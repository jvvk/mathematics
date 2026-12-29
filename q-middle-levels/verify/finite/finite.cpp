// Deterministic search and certificate check for the prime powers q = 3..19 of paper/note.tex, Section 8.
// Compile with -O3 -std=c++17. Single threaded. Never compile out checks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
#include <unistd.h>
#include <cstring>
using namespace std;
using I = int64_t;
using U = uint64_t;
#define REQUIRE(x) do { if(!(x)){fprintf(stderr,"check failed, line %d\n",__LINE__); exit(1);} }while(0)

U mix(U x) {
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
U seed=0;
U draw(){return mix(seed+=0x9e3779b97f4a7c15ULL);}

// All nonzero field elements are stored as logs to base x. Zero is -1.
// Construct arithmetic from scratch in F_q[x], x^7 = poly (digits base q).
int q,Q[8],M,N,D,poly,minus1,inv3;
int plusq[20][20],timesq[20][20],off[8],invq[20],lg[20],pw[20];
int smalladd(int a,int b){
    if(!(q&(q-1)))return a^b;
    if(q==9)return (a+b)%3+3*((a/3+b/3)%3);
    return (a+b)%q;
}
int smallmul(int a,int b){
    if(!(q&(q-1))){
        int r=0;
        while(b){
            if(b&1)r^=a;
            b>>=1; a*=2;
            if(a>=q)a^=(q==4?7:q==8?11:19);
        }
        return r;
    }
    if(q==9)return (a%3*(b%3)-a/3*(b/3)+9)%3+3*((a/3*(b%3)+a%3*(b/3))%3);
    return a*b%q;
}
vector<int> expT,logT,low[20],high[20],Z;
int scaleRaw(int a,int v){return low[a][v%Q[4]]+high[a][v/Q[4]];}
int indexRaw(int v,int &c){
    int i=6;
    while(v<Q[i]) --i;
    c=v/Q[i];
    return off[i]+scaleRaw(invq[c],v)-Q[i];
}
int mod(I x,int m){int r=x%m;return r<0?r+m:r;}
int rawZ(int t){
    // x^t + 1 = x^(j*N) (x^r + x^(-j*N)).
    int j=t/N,r=t%N,v=expT[r],a=v%q;
    v+=plusq[a][pw[j?q-1-j:0]]-a;
    if(!v)return -1;
    int c,idx=indexRaw(v,c);
    return mod(logT[idx]+I(j+lg[c])*N,M);
}
int times(int a,int b){
    if(a<0||b<0)return -1;
    int v=a+b;
    return v>=M?v-M:v;
}
int neg(int a){return times(minus1,a);}
int raise(int a,I b){return a<0?-1:mod(a*b,M);}
int add(int a,int b){
    if(a<0)return b;
    if(b<0)return a;
    int t=b-a;
    if(t<0)t+=M;
    if(t>M/2){swap(a,b);t=M-t;}
    return times(a,Z.empty()?rawZ(t):Z[t]);
}
void field(){
    Q[0]=1;
    for(int i=1;i<=7;i++){Q[i]=Q[i-1]*q;off[i]=off[i-1]+Q[i-1];}
    M=Q[7]-1;N=M/(q-1);D=off[4];minus1=q%2?M/2:0;
    for(int a=0;a<q;a++)for(int b=0;b<q;b++){
        plusq[a][b]=smalladd(a,b);timesq[a][b]=smallmul(a,b);
        if(timesq[a][b]==1)invq[a]=b;
    }
    for(int a=1;a<q;a++){
        REQUIRE(invq[a]);
        low[a].resize(Q[4]);high[a].resize(Q[3]);
        for(int i=1;i<Q[4];i++)low[a][i]=q*low[a][i/q]+timesq[a][i%q];
        for(int i=1;i<Q[3];i++)high[a][i]=Q[4]*low[a][i];
    }
    expT.resize(N);logT.assign(N,-1);
    int v=1;
    for(int i=0;i<N;i++){
        expT[i]=v;
        REQUIRE(v>0 && v<=M);
        int c,idx=indexRaw(v,c);
        REQUIRE(idx>=0 && idx<N && logT[idx]==-1);
        logT[idx]=i; // corrected below for the leading coefficient
        int h=v/Q[6];
        v=(v%Q[6])*q;
        if(h)for(int j=0;j<7;j++){
            int a=v/Q[j]%q,b=timesq[h][poly/Q[j]%q];
            v+=(plusq[a][b]-a)*Q[j];
        }
    }
    REQUIRE(v>0&&v<q);
    int g=1;
    for(int j=0;j<q-1;j++){
        REQUIRE(j==0||g!=1);
        lg[g]=j;pw[j]=g;g=timesq[v][g];
    }
    REQUIRE(g==1);
    for(int i=0;i<N;i++){
        int c,idx=indexRaw(expT[i],c);
        logT[idx]=mod(i-I(lg[c])*N,M);
    }
    for(int i=1;i<N;i++)if(I(i)*off[3]%N==1){inv3=i;break;}
    REQUIRE(inv3>0);
    if(q<=16){
        Z.resize(M/2+1);
        for(int t=0;t<=M/2;t++)Z[t]=rawZ(t);
        vector<int>().swap(expT);vector<int>().swap(logT);
    }
}

// Key is the normalized polynomial F^3 + a F^2 + b F - 1, F(z)=z^q.
struct Key {int a,b;};
bool operator==(Key x,Key y){return x.a==y.a&&x.b==y.b;}
U code(Key x){return (U(unsigned(x.a+1))<<32)|unsigned(x.b+1);}
Key normalize(int a,int b,int c){
    REQUIRE(c>=0 && (c-minus1)%(q-1)==0);
    int l=mod(I((minus1-c)/(q-1))*inv3,N);
    return {times(a,mod(I(l)*(Q[3]-Q[2]),M)),times(b,mod(I(l)*(Q[3]-q),M))};
}
// Build a subspace polynomial directly from independent vectors.
using Poly=array<int,5>;
Poly span(initializer_list<int> vectors){
    Poly p={0,-1,-1,-1,-1};int d=0;
    for(int x:vectors){
        int y=-1;
        for(int i=0;i<=d;i++)y=add(y,times(p[i],raise(x,Q[i])));
        REQUIRE(y>=0);
        int t=neg(raise(y,q-1));
        for(int i=d+1;i>=0;i--)p[i]=add(i?raise(p[i-1],q):-1,times(t,p[i]));
        d++;
    }
    return p;
}
Key space3(Poly p){return normalize(p[2],p[1],p[0]);}
Key dual4(int A,int C,int E){
    // P=F^4+A F^3+B F^2+C F+E. R P=F^7-1, R=F^3+u F^2+v F+w.
    int u=neg(raise(A,Q[3])),w=mod(minus1-E,M);
    int v=times(neg(times(w,C)),mod(-I(E)*q,M));
    int c=mod(-I(w)*Q[3],M);
    return normalize(times(c,raise(v,Q[2])),times(c,raise(u,q)),c);
}
Key perp(Poly p){return dual4(p[3],p[1],p[0]);}
// Extend by x^e and take the trace annihilator. Return false for dependent x^e.
bool neighbor(Key s,int e,Key &r){
    int z=add(add(raise(e,Q[3]),times(s.a,raise(e,Q[2]))),
              add(times(s.b,raise(e,q)),neg(e)));
    if(z<0)return false;
    int t=raise(z,q-1);
    r=dual4(add(raise(s.a,q),neg(t)),neg(add(0,times(t,s.b))),t);
    return true;
}
int fold;
bool emitWalk;
Key frob(Key x,int j){return {raise(x.a,Q[j]),raise(x.b,Q[j])};}
Key canon(Key x,int &shift){
    Key y=x;shift=0;
    for(int j=1;j<fold;j++){
        Key z=frob(x,j);
        REQUIRE(!(z==x));
        if(code(z)<code(y)){y=z;shift=j;}
    }
    return y;
}

// The search uses an implicit treap for suffix reversals. A separate
// undirected list retains witnesses for the final mathematical check.
struct Link {int to,e;}; // nonnegative at source, bitwise complement at target
struct Node {Key key; Link edge[2]; int l,r,p; bool flip;};
vector<Node> V;
vector<int> table;
int slot(Key x){
    unsigned mask=table.size()-1,h=mix(code(x))&mask;
    while(table[h] && !(V[table[h]].key==x))h=(h+1)&mask;
    return h;
}
void connect(int i,int j,int e){
    auto put=[](int a,int b,int f){
        auto &w=V[a].edge;
        int h=!!w[0].to;REQUIRE(!w[h].to);w[h]={b,f};
    };
    put(i,j,e);put(j,i,~e);
}
void cut(int i,int j){
    auto drop=[](int a,int b){
        auto &w=V[a].edge;
        int h=w[0].to!=b;REQUIRE(w[h].to==b);w[h]={0,0};
    };
    drop(i,j);drop(j,i);
}
void push(int i){
    auto &v=V[i];
    if(v.flip){
        swap(v.l,v.r);
        if(v.l)V[v.l].flip^=1;
        if(v.r)V[v.r].flip^=1;
        v.flip=false;
    }
}
int join(int i,int j){
    if(!i||!j)return i+j;
    if(mix(i)>mix(j)){
        push(i);int r=join(V[i].r,j);
        V[i].r=r;V[r].p=i;return i;
    }
    push(j);int l=join(i,V[j].l);
    V[j].l=l;V[l].p=j;return j;
}
// Split after node i. Return two roots.
pair<int,int> split(int i){
    int stack[256],k=0;
    for(int a=i;a;a=V[a].p){REQUIRE(k<256);stack[k++]=a;}
    for(int t=k-1;t>=0;t--)push(stack[t]);
    int a=i,b=V[i].r;
    V[i].r=0;
    for(int t=1;t<k;t++){
        int v=stack[t];
        if(V[v].l==stack[t-1]){V[v].l=b;if(b)V[b].p=v;b=v;}
        else {REQUIRE(V[v].r==stack[t-1]);V[v].r=a;V[a].p=v;a=v;}
    }
    V[a].p=V[b].p=0;return {a,b};
}
int first(int i){
    REQUIRE(i);
    for(;;){push(i);if(!V[i].l)return i;i=V[i].l;}
}

// Ignore the search tree. Recheck a simple cycle of exactly target vertices
// beginning with the five prescribed vertices. For fold=7 test its net twist.
bool verify(int target,const Key *start,int last,int closeExp){
    vector<bool> seen(target+1,false);
    vector<Key> walk;
    if(emitWalk) walk.reserve(target+1);
    fill(table.begin(),table.end(),0);
    int twist=0,i=1,prev=0,initial=0;
    for(int step=0;step<target;step++){
        REQUIRE(i>=1&&i<=target&&!seen[i]);seen[i]=true;
        Key s=V[i].key;int shift;
        REQUIRE(canon(s,shift)==s);
        int h=slot(s);REQUIRE(!table[h]);table[h]=i;
        if(step<5){
            REQUIRE(i==step+1&&canon(start[step],shift)==s);
            if(step==0){initial=shift;twist+=shift;}
            if(step==4)twist-=shift;
        }
        if(emitWalk)walk.push_back(step<5?start[step]:frob(s,mod(twist-initial,fold)));
        if(step<4){prev=i;i++;continue;}
        Link l;
        if(step+1==target){REQUIRE(i==last);l={1,closeExp};}
        else {
            auto &w=V[i].edge;
            l=w[0].to&&w[0].to!=prev?w[0]:w[1];
            REQUIRE(l.to>=5&&l.to<=target);
        }
        int j=l.to;bool back=l.e<0;
        int e=back?~l.e:l.e;
        Key r;
        REQUIRE(e>=0&&e<N&&neighbor(V[back?j:i].key,e,r));
        REQUIRE(canon(r,shift)==V[back?i:j].key);
        twist+=back?shift:-shift;
        prev=i;i=j;
    }
    fprintf(stderr,"checked %d distinct keys and cycle edges, twist %d mod %d\n",target,mod(twist,fold),fold);
    if(emitWalk && (fold==1 || twist%7)){
        walk.push_back(frob(start[0],mod(twist,fold)));
        for(auto &s:walk) printf("%d %d\n",s.a,s.b);
    }
    return fold==1||twist%7;
}
int main(int argc,char**argv){
    alarm(3300);
    REQUIRE(argc==2||(argc==3 && !strcmp(argv[2],"--emit")));
    emitWalk=argc==3;q=atoi(argv[1]);
    switch(q){
      case 3:poly=11;break;case 4:poly=27;break;case 5:poly=7;break;
      case 7:poly=10;break;case 8:poly=83;break;case 9:poly=13;break;
      case 11:poly=18;break;case 13:poly=132;break;case 16:poly=34;break;
      case 17:poly=20;break;case 19:poly=162;break;default:return 1;
    }
    fold=q>=17?7:1;
    fprintf(stderr,"q=%d poly=%d fold=%d\n",q,poly,fold);
    field();
    int n=(q*q-q+1)*off[5],target=n/fold;
    REQUIRE(fold*target==n);
    Key start[]={perp(span({0,1,2,4})),space3(span({0,1,2})),
                 perp(span({0,1,2,add(4,5)})),space3(span({0,1,4})),perp(span({0,1,2,5}))};
    V.resize(target+1);
    int m=1;while(m<1.35*target)m*=2;
    table.assign(m,0);
    int root=0,last=5,len=5;
    for(int i=1;i<=5;i++){
        int t;Key s=canon(start[i-1],t);
        int h=slot(s);REQUIRE(!table[h]);
        V[i].key=s;table[h]=i;
        root=join(root,i);V[root].p=0;
    }
    fprintf(stderr,"field and prescribed segment checked, target %d\n",target);
    I rotations=0;
    int tries=0;
    for(I it=1;it<=I(1000)*target;it++){
        if(it%max(100000,target/2)==0)fprintf(stderr,"trials %lld length %d rotations %lld\n",(long long)it,len,(long long)rotations);
        int e=draw()%N,t;Key r;
        if(!neighbor(V[last].key,e,r))continue;
        Key s=canon(r,t);
        int h=slot(s),i=table[h];
        if(!i){
            REQUIRE(len<target);
            int j=++len;
            V[j].key=s;table[h]=j;connect(last,j,e);last=j;
            root=join(root,j);V[root].p=0;tries=0;
            continue;
        }
        if(i==1&&len==target&&verify(target,start,last,e)){
            fprintf(stderr,"PASS q=%d n=%d trials=%lld rotations=%lld\n",q,n,(long long)it,(long long)rotations);
            return 0;
        }
        if(i<5||i==last||++tries<(len<target?32:8))continue;
        tries=0;
        auto [a,b]=split(i);int j=first(b);
        if(j!=last){
            cut(i,j);connect(last,i,e);last=j;
            V[b].flip^=1;rotations++;
        }
        root=join(a,b);V[root].p=0;
    }
    REQUIRE(false);
}
