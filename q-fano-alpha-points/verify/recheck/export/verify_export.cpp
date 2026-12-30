// Stand-alone search. No data files, floating-point tests or external solvers.
// The program must reach PASS. Build with assertions enabled.
#ifdef NDEBUG
#error "Assertions are part of the verification"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
#include <unistd.h>
using namespace std;
using Byte=unsigned char;
using Word=unsigned long long;
using Line=array<int,3>;
using Plane=array<int,7>;
using Tuple=array<int,5>;
using Matrix=array<Byte,128>;
static_assert(sizeof(Word)>=8);

int rep(int p,int x){return min(x,x^p);}
struct Star { int p; Byte j[128]; };
// Generate omega operators. Extend the known domain by x and y=Jx.
// On the first pair we equate J and J+I.
template<class F>
void extend(Star& a,int *dom,int n,F& visit){
    if(n==128){visit(a);return;}
    int x=1;
    while(a.j[x]!=255)x++;
    for(int y=x+1;y<128;y++) {
        if(a.j[y]!=255 || y!=rep(a.p,y) || a.j[x^y]!=255) continue;
        if(n==2 && y>rep(a.p,x^y))continue;
        for(int k=0;k<n;k++) {
            int z=dom[k],w=a.j[z];
            dom[n+k]=x^z; a.j[x^z]=rep(a.p,y^w);
            dom[2*n+k]=y^z; a.j[y^z]=rep(a.p,x^y^w);
            dom[3*n+k]=x^y^z; a.j[x^y^z]=rep(a.p,x^w);
        }
        extend(a,dom,4*n,visit);
        for(int k=n;k<4*n;k++)a.j[dom[k]]=255;
    }
}
template<class F>
void generate(int p,F visit){
    Star a; a.p=p;
    fill(a.j,a.j+128,255);
    a.j[0]=a.j[p]=0;
    int dom[128]={0,p};
    extend(a,dom,2,visit);
}

// Geometry. Subspace IDs are assigned in order of their greedy bases.
int lineId[128][128],planeId[128][128][128];
vector<Line> lines;
vector<Plane> planes,incidence;
vector<int> through[2667];
void geometry(){
    for(int a=1;a<128;a++)for(int b=a+1;b<128;b++)if((a^b)>b){
        Line l={a,b,a^b};
        for(int x:l)for(int y:l)if(x!=y)lineId[x][y]=lines.size();
        lines.push_back(l);
    }
    assert(lines.size()==2667);
    for(auto [a,b,d]:lines)for(int c=b+1;c<128;c++)
    if(c<(c^a) && c<(c^b) && c<(c^d)){
        Plane p={a,b,d,c,a^c,b^c,d^c},inc;
        int k=0;
        for(int x:p)for(int y:p)if(y!=x){
            if(x<y && y<(x^y)){
                int i=lineId[x][y];assert(k<7);
                inc[k++]=i;through[i].push_back(planes.size());
            }
            for(int z:p)if(z!=x && z!=y && z!=(x^y))planeId[x][y][z]=planes.size();
        }
        assert(k==7);
        planes.push_back(p);incidence.push_back(inc);
    }
    assert(planes.size()==11811);
    for(auto& r:through)assert(r.size()==31);
}
int join(const Star& a,int x){
    assert(x && x!=a.p);
    return planeId[a.p][x][a.j[x]];
}
vector<int> blocks(const Star& a){
    bool seen[128]={};
    vector<int> v;
    for(int x=1;x<128;x++)if(x!=a.p && !seen[x]){
        int t=join(a,x);v.push_back(t);
        for(int u:planes[t]){
            if(u!=a.p)assert(!seen[u] && join(a,u)==t);
            seen[u]=true;
        }
    }
    assert(v.size()==21);return v;
}
// The two stars must agree on their common block, and every other
// block of the second must avoid all lines used by the first.
struct Family{
    vector<int> ids;
    bool used[2667]={};
    explicit Family(const Star& a):ids(blocks(a)){
        for(int t:ids)for(int l:incidence[t]){assert(!used[l]);used[l]=true;}
    }
    bool accepts(const vector<int>& v,int common)const{
        for(int t:v)if(t!=common)for(int l:incidence[t])if(used[l])return false;
        return true;
    }
};
bool agrees(const Star& a,const Star& b){
    return a.p!=b.p && join(a,b.p)==join(b,a.p);
}

// A map used to discard cases must be an invertible linear map that
// takes every source star to the specified target star.
void verifyMap(const Matrix& g){
    bool seen[128]={};
    for(int x=0;x<128;x++){
        assert(g[x]<128 && !seen[g[x]]);seen[g[x]]=true;
        for(int e=1;e<128;e*=2)assert(g[x^e]==(g[x]^g[e]));
    }
}
bool carries(const Matrix& g,const Star& a,const Star& b){
    if(g[a.p]!=b.p)return false;
    for(int x=1;x<128;x++)if(x!=a.p){
        int y=g[x],z=g[a.j[x]];
        if(rep(b.p,z)!=b.j[y] && rep(b.p,z^y)!=b.j[y])return false;
    }
    return true;
}
Word key(const Star& a){
    Word code[2]={Word(a.p),Word(a.p)};
    for(int x=1;x<=64;x*=2)for(int d=0;d<2;d++)
        code[d]=(code[d]<<7)|rep(a.p,a.j[x]^(d*x));
    return min(code[0],code[1]);
}
Matrix expandMap(Word x){
    Matrix g={};
    for(int j=1;j<=64;j*=2,x>>=7)
        for(int i=0;i<j;i++)g[i+j]=g[i]^(x&127);
    return g;
}
Matrix inverse(const Matrix& g){
    Matrix h={};
    for(int i=0;i<128;i++)h[g[i]]=i;
    return h;
}
// Solve g(source.p)=target.p, g J_source = (J_target + eI) g mod target.p
// on the 49 bits of g for each of the four choices of e on the two stars.
vector<Matrix> transport(const Star& a,const Star& b,const Star& u,const Star& v,bool single){
    vector<Matrix> maps;
    for(int option=0;option<4;option++){
        Word piv[49]={},rhs=1ULL<<49;
        bool bad=false;
        auto eq=[&](Word x){
            while(x && x!=rhs){
                int i=__builtin_ctzll(x);
                if(!piv[i]){piv[i]=x;return;}
                x^=piv[i];
            }
            if(x)bad=true;
        };
        auto vec=[&](int x,int k){
            Word w=0;
            for(int i=0;i<7;i++)if(x&(1<<i))w|=1ULL<<(7*i+k);
            return w;
        };
        auto impose=[&](const Star& s,const Star& t,int e){
            for(int k=0;k<7;k++)eq(vec(s.p,k)^((t.p>>k&1)*rhs));
            for(int x=1;x<128;x*=2)for(int k=0;k<7;k++){
                Word w=0;
                for(int i=0;i<7;i++){
                    int y=1<<i;
                    if(rep(t.p,y)&(1<<k))w^=vec(s.j[x],i);
                    if(rep(t.p,t.j[y]^(e*y))&(1<<k))w^=vec(x,i);
                }
                eq(w);
            }
        };
        impose(a,u,option&1);impose(b,v,option>>1);
        if(bad)continue;
        vector<int> freebits;
        for(int i=0;i<49;i++)if(!piv[i])freebits.push_back(i);
        assert(freebits.size()<16);
        for(int mask=0;mask<(1<<freebits.size());mask++){
            Word w=rhs;
            for(int i=0;i<freebits.size();i++)if(mask>>i&1)w|=1ULL<<freebits[i];
            for(int i=48;i>=0;i--)if(piv[i] && __builtin_parityll(w&piv[i]))w|=1ULL<<i;
            Matrix g=expandMap(w);
            if(find(g.begin()+1,g.end(),0)!=g.end())continue;
            verifyMap(g); assert(carries(g,a,u) && carries(g,b,v));
            maps.push_back(g);
            if(single)return maps;
        }
    }
    assert(!maps.empty());return maps;
}
vector<Star> stars;
vector<Family> families;
unordered_map<Word,int> indexOf;
vector<Matrix> group,anchor;
vector<vector<int>> action;
Matrix flip;
vector<vector<int>> larger;
int imageId(int i,const Matrix& g){
    Star t;t.p=g[stars[i].p];
    for(int x=0;x<128;x++)t.j[g[x]]=g[stars[i].j[x]];
    return indexOf.at(key(t));
}
void setup(){
    // Any first star can be put in standard form, with the second
    // center at 2. Test every compatible choice of the second star.
    int count=0,pairs=0;
    generate(1,[&](const Star& t){if(!count++)stars.push_back(t);});
    assert(count==55552);
    Star a=stars[0];Family A(a);
    generate(2,[&](const Star& t){
        if(!agrees(a,t) || !A.accepts(blocks(t),join(a,2)))return;
        if(!pairs++)stars.push_back(t);
        transport(a,t,a,stars[1],true);
    });
    assert(pairs==960);
    Star b=stars[1];Family B(b);
    for(int p=3;p<128;p++){
        int generated=0;
        generate(p,[&](const Star& t){
            generated++;
            if(!agrees(a,t) || !agrees(b,t))return;
            auto v=blocks(t);
            if(A.accepts(v,join(a,p)) && B.accepts(v,join(b,p)))stars.push_back(t);
        });
        assert(generated==count);
    }
    // For convenience, put centers outside the anchor block first.
    assert(a.j[2]==4);
    stable_partition(stars.begin()+2,stars.end(),[](const Star& t){return t.p>7;});
    int N=stars.size();assert(N==5402);
    for(int i=0;i<N;i++){
        families.emplace_back(stars[i]);
        indexOf[key(stars[i])]=i;
    }
    assert(indexOf.size()==N);
    group=transport(a,b,a,b,false);
    flip=transport(b,a,a,b,true)[0];
    for(int i=0;i<N;i++)
        anchor.push_back(i<2?expandMap(0):transport(a,stars[i],a,b,true)[0]);
    for(int x=0;x<128;x++)anchor[1][x]=x;
    for(auto& g:group){
        vector<int> f;
        for(int i=0;i<N;i++)f.push_back(imageId(i,g));
        action.push_back(f);
    }
    larger.resize(N);
    long long edges=0,triangles=0;
    for(int i=2;i<N;i++)for(int j=i+1;j<N;j++)
        if(agrees(stars[i],stars[j]) &&
           families[i].accepts(families[j].ids,join(stars[i],stars[j].p))){
            larger[i].push_back(j);edges++;
        }
    // Raw number of anchored triples of extra stars (no symmetry cuts).
    vector<int> mark(N);
    for(int i=2;i<N;i++){
        for(int j:larger[i])mark[j]=i;
        for(int j:larger[i])for(int k:larger[j])triangles+=mark[k]==i;
    }
    printf("stars/center %d, pairs tested %d, stabilizer maps %zu\n",count,pairs,group.size());
    printf("extra stars %d, edges %lld, triangles %lld\n",N-2,edges,triangles);
    fflush(stdout);
}
Matrix compose(const Matrix& g,const Matrix& h){
    Matrix r;
    for(int x=0;x<128;x++)r[x]=g[h[x]];
    return r;
}
// The search heuristic is not trusted to identify equivalent prefixes.
// For each rejection, check the full map on every point of every star
// and verify that the target tuple is strictly earlier in the ordering.
void verifyDecrease(const Tuple& v,int n,const Matrix& g){
    verifyMap(g);
    Tuple u={};
    for(int k=0;k<n;k++){
        u[k]=imageId(v[k],g);
        assert(carries(g,stars[v[k]],stars[u[k]]));
    }
    sort(u.begin(),u.begin()+n);
    assert(u[0]==0 && u[1]==1);
    for(int k=1;k<n;k++)assert(u[k]>u[k-1]);
    assert(lexicographical_compare(u.begin(),u.begin()+n,v.begin(),v.begin()+n));
}
bool decrease(const Tuple& v,int n){
    for(int i=0;i<n;i++){
        Matrix first=i?compose(flip,anchor[v[i]]):anchor[1];
        for(int j=0;j<n;j++)if(j!=i){
            Matrix g=compose(anchor[imageId(v[j],first)],first);
            Tuple w={};
            int len=0;
            for(int k=0;k<n;k++)if(k!=i && k!=j)w[len++]=imageId(v[k],g);
            for(int m=0;m<int(action.size());m++){
                const auto& f=action[m];
                int x=f[w[0]],y=len>=2?f[w[1]]:10000,z=len>=3?f[w[2]]:10000;
                if(x>y)swap(x,y);
                if(y>z)swap(y,z);
                if(x>y)swap(x,y);
                Tuple u={0,1,x,y,z};
                if(lexicographical_compare(u.begin(),u.begin()+n,v.begin(),v.begin()+n)){
                    verifyDecrease(v,n,compose(group[m],g));
                    return true;
                }
            }
        }
    }
    return false;
}

// Exact certificates. A weight vector with 7 * total < L * minimum
// is impossible for an exact cover of L lines by L/7 remaining blocks.
// Check this independently of the compressed indices used to find it.
using T=long long;
constexpr T unit=1LL<<30;
bool covered[2667];
bool available(int t){
    for(int l:incidence[t])if(covered[l])return false;
    return true;
}
void certify(const T weight[]){
    T sum=0;
    int L=0;
    for(int l=0;l<2667;l++)if(!covered[l]){
        assert(-63*unit<=weight[l] && weight[l]<=63*unit);
        L++;sum+=weight[l];
    }
    assert(L>0);
    for(int t=0;t<11811;t++)if(available(t)){
        T s=0;
        for(int l:incidence[t])s+=weight[l];
        assert(L*s>7*sum);
    }
}

// Integer iteration for finding a separating vector, or a branching line.
// All arrays here are scratch space. Recursion retains only 'covered'.
Plane rows[11811];
int original[2667];
T y[2667],x[11811],z[11811],gradient[11811];
long long steps=0;
int findCut(int limit){
    int L=0,R=0,id[2667];
    for(int l=0;l<2667;l++)if(!covered[l]){
        original[L]=l;id[l]=L++;
    }
    assert(L>0);
    for(int t=0;t<11811;t++)if(available(t)){
        int k=0;
        for(int l:incidence[t])rows[R][k++]=id[l];
        x[R]=z[R]=unit/8;R++;
    }
    for(int it=1;it<=limit;it++){
        steps++;
        fill(y,y+L,-unit);
        for(int j=0;j<R;j++)for(int i:rows[j])y[i]+=z[j];
        T mn=1LL<<60,total=0;
        for(int i=0;i<L;i++)total+=y[i];
        for(int j=0;j<R;j++){
            T s=0;
            for(int i:rows[j])s+=y[i];
            gradient[j]=s;mn=min(mn,s);
        }
        if(!R || L*mn>7*total){
            T weight[2667]={};
            for(int i=0;i<L;i++)weight[original[i]]=y[i];
            certify(weight);return -1;
        }
        for(int j=0;j<R;j++){
            T t=max(0LL,min(unit,z[j]-gradient[j]/64));
            z[j]=t+(t-x[j])*(it-1)/(it+2);x[j]=t;
        }
    }
    T mx[2667]={};
    for(int j=0;j<R;j++)for(int i:rows[j])mx[i]=max(mx[i],x[j]);
    return original[min_element(mx,mx+L)-mx];
}

int tested[11],branched[11];
void exclude(int depth){
    assert(depth<=10);
    tested[depth]++;
    int l=findCut(depth?800:1200);
    if(l<0)return;
    assert(l<2667 && !covered[l]);
    branched[depth]++;
    for(int t:through[l])if(available(t)){
        for(int i:incidence[t])covered[i]=true;
        exclude(depth+1);
        for(int i:incidence[t])covered[i]=false;
    }
}
#ifndef INVOLUTION_CHECK
// Optional additional result for real nonnegative block weights.
// Only an unbranched certificate is allowed to prune this search.
int additional[10],uncut[10],extraIds[9];
long long extraSteps=0;
void extensions(const vector<int>& cand,int n){
    for(int i:cand){
        vector<int> added;
        for(int t:families[i].ids)if(available(t)){
            added.push_back(t);
            for(int l:incidence[t])covered[l]=true;
        }
        additional[n+1]++;
        extraIds[n]=i;
        long long start=steps;
        int result=findCut(1000);
        extraSteps+=steps-start;steps=start;
        if(result>=0){
            uncut[n+1]++;
            printf("fractional candidate size %d: 0 1",n+1);
            for(int j=2;j<=n;j++)printf(" %d",extraIds[j]);
            puts("");
            if(n+1==9){puts("UNRESOLVED");exit(1);}
            vector<int> next;
            set_intersection(cand.begin(),cand.end(),larger[i].begin(),larger[i].end(),back_inserter(next));
            extensions(next,n+1);
        }
        for(int t:added)for(int l:incidence[t])covered[l]=false;
    }
}
int tried[2][6],kept[2][6];
Tuple path={0,1};
void visit(int n,const vector<int>& cand){
    for(int i:cand){
        path[n]=i;
        bool inside=stars[path[2]].p<=7;
        tried[inside][n+1]++;
        if(decrease(path,n+1))continue;
        kept[inside][n+1]++;
        if(n+1==5){
            fprintf(stderr,"T %d %d %d %d %d\n",path[0],path[1],path[2],path[3],path[4]);
            continue;
            bool selected[11811]={};
            fill(covered,covered+2667,false);
            for(int j:path)for(int t:families[j].ids)if(!selected[t]){
                selected[t]=true;
                for(int l:incidence[t]){assert(!covered[l]);covered[l]=true;}
            }
            int before=branched[0];
            exclude(0);
            if(branched[0]>before){
                copy(path.begin(),path.end(),extraIds);
                vector<int> next;
                set_intersection(cand.begin(),cand.end(),larger[i].begin(),larger[i].end(),back_inserter(next));
                extensions(next,5);
            }
            if(branched[0]>before)printf("split %d: %d %d %d\n",tested[0],path[2],path[3],path[4]);
            if(tested[0]%1000==0 || branched[0]>before){
                printf("checked %d, iterations %lld\n",tested[0],steps);
                fflush(stdout);
            }
        }else{
            vector<int> next;
            set_intersection(cand.begin(),cand.end(),larger[i].begin(),larger[i].end(),back_inserter(next));
            visit(n+1,next);
        }
    }
}
int main(){
    alarm(1200);
    geometry();setup();
    vector<int> start;
    for(int i=2;i<int(stars.size());i++)start.push_back(i);
    for(int i=0;i<int(stars.size());i++){
        fprintf(stderr,"S %d %d",i,stars[i].p);
        for(int t:families[i].ids){unsigned long long lo=0,hi=0;for(int u:planes[t]){if(u<64)lo|=1ULL<<u;else hi|=1ULL<<(u-64);}fprintf(stderr," %llx:%llx",hi,lo);}
        fprintf(stderr,"\n");
    }
    visit(2,start);
    return 0;
    for(int a=0;a<2;a++)for(int k=3;k<=5;k++)
        printf("inside %d, size %d: tried %d, kept %d\n",a,k,tried[a][k],kept[a][k]);
    for(int d=0;d<=10;d++)if(tested[d])
        printf("depth %d: tests %d, branched %d, certificates %d\n",d,tested[d],branched[d],tested[d]-branched[d]);
    for(int k=6;k<=9;k++)
        printf("fractional size %d: tried %d uncut %d\n",k,additional[k],uncut[k]);
    printf("extra iterations %lld\n",extraSteps);
    assert(tested[0]==35739);
    printf("PASS, iterations %lld\n",steps);
}
#endif
