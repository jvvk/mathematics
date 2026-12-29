// Independent checker for the streams from finite.cpp --emit. C++17.
// Uses ordinary degree-6 polynomial representatives, field products and
// row reduction. Does not use the search, its neighbor rule or its tables.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
#include <unistd.h>
using namespace std;
using Row=array<int,7>;
using Mat=array<Row,12>;
using Key=pair<int,int>;
void check(bool ok){if(!ok){cerr<<"audit failure\n";exit(1);}}
int q,M,N,pol,label;
int sumT[20][20],prodT[20][20],opposite[20],recip[20];
// K=F_p[y]/f with three potentially nonzero lower coefficients for f.
void base(){
    int p=2;while(q%p)++p;
    int d=0;for(int h=q;h>1;h/=p)++d;
    // y^d = constant + linear*y in each non-prime case.
    int constant=(q==9?2:1),linear=(q==9?0:1);
    for(int i=0;i<q;i++)for(int j=0;j<q;j++){
        int a[4]={},b[4]={},c[8]={};
        for(int h=0,u=i,v=j;h<d;h++,u/=p,v/=p){a[h]=u%p;b[h]=v%p;}
        for(int h=0;h<d;h++)for(int k=0;k<d;k++)c[h+k]+=a[h]*b[k];
        for(int h=2*d-2;h>=d;h--){
            c[h-d]+=constant*c[h];c[h-d+1]+=linear*c[h];
        }
        int u=0,v=0;
        for(int h=d-1;h>=0;h--){u=p*u+(a[h]+b[h])%p;v=p*v+c[h]%p;}
        sumT[i][j]=u;prodT[i][j]=v;
        if(!u)opposite[i]=j;
        if(v==1)recip[i]=j;
    }
    for(int i=1;i<q;i++)check(prodT[i][recip[i]]==1);
}
Row X={0,1},one={1},poly;
Row add(Row a,const Row &b){
    for(int j=0;j<7;j++)a[j]=sumT[a[j]][b[j]];
    return a;
}
Row mul(const Row &a,const Row &b){
    int t[13]={};
    for(int i=0;i<7;i++)if(a[i])for(int j=0;j<7;j++)
        t[i+j]=sumT[t[i+j]][prodT[a[i]][b[j]]];
    // All eleven polynomials satisfy x^7 = c0+c1*x+c2*x^2.
    for(int i=12;i>=7;i--)for(int j=0;j<3;j++)
        t[i-7+j]=sumT[t[i-7+j]][prodT[t[i]][poly[j]]];
    return {t[0],t[1],t[2],t[3],t[4],t[5],t[6]};
}
Row power(Row a,int e){
    Row b=one;
    while(e){if(e&1)b=mul(a,b);a=mul(a,a);e/=2;}
    return b;
}
Row lo[32768],hi[32768],Q1[7],Q2[7],Q3[7];
Row elt(int e){return e<0?Row{}:mul(lo[e%32768],hi[e/32768]);}
void setup(){
    base();
    M=q*q*q*q*q*q*q-1;N=M/(q-1);
    check(pol<q*q*q);
    for(int j=0,v=pol;j<3;j++,v/=q)poly[j]=v%q;
    check(power(X,M)==one);
    int m=M;
    for(int i=2;i*i<=m;i++)if(m%i==0){
        check(power(X,M/i)!=one);
        while(m%i==0)m/=i;
    }
    if(m>1)check(power(X,M/m)!=one);
    Row z=power(X,label);
    check(z[0]&&z[0]==z[1]&&all_of(z.begin()+2,z.end(),[](int c){return c==0;}));
    check(gcd(2*label-1,N)==1);
    lo[0]=hi[0]=one;
    Row step=power(X,32768);
    for(int i=1;i<32768;i++){lo[i]=mul(lo[i-1],X);hi[i]=mul(hi[i-1],step);}
    for(int i=0;i<7;i++){
        Row v={};v[i]=1;
        Q1[i]=power(v,q);Q2[i]=power(Q1[i],q);Q3[i]=power(Q2[i],q);
        Q3[i][i]=sumT[Q3[i][i]][opposite[1]];
    }
}
// If requested, place a basis of the nullspace into 'out'.
int rankOf(Mat &A,int rows,Mat *out=nullptr){
    int r=0,where[7];
    for(int j=0;j<7;j++){
        int i=r;while(i<rows&&!A[i][j])++i;
        where[j]=-1;
        if(i==rows)continue;
        swap(A[r],A[i]);where[j]=r;
        int c=recip[A[r][j]];
        for(int k=j;k<7;k++)A[r][k]=prodT[c][A[r][k]];
        for(i=out?0:r+1;i<rows;i++)if(i!=r&&A[i][j]){
            int h=opposite[A[i][j]];
            for(int k=j;k<7;k++)A[i][k]=sumT[A[i][k]][prodT[h][A[r][k]]];
        }
        ++r;
    }
    if(out){
        int h=0;
        for(int j=0;j<7;j++)if(where[j]<0){
            Row v={};v[j]=1;
            for(int k=0;k<7;k++)if(where[k]>=0)v[k]=opposite[A[where[k]][j]];
            (*out)[h++]=v;
        }
    }
    return r;
}
Mat roots(Key s){
    Row a=elt(s.first),b=elt(s.second);
    Mat A={},R={};
    for(int j=0;j<7;j++){
        Row c=add(Q3[j],add(mul(a,Q2[j]),mul(b,Q1[j])));
        for(int i=0;i<7;i++)A[i][j]=c[i];
    }
    check(rankOf(A,7,&R)==4);
    return R;
}
// Test whether products of the two spaces span a proper subspace.
bool proper(const Mat &R,const Mat &S,int d=3){
    Mat A={};
    for(int i=0;i<3;i++)for(int j=0;j<d;j++)A[i*d+j]=mul(R[i],S[j]);
    return rankOf(A,3*d)<7;
}
// Check the five required orbit identities. In each case form a 4-space
// whose annihilator must be in the given orbit.
void prescribed(const Mat &R,int i){
    Mat B={};
    B[0]=one;B[1]=X;B[2][2]=1;
    if(i%2==0){
        if(i!=4)B[3][4]=1;
        if(i!=0)B[3][5]=1;
    }else{
        if(i==3){B[2][2]=0;B[2][4]=1;}
        Mat A={};
        for(int k=0;k<3;k++)for(int j=0;j<7;j++){
            Row e={};e[j]=1;
            A[k][j]=mul(B[k],e)[0];
        }
        check(rankOf(A,3,&B)==3);
    }
    check(proper(R,B,4));
}
int F(int a){return a<0?-1:int((1LL*a*q)%M);}
Key conjugateKey(Key a){return {F(a.first),F(a.second)};}
int main(int argc,char **argv){
    alarm(3500);ios::sync_with_stdio(false);cin.tie(nullptr);
    check(argc==2);q=atoi(argv[1]);
    switch(q){
        case 3:pol=11;label=1004;break;
        case 4:pol=27;label=2278;break;
        case 5:pol=7;label=1915;break;
        case 7:pol=10;label=16807;break;
        case 8:pol=83;label=279314;break;
        case 9:pol=13;label=486002;break;
        case 11:pol=18;label=1595587;break;
        case 13:pol=132;label=2014449;break;
        case 16:pol=34;label=7;break;
        case 17:pol=20;label=6606402;break;
        case 19:pol=162;label=18737540;break;
        default:return 1;
    }
    setup();
    int fold=q>16?7:1;
    int n=(q*q-q+1)*(q*q*q*q+q*q*q+q*q+q+1);
    int length=n/fold;
    check(fold*length==n);
    vector<Key> seen;seen.reserve(length);
    Key initial,cur;
    Mat prev={};
    for(int i=0;i<=length;i++){
        check(bool(cin>>cur.first>>cur.second));
        check(cur.first>=-1&&cur.first<M&&cur.second>=-1&&cur.second<M);
        Mat R=roots(cur);
        if(i==0)initial=cur;
        if(i<5)prescribed(R,i);
        if(i)check(proper(prev,R));
        prev=R;
        if(i==length)break;
        Key w=cur,mn=cur;
        for(int j=1;j<fold;j++){
            w=conjugateKey(w);check(w!=cur);mn=min(mn,w);
        }
        seen.push_back(mn);
    }
    cin>>ws;check(cin.eof());
    int h=0;
    while(h<fold&&initial!=cur){initial=conjugateKey(initial);++h;}
    check(h<fold&&gcd(h,fold)==1);
    sort(seen.begin(),seen.end());
    check(adjacent_find(seen.begin(),seen.end())==seen.end());
    cout<<"AUDIT PASS q="<<q<<" rows="<<length<<" twist="<<h
        <<" fold="<<fold<<" orbits="<<n<<" label="<<label<<'\n';
}
