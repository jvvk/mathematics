// Compute the real scalar left after extracting i^(index sum mod 2).
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
using I = __int128;
using L = long long;
constexpr L scale=1000000000000000000LL;
struct Interval { L lo,hi; };
L down(I x) {
    I y=x/scale-(x%scale<0);
    assert(y>=-9000000000000000000LL && y<=9000000000000000000LL);
    return L(y);
}
int choose_[32][7];
Interval weights[22][7];
int n,h;
using Index=array<int,6>;
int rankof(const Index &a){
    int r=0;
    for(int i=0;i<2*h;i++)r+=choose_[a[i]+i][i+1];
    return r;
}
vector<Interval> mem[22];
Interval rec(int j,const Index &a){
    if(j==0)return {scale,scale};
    Interval& ans=mem[j][rankof(a)];
    if(ans.lo!= -9100000000000000000LL)return ans;
    int sum=0;
    for(int i=0;i<2*h;i++)sum+=a[i];
    I lo=0,hi=0;
    for(int mask=0;mask<(1<<(2*h));mask++){
        int k=__builtin_popcount(mask);
        auto [x,y]=weights[j][k];
        if(x==0 && y==0)continue;
        Index t=a;
        bool ok=true;
        for(int i=0;i<2*h;i++){
            if(mask&(1<<i))t[i]=j-a[i];
            if(t[i]==j){ok=false;break;}
        }
        if(!ok)continue;
        sort(t.begin(),t.begin()+2*h);
        auto [u,v]=rec(j-1,t);
        if(j%2 && k%2 && !(sum%2)){L temp=x; x=-y; y=-temp;}
        I p=I(x)*u,q=I(x)*v,r=I(y)*u,s=I(y)*v;
        lo+=min({p,q,r,s});
        hi+=max({p,q,r,s});
    }
    ans={down(lo),-down(-hi)};
    return ans;
}
int main(){
    for(int i=0;i<32;i++){
        choose_[i][0]=1;
        for(int j=1;j<=min(i,6);j++)choose_[i][j]=choose_[i-1][j-1]+choose_[i-1][j];
    }
    while(cin>>n>>h){
        assert(n>=18 && n<=21 && h>=0 && h<=3);
        for(int j=1;j<n;j++){
            mem[j].assign(choose_[j+2*h][2*h],{-9100000000000000000LL,0});
            for(int k=0;k<=2*h;k++){
                cin>>weights[j][k].lo>>weights[j][k].hi;
                assert(cin);
            }
        }
        int count=1;
        for(int i=0;i<h;i++)count*=n;
        L lo=0,hi=0;
        for(int m=0;m<count;m++){
            Index a{};
            int c=m;
            for(int i=0;i<h;i++){a[2*i]=a[2*i+1]=c%n;c/=n;}
            sort(a.begin(),a.begin()+2*h);
            auto [u,v]=rec(n-1,a);
            lo+=u;hi+=v;
        }
        cout<<lo<<" "<<hi<<endl;
    }
}
