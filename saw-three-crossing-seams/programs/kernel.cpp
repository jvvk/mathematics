// Three to three crossings, unrestricted inside. stdin carries a batch
// of symmetric input distributions, specified by their bottom type.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;using W=__uint128_t;
constexpr U S=U(1)<<56;
int d,G,h;
U q;
bool up;
U add(U a,U b){if(a+b<a)abort();return a+b;}
U scaled(W v){if(v/S>=UINT64_MAX)abort();return v/S+(up&&v%S);}
U mul(U a,U b){return scaled(W(a)*b);}
using State=array<int8_t,17>;
using Vec=vector<U>;
using Table=map<State,Vec>;
// Slots 0,1,2 left and 3,4,5 right, in encounter order.
// 6..h-1 vertical, h horizontal. Negative means unused.
bool link(State &s,int i,int j){
    int a=s[i],b=s[j];
    if(a==j)return false;
    s[i]=s[j]=-1;
    if(a<0)a=i;
    if(b<0)b=j;
    s[a]=b;s[b]=a;
    return true;
}
struct Edge{State t;int l,r,n;};
map<State,vector<Edge>> cache;
int nl(const State &s){return (s[0]>=0)+(s[1]>=0)+(s[2]>=0);}
int nr(const State &s){return (s[3]>=0)+(s[4]>=0)+(s[5]>=0);}
const vector<Edge>& row(State s){
    auto [it,fresh]=cache.try_emplace(s);
    auto& v=it->second;
    if(fresh)for(int a=0;a<=int(nl(s)<3);a++){
        State u=s;if(a)link(u,nl(s),h);
        auto rec=[&](auto &&self,State t,int i,int n)->void{
            if(i==h){
                int b=t[h]>=0;
                if(b){if(nr(t)>=2)return;link(t,h,3+nr(t));}
                v.push_back({t,a,b,n});return;
            }
            int k=(t[i]>=0)+(t[h]>=0);
            if(k<2)self(self,t,i+1,n+k);
            if(link(t,i,h))self(self,t,i+1,n+1);
        };
        rec(rec,u,6,0);
    }
    return v;
}
Vec weight,coef;
int sizeL(int l){return l==0||l==3?1:G;}
// One row. Left ages and countdowns indexed from 0 (distance 1).
struct Arrow{int t,l,n;};
struct Layer{
    map<State,int> ix;
    vector<State> states;
    vector<vector<Arrow>> edges[2];
    int index(State s){
        auto [it,fresh]=ix.try_emplace(s,states.size());
        if(fresh)states.push_back(s);
        return it->second;
    }
    void setup(Layer &next){
        for(int i=0;i<int(states.size());i++){
            for(auto& e:edges)e.emplace_back();
            for(auto &e:row(states[i])){
                int t=(e.r?next:*this).index(e.t);
                edges[e.r][i].push_back({t,e.l,e.n});
            }
        }
    }
    using Values=vector<Vec>;
    Values zero(){
        Values v;v.reserve(states.size());
        for(auto& s:states)v.emplace_back(sizeL(nl(s)),0);
        return v;
    }
    Values step(const Values& in,int emit,Layer& dest,int only=-1,int newleft=-1){
        Values out=dest.zero();
        Vec trans(G);
        for(int k=0;k<int(in.size());k++){
            int l=nl(states[k]);
            if(only>=0&&l!=only)continue;
            const auto& v=in[k];
            if(l==1){
                fill(trans.begin(),trans.end(),0);
                for(int i=0;i<G;i++)if(v[i])for(int j=0;j<G;j++)
                    trans[j]=add(trans[j],mul(v[i],coef[i*G+j]));
            }
            for(auto &e:edges[emit][k]){
                if(newleft>=0&&e.l!=newleft)continue;
                auto& dst=out[e.t];
                U p=weight[e.n];
                auto plus=[&](int i,U a){dst[i]=add(dst[i],e.n?mul(a,p):a);};
                if(e.l){
                    if(l==1){for(int j=0;j<G;j++)plus(j,trans[j]);}
                    else plus(0,v[0]);
                }else if(l==1){for(int j=1;j<G;j++)plus(j,v[j-1]);}
                else if(l==2){for(int j=0;j<G-1;j++)plus(j,v[j+1]);}
                else plus(0,v[0]);
            }
        }
        return out;
    }
} L[3];
using Blocks=vector<Layer::Values>;
struct Halves{Blocks bot,top;};
Halves half(){
    // Before the first right emission the fixed point is triangular
    // in left count. Ages increase, countdowns decrease.
    auto &A=L[0];
    auto t=A.zero();
    for(int l=0;l<=3;l++){
        auto src=l?A.step(t,0,A,l-1,1):A.zero();
        if(l==0||l==3){
            if(l==0)t[0][0]=S;
            for(int iter=0;;iter++){
                bool stable=true;
                auto y=A.step(t,0,A,l,0);
                for(int k=0;k<int(y.size());k++)if(nl(A.states[k])==l){
                    U a=add(y[k][0],src[k][0]);
                    stable&=a==t[k][0];t[k][0]=a;
                }
                if(stable)break;
                assert(iter<1500);
            }
        }else{
            for(int k=0;k<int(t.size());k++)if(nl(A.states[k])==l)t[k].swap(src[k]);
            for(int i=1;i<G;i++){
                int a=l==1?i-1:G-i,b=l==1?i:G-1-i;
                for(int k=0;k<int(t.size());k++)if(nl(A.states[k])==l){
                    U v=t[k][a];
                    for(auto &e:A.edges[0][k])if(!e.l)
                        t[e.t][b]=add(t[e.t][b],mul(v,weight[e.n]));
                }
            }
        }
    }
    t=L[0].step(t,1,L[1]);
    Halves out;
    for(int g=1;g<=G;g++){
        out.top.push_back(L[1].step(t,1,L[2]));
        out.bot.push_back(std::move(t));
        if(g<G)t=L[1].step(out.bot.back(),0,L[1]);
    }
    return out;
}
// Union-find. Reject every cycle, including those formed by exterior links.
bool fits(State a,State b,int type){
    int p[17];for(int i=0;i<17;i++)p[i]=i;
    auto root=[&](int i){while(p[i]!=i)i=p[i];return i;};
    auto join=[&](int i,int j){i=root(i);j=root(j);if(i==j)return false;p[i]=j;return true;};
    auto rev=[](int i){return i<3?2-i:i<6?8-i:i;};
    if(nl(a)+nl(b)!=3)return false;
    for(int i=0;i<h;i++){
        if(i>=6&&(a[i]<0)!=(b[i]<0))return false;
        if(a[i]>i&&!join(i,a[i]))return false;
        if(b[i]>i&&!join(rev(i),rev(b[i])))return false;
    }
    return join(1,type?0:2)&&join(3,4);
}
Vec applyKernel(const Vec& input){
    Vec tr(G*G);
    for(int i=0;i<G;i++)for(int j=0;j<G;j++)tr[i*G+j]=input[j*G+i];
    Vec out(G*G);
    coef=input;auto first=half();
    coef=tr;auto second=half();
    for(int type=0;type<2;type++){
        auto &bot=(type?second:first).bot;
        auto &top=(type?first:second).top;
        auto mask=[](State s){
            int m=0;for(int i=6;i<h;i++)if(s[i]>=0)m|=1<<(i-6);return m;
        };
        vector<vector<int>> keys(1<<d);
        for(int b=0;b<int(L[2].states.size());b++)keys[mask(L[2].states[b])].push_back(b);
        for(int a=0;a<int(L[1].states.size());a++){
            int n=sizeL(nl(L[1].states[a]));
            // Sum compatible top continuations before the final dot product.
            vector<Vec> v(G,Vec(n));
            bool ok=false;
            for(int b:keys[mask(L[1].states[a])])if(fits(L[1].states[a],L[2].states[b],type)){
                ok=true;
                for(int j=0;j<G;j++)for(int k=0;k<n;k++)v[j][k]=add(v[j][k],top[j][b][k]);
            }
            if(ok)for(int i=0;i<G;i++)for(int j=0;j<G;j++){
                W val=0;
                for(int k=0;k<n;k++){
                    W prod=W(bot[i][a][k])*v[j][k];
                    if((val+=prod)<prod)abort();
                }
                out[i*G+j]=add(out[i*G+j],scaled(val));
            }
        }
    }
    return out;
}
int main(int argc,char** argv){
    assert(argc==4);
    d=atoi(argv[1]);G=atoi(argv[2]);h=d+6;q=strtoull(argv[3],0,10);
    assert(d>0&&d<=10&&G>0&&G<=100);
    State e;e.fill(-1);L[0].index(e);L[0].setup(L[1]);L[1].setup(L[2]);
    while(cin>>up){
        weight={S};
        for(int i=1;i<=d;i++)weight.push_back((W(weight.back())*q+(up?UINT64_MAX:0))>>64);
        Vec v(G*G);for(U &x:v)if(!(cin>>x))abort();
        for(U x:applyKernel(v))cout<<x<<" ";
        cout<<endl;
    }
}
