// clang++ -O3 -std=c++17 -pthread check.cpp -o check
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#ifdef __APPLE__
#include <dispatch/dispatch.h>
#endif
using namespace std;
using U=uint64_t;
using Wide=__uint128_t;
#ifndef WEIGHT
#define WEIGHT 7017439827180565152ULL
#endif
constexpr U scale=U(1)<<60, q=WEIGHT;
template<bool up> inline U mul(U v) {
    return (Wide(v)*q+(up?UINT64_MAX:0))>>64;
}
inline U add(U a,U b) {
    if(a+b<a) abort();
    return a+b;
}
int threads=6;
template<class F> void parallel(int n,F f) {
    int nt=n<2 ? 1: min(n,threads);
#ifdef __APPLE__
    if(nt>1) {
        auto work=[&](int i){f(int(int64_t(n)*i/nt),int(int64_t(n)*(i+1)/nt));};
        dispatch_apply_f(nt,dispatch_get_global_queue(0,0),&work,[](void *p,size_t i){(*static_cast<decltype(work)*>(p))(i);});
        return;
    }
#endif
    f(0,n);
}
// D[n][h] possible length n suffixes starting at height h, ending at zero
int D[23][25];
void init(){
    D[0][0]=1;
    for(int n=1;n<=22;n++) for(int h=0;h<=n;h++)
        D[n][h]=D[n-1][h]+D[n-1][h+1]+(h?D[n-1][h-1]:0);
}
int rankword(const string& s,int n){
    int k=0,h=0;
    for(char c:s){
        --n;
        if(c!='.'){
            k+=D[n][h];
            if(c=='(')h++;
            else { k+=D[n][h+1];h--;assert(h>=0); }
        }
    }
    return k;
}
int mate(const string& s,int j) {
    int d=s[j]=='('?1:-1,h=0;
    do {h+=(s[j]=='(')-(s[j]==')');j+=d;}while(h);
    return j-d;
}
string flip(string s) {
    reverse(s.begin(),s.end());
    for(char& c:s) if(c!='.') c=c=='('?')':'(';
    return s;
}
template<class F> void prefixes(int l,int n,F f) {
    string s;
    auto visit=[&](auto&& rec,int h)->void {
        if(int(s.size())==l){ f(s,h);return; }
        for(char c:string(".()")){
            int j=h+(c=='(')-(c==')');
            if(j>=0 && j<=n-int(s.size())-1){
                s.push_back(c); rec(rec,j); s.pop_back();
            }
        }
    };
    visit(visit,0);
}
// At a pair of slots after prefix p, all suffixes with a fixed starting
// height form a contiguous block. Join of "((" changes the first closing
// symbol returning to height h+1 into an opening symbol.
struct Block{int src,dst,len;};
struct Job{
    int h,zero,openclose,closeopen,open1,open2,close1,close2,oo;
    vector<int> cc;
};
struct Step{
    int l,r,n;
    vector<Job> jobs;
    vector<vector<Block>> blocks;
    int cycle;
    Step(int l,int n):l(l),r(n-l-2),n(n),blocks(n+1){
        vector<pair<int,int>> lookup;
        vector<pair<int,int>> joins;
        prefixes(l,n,[&](string p,int h){
            auto at=[&](const char* a){return rankword(p+a,n);};
            if(h>=2){
                string t=p;t[mate(p+"))",l)]=')';
                joins.push_back({rankword(t,n),at("))")});
            }
            if(h<=r){
                lookup.push_back({at(".."),int(jobs.size())});
                jobs.push_back({h,at(".."),at("()"),h?at(")("):0,at("(."),at(".("),
                   h?at(")."):0,h?at(".)"):0,at("(("),{}});
            }else if(h==r+1){
                jobs.push_back({h,0,0,0,0,0,at(")."),at(".)"),0,{}});
            }
        });
        for(auto [key,src]:joins){
            auto it=lower_bound(lookup.begin(),lookup.end(),make_pair(key,0));
            assert(it!=lookup.end()&&it->first==key);
            jobs[it->second].cc.push_back(src);
        }
        for(int h=0;h<=min(l,r-2);h++){
            // suffix starts at h+2 (source), h (destination); they
            // have identical symbols until first descent by one.
            auto walk=[&](auto&& rec,int len,int a,int b,int d)->void{
                if(!D[len][h+2+d])return;
                assert(len>0);
                int *row=D[len-1];
                rec(rec,len-1,a,b,d);
                a+=row[h+2+d];b+=row[h+d];
                rec(rec,len-1,a,b,d+1);
                a+=row[h+3+d];
                if(!d)blocks[h].push_back({a,b,row[h+1]});
                else rec(rec,len-1,a,b+row[h+d+1],d-1);
            };
            walk(walk,r,0,0,0);
        }
        cycle=rankword(string(l,'.')+"()",n);
    }
    template<bool up> void apply(U *v) const{
        auto one=[&](int a,int b,int size){
            for(int k=0;k<size;k++){
                U m=mul<up>(add(v[a+k],v[b+k]));
                v[a+k]=v[b+k]=m;
            }
        };
        // Each job owns both the inputs and outputs it touches.
        parallel(jobs.size(),[&](int i,int end){
            for(;i<end;i++){
                const auto& j=jobs[i];
                int h=j.h,m=D[r][h];
                if(h) one(j.close1,j.close2,D[r][h-1]);
                if(!m)continue;
                one(j.open1,j.open2,D[r][h+1]);
                U *a=v+j.zero,*b=v+j.openclose;
                for(int k=0;k<m;k++) b[k]=mul<up>(a[k]);
                if(h)for(int k=0;k<m;k++) a[k]=add(a[k],mul<up>(v[j.closeopen+k]));
                for(int start:j.cc) for(int k=0;k<m;k++) a[k]=add(a[k],mul<up>(v[start+k]));
                for(auto f:blocks[h])for(int k=0;k<f.len;k++)
                    a[f.dst+k]=add(a[f.dst+k],mul<up>(v[j.oo+f.src+k]));
            }
        });
        // Clear two occupied inputs which cannot be outputs.
        parallel(jobs.size(),[&](int i,int end){
            for(;i<end;i++){
                auto &j=jobs[i];
                if(j.h)fill_n(v+j.closeopen,D[r][j.h],U(0));
                for(int start:j.cc)fill_n(v+start,D[r][j.h],U(0));
                fill_n(v+j.oo,D[r][j.h+2],U(0));
            }
        });
    }
};
using Perm=vector<int>;
Perm reflection(int n){
    Perm p;
    p.reserve(D[n][0]);
    prefixes(n,n,[&](const string& s,int){p.push_back(rankword(flip(s),n));});
    return p;
}
struct Sweep{
    int n;
    vector<Step> first,last;
    Perm perm;
    Sweep(int n,int skip):n(n),perm(reflection(n)){
        for(int k=0;k<n-1-skip;k++){
            if(skip+k<=n-2-skip-k) first.emplace_back(skip+k,n);
            else last.emplace_back(n-2-skip-k,n);
        }
    }
    template<bool up> U run(vector<U>& x,vector<U>& y,bool wired){
        U done=0;
        for(auto& a:first){
            if(wired)done=add(done,mul<up>(x[a.cycle]));
            a.apply<up>(x.data());
        }
        parallel(perm.size(),[&](int i,int end){
            for(;i<end;i++)y[i]=x[perm[i]];
        });
        for(auto& a:last){
            if(wired)done=add(done,mul<up>(y[a.cycle]));
            a.apply<up>(y.data());
        }
        return done;
    }
};
struct Bridge{
    int w;
    Sweep A,B;
    Perm p;
    vector<array<int,3>> single;
    Perm empty;
    vector<pair<int,int>> both;
    int direct;
    Bridge(int w):w(w),A(w+2,1),B(w+1,0),p(reflection(w)){
        prefixes(w,w,[&](const string& s,int){empty.push_back(rankword("."+s+".",w+2));});
        prefixes(w+2,w+2,[&](string s,int){
            int i=rankword(s,w+2);
            if(s[0]=='.'&&s.back()==')'){
                string t=s.substr(1,w);
                int k=rankword("(."+flip(t),w+2);
                t[mate(s,w+1)-1]=')';
                single.push_back({i,k,rankword("("+t,w+1)});
            }
            if(s[0]=='('&&s.back()==')'){
                int k=mate(s,0);
                if(k!=w+1){
                    int j=mate(s,w+1);
                    s[k]='(';s[j]=')';
                    both.emplace_back(i,rankword(flip(s.substr(1,w)),w));
                }
            }
        });
        direct=rankword("("+string(w,'.')+")",w+2);
    }
    template<bool up> vector<U> compute(int H){
        vector<U> ax(A.perm.size()),ay(ax.size()),bx(B.perm.size()),by(bx.size());
        vector<U> answers;
        ay[0]=1ULL<<60;
        const int enter=rankword("()",w+2);
        // y contains the reflected end of the previous row
        for(int iter=1;iter<=H;iter++){
            parallel(ax.size(),[&](int i,int end){fill(ax.begin()+i,ax.begin()+end,0);});
            parallel(p.size(),[&](int i,int end){
                for(;i<end;i++){
                    int j=p[i];
                    ax[i]=ax[enter+i]=ay[empty[j]];
                    bx[i]=by[j];
                }
            });
            for(auto [i,t]:both)bx[t]=add(bx[t],ay[i]);
            parallel(single.size(),[&](int i,int end){
                for(;i<end;i++){
                    auto [j,k,t]=single[i];
                    ax[k]=bx[t]=ay[j];
                }
            });
            assert(bx[0]==0);
            A.run<up>(ax,ay,false);
            U done=B.run<up>(bx,by,true);
            answers.push_back(add(done,ay[direct]));
        }
        return answers;
    }
};
int main(int argc,char** argv){
    init();
    int lo=argc>1?atoi(argv[1]):1,hi=argc>2?atoi(argv[2]):12,H=argc>3?atoi(argv[3]):110;
    if(argc>4) threads=atoi(argv[4]);
    int mode=argc>5?atoi(argv[5]):0;
    assert(1<=lo && lo<=hi && hi<=19 && H>=1 && threads>=1);
    for(int w=lo;w<=hi;w++){
        auto t=chrono::steady_clock::now();
        Bridge b(w);
        auto report=[&](const vector<U>& a,const char* label){
            for(int i=0;i<H;i++) if(i+1==H||(i+1)%10==0)
                cout<<w<<" "<<i+1<<" "<<label<<" "<<a[i]<<endl;
            cerr<<w<<" "<<label<<" "<<double(a.back())/scale<<" "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" sec"<<endl;
        };
        if(mode!=2)report(b.compute<false>(H),"lo");
        if(mode!=1)report(b.compute<true>(H),"hi");
    }
    return 0;
}
