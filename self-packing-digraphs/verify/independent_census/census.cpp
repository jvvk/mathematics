#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
// CHECK is kept under NDEBUG: a violated invariant prints FAIL and exits with status 1.
#define CHECK(c) do{ if(!(c)){ fprintf(stderr,"FAIL invariant %s (line %d)\n",#c,__LINE__); exit(1);} }while(0)
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using U = unsigned long long;
using Perm = array<int,9>;
using Edge = pair<int,int>;
int pc(U x){return __builtin_popcountll(x);}
U bit(int i){return 1ULL<<i;}
U edge(int a,int b){
    if(a>b)swap(a,b);
    return bit(b*(b-1)/2+a);
}
U fact(int n){return n ? n*fact(n-1) : 1;}
U choose(int n,int k){
    U v=1;
    for(int i=1;i<=k;i++)v=v*(n+1-i)/i;
    return v;
}
// Order vertices by invariant signatures, minimize within ties.
// Number of minimizers is the size of the automorphism group.
pair<U,int> canonical(U g,int n){
    int d[9]={},power[9]={1};
    for(int i=1;i<n;i++){
        power[i]=10*power[i-1];
        for(int j=0;j<i;j++)if(g&edge(i,j)){d[i]++;d[j]++;}
    }
    int sig[9]={};
    Perm v{};
    for(int i=0;i<n;i++){
        v[i]=i;
        for(int j=0;j<n;j++) if(i!=j && (g&edge(i,j)))sig[i]+=power[d[j]];
    }
    stable_sort(v.begin(),v.begin()+n,[&](int a,int b){return sig[a]<sig[b];});
    U best=~0ULL; int copies=0;
    for(;;){
        U val=0;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++)
            if(g&edge(v[i],v[j])) val|=edge(i,j);
        if(val<best){best=val;copies=0;}
        if(val==best)copies++;
        int l=0,r;
        while(l<n){
            for(r=l+1;r<n && sig[v[r]]==sig[v[l]];r++){}
            if(next_permutation(v.begin()+l,v.begin()+r))break;
            l=r;
        }
        if(l==n)break;
    }
    return {best,copies};
}
map<U,int> extend(const map<U,int>& prev,int n){
    map<U,int> cur;
    int off=(n-1)*(n-2)/2;
    for(auto [g,aut]:prev){
        int d[9]={};
        for(int i=1;i<n-1;i++)for(int j=0;j<i;j++)
            if(g&edge(i,j)){d[i]++;d[j]++;}
        for(U s=0;s<bit(n-1);s++){
            int k=pc(s);
            if(k+pc(g)>14)continue;
            int i=0;
            while(i<n-1 && d[i]+int((s>>i)&1)>=k)i++;
            if(i==n-1)cur.insert(canonical(g|(s<<off),n));
        }
    }
    U counts[15]={};
    for(auto [g,a]:cur){CHECK(fact(n)%a==0);counts[pc(g)]+=fact(n)/a;}
    for(int e=0;e<=min(14,n*(n-1)/2);e++)
        CHECK(counts[e]==choose(n*(n-1)/2,e));
    return cur;
}
vector<Perm> all,der;
void init(int n){
    all.clear();der.clear();
    Perm p{}; iota(p.begin(),p.end(),0);
    do{
        all.push_back(p);
        int i=0;while(i<n && p[i]!=i)i++;
        if(i==n)der.push_back(p);
    }while(next_permutation(p.begin(),p.begin()+n));
    mt19937 rng(43);shuffle(der.begin(),der.end(),rng);
}
struct Stats{
    U configs=0,labelled=0,bad=0,ordinaryBad=0;
    set<U> failed;
};
// Direct permutation test and canonical directed mask for n<=6 failures
void failure(int n,const vector<Edge>& E,int doubles,int orient,Stats& stats,U mult){
    CHECK(n<=6);
    vector<Edge> arcs;
    int k=0;
    for(int i=0;i<(int)E.size();i++){
        auto [a,b]=E[i];
        if(doubles&bit(i)){arcs.emplace_back(a,b);arcs.emplace_back(b,a);}
        else if(orient&bit(k++))arcs.emplace_back(b,a);
        else arcs.emplace_back(a,b);
    }
    U A=0,rep=~0ULL; bool packs=false;
    for(auto [a,b]:arcs)A|=bit(n*a+b);
    for(auto &p:all){
        U B=0;
        for(auto [a,b]:arcs)B|=bit(n*p[a]+p[b]);
        rep=min(rep,B);
        if(!(B&A)){
            packs=true;int i=0;while(i<n && p[i]!=i)i++;
            CHECK(i<n);
        }
    }
    stats.failed.insert(rep);stats.bad+=mult;
    if(!packs)stats.ordinaryBad+=mult;
}
// One bit per orientation of the single edges. A graph is covered
// by a derangement iff all overlapping edges have opposite images.
U pattern[6];
U signs(int index,int word){
    return index<6 ? pattern[index] : (word & bit(index-6) ? ~0ULL:0);
}
void check(int n,const vector<Edge>& E,int doubles,Stats& stats,U mult){
    int id[9][9]={},idx[14],s=0,e=E.size();
    for(int i=0;i<e;i++){
        auto [a,b]=E[i];id[a][b]=id[b][a]=i+1;
        idx[i]=(doubles&bit(i)) ? -1:s++;
    }
    stats.configs+=bit(s);stats.labelled+=mult*bit(s);
    U left[256]; int words[256],cnt=(bit(s)+63)/64;
    for(int w=0;w<cnt;w++){left[w]=s>=6 ? ~0ULL : bit(bit(s))-1;words[w]=w;}
    for(auto &p:der){
        int from[14],to[14],r=0; U flip[14];
        bool impossible=false;
        for(int i=0;i<e;i++){
            int a=p[E[i].first],b=p[E[i].second],j=id[a][b]-1;
            if(j<0)continue;
            if(idx[i]<0 || idx[j]<0){impossible=true;break;}
            from[r]=idx[i];to[r]=idx[j];flip[r++]=a>b ? ~0ULL:0;
        }
        if(impossible)continue;
        if(!r)return;
        for(int t=cnt-1;t>=0;t--){
            int w=words[t];U good=left[w];
            for(int h=0;h<r && good;h++)
                good&=signs(from[h],w)^signs(to[h],w)^flip[h];
            left[w]&=~good;
            if(!left[w])words[t]=words[--cnt];
        }
        if(!cnt)return;
    }
    for(int t=0;t<cnt;t++){
        int w=words[t];
        for(int b=0;b<64;b++)if(left[w]&bit(b)){
            if(n>6){printf("Unexpected failure n=%d doubles=%d orientation=%d\n",n,doubles,64*w+b);fflush(stdout);
                fprintf(stderr,"FAIL unexpected failure at n=%d\n",n);exit(1);}
            failure(n,E,doubles,64*w+b,stats,mult);
        }
    }
}
int exitCode=0;
// Usage: census [max_n]  (default 9). Exit status 1 if any check below fails.
int main(int argc,char** argv){
    int maxN = argc>1 ? atoi(argv[1]) : 9;
    if(maxN<4 || maxN>9){fprintf(stderr,"FAIL max_n must be between 4 and 9\n");return 1;}
    for(int i=0;i<6;i++)for(int j=0;j<64;j++)if(j&bit(i))pattern[i]|=bit(j);
    map<U,int> supports{{0,1}};
    puts("n m supports configs labelled FPF_fail_classes FPF_fail_labelled no_packing_labelled");
    for(int n=2;n<=maxN;n++){
        supports=extend(supports,n);
        if(n<4)continue;
        init(n);
        for(int m=n<=6?0:2*n-4;m<=2*n-4;m++){
            Stats stats;int used=0;
            for(auto [g,aut]:supports){
                int e=pc(g);if(e>m || 2*e<m)continue;
                used++;
                vector<Edge> E;
                for(int i=1;i<n;i++)for(int j=0;j<i;j++)if(g&edge(i,j))E.emplace_back(j,i);
                for(int d=0;d<(1<<e);d++)if(pc(d)==m-e)check(n,E,d,stats,fact(n)/aut);
            }
            // Explicit checks (not assert, which NDEBUG removes): the weighted total must equal the number of
            // labelled digraphs, every digraph must pack, and the fixed-point-free failures must be exactly the
            // known exceptions (19 classes at n=5, m=6; 3 at n=6, m=8; none otherwise).
            size_t wantFpf = (n==5 && m==6) ? 19 : (n==6 && m==8) ? 3 : 0;
            if(stats.labelled!=choose(n*(n-1),m) || stats.ordinaryBad!=0 || stats.failed.size()!=wantFpf){
                fprintf(stderr,"FAIL n=%d m=%d labelled=%llu expected=%llu no_packing=%llu fpf_classes=%zu expected=%zu\n",
                        n,m,stats.labelled,choose(n*(n-1),m),stats.ordinaryBad,stats.failed.size(),wantFpf);
                exitCode=1;
            }
            if(!stats.failed.empty()){
                U rep=*stats.failed.begin();
                fprintf(stderr,"n=%d example",n);
                for(int a=0;a<n;a++)for(int b=0;b<n;b++)
                    if(rep&bit(n*a+b))fprintf(stderr," %d->%d",a,b);
                fprintf(stderr,"\n");
            }
            printf("%d %d %d %llu %llu %zu %llu %llu\n",n,m,used,stats.configs,stats.labelled,stats.failed.size(),stats.bad,stats.ordinaryBad);
            fflush(stdout);
        }
    }
    return exitCode;
}
