// End-to-end check. No dependency on any precomputed traversal or pairing.
#ifdef NDEBUG
#error "the checks use assert: build without -DNDEBUG"
#endif
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint32_t;
constexpr U n=1u<<20, m=320, N=m*n;
U add(U x,U y){
    constexpr U a=0xf0f0f,b=0xf0f0;
    return (((x&a)+(y&a))&a)|(((x&b)+(y&b))&b);
}
struct Bits {
    vector<U> data=vector<U>(N/32);
    bool get(U v) const {return (data[v/32]>>(v%32))&1u;}
    void mark(U v){assert(!get(v)); data[v/32]|=1u<<(v%32);}
};
int main(){
    U mate[20],delta[20],step[6]={};
    int dz[20];
    for(int i=0;i<20;i++) cin>>mate[i]>>dz[i]>>delta[i];
    vector<pair<U,U>> cuts[6];
    for(int i=0;i<6;i++){
        if(i)cin>>step[i];
        U k; cin>>k;
        while(k--){
            U c,r;cin>>c>>r;assert(cin && r+1<m);
            cuts[i].push_back({c,r});
        }
    }
    Bits omit,seen;
    vector<bool> used(n);
    vector<U> q;
    uint64_t count=0;
    auto insert=[&](U c,int i){
        used[c]=true; q.push_back(c);
        for(auto [u,r]:cuts[i]){
            omit.mark(add(c,u)*m+r); count++;
        }
    };
    insert(0,0);
    for(size_t i=0;i<q.size();i++) for(int j=1;j<=5;j++){
        U v=add(q[i],step[j]);
        if(!used[v])insert(v,j);
    }
    cout<<"tiles "<<q.size()<<" cuts "<<count<<endl;
    // The three possible moves are +1, -1 on a column, and the unique chord.
    // Require exactly two edges, with the entry edge among them.
    U start=0,prev=N,cur=start,first=0;
    uint64_t chords=0;
    for(U i=0;i<=N;i++){
        if(i<N)seen.mark(cur);
        else assert(cur==start);
        U c=cur/m,t=cur%m,x=t%20;
        U lo=t?cur-1:cur+m-1,hi=t==m-1?cur-m+1:cur+1;
        bool a=omit.get(lo),b=omit.get(cur);
        assert(!(a&&b));
        if(a||b){
            U h=add(c,delta[x])*m+((t/20+16+dz[x])%16)*20+mate[x];
            if(a)lo=h;
            else hi=h;
        }
        assert(!i||lo==prev||hi==prev);
        U next=(prev==lo)?hi:lo;
        if(!i)first=next;
        if(i==N){assert(next==first);break;}
        if(next/m!=c)chords++;
        prev=cur;cur=next;
    }
    assert(chords==count);
    cout<<"cycle "<<N<<" chord steps "<<chords<<" expanded "<<3*N<<endl;
}
