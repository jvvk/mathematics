// Bits run from earliest (low) to latest (high). A one is a north step.
// Build in this directory with assertions enabled. Test lengths L <= 15.
#ifdef NDEBUG
#error "verify.cpp needs assertions: do not compile with -DNDEBUG"
#endif
#include <cassert>
#include <charconv>
#include <cstring>
#include <system_error>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using Word = unsigned;
using Count = std::uint64_t;
struct Pair { Word a,b; };
struct Out { Word a,b,c; int mark; }; // -1 selects an ordinary pair
bool operator==(Pair u,Pair v){return u.a==v.a && u.b==v.b;}
bool operator==(Out u,Out v){return u.a==v.a && u.b==v.b && u.c==v.c && u.mark==v.mark;}
Word mask(int k){return (1u<<k)-1;}
int weight(Word w){return __builtin_popcount(w);}
Word read_from(Word w,int k,int len){
    return (w>>k)|((w&mask(k))<<(len-k));
}
int delta(Word a,Word b,int i){return int((a>>i)&1)-int((b>>i)&1);}
Out forward(Pair p,int L){
    const int N=2*L;
    Word a=p.a|(p.a<<L), b=p.b;
    int r=-1,h=0,low=0;
    for(int i=0;i<N;i++){
        h+=delta(a,b,i);
        if(h<low){ low=h; r=i; }
    }
    assert(r>=0 && h==-1);
    int j=r%L;
    Word x=read_from(p.a,(j+1)%L,L)&mask(L-1);
    Word y=read_from(b,(r+1)%N,N);
    if(r>=L && !(y&(1u<<(L-1))) && weight(x)==weight(y&mask(L-1))){
        return {x,y&mask(L-1),(y>>L)&mask(L-1),j};
    }
    return {p.a|(1u<<j),b^(1u<<r),0,-1};
}
Pair inverse(Out u,int L){
    const int N=2*L;
    if(u.mark>=0){
        int r=u.mark+L;
        Word a=read_from(u.a,L-1-u.mark,L);
        Word b=read_from(u.b|(u.c<<L)|(1u<<(N-1)),N-1-r,N);
        return {a,b};
    }
    Word a=u.a|(u.a<<L), b=u.b;
    int h=0,low=0,i0=0;
    for(int i=0;i<N;i++){
        if(h<=low){low=h;i0=i;}
        h+=delta(a,b,i);
    }
    assert(h==2);
    int i1=-1;
    h=0;
    for(int k=0;k<N;k++){
        if(h==1)i1=k;
        h+=delta(a,b,(i0+k)%N);
        assert(h>0);
    }
    assert(i1>0);
    int r=i1<L ? i0 : (i0+i1)%N;
    if(i1==L)r=i0%L;
    return {u.a^(1u<<(r%L)),b|(1u<<r)};
}
bool above(Word a,Word b,int t){
    int h=0;
    for(int i=0;i<t;i++){
        h+=delta(a,b,i);
        if(h<0)return false;
    }
    return h==0;
}
std::vector<Word> choices(int len,int ones){
    std::vector<Word> v;
    for(Word i=0;i<=mask(len);i++)if(weight(i)==ones)v.push_back(i);
    return v;
}
Count check(int L,int n){
    int t=L-1;
    Count minus=0,plus=0,triples=0,marked=0;
    auto bminus=choices(2*L,2*n+1),bplus=choices(2*L,2*n);
    for(auto a:choices(L,n))for(auto b:bminus){
        Pair v{a,b};
        Out u=forward(v,L);
        assert(inverse(u,L)==v);
        if(u.mark==-1){
            assert(u.a<=mask(L) && u.b<=mask(2*L) && u.c==0);
            assert(weight(u.a)==n+1 && weight(u.b)==2*n);
        }else{
            assert(u.mark>=0 && u.mark<L && (u.a|u.b|u.c)<=mask(t));
            assert(weight(u.a)==n && above(u.a,u.b,t) && above(u.a,u.c,t));
            marked++;
        }
        minus++;
    }
    auto test=[&](Out u){
        Pair v=inverse(u,L);
        assert(v.a<=mask(L) && v.b<=mask(2*L));
        assert(weight(v.a)==n && weight(v.b)==2*n+1);
        assert(forward(v,L)==u);
    };
    for(auto a:choices(L,n+1))for(auto b:bplus){
        test({a,b,0,-1});
        plus++;
    }
    auto paths=choices(t,n);
    for(auto a:paths)for(auto b:paths)if(above(a,b,t))
        for(auto c:paths)if(above(a,c,t)){
            for(int j=0;j<L;j++)test({a,b,c,j});
            triples++;
        }
    assert(minus==plus+L*triples && marked==L*triples);
    std::printf("%2d %2d %12llu %12llu %10llu %9llu\n",t-n,n,
       (unsigned long long)minus,(unsigned long long)plus,
       (unsigned long long)marked,(unsigned long long)triples);
    return minus;
}
int main(int argc,char**argv){
    int maxT=8;
    if(argc>1){
        const char* s=argv[1]; const char* e=s+std::strlen(s);
        auto [ptr,ec]=std::from_chars(s,e,maxT);
        if(ec!=std::errc() || ptr!=e || s==e){ std::fprintf(stderr,"bound must be an integer\n"); return 2; }
    }
    if(maxT<0||maxT>14){ std::fprintf(stderr,"bound must be between 0 and 14\n"); return 2; }
    assert(maxT>=0 && maxT<=14);
    Count total=0;
    std::puts(" m  n        minus         plus     marked   triples");
    for(int t=0;t<=maxT;t++){
        for(int n=0;n<=t;n++)total+=check(t+1,n);
        std::fflush(stdout);
    }
    std::printf("PASS %llu objects on each side\n",(unsigned long long)total);
}
