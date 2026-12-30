// An additional coverage check for the main five-point search.
// Recount raw triangles with a different test for pairwise compatibility.
// Regenerate images under every possible ordered pair of anchors and
// verify the sum of orbit sizes using the multiplicity of the least image.
#define INVOLUTION_CHECK
#include "verify.cpp"
#include <map>
#include <set>

int reduced(int p,int q,int r,int x){
    int m=min(rep(p,x),rep(p,q^x));
    return min(m,min(rep(p,r^x),rep(p,q^r^x)));
}
bool quotientTest(const Star& a,const Star& b){
    int p=a.p,q=b.p,r=a.j[q];
    if(p==q || reduced(p,q,r,b.j[p]))return false;
    for(int x=1;x<128;x++)if(reduced(p,q,r,x)==x){
        int y=a.j[x]^b.j[x];
        if(!reduced(p,q,r,y) || !reduced(p,q,r,x^y))return false;
    }
    return true;
}
long long countRaw(){
    int N=stars.size();
    vector<vector<int>> prev(N);
    for(int j=2;j<N;j++)for(int i=2;i<j;i++){
        bool edge=quotientTest(stars[i],stars[j]);
        assert(edge==binary_search(larger[i].begin(),larger[i].end(),j));
        if(edge)prev[j].push_back(i);
    }
    long long total=0;
    vector<int> flag(N,-1);
    for(int k=2;k<N;k++){
        for(int j:prev[k])flag[j]=k;
        for(int j:prev[k])for(int i:prev[j])if(flag[i]==k)total++;
    }
    return total;
}
map<int,int> aut;
long long mass=0;
int countSets=0;
void measure(const Tuple& v){
    int mult=0;
    for(int i:v)for(int j:v)if(i!=j){
        // Use a direct map from this pair, independently of the maps
        // selected for the prefix reduction. Cache on ordered pairs.
        static unordered_map<int,Matrix> cache;
        int id=6000*i+j;
        if(!cache.count(id))cache[id]=transport(stars[i],stars[j],stars[0],stars[1],true)[0];
        const Matrix &g=cache.at(id);
        int w[3],n=0;
        for(int k:v)if(k!=i && k!=j)w[n++]=imageId(k,g);
        for(auto& f:action){
            Tuple a={0,1,f[w[0]],f[w[1]],f[w[2]]};
            sort(a.begin()+2,a.end());
            assert(a>=v);mult+=a==v;
        }
    }
    assert(mult>0 && 3840%mult==0);
    mass+=3840/mult;aut[mult]++;countSets++;
}
int main(){
    alarm(600);
    geometry();setup();
    assert(group.size()==192);
    for(int i=0;i<192;i++)for(int j=0;j<i;j++)assert(group[i]!=group[j]);
    long long total=countRaw();
    for(int i=2;i<int(stars.size());i++){
        Tuple v={0,1,i};
        if(decrease(v,3))continue;
        for(int j:larger[i]){
            v[3]=j;
            if(decrease(v,4))continue;
            for(int k:larger[j])if(binary_search(larger[i].begin(),larger[i].end(),k)){
                v[4]=k;
                if(!decrease(v,5))measure(v);
            }
        }
        printf("first id %d: %d sets, mass %lld\n",i,countSets,mass);
        fflush(stdout);
    }
    for(auto [m,c]:aut)printf("multiplicity %d: %d sets\n",m,c);
    printf("sets %d, mass %lld, raw %lld\n",countSets,mass,total);
    assert(mass==total && countSets==35739);
    puts("PASS");
}
