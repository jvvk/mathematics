// Rotation-extension (Posa) search for a Hamilton cycle in a cubic graph read from an adjacency file.
// Prints HAM and verifies the cycle edge by edge, or UNKNOWN after the step budget.
#include <cstdio>
#include <vector>
#include <random>
#include <algorithm>
#include <array>
#include <cstdlib>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int n; if(fscanf(f,"%d",&n)!=1) return 2;
  std::vector<std::array<int,3>> adj(n);
  for(int i=0;i<n;i++) for(int k=0;k<3;k++) if(fscanf(f,"%d",&adj[i][k])!=1) return 2;
  long long budget=argc>2?atoll(argv[2]):4000000000LL;
  for(unsigned seed=0;seed<20;seed++){
    std::mt19937_64 r(seed); std::vector<int> path; path.reserve(n); std::vector<int> pos(n,-1);
    int s=r()%n; path.push_back(s); pos[s]=0;
    for(long long step=0;step<budget/20;step++){
      int end=path.back();
      if((int)path.size()==n){ for(int k=0;k<3;k++) if(adj[end][k]==path[0]){
          // verify
          std::vector<char> seen(n,0); bool ok=true;
          for(int i=0;i<n;i++){ int a=path[i],b=path[(i+1)%n]; if(seen[a]) ok=false; seen[a]=1;
            bool e=false; for(int t=0;t<3;t++) if(adj[a][t]==b) e=true; if(!e) ok=false; }
          printf("%s n=%d seed=%u steps=%lld\n", ok?"HAM":"BADCYCLE", n, seed, step); return ok?0:1; } }
      int fr[3],nf=0; for(int k=0;k<3;k++) if(pos[adj[end][k]]<0) fr[nf++]=adj[end][k];
      if(nf){ int w=fr[r()%nf]; pos[w]=path.size(); path.push_back(w); continue; }
      if(r()%100==0){ std::reverse(path.begin(),path.end()); for(size_t i=0;i<path.size();i++) pos[path[i]]=i; continue; }
      int c[3],nc=0; int prev=path.size()>1?path[path.size()-2]:-1;
      for(int k=0;k<3;k++) if(adj[end][k]!=prev) c[nc++]=adj[end][k];
      int w=c[r()%nc]; int i=pos[w];
      std::reverse(path.begin()+i+1,path.end()); for(size_t k=i+1;k<path.size();k++) pos[path[k]]=k;
    }
  }
  printf("UNKNOWN n=%d\n",n); return 3;
}
