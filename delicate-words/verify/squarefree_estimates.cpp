// Independent check of the finite estimates for square-free words (Proposition 10 of the paper). Shares no code with the Lean proof.
// A word is stored by its steps x[i+1]-x[i] mod 3 in {1,2}, that is, up to adding a constant. The Lean proof stores it by whether
// each letter equals the one two places before, that is, up to renaming the letters. So the graphs here have about twice as many states.
// Build and run: c++ -O3 -std=c++20 -o squarefree squarefree_estimates.cpp && ./squarefree
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <thread>
#include <cmath>
using namespace std;
typedef vector<unsigned char> W;
const double H = 1.301939;
static void need(bool c, const char* m){ if(!c){ printf("FAIL %s\n", m); exit(1);} }

static bool endsInSquare(const W& w){           // some square is a suffix of w
  int n=w.size();
  for(int p=1;2*p<=n;p++){ bool e=true; for(int i=n-p;i<n&&e;i++) e=(w[i]==w[i-p]); if(e) return true; }
  return false;
}
static bool minimalSquare(const W& u){          // uu has no proper square factor; u is square-free
  W w(u); int p=u.size();
  for(int i=0;i<p;i++){ w.push_back(u[i]); 
    int n=w.size();
    for(int q=1;2*q<=n&&q<p;q++){ bool e=true; for(int j=n-1;j>=n-q&&e;j--) e=(w[j]==w[j-q]); if(e) return false; } }
  return true;
}
static vector<vector<W>> pats;                  // pats[p] = step strings of minimal squares of period p
static void grow(W& w,int D){
  int p=w.size();
  if(p>=2 && w[0]!=w[p-1] && minimalSquare(w)){
    W s; for(int i=0;i<2*p-1;i++) s.push_back((w[(i+1)%p]+3-w[i%p])%3); pats[p].push_back(s); }
  if(p==D) return;
  for(int c=0;c<3;c++) if(c!=w.back()){ w.push_back(c); if(!endsInSquare(w)) grow(w,D); w.pop_back(); }
}
struct Aut{ vector<int> next[2]; vector<char> live; int n; int rounds; };
static Aut build(int d){
  vector<int> ch[2]; vector<char> bad; auto node=[&]{ch[0].push_back(-1);ch[1].push_back(-1);bad.push_back(0);return (int)bad.size()-1;}; node();
  for(int p=2;p<=d;p++) for(auto&s:pats[p]){ int v=0; for(size_t i=0;i<s.size();i++){ need(!bad[v],"prefix"); int e=s[i]-1; if(ch[e][v]<0){int k=node(); ch[e][v]=k;} v=ch[e][v]; } bad[v]=1; }
  int N=bad.size(); vector<int> fail(N,0), q; Aut A; A.next[0]=ch[0]; A.next[1]=ch[1];
  for(int e=0;e<2;e++){ int c=ch[e][0]; need(c>=0,"root"); q.push_back(c); }
  for(size_t h=0;h<q.size();h++){ int v=q[h]; if(bad[v]) continue; need(!bad[fail[v]],"minimality");
    for(int e=0;e<2;e++){ int f=A.next[e][fail[v]]; if(ch[e][v]>=0){ fail[ch[e][v]]=f; q.push_back(ch[e][v]); } else A.next[e][v]=f; } }
  // f is a complete transition because fail[v] is shallower and already processed
  for(int v=0;v<N;v++) for(int e=0;e<2;e++) if(bad[v]||A.next[e][v]<0||bad[A.next[e][v]]) A.next[e][v]=-1;
  A.live.assign(N,1); A.live[0]=0; for(int v=0;v<N;v++) if(bad[v]) A.live[v]=0;
  A.n=0; for(int v=1;v<N;v++) A.n+=!bad[v];
  A.rounds=0;
  for(;;){ vector<char> in(N,0),out(N,0); for(int v=0;v<N;v++) if(A.live[v]) for(int e=0;e<2;e++){int u=A.next[e][v]; if(u>=0&&A.live[u]){out[v]=1;in[u]=1;}}
    bool ch2=false; for(int v=0;v<N;v++) if(A.live[v]&&!(in[v]&&out[v])){A.live[v]=0;ch2=true;} if(!ch2)break; A.rounds++; }
  return A;
}
template<class F> static void par(int n,F f){ const int T=4; vector<thread> t; for(int k=0;k<T;k++) t.emplace_back([=]{ f((long)n*k/T,(long)n*(k+1)/T,k);}); for(auto&x:t)x.join(); }

int main(){
  pats.resize(47); for(int c=0;c<1;c++){ W w{(unsigned char)c}; grow(w,46); }
  Aut S=build(24), L=build(46);
  int NS=S.live.size(), NL=L.live.size(); long ls=0,ll=0; for(char c:S.live)ls+=c; for(char c:L.live)ll+=c;
  printf("states up to a constant: small %d live %ld rounds %d; large %d live %ld rounds %d\n",S.n,ls,S.rounds,L.n,ll,L.rounds);
  need(S.rounds<=98&&L.rounds<=98,"rounds");
  // (1)
  vector<int64_t> cnt(NS); for(int v=0;v<NS;v++) cnt[v]=S.live[v];
  for(int k=0;k<130;k++){ vector<int64_t> z(NS,0); for(int v=0;v<NS;v++) if(S.live[v]) for(int e=0;e<2;e++){int u=S.next[e][v]; if(u>=0&&S.live[u]) z[v]+=cnt[u];} cnt=z; }
  int64_t mx=*max_element(cnt.begin(),cnt.end()); vector<int64_t> h(NS);
  int64_t hm=1e9; for(int v=0;v<NS;v++){ h[v]=(int64_t)((__int128)cnt[v]*100000000/mx); if(S.live[v]) hm=min(hm,h[v]); }
  for(int v=0;v<NS;v++) if(S.live[v]){ int64_t t=0; for(int e=0;e<2;e++){int u=S.next[e][v]; if(u>=0) t+=h[u];} need(t*1000000<=h[v]*1301939,"(1)"); }
  printf("(1) OK, min h = %lld e-8\n",(long long)hm); need(hm>=11800000,"h0");
  // (2)
  vector<int> id(NS,-1), lv; for(int v=0;v<NS;v++) if(S.live[v]){id[v]=lv.size();lv.push_back(v);} int M=lv.size();
  vector<W> str(NS); { vector<int> st{0}; // spell trie nodes: walk patterns again
    for(int p=2;p<=24;p++) for(auto&s:pats[p]){ int v=0; W w; for(size_t i=0;i+1<s.size();i++){ v=S.next[s[i]-1][v]; w.push_back(s[i]); str[v]=w; } } }
  vector<double> lo(4,1e9),hi(4,0);
  double H100=pow(H,100);
  par(M,[&](int a,int b,int k){ vector<int64_t> f(3*M),g(3*M);
    for(int ti=a;ti<b;ti++){ int t=lv[ti]; const W& w=str[t]; if(w[0]!=1) continue;
      for(int s=0;s<M;s++){ f[3*s]=0; for(int d=1;d<3;d++){ int v=S.next[d-1][lv[s]]; for(int i=(int)w.size()-1;i>=0&&v>=0;i--) v=S.next[(3-w[i])-1][v]; f[3*s+d]=(v>=0); } }
      for(int j=0;j<100;j++){ for(int s=0;s<M;s++) for(int d=0;d<3;d++){ int64_t z=0; for(int e=1;e<3;e++){ int u=S.next[e-1][lv[s]]; if(u>=0&&id[u]>=0) z+=f[3*id[u]+(d+3-e)%3]; } g[3*s+d]=z; } swap(f,g); }
      for(int s=0;s<M;s++) for(int d=0;d<3;d++){ double r=f[3*s+d]/(H100*h[lv[s]]*1e-8*h[t]*1e-8); lo[k]=min(lo[k],r); hi[k]=max(hi[k],r); } } });
  double l=*min_element(lo.begin(),lo.end()), u=*max_element(hi.begin(),hi.end());
  printf("(2) F_100 / (H^100 h h) in [%.8f, %.8f]\n",l,u); need(l>0.2210001&&u<0.2249999,"(2)");
  // (3)
  double tot=0; for(int p=25;p<=46;p++){ double Sp=0; for(auto&s:pats[p]){ int v=0,w=0; for(size_t i=0;i<s.size();i++){ v=S.next[s[i]-1][v]; w=S.next[2-s[s.size()-1-i]][w]; need(v>=0&&w>=0,"legal"); } need(S.live[v]&&S.live[w],"live"); Sp+=3.0*h[v]*h[w]*1e-16; } tot+=(100+2*p-1)*Sp*pow(H,-2*p); }
  printf("(3) sum = %.9f\n",tot); need(tot<0.3999,"(3)");
  // (4)
  vector<int> pi(NL,-1); pi[0]=0; { for(int p=2;p<=46;p++) for(auto&s:pats[p]){ int v=0,x=0; for(size_t i=0;i+1<s.size();i++){ v=L.next[s[i]-1][v]; x=S.next[s[i]-1][x]; need(v>=0&&x>=0,"pi"); pi[v]=x; } } }
  vector<int> ix(NL,-1), lw; for(int v=0;v<NL;v++) if(L.live[v]){ix[v]=lw.size();lw.push_back(v);} int K=lw.size();
  vector<int> nx(2*K); for(int i=0;i<K;i++){ need(S.live[pi[lw[i]]],"proj live"); for(int e=0;e<2;e++){ int z=L.next[e][lw[i]]; nx[2*i+e]=z>=0?ix[z]:-1; if(z>=0) need(pi[z]==S.next[e][pi[lw[i]]],"proj"); } }
  vector<double> v(K),z(K); for(int i=0;i<K;i++) v[i]=h[pi[lw[i]]]*1e-8;
  for(int j=0;j<491;j++){ par(K,[&](int a,int b,int){ for(int i=a;i<b;i++){ double t=0; for(int e=0;e<2;e++) if(nx[2*i+e]>=0) t+=v[nx[2*i+e]]; z[i]=t/H; } }); swap(v,z); }
  vector<double> g(K); for(int i=0;i<K;i++) g[i]=floor((v[i]/(h[pi[lw[i]]]*1e-8)-1e-6)*1000)/1000;
  vector<double> c(K,0),n2(K);
  for(int j=0;j<300;j++){ par(K,[&](int a,int b,int){ for(int i=a;i<b;i++){ double m=1e9; for(int e=0;e<2;e++) if(nx[2*i+e]>=0){ double q=nx[2*i+1-e]>=0?g[nx[2*i+1-e]]:0; m=min(m,max(q-0.42,0.0)+c[nx[2*i+e]]); } n2[i]=m; } }); swap(c,n2); }
  double m4=*min_element(c.begin(),c.end()); printf("(4) minimum over 300-step walks = %.6f\n",m4); need(m4>=35.1,"(4)");
  puts("ALL FINITE ESTIMATES CONFIRMED");
}
