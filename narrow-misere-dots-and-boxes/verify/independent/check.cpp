#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

// Independent state quotient: each pair of private horizontal edges is
// interchangeable. h is base 3; v is a bit mask. No author code is used.
struct Move { int edge, h, v, boxes; };
struct Game {
 int n, nv, fullv, fullh; vector<int> pow3;
 vector<uint8_t> opt[2], strat;
 uint64_t optstates=0, strategyStates=0, transitions=0, replies=0;
 uint64_t phase1states=0, attacks=0, cashes=0, checks=0, safeChecks=0;
 uint64_t oddEndAttacks=0, transientPending=0;
 Game(int n):n(n),nv(1<<(n+1)),fullv(nv-1) {
  pow3={1}; for(int b=0;b<n;b++) pow3.push_back(pow3.back()*3);
  fullh=pow3[n]-1;
 }
 size_t key(int h,int v) { return size_t(h)*nv+v; }
 array<int,12> digits(int h) {
  array<int,12> a{}; for(int b=0;b<n;b++){a[b]=h%3;h/=3;} return a;
 }
 bool side(int v,int b) { return (v>>b)&1; }
 bool interiorLeft(int b) { return b>0; }
 bool interiorRight(int b) { return b+1<n; }
 bool allInterior(int v,int b) {
  return (!interiorLeft(b)||side(v,b))&&(!interiorRight(b)||side(v,b+1));
 }
 bool anyInterior(int v,int b) {
  return (interiorLeft(b)&&side(v,b))||(interiorRight(b)&&side(v,b+1));
 }
 int missingInterior(int v,int b) {
  return (interiorLeft(b)&&!side(v,b))+(interiorRight(b)&&!side(v,b+1));
 }
 bool attack(const array<int,12>& a,int v,int b) {
  return b>=1&&b<=n-2&&a[b]==0&&!side(v,b)&&!side(v,b+1);
 }
 bool pending(const array<int,12>& a,int v,int b) {
  return b>=1&&b<=n-2&&a[b]==1&&(side(v,b)!=side(v,b+1));
 }
 bool phase1(int v) { return (v & (fullv^1^(1<<n)))!=(fullv^1^(1<<n)); }
 vector<Move> moves(int h,int v) {
  auto a=digits(h); vector<Move> out;
  for(int e=0;e<=n;e++) if(!side(v,e)) {
   int k=0;
   if(e>0 && a[e-1]==2 && side(v,e-1)) k++;
   if(e<n && a[e]==2 && side(v,e+1)) k++;
   out.push_back({e,h,v|(1<<e),k});
  }
  for(int b=0;b<n;b++) if(a[b]<2)
   out.push_back({n+1+b,h+pow3[b],v,int(a[b]==1&&side(v,b)&&side(v,b+1))});
  return out;
 }
 int minimax(int h,int v,int turn) {
  if(h==fullh&&v==fullv) return 0;
  auto &memo=opt[turn]; auto id=key(h,v);
  if(memo[id]!=255) return memo[id];
  optstates++; int val=turn==0?n+1:-1;
  for(auto m:moves(h,v)) {
   int z=(turn==0?m.boxes:0)+minimax(m.h,m.v,m.boxes?turn:1-turn);
   val=turn==0?min(val,z):max(val,z);
  }
  return memo[id]=val;
 }
 int solve() {
  for(auto &m:opt)m.assign(size_t(pow3[n])*nv,255);
  return minimax(0,0,0);
 }
 int potential(int h,int v) {
  auto a=digits(h); int q=0,run=0;
  for(int b=0;b<n;b++) {
   q+=pending(a,v,b);
   if(attack(a,v,b))run++;
   else {q+=(run+1)/2;run=0;}
  }
  q+=(run+1)/2; return (q+1)/2;
 }
 void invariants(int h,int v) {
  if(!phase1(v))return;
  phase1states++; auto a=digits(h);
  for(int b=0;b<n;b++) {
   assert(a[b]<1||anyInterior(v,b));
   assert(a[b]<2||allInterior(v,b));
  }
  // Segment characterization, tested separately from attack predicate.
  int l=0;
  for(int r=0;r<n;r++) if(r==n-1||side(v,r+1)) {
   for(int b=l;b<=r;b++)
    assert(attack(a,v,b)==(b>l&&b<r&&b>0&&b<n-1));
   l=r+1;
  }
 }
 vector<int> freeEdges(int h,int v) {
  auto a=digits(h); vector<int> edges;
  for(int b=1;b<n-1;b++) if(pending(a,v,b))
   edges.push_back(side(v,b)?b+1:b);
  if(!edges.empty())return edges;
  for(int b=1;b<n-1;b++) if(attack(a,v,b)&&(b==1||!attack(a,v,b-1))
      &&b+1<n-1&&attack(a,v,b+1)) edges.push_back(b+1);
  if(!edges.empty())return edges;
  for(int b=1;b<n-1;b++)if(attack(a,v,b)) {
   edges.push_back(b);edges.push_back(b+1);
  }
  if(!edges.empty())return edges;
  for(int e=1;e<n;e++)if(!side(v,e))edges.push_back(e);
  return edges;
 }
 // Finish P1's turn. At free=true apply F, or Phase II if all interior
 // edges have been drawn. Every unspecified choice is included adversarially.
 vector<pair<Move,int>> finish(int h,int v) {
  vector<pair<Move,int>> out;
  auto ms=moves(h,v);
  if(ms.empty()) {out.push_back({{-1,h,v,0},0});return out;}
  if(!phase1(v)) {
   safeChecks++;
   for(auto m:ms) if(m.boxes==0) out.push_back({m,0});
   assert(!out.empty()); return out;
  }
  auto es=freeEdges(h,v);assert(!es.empty());
  for(int e:es) for(auto m:ms)if(m.edge==e) {
   assert(m.boxes==0);out.push_back({m,0});
  }
  return out;
 }
 vector<pair<Move,int>> reply(int h,int v,Move e) {
  replies++;
  if(!phase1(e.v))return finish(e.h,e.v);
  auto before=digits(h); int chosen=-1;
  if(e.edge>n) {
   int b=e.edge-(n+1);
   if(attack(before,v,b)) {
    attacks++; int i=1;for(int j=b-1;j>=1&&attack(before,v,j);j--)i++;
    chosen=(i%2)?b+1:b;
    if(i%2&&(b==n-2||!attack(before,v,b+1)))oddEndAttacks++;
   }
   if(before[b]==0&&b>0&&b<n-1&&(side(v,b)!=side(v,b+1)))
    transientPending++;
  }
  if(chosen<0 && (e.edge>n||e.edge==0||e.edge==n)) {
   int b=e.edge>n?e.edge-(n+1):(e.edge==0?0:n-1);
   if(missingInterior(e.v,b)==1) {
    chosen=(!allInterior(e.v,b)&&b>0&&!side(e.v,b))?b:b+1;
   }
  }
  if(chosen<0)return finish(e.h,e.v);
  for(auto m:moves(e.h,e.v))if(m.edge==chosen) {
   assert(m.boxes<=1);
   if(!m.boxes)return {{m,0}};
   cashes++;
   assert(e.edge>n);
   int b=e.edge-(n+1);assert(pending(before,v,b)&&before[b]==1);
   auto out=finish(m.h,m.v);
   for(auto &z:out)z.second++;
   return out;
  }
  assert(false); return {};
 }
 int strategy(int h,int v) {
  if(h==fullh&&v==fullv)return 0;
  auto id=key(h,v);if(strat[id]!=255)return strat[id];
  strategyStates++;invariants(h,v);int val=0;
  for(auto m:moves(h,v)) {
   transitions++;assert(m.boxes<=1);
   if(m.boxes) {
    assert(potential(h,v)==potential(m.h,m.v));
    val=max(val,strategy(m.h,m.v));
   } else {
    for(auto z:reply(h,v,m)) {
     checks++;
     assert(potential(z.first.h,z.first.v)<=potential(h,v)-z.second);
     val=max(val,z.second+strategy(z.first.h,z.first.v));
    }
   }
  }
  return strat[id]=val;
 }
 int testStrategy() {
  strat.assign(size_t(pow3[n])*nv,255);
  // n<=3: an independent completion of the paper's unspecified small-board
  // strategy: open v0 for n=1, v1 for n=2,3, then use the same rules.
  return strategy(0,1<<(n>=4?2:(n==1?0:1)));
 }
};
int main(int argc,char**argv) {
 string mode=argc>1?argv[1]:"all";
 if(mode=="all"||mode=="optimal")for(int n=1;n<=8;n++) {
  Game g(n);int z=g.solve();
  cout<<"OPT n="<<n<<" value="<<z<<" states="<<g.optstates<<endl;
 }
 if(mode=="all"||mode=="strategy")for(int n=1;n<=9;n++) {
  Game g(n);int z=g.testStrategy();
  cout<<"STRATEGY n="<<n<<" worst="<<z<<" bound="<<(n-1)/4
   <<" states="<<g.strategyStates<<" phase1_states="<<g.phase1states
   <<" P2_edges="<<g.transitions<<" reply_checks="<<g.checks
   <<" attacks="<<g.attacks<<" cashes="<<g.cashes
   <<" odd_end_attacks="<<g.oddEndAttacks<<" transient_pending="<<g.transientPending
   <<" phase2_safe_checks="<<g.safeChecks<<endl;
 }
}
