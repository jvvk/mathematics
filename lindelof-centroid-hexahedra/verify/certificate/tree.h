double mag(I x){return max(abs(x.a),abs(x.b));}
#include "affine.h"
#include <vector>
#include <unordered_map>
struct Piece{
 Side a;Taylor t;bool ok;
 Piece(I c,I m,I e,int d,bool first){
  ok=a.get(c,m,e,first);
  if(ok&&d>=5)ok=t.get(c,m,e,first,a);
 }
};
long long cnt[40],sides[40],finals=0;
const int depth=22;
int nbip=0,npyr=0;
bool inside(const I box[5],const long long mid[5]){
 for(int i=0;i<5;++i)
  if(box[i].a<ldexp(mid[i]-4096,-30)||box[i].b>ldexp(mid[i]+4096,-30))return false;
 return true;
}
bool test(const Piece &left,const Piece &right){
 const Side &a=left.a,&b=right.a;

 if(!a.MQ.meet(b.MQ)||!a.EQ.meet(b.EQ)||!a.U.meet(b.U)||!a.V.meet(b.V))return false;
 if(!(a.P*a.w).meet(b.P*b.w))return false;
 I h=root(a.H),g=root(b.H);
 // Re-evaluate the minus endpoint with (M-1)/b bounded even as b goes to zero.
 if(a.b.b<.125 && b.b.a>1 && b.r.b<0){
   I u(-1.5,.5),d=a.C*a.a-a.b*sq(u);
   if(d.a>0){
     I ax=root(a.b)*(u-1.5*((1+a.r*a.g)*(a.B-a.C*a.E)+4*a.C*a.a*a.g/a.D))/root(d);
     I v=a.V;if(!v.cut(b.V))return false;
     I gg=b.g;if(!gg.cut((1-v/b.b)/(-b.r)))return false;
     I bx=b.M-1-1.5*(v*(b.B-b.C*b.E)+b.R*gg);
     if(!(ax*g).meet(-bx))return false;
   }
 }
 if(!(a.QX*g).meet(-b.QX*h)||!(a.DX*g).meet(-b.DX*h))return false;
 if(!(a.XX*a.P*g).meet(-b.XX*b.P*h)||!(a.ZZ*a.P*g).meet(-b.ZZ*b.P*h)||!(a.YZ*a.P*g).meet(-b.YZ*b.P*h))return false;
 if(!(a.XX*b.w*g).meet(-b.XX*a.w*h)||!(a.ZZ*b.w*g).meet(-b.ZZ*a.w*h)||!(a.YZ*b.w*g).meet(-b.YZ*a.w*h))return false;
 if(max({a.X2.b,b.X2.b,(a.X2*sq(a.r)).b,(b.X2*sq(b.r)).b})<1./3)return false;
 if(left.t.ready&&right.t.ready){
    for(int j=0;j<8;++j){
       auto *f=left.t.out,*g=right.t.out;
       A u=j==7?6*f[4]+13*f[1]+4*f[2]:f[j];
       A v=j==7?6*g[4]-13*g[1]+4*g[2]:g[j];
       I diff=j<2?u.v[0]-v.v[0]:u.v[0]+v.v[0];
       I der=j<2?u.v[1]-v.v[1]:u.v[1]+v.v[1];
       double rad=(I(mag(der))+u.e+v.e+mag(u.v[2])+mag(u.v[3])+mag(v.v[2])+mag(v.v[3])).b;
       if(!diff.meet({-rad,rad}))return false;
    }
 }
 return true;
}
using key=long long;
struct Pair{key a,b;};
I get(int d,key i,int j){
 double sc=ldexp(1.,-d);
 double l[]={.109375,.5,0,.5,-1},w[]={.5,1.5,1,1.5,2};
 return {l[j]+w[j]*sc*i,l[j]+w[j]*sc*(i+1)};
}
void walk(int d,key ci,const vector<Pair>&in){
 I C=get(d,ci,0);
 vector<Pair>out;
 unordered_map<key,Piece>cache[2];
 auto make=[&](key id,int j)->Piece&{
   auto &m=cache[j];
   auto it=m.find(id);
   if(it!=m.end())return it->second;
   sides[d]++;
   return m.try_emplace(id,C,get(d,id>>28,1+2*j),get(d,id%268435456,2+2*j),d,!j).first->second;
 };
 for(auto pair:in){
   Piece *a[4],*b[4];key i[4],j[4];
   for(int k=0;k<4;k++){
     key add=((key)(k>>1)<<28)+(k%2);
     i[k]=2*pair.a+add;j[k]=2*pair.b+add;
     a[k]=&make(i[k],0);b[k]=&make(j[k],1);
   }
   for(int k=0;k<4;k++)if(a[k]->ok)for(int l=0;l<4;l++)if(b[l]->ok&&test(*a[k],*b[l])){
      cnt[d]++;
      if(d==depth){
        const key bip[]={178956971,1073741824,214748365,1073741824,-214748365};
        const key pyr[]={357913941,1568366726,579116922,1568366726,579116922};
        I box[]={C,get(d,i[k]>>28,1),get(d,i[k]%268435456,2),get(d,j[l]>>28,3),get(d,j[l]%268435456,4)};
        if(inside(box,bip))++nbip;
        else if(inside(box,pyr))++npyr;
        else ++finals;
      }else out.push_back({i[k],j[l]});
   }
 }
 if(!out.empty()){
   walk(d+1,2*ci,out);
   walk(d+1,2*ci+1,out);
 }
}
int main(){
 assert(up(0.)>0 && dn(0.)<0);
 puts("level  surviving-boxes  half-boxes-tested");
 for(int i=0;i<2;++i)walk(1,i,{{0,0}});
 for(int i=1;i<=depth;i++)printf("%d %lld %lld\n",i,cnt[i],sides[i]);
 printf("Inside B: %d, inside P: %d, uncovered: %lld\n",nbip,npyr,finals);
 return finals!=0;
}
