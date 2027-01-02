#include "fixed.h"
// polynomial coefficients for E(k), k = .5 log conductor
struct Poly{
 I a=0,b=0,c=0,h=0;
 I val(I k,I var)const{
   return a+m(b,k)+m(c,sq(k)+var)+m(h,cb(k)+3*m(k,var));
 }
};
constexpr I A=15*F/10,C=193*F/100;
I integral(I y,I delta,int power){
 // upper integral exp(-delta*v)/(v+y)^power
 I r=0;
 for(int i=0;i<512;i++){
  I b=y+dl(F*i,32*delta);
  r+=d(negexp(F*i/32),power==1?b:ml(b,b));
 }
 return d(r+F/10000,32*delta);
}
I amp(I y,I delta,I w){
 I b=integral(y,delta,1);
 I t=4*F/10;
 I r=max(m(sq(A)+sq(t),b),d(d(sq(A),t)+t,y));
 I u=d(2*F,w);
 return d(max(r,d(u+d(sq(A),u-1),y)),A);
}
Poly price(I L,I R,I z,I y,I w,I delta,bool more){
 I z0=z-F/2;
 I U=m(amp(z0,delta,F),ex(up(delta,2)))+up(m(amp(y,delta,w),ex(-ml(delta,y-z))),3);
 I B=0;
 if(z>13*F)B=m(ex(up(delta,2)+up(z+F/2,2)),d(F,z0)+F/1000)/2+1;else for(auto p:primes){
  if(p.l>z+F/2)break;
  if(p.u<z0)continue;
  I h=min(F,max(p.u-z0,z0+F-p.l)); // refine below
  h=p.u<z?p.u-z0:z0+F-p.l;
  B+=m(h,ex(-p.l/2-m(delta,p.l-z)+2));
 }
 // power corrections and trivial zeros
 B+=m(ex(m(delta,z)),up(lnup(F+d(F,2*delta)),2)+F)+m(ex(up(delta,2)),d(3*negexp(z0/2),z0));
 if(more)B+=3*negexp(z/2);
 I H=m(sq(A),integral(y,2*delta,2))+d(F,ml(w,ml(y,y)));
 H+=d(1000*negexp(y),ml(y,y));
 I V=m(174*F/1000,H)+m(55*F/1000,sq(d(2*F,ml(w,y))));
 I r=22*F/100; // K incl trivial
 I a=m(r,U)+B,b=2*F/10,j=95*F/100;
 // (K)(UK+B)(H(k+b)+V)/C + (2UK+B)(H(k+j)+V)/6 + U(H(k+j+.5)+V)/6
 I s=m(H,b)+V,t=m(H,j)+V;
 I e0=d(m(m(r,a),s),C)+up(m(a+m(r,U),t)+m(U,t+up(H,2)),6);
 I e1=d(m(m(r,a),H)+m(a+m(r,U),s),C)+up(m(a+m(r,U),H)+m(2*U,t)+m(U,H),6);
 I e2=d(m(a+m(r,U),H)+m(U,s),C)+up(m(2*U,H),6);
 I e3=d(m(U,H),C);
 I coeff=m(R+694*F/1000,ex(m(delta,R-z-2*y))); // 6/4 /a
 (void)L;
 return {m(coeff,e0),m(coeff,e1),m(coeff,e2),m(coeff,e3)};
}
