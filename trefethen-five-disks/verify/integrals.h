#include "iv.h"
template<int N>struct Rad{
 using X=J<N>;
 X a,v,r,hole,w,e; // e=A/2
 Rad(X a_,X v_):a(a_),v(v_){
 auto [s,c]=sc(v);
 hole=4*sn(a*.5)*sn(H+a*.5);
 r=tight(2*s,meet(1-hole.v,{0,1}));
 w=2*r*c;
 e=v+s*c;
 }
};
template<int N>struct Sat{
 using X=J<N>;
 X jac;
 Rad<N> a;
 Sat(Rad<N> c,X m,X rem):a(make(c,m,rem)){}
 Rad<N> make(Rad<N> c,X m,X rem){
 X k=tight(c.a+rem,{0,H.h});
 auto [s,d]=sc(k);
 X r=c.r;
 X R2=1+sq(r)+2*r*d;
 X G=tight(c.hole*(3+r)+4*r*sq(sn(k*.5)),4-R2.v);
 R2=tight(R2,4-G.v);
 X R=rt(R2),g=rt(G);
 jac=tight(.5*r*((d+r)/R2+s/(R*g)),{0,.5});
 X v=.5*(ar(r*s/(1+r*d))+ar(g/R));
 v=tight(v,{0,T.h});
 X a=ar(2*r*sn(m*.5)*cs(c.v-m*.5)/(sn(X(H))+r*sn(H-k)+R*g*.5));
 a=tight(a,meet(T-v.v,{0,m.v.h*.5}));
 v=tight(v,T-a.v);
 return Rad<N>(a,v);
 }
};
template<int N>J<N> lower(J<N> z,I b){
 z.set(meet(z.v,{b.l,10}));return z;}
template<int N>J<N> edge(Rad<N> a,Rad<N> b,J<N> t,int type){
 // 0: closed gap t, return P. 1: pi+t return F. 2: pi-t return P/2. 3: pi-t return F
 using X=J<N>;
 X r=a.r,s=b.r;
 auto [si,co]=sc(type?t:t-H);
 if(!type){
 X cc=.5*co-sn(X(H))*si;
 si=.5*si+sn(X(H))*co;co=0-cc;
 }
 X D=tight(sq(r)+sq(s)+2*r*s*co,{1,4});
 X G=4-D;
 if(type){
 X alt=(a.hole+b.hole)*(2+r+s)+4*r*s*sq(sn(t*.5));
 if(alt.v.l>0 && G.v.l<.5)G=tight(alt,G.v);
 }
 X d=rt(D),g=rt(G);
 X z=a.e+b.e-E(d,g);
 if(type==3)return z-.5*r*s*si;
 z=lower(z,.125*r.v*s.v*meet(r.v+s.v,{1,2}));
 if(type==2)return z;
 return z+.5*r*s*si;
}
template<int N> J<N> factor(Rad<N> a,Rad<N> b){
 return (a.w/a.e)*b.w+(b.w/b.e)*a.w;
}
// x=(c/T,m/(2v), outer slack fraction, inner fraction, q)
template<int N>J<N> abc(array<J<N>,5> x,int mode){
 using X=J<N>;
 Rad<N> c(T*x[0],T*(1-x[0]));
 X m=2*c.v*x[1],L=2*c.v*(1-x[1]);
 Sat<N> A(c,m,L);
 Rad<N> a=A.a;
 X f=H+c.a+m-a.a;
 X jac=T*2*c.v*A.jac*L;
 if(mode==0){
 X R=L*(1-x[2]);
 X y=sn(X(H))-sn(H-R)-.5*R;
 // sin(2H+R)=sin(H-R)
 y=tight(y,{0,(.5*sq(R.v)).h});
 return jac*factor(a,c)*y/edge(a,c,f+L*x[2],0);
 }
 if(mode==1){
 X b0=L*.5*x[2],D=L*(1-x[2]);
 Rad<N> b(b0,c.a+m*.5+D*.5);
 X t=c.a+m+b0+D*(1-x[3]);
 return jac*.5*D*D*(1-x[3])*a.w*factor(b,c)/edge(b,c,t,2);
 }
 X u=L*x[2],l=L*(1-x[2]),n=l*x[3],t=l*(1-x[3]);
 Sat<N> B(c,n,m+u+t);Rad<N> b=B.a,unit(0,T);
 X off=a.a+b.a+t;
 X V=edge(a,b,off,1),P=2*edge(a,b,off,2);
 X W=edge(a,unit,c.a*2+tight(m-a.a,{(.5*m.v).l,m.v.h})+n+u,3)+edge(b,unit,c.a*2+tight(n-b.a,{(.5*n.v).l,n.v.h})+m+u,3);
 W=tight(W,{0,V.v.h});
 X val=jac*u*l*B.jac*W/V;
 X first=factor(a,b)*c.w/P;
 X second=2*factor(a,c)*b.w/edge(a,c,f+u*x[4],0);
 return val*(first+second);
}
