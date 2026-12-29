I bquad(Box b,Orders N){
 using X=J<0>;
 auto node=[&](int i,I q){return X(b[i].l+q*(I(b[i].h)-b[i].l));};
 I s0;
 for(auto [p0,w0]:rules[N[0]]){
 X x=node(0,p0);
 Rad<0> c(T*x,T*(1-x)),unit(0,T);
 I s1;
 for(auto [p1,w1]:rules[N[1]]){
 X y=node(1,p1),m=2*c.v*y,L=2*c.v*(1-y);
 Sat<0> A(c,m,L);Rad<0> a=A.a;
 X f=H+c.a+m-a.a;
 X jac=T*2*c.v*A.jac*L;
 I s2;
 for(auto [p2,w2]:rules[N[2]]){
 X z=node(2,p2),u=L*z,l=L*(1-z);
 I q;
 for(auto [p4,w4]:rules[N[4]])q+=w4/edge(a,c,f+u*node(4,p4),0).v;
 X term=2*factor(a,c)*q;
 I s3;
 for(auto [p3,w3]:rules[N[3]]){
 X j=node(3,p3),n=l*j,t=l*(1-j);
 Sat<0> B(c,n,m+u+t);Rad<0> r=B.a;
 X off=a.a+r.a+t;
 X P=2*edge(a,r,off,2);
 X V=.5*(P+a.r*r.r*sn(off));
 X W=edge(a,unit,c.a*2+tight(m-a.a,{(.5*m.v).l,m.v.h})+n+u,3)+edge(r,unit,c.a*2+tight(n-r.a,{(.5*n.v).l,n.v.h})+m+u,3);
 W=tight(W,{0,V.v.h});
 s3+=w3*(B.jac*W/V*(factor(a,r)*c.w/P+term*r.w)).v;
 }
 s2+=w2*(u*l).v*s3;
 }
 s1+=w1*jac.v*s2;
 }
 s0+=w0*s1;
 }
 return s0;
}
