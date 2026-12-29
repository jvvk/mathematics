I cquad(Box b,Orders N){
 using X=J<0>;
 auto node=[&](int i,I q){return X(b[i].l+q*(I(b[i].h)-b[i].l));};
 Rad<0> unit(0,T);
 I r0;
 for(auto [p0,w0]:rules[N[0]]){
 X t=H*node(0,p0),am=cap(unit,t);
 I r1;
 for(auto [p1,w1]:rules[N[1]]){
 X aa=am*node(1,p1);Rad<0> a(aa,T-aa);
 X bm=cap(a,t);
 I r2;
 for(auto [p2,w2]:rules[N[2]]){
 X bb=bm*node(2,p2);Rad<0> b(bb,T-bb);
 X off=t+aa+bb;
 X g=(a.hole+b.hole)*(2+a.r+b.r)*.25+a.r*b.r*sq(sn(.5*off));
 g=tight(g,{0,.25});
 X s=rt(g),h=rt(1-g),lambda=asn(s);
 X U=tight(T-lambda,{0,T.h});
 X Xo=(sq(a.r)-sq(b.r))/(4*h),Y=a.r*b.r*sn(off)/(2*h);
 X Eab=.5*PI-lambda+h*s;
 X P=a.e+b.e-Eab;
 X F=P+h*Y;
 X W=edge(a,unit,H-t-aa,3)+edge(b,unit,H-t-bb,3);
 X fa=1/a.e,fb=1/b.e,ab=(fa+fb)/(2*P);
 I r3;
 for(auto [p3,w3]:rules[N[3]]){
 X beta=U*node(3,p3);
 X low=tight(2*sn(lambda+beta),{2*s.v.l,1});
 X other=2*sn(lambda-beta);
 auto [si,co]=sc(beta);
 I r4;
 for(auto [p4,w4]:rules[N[4]]){
 X rho=low+(1-low)*node(4,p4);
 X Z=rho*co-s,C=rho*si;
 X rc=rt(sq(Xo-C)+sq(Z+Y));
 X ec=E(rc,rt(4-sq(rc)));
 X da=1+rho*(rho-other);
 X db=1+rho*(rho-low);
 X ea=E(rt(da),rt(4-da)),eb=E(rt(db),rt(4-db));
 X ac=a.e+ec-ea+.5*((h+Xo)*Z+Y*(h+C));
 X bc=b.e+ec-eb+.5*((h-Xo)*Z+Y*(h-C));
 X loss=ea+eb-Eab-h*Z;
 X V=F-loss;
 X fc=1/ec;
 X density=ab+(fa+fc)/ac+(fb+fc)/bc;
 r4+=w4*(rho*density*loss/V).v;
 }
 r3+=w3*(1-low.v)*r4;
 }
 r2+=w2*(U*b.w*W/F).v*r3;
 }
 r1+=w1*(a.w*bm).v*r2;
 }
 r0+=w0*am.v*r1;
 }
 return 2*H*r0;
}
