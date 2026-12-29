template<int N>J<N> cap(Rad<N> b,J<N> t){
 using X=J<N>;
 auto [s,d]=sc(H-b.a-t);
 X p=1+b.r*d,q=b.r*s,S=tight(1+sq(b.r)+2*b.r*d,{1.53,4});
 X k=sn(X(H));
 X D=.5*(S-p)+k*q-1;
 X V=rt(S-sq(1-S*.5));
 return tight(ar(D/(k*p+.5*q+V)),{0,.16});
}
template<int N>J<N> corr(array<J<N>,5>x){
 using X=J<N>;
 Rad<N> unit(0,T);
 X t=H*x[0];
 X am=cap(unit,t),aa=am*x[1];Rad<N> a(aa,T-aa);
 X bm=cap(a,t),bb=bm*x[2];Rad<N> b(bb,T-bb);
 X off=t+aa+bb;
 X g=(a.hole+b.hole)*(2+a.r+b.r)*.25+a.r*b.r*sq(sn(.5*off));
 g=tight(g,{0,.25});
 X s=rt(g),h=rt(1-g),lambda=asn(s);
 X U=tight(T-lambda,{0,T.h}),beta=U*x[3];
 X low=tight(2*sn(T-U*(1-x[3])),{2*s.v.l,1});
 X rho=tight(low+(1-low)*x[4],{low.v.l,1});
 rho=tight(rho,1-(1-low.v)*(1-x[4].v));
 X Xo=(sq(a.r)-sq(b.r))/(4*h),Y=a.r*b.r*sn(off)/(2*h);
 Y=tight(Y,{0,s.v.h});
 auto [si,co]=sc(beta);
 X Z=tight(rho*co-s,{(.36*rho.v).l,1}),C=rho*si;
 X rc=tight(rt(sq(Xo-C)+sq(Z+Y)),{Z.v.l,1});
 X ec=lower(E(rc,rt(4-sq(rc))),.9*rc.v);
 X da=tight(1+rho*(rho-2*sn(lambda-beta)),{1,3});
 X db=tight(1+rho*(rho-low),{1,3});
 X ea=E(rt(da),rt(4-da)),eb=E(rt(db),rt(4-db));
 X ac=lower(a.e+ec-ea+.5*((h+Xo)*Z+Y*(h+C)),.39*rc.v);
 X bc=lower(b.e+ec-eb+.5*((h-Xo)*Z+Y*(h-C)),.39*rc.v);
 X V=lower(a.e+b.e-ea-eb+h*(Z+Y),.15*rho.v+h.v*Y.v);
 X P=lower(a.e+b.e-(.5*PI-lambda+h*s),.125*a.r.v*b.r.v*(a.r.v+b.r.v));
 X F=P+h*Y;
 X W=edge(a,unit,H-t-aa,3)+edge(b,unit,H-t-bb,3);
 W=tight(W,{0,V.v.h});
 X loss=tight(ea+eb-(.5*PI-lambda+h*s)-h*Z,{0,F.v.h});
 X density=(1/a.e+1/b.e)/(2*P)+(1/a.e+1/ec)/ac+(1/b.e+1/ec)/bc;
 return 2*H*am*bm*U*(1-low)*rho*a.w*b.w*density*(W/F)*(loss/V);
}
