default(seriesprecision,1200);
D(t)=x*deriv(t,x)
schwarz(R,N,H,bound)={
  my(r=R+O(x^200));
  my(E=(2*D(r)*D(D(D(r)))-3*D(D(r))^2)*subst(H,X,r)^2+subst(N,X,r)*D(r)^4);
  print("R = ",R+O(x^12));
  print("Schwarzian order >= ",valuation(E,x)," vs ",bound);
  if(valuation(E,x)<=bound,error("Schwarzian bound"))
}
check(R,n,d,bound,C,y2,iv)={
  my(t=R+O(x^240),w=subst(t,x,x^n),s=d*(n+1));
  my(v=vector((d+1)^2,j,t^((j-1)%(d+1))*w^((j-1)\(d+1))));
  my(M=matrix(165,#v,i,j,polcoef(v[j],i-1-s)),K=matker(M));
  if(matsize(K)[2]!=1,error("kernel"));
  my(F=sum(j=1,#v,K[j,1]*X^((j-1)%(d+1))*Y^((j-1)\(d+1))));
  F=F/content(F);
  if(F!=subst(subst(subst(F,X,Z),Y,X),Z,Y),error("symmetry"));
  print("Phi",n," = ",F);
  my(W=subst(R,x,x^n),V=sum(i=0,d,subst(polcoef(F,i,Y),X,R)*W^i));
  print("order >= ",valuation(V,x)," vs ",bound);
  if(valuation(V,x)<=bound,error("polar bound"));
  my(f=subst(F,Y,X));
  print("diagonal factors ",factor(f));
  if(f%C!=0,error("diagonal"));
  \\ Lemma 5.3: exactly one real root of the diagonal in the range iv (exact count of distinct real roots, polsturm)
  my(sf=f/gcd(f,deriv(f,X)),cnt=polsturm(sf,iv));
  print("distinct real roots of the diagonal in ",iv,": ",cnt);
  if(cnt!=1||polsturm(C,iv)!=1,error("root count"));
  my(fx=Mod(subst(deriv(F,X),Y,X),C));
  my(ypp=-subst(deriv(deriv(F,X),X)-2*deriv(deriv(F,X),Y)+deriv(deriv(F,Y),Y),Y,X)/fx);
  print("Fx = ",fx," y2 = ",ypp);
  if(ypp!=Mod(y2,C),error("implicit derivative"))
}
print("Level 30")
U=eta(x^3)*eta(x^5)*eta(x^6)*eta(x^10)/eta(x)/eta(x^2)/eta(x^15)/eta(x^30)/x;
R=2+U+1/U;
N=X^8-22*X^7+225*X^6-1292*X^5+4436*X^4-8304*X^3+5124*X^2+2016*X+6912;
H=X*(X-8)*(X-4)*(X-3)*(X+1);
schwarz(R,N,H,144)
check(R,2,4,128,X-9,56/45,[4,+oo])
check(R,7,8,1024,X+6,-122/315,[-oo,-4])
check(R,5,10,800,X^2-20*X+60,(223*X-3270)/1620,[12,+oo])
print("Level 10")
U=(eta(x)*eta(x^2)/eta(x^5)/eta(x^10))^2/x;
R=6+U+25/U;
schwarz(R,X^4-16*X^3+224*X^2+976*X+3840,X*(X-16)*(X+4),44)
check(R,5,10,400,X^3-88*X^2-112*X-256,(831*X^2-73432*X-64144)/143360,[80,+oo])
print("GP_SCRIPT_COMPLETE")
