default(parisizemax,1000000000);
default(parisize,32000000);
checkpair(t,L,a,b) = {
  my(d=t+1,p=a-b,q=b,g,y,m,U,ans=[]);
  if(q<0,p=-p;q=-q);
  if(q<=0 || gcd(p,q)!=1 || d*p^2-q^2!=L,return([]));
  g=2*(p+q)/L;
  if(denominator(g)!=1 || g<=0,return([]));
  y=1+g*q; m=g*p;
  if(!issquare(d*y-t,&U),error("conic"));
  forstep(j=-1,1,2,
    my(n=(j*U+1)/d);
    if(denominator(n)==1,
      if((n-1)^2+t*n^2!=y || (m-1)^2+t*m^2!=y^2,error("witness"));
      ans=setunion(ans,[[y,n-1,m-1]])));
  return(ans);
}
changevars(B,M)={
  my(a=M[1,1],b=M[1,2],c=M[2,1],e=M[2,2]);
  return(B*[a^2,2*a*b,b^2;a*c,a*e+b*c,b*e;c^2,2*c*e,e^2]);
}
reduceB(B)={
  my(a=B[3,1],b=B[3,2],c=B[3,3],M=qflllgram(sign(a)*[2*a,b;b,2*c]));
  if(abs(matdet(M))!=1,error("LLL"));
  return(changevars(B,M));
}
quartic(t,B)={
  my(V=B*[x^2,x,1]~);
  return((t+1)*(V[1]-V[2])^2-V[2]^2);
}
smallB(t,B)={
  B=reduceB(B);
  my(F=quartic(t,B),best=abs(pollead(F)),M=matid(2));
  for(j=1,6,for(i=-8,8,
    my(z=bezout(i,j));
    if(z[3]!=1,next);
    my(w=abs(subst(F,x,i/j)*j^4));
    if(w<best,best=w;M=[i,-z[2];j,z[1]])));
  return(changevars(B,M));
}
possible(F,H,p)={
  my(e=(p-1)/gcd(4,p-1),h=Mod(H,p)^e);
  if(Mod(pollead(F),p)^e==h,return(1));
  for(j=0,p-1,if(subst(F,x,Mod(j,p))^e==h,return(1)));
  return(0);
}
verbose=0;
primitive(t,L,B)={
  B=smallB(t,B);
  my(F=quartic(t,B),C=content(F),H=L/C,T,S,ans=[]);
  if(denominator(H)!=1,return([]));
  F=F/C;
  foreach(Set(concat([3,5,7,13,17],Vec(factor(2*t*(t+1))[,1]))),p,
    if(!possible(F,H,p),return([])));
  if(poldegree(F)!=4 || !polisirreducible(F),error("quartic"));
  if(verbose,print([t,L,F,H]));
  T=thueinit(F,1);
  S=thue(T,H);
  foreach(S,r,
    my(W=B*[r[1]^2,r[1]*r[2],r[2]^2]~);
    ans=setunion(ans,checkpair(t,L,W[1],W[2])));
  return(ans);
}
descend(t,L,B,c)={
  if(c==1,return(primitive(t,L,B)));
  my(p=factor(c)[1,1],ans=[],W);
  if(content(B)%p==0,return(descend(t,L,B/p,c/p)));
  for(j=0,p,
    if(j==p,W=changevars(B,[1,0;0,p]),W=changevars(B,[p,j;0,1]));
    if(content(W)%p==0,ans=setunion(ans,descend(t,L,W/p,c/p))));
  return(ans);
}
solveL(t,L) = {
  my(d=t+1,G=matdiagonal([d,t,-L]),s=qfsolve(G),B,V,D,ans=[]);
  if(type(s)=="t_INT",return([]));
  B=qfparam(G,s); B=B/content(B);
  V=B*[x^2,x,1]~;
  if(matdet(B)==0 || V~*G*V!=0,error("param"));
  D=matsnf(B)[1];
  fordiv(D,c,ans=setunion(ans,descend(t,L,B,c)));
  return(ans);
}
solveT(t) = {
  my(ans=[]);
  if(!issquare(t+1),fordiv(2*t,L,ans=setunion(ans,solveL(t,L))));
  print(t,"  ",ans,"   ",gettime(),"ms");
}
run(a,b) = for(t=a,b,solveT(t));
