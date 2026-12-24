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
local2(t,L,B)={
  my(h=8,d=t+1);
  for(j=0,h-1,for(i=0,1,
    my(v=if(i,[1,j,j^2]~,[j^2,j,1]~),w=B*v,a=w[1],q=w[2],p=a-q);
    if((p%2==0 && q%2==0) || (2*a)%gcd(h,L)!=0,next);
    if((w[3]-1)%gcd(h,d)!=0 && (w[3]+1)%gcd(h,d)!=0,next);
    my(z=d*p^2-q^2);
    if((z-L)%h==0,return(1))));
  return(0);
}
verbose=0;
nt=0;
cache=Map();
primitive(t,L,B)={
  if(!local2(t,L,B),return([]));
  B=smallB(t,B);
  my(F=quartic(t,B),C=content(F),H=L/C,T,S,ans=[]);
  if(denominator(H)!=1,return([]));
  F=F/C;
  if(poldegree(F)!=4 || !polisirreducible(F),error("quartic"));
  foreach(Set(concat([3,5,7,13,17],Vec(factor(2*t*(t+1))[,1]))),p,
    if(!possible(F,H,p),return([])));
  if(verbose,print([t,L,F,H]));
  if(!mapisdefined(cache,[F,H],&S),
    T=thueinit(F,1);
    S=thue(T,H); nt++;
    mapput(cache,[F,H],S));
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
  my(ans=[]);cache=Map();nt=0;
  if(!issquare(t+1),fordiv(2*t,L,ans=setunion(ans,solveL(t,L))));
  print(t,"  ",ans,"  #Thue=",nt);return(ans);
}
run(a,b) = for(t=a,b,solveT(t));
\\ Release wrapper (added for the paper): run t = 1..T and compare with Table 1 of the paper.
TABLE1 = [[1,[[5,-2,-4],[5,-2,3],[5,1,-4],[5,1,3]]],[2,[[41,3,23]]],[4,[[89,-5,39]]],[5,[[29,-3,11]]],[7,[[11,-2,3],[781,9,-277]]],[9,[[13,-2,-5]]],[17,[[21,-2,4],[441,4,103]]],[77,[[309,1,34]]]];
expected(t) = {my(r=[]); foreach(TABLE1,e,if(e[1]==t,r=e[2])); Set(r)};
verify(T) = iferr(verify0(T), E, print("FAIL error: ", E); quit(1));
verify0(T) = {
  my(bad=0);
  for(t=1,T, my(got=solveT(t)); if(Set(got)!=expected(t), print("FAIL t=",t); bad=1));
  if(bad, print("FAIL table"); quit(1), print("FAST PASS t <= ",T));
}
