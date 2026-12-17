\\ Possible factor degrees allowed by the 2-, 3- and 5-adic factorisations together (Section 6).
\\ For each 18 <= N <= 178 prints N, the allowed degrees d with 18 <= d <= N/2, and the number of allowed 0 < d < N.
\\ Ends with a check that N = 159 (d = 30) is the only N with an allowed degree in [18, N/2]; quits with status 1
\\ otherwise. A gp error also stops the block before the final "check passed" line, which run_all.py requires.
NSTART=18;NEND=178;PR=100;
default(parisizemax, 2000000000);
a(k)=(5*k)!/(k!)^5;
\\ set of achievable factor degrees (subset sums of p-adic irreducible factor degrees, with multiplicity)
sums(f,p,prec)=my(F=factorpadic(f,p,prec),S=[0]); for(i=1,#F[,1], my(dg=poldegree(F[i,1])); for(e=1,F[i,2], S=Set(concat(S,[s+dg|s<-S])))); S;
{
my(W=List());
for(N=NSTART,NEND,
  f=sum(k=0,N,a(k)*x^k);
  S=setintersect(setintersect(sums(f,2,PR),sums(f,3,PR)),sums(f,5,PR));
  S=[s|s<-S, s>0 && s<N];
  T=[s|s<-S, s>=18 && s<=N/2];
  if(#T, listput(W,[N,T]));
  print(N," ",T," all:",#S); );
W=Vec(W);
if(W!=[[159,[30]]], print("check FAILED: ",W); quit(1));
print("check passed: only N = 159 (d = 30) has an allowed degree in [18, N/2] for ",NSTART," <= N <= ",NEND);
}
