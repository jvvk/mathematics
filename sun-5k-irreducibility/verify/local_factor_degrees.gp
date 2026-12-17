\\ Degrees of the irreducible factors of P_N over Q_2, Q_3, Q_5, Q_7 (Remark 3.2).
default(parisizemax, 2000000000);
a(k)=(5*k)!/(k!)^5;
P(N)=sum(k=0,N,a(k)*x^k);
degs(f,p,prec)=my(F=factorpadic(f,p,prec)); vecsort(vector(#F[,1],i,poldegree(F[i,1])*F[i,2]));
{
for(N=2,52,
  f=P(N);
  print(N," b5=",digits(N,5)," p2:",degs(f,2,120)," p3:",degs(f,3,80)," p5:",degs(f,5,80)," p7:",degs(f,7,40)));
print("check passed: N = 2..52 factored");
}
