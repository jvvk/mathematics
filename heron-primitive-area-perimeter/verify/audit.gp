\\ Independent exact polynomial and numerical checks for Sections 2-4.
a=x+19;b=5*x+18;c=50-3*x;d=19*x-60;
s=703703*x;nn=117100714500*x*a*b*c*d;
f=7215*a*b*c*d;
R=[13167*x*a,38500*b,231*c*d;1386*x*b,36575*d,2310*a*c;3850*x*c,13167*d,2310*a*b;456533*x,450*a*d,570*b*c;69300*x,1155*a*d,1463*b*c];
test(e)=if(!e,print("FAILED: check failed"); quit(1));
for(i=1,5,test(vecsum(R[i,])==s && prod(j=1,3,R[i,j])==nn));
test(s*nn==(3379530*x)^2*f);
m=55129906250269197309115;n=3552340753025002787691;
w=1750729549625150227918999841558425242540553711950;
test(gcd(m,n)==1 && n^4*subst(f,x,m/n)==w^2 && 60/19<m/n && m/n<50/3);
L=matrix(5,3,i,j,n^2*subst(s-R[i,j],x,m/n));
test(#Set(vector(5,i,vecsort(L[i,])))==5);
for(i=1,5,test(gcd(L[i,])==1155));
print("Polynomial and seed checks passed.");
\\ Cubic transformation with origin T=-19
h=simplify(x^4*subst(f,x,1/x-19));
aa=polcoef(h,3);bb=polcoef(h,2);cc=polcoef(h,1);dd=polcoef(h,0);
E=ellinit([0,bb,0,aa*cc,aa^2*dd]);
P=[aa/(m/n+19),aa*w/(m+19*n)^2];
test(ellisoncurve(E,P));
print("Order on transformed elliptic curve (0 means infinite) = ",ellorder(E,P));
test(ellorder(E,P)==0);
print("P = ",vecsum(L[1,])/1155);
print("A = ",3379530*m*n*w/1155^2);
print("audit.gp: OK");
