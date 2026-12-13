from ratios17 import *
F=fq_default_ctx(17,2,'a');P=fq_default_poly_ctx(F);x=P.gen()
u=(x*x+4*x-2).roots()[0][0]
y=[F.one(),u,2*u,2*u,u]
h=sum(c*x**i for i,c in enumerate(form(y)))
print(h,h.factor())
for y in [[0,0,0,1,-3],[1,1,-2,-2,-2]]:
 f=form(y);print(sum(c*x**i for i,c in enumerate(f)).factor())
print('late d>=1', (15*3-16*8)%17)
