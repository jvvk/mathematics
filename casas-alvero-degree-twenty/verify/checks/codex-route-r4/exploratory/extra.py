from outer17 import *
F=fq_default_ctx(19,1,'a');P=fq_default_poly_ctx(F);q=P.gen()
for i in (8,10,12,17,18):
 b,E,G=evals({k:P([int(k==i)]) for k in [8,10,12,17,18]},q)
 print(i,b.truncate(3),E.truncate(3))
