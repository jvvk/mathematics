from series import *
from base import Js
from explorelib import *
J=Js[9]
F=fq_default_ctx(19,1,'a');P=fq_default_poly_ctx(F)
for d in range(1,7):
 print(d,len(list(series(J,{8:F(1),9:F(16),10:F(16),14:F(1),18:F(17),13:F(1)},P,d,expansion(J)))))
