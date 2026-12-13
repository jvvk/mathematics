from arithmetic8 import *
from flint import fmpz_mod_poly_ctx
for p in (17,19):
 a=[C(20,i)//p%p for i in range(7,13)]
 print(p,a,(a[2]-12*a[1])%p,(a[1]-13*a[0])%p)
x=fmpz_mod_poly_ctx(19).gen()
for r in (7,8,9):
 head,e=scaled(19,r,m=7,j=7) if r!=7 else ('',[])
 if head:print(singular(head+'H;'+gb(e+['a','D'],True)))
