from probe import *
for p in (17,19):
 h,e=scaled(p,12,7,7)
 print(singular(h.replace(',dp;',',lp;')+'short=0;option(redSB);'+gb(e+['a','D'],True))[:1200])
