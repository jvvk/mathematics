from ratios17 import *
from p17m7 import Epoly
E=collect(Epoly(17,[12,13,14,16],[12,13,16]),{15:11})
print({m:c%17 for m,c in E.items() if c%17 and (len(m)<=4 and max(m)<=11 or sum(5 if k>11 else 2 for k in m)<10 and max(m)>11)})
