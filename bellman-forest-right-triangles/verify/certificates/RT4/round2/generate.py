from study import *
from shape import *
def aux(k):
 t=degrees(atan(k));L=shape(atan(k))[6];u=t-degrees(atan(.04))
 us=[0,180,t,180+t,t/2,180+t/2,t+90,u,180+.75*t,180+.875*t]
 rows=[]
 for i,(l,h,x,y) in enumerate([(t,180,0,t/2),(t,180,t/2,t),(t,180,t,180),(t-u,t,0,180),(0,t,0,.5*t),(0,t,.5*t,.75*t),(0,t,.75*t,.875*t),(0,t,.875*t,t)]):
    z=lp(t,l,h,x,y,us,False,"weights");rows.append([round(float(v)*10000000) for v in z])
 return rows
import json
json.dump([aux(j/1000) for j in range(577,703,5)],open("weights.json","w"))
