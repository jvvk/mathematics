from study import *
import json
def get(j,detail=False):
 t=np.degrees(np.arctan(j/1000))
 us=[0,180,t,180+t,t/2,180+t/2,t+90]
 rows=[]
 for a,b in [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]:
    c=[0,t/2,t,180]
    z=lp(t,c[a],c[a+1],c[b],c[b+1],us,False,"weights")
    rows.append([round(float(v)*10**7) for v in z])
 if detail:print(j,np.array([sum(v[:-1])/1e7 for v in rows]).round(6))
 return rows
json.dump([get(j,True) for j in range(520,571,2)],open("dweights.json","w"))
