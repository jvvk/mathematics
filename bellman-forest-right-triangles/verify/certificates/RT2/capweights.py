from study import *
import json
def get(j):
 t=np.degrees(np.arctan(j/1000))
 us=[0,180,t,180+t,t/2,180+t/2,t+90]
 return [[round(float(v)*10**7) for v in lp(t,0,t,x,y,us,True,'weights')] for x,y in [(0,t),(t,180)]]
json.dump([get(j) for j in range(495,631,5)],open("capweights.json","w"))
