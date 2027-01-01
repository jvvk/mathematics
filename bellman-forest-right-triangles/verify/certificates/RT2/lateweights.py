from study import *
import json
def get(j):
 t=np.degrees(np.arctan(j/1000));u=t-np.degrees(np.arctan(.015))
 z=lp(t,t-u,t,t,180,[0,180,t,180+t,u],False,'weights')
 print(j,-0.0+sum(z[:-1]),z)
 return [round(float(x)*10**7) for x in z]
json.dump([get(j) for j in range(556,565)],open('lateweights.json','w'))
