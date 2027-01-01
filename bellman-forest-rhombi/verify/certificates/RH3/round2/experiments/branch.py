from search import *
def dirs(a,v,i,t=19.5,q=35):
 return [t,v,v+a] if i==0 else [v-a,v,min(v+a,q),v+a]
def both(a,v,w,i,j,t=19.5,q=35):
 return solve(a,[-r for r in dirs(a,w,j,t,q)]+dirs(a,v,i,t,q))
if __name__=='__main__':
 for a in [9.66,9.64,9.63,9.625]:
  for i,j in [(0,0),(0,1),(1,1)]:
   for t in [19.5]:
    g=np.linspace(t,t+a,21)
    print(a,i,j,min((round(both(a,v,w,i,j,t)*1e6,2),round(v,2),round(w,2)) for v in g for w in g))
