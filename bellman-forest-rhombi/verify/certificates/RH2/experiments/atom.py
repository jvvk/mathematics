from search import *
def extra(a,c):
 return c-a
def side(a,v,c=28.35,t=19.5):
 return [v,v+a]+([t] if v>t else [])
def fun(a,v,w,c=28.35,t=19.5):
 return solve(a,[-q for q in side(a,w,c,t)]+side(a,v,c,t))
if __name__=='__main__':
 for a in [9.68,9.65,9.64,9.63,9.625]:
  for c in [28.3,28.6,29,29.2]:
   g=[c-a,19,19.5,22,25,26,27,27.5,27.8,28,c]
   print(a,c,min((round(fun(a,v,w,c)*1e6,3),round(v,3),round(w,3)) for i,v in enumerate(g) for w in g[i:]))
