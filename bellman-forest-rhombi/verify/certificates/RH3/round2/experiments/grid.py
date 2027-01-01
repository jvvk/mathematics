from search import *
a=float(sys.argv[1])
g=np.arange(17.5,29.56,.2)
for i,w in enumerate(g):
 print('%4.1f'%w,''.join(' ' if abs(w-v)>15 else ('X' if solve(a,[-w-a,-w,v,v+a])<-1e-8 else '.') for v in g), flush=True)
