D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def rows(n,signs=None):
 f=n//2
 T=set(); a=0
 for j in range(n):
  l=f+j%2
  T.update(((a+i)%n,j) for i in range(l))
  if j<n-1:a+=l-(1 if (j<f if signs is None else signs[j]) else n)
 return T
def arms(T,n):
 def nb(p):
  i,j=p
  return T.intersection(((i+x)%n,(j+y)%n) for x,y in D)
 for p in sorted(T):
  if len(nb(p))!=3:continue
  a=[]
  for q in sorted(nb(p)):
   stack=[q]; S={p,q}
   for v in stack:
    for r in nb(v)-S: S.add(r);stack.append(r)
   a.append((len(stack),*(sum(v[i]-p[i] for v in stack)%n for i in range(2))))
  s,t=[sum(u[i] for u in a)%n for i in (1,2)]
  (_,x,y),(_,z,w),_=a
  yield p,a,(s,t),(x*w-y*z)%n
if __name__=='__main__':
 for n in range(3,54,2):print(n,*next(arms(rows(n),n)))
