import sys
import os; sys.path[:0]=[os.path.dirname(os.path.abspath(__file__))]
from deeper import *
def compare(T):
 a,b=T
 z=Z(T)
 p=padd(a,b[1:])
 def modes(l):
    return [i for i,c in enumerate(l) if c==max(l)]
 i,j=modes(p),modes(z)
 return j[0]-i[0],j[-1]-i[-1]
if __name__=='__main__':
 for n in range(2,15):
    ts=[compare(build(s)) for s in trees(n)]
    print(n,len(ts),sorted(set(ts)))
 for n in (13,15,17):
    a,b=sym([n,1])
    print('branching', [n,1], 'shift', compare((a,b)))
    if n==15:
        print('root deleted (scaled)',padd(a,b[1:]))
        print('Z',Z((a,b)))
