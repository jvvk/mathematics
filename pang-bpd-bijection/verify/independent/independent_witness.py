import independent_check as q
from independent_extra import inverse_step

C=('..r-----','..|.r---','r-+-j.r-','|.|..rjr','|rj..|r+','||.r-+++','||rjr+++','|||r++++')
B=inverse_step(C,(6,1))
D,pop1,rec1=q.step(B)
E,pop2,rec2=q.step(C,(C,[(0,4,2),(3,7,5)],[2,2,2,5,5,5,5,5]))
assert C==D
print('DELAYED HOP WITNESS (coordinates are 1-based)')
print('B permutation:',q.trace(B)[0]); print('B:'); print('\n'.join(B))
print('Bprime permutation:',q.trace(C)[0]); print('Bprime:'); print('\n'.join(C))
print('pops:',pop1,pop2)
print('first-step shifts:',[(x+1,e+1,y+1,f) for x,e,y,f in rec1])
print('second-step shifts:',[(x+1,e+1,y+1,f) for x,e,y,f in rec2])
print('second step: shift at (1,2), stop row 5; slide (5,3)->(5,4), hop ->(4,5)')
print('first-step runs:',[(1,5,3),(4,8,6)])
print('W:',[3,3,3,6,6,6,6,6])

C=('..r-------','..|.r-----','r-+-jr----','|.|.rjr---','|rjr+-j.r-','||rj|..rjr','|||rj..|r+','||||.r-+++','||||rjr+++','|||||r++++')
B=inverse_step(C,(8,1))
D,pop1,rec1=q.step(B)
E,pop2,rec2=q.step(C,(C,[(0,4,2),(3,6,4),(5,9,7)],[2,2,2,4,4,7,7,7,7,7]))
assert C==D
print('LOWER-SHIFT HOP WITNESS (coordinates are 1-based)')
print('B permutation:',q.trace(B)[0]); print('B:'); print('\n'.join(B))
print('Bprime permutation:',q.trace(C)[0]); print('Bprime:'); print('\n'.join(C))
print('pops:',pop1,pop2)
print('first-step shifts:',[(x+1,e+1,y+1,f) for x,e,y,f in rec1])
print('second-step shifts:',[(x+1,e+1,y+1,f) for x,e,y,f in rec2])
print('second step: lower shift at (6,4), stop row 7; slide (7,5)->(7,6), hop ->(6,7)')
