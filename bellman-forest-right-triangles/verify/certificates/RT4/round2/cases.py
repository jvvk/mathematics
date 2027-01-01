from study import *
from shape import *
for t in [30,30.2,31,32,32.5,33,33.5,34,34.5,35]:
 a,b,d,p,q,A,L,*_=shape(radians(t))
 cut=t-degrees(d);u=t-min(cut/2,1)
 us=[0,180,t,180+t,t/2,180+t/2,t+90,u]
 print(t,round(cut,4),end=" ")
 for i,j in [(0,0),(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]:
    l,h=[(0,t),(t-u,t),(t,180)][i];x,y=[(0,t/2),(t/2,t),(t,180)][j]
    print(round(lp(t,l,h,x,y,us)-L,6),end=" ")
 print()
