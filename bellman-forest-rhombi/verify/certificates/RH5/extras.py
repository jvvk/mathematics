"""Certified comparisons in the open range. All lengths in width units."""
from analytic import *
def tangent(z,t):
 w=((t-z)/2).tan()
 return z.cos()-w*z.sin(),z.sin()+w*z.cos()
def dist(P,Q):
 return norm(P[0]-Q[0],P[1]-Q[1])
def point(t):return t.cos(),t.sin()
def length(P):return sum(dist(p,q) for p,q in zip(P,P[1:]))
a=D*R('4.7')
r=root(a)
f=2*formula(a,r)
X,Y,t,H,J=coords(a,r)
assert r>a and t>r+2*a and t+2*a<90*D-a/2
print('4.7 polygon stationary',r/D,f)
r=D*R('18.058')
X,Y,t,H,J=coords(a,r)
z=r+a
v=z+D*R('3.902')
w=t-D*R('4.102')
assert r>a and t>r+2*a and t+2*a<90*D-a/2 and z<v<w<t
g=2*(length([(2*X,0),tangent(z,v),point(v)])+w-v+
     length([point(w),tangent(w,t),(X,Y)]))
assert f-g>R('.000027')
print('4.7 arc',g,'saving',f-g)
a=D*R('3.5')
r=D*R('17.708')
X,Y,t,H,J=coords(a,r)
def poly3(h):
 assert r>a and r+2*a<h and h+2*a<t and t+2*a<90*D-a/2
 return 2*length([(2*X,0),tangent(r+a,h),tangent(h+a,t),(X,Y)])
f=poly3((r+t)/2)
g=poly3((r+t)/2-D*R('.056'))
assert f-g>R('.00000007')
print('3.5 equal',f,'unequal',g,'saving',f-g)
