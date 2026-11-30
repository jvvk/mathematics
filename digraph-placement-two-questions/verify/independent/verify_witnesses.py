"""Verify C++ six-vertex certificates by solving G-H directly; no value canonicalization."""
from functools import cache
import re

def parse(s):
 m=re.search(r'n=(\d+) B=(\d+) N=([\d,]*)',s)
 n,b=int(m[1]),int(m[2]);N=tuple(map(int,m[3].strip(',').split(','))) if n else ()
 assert len(N)==n
 return n,b,N

def equal(g,h):
 n,b,N=g;k,c,M=h
 allN=N+tuple(x<<n for x in M);blue=b|((((1<<k)-1)^c)<<n)
 @cache
 def win(mask,left):
  moves=mask&(blue if left else ~blue)
  while moves:
   bit=moves&-moves;moves^=bit
   if not win(mask&~allN[bit.bit_length()-1],not left):return True
  return False
 mask=(1<<(n+k))-1
 return not win(mask,True) and not win(mask,False)

def connected(g):
 n,b,N=g;seen=1
 while True:
  t=seen
  for v in range(n):
   if seen>>v&1:
    t|=N[v]
    for w in range(n):
     if N[w]>>v&1:t|=1<<w
  if t==seen:return seen==(1<<n)-1
  seen=t

count=0
for line in open('six_vertex_witnesses.txt'):
 a,b=line.split(' connected ')
 g,h=parse(a),parse(b)
 assert g[0]==h[0]==6
 assert connected(h)
 assert equal(g,h),line
 count+=1
assert count==513, count  # every new nonzero value arising from disconnected six-vertex positions (exhaustive.cpp)
print('six_vertex_certificates_direct_difference:',count,'passed')
