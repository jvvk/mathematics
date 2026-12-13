p='reproduce.py'
s=open(p).read().replace(' import certfix',' import certfix').replace(' from split import split',' from split import split\n from residual import verify17').replace('  split(Js[5])','  split(Js[5])\n  verify17(a["S"])').replace('smaller root at index 5','exceptional roots at indices 5,17').replace('not in [5,11,14]','not in [5,11,14,17]')
open(p,'w').write(s)
