exec(open('explore.py').read().split('S=list')[0])
for l in open('rerun8.out'):
 if not l.startswith('('):continue
 J=literal_eval(l)
 D=expansion(J)
 print(J)
 for d in [1,2,3]:
  print(' '.join(str(c%19)+'*'+'.'.join(map(str,m)) for m,c in D.items() if c%19 and len(m)==d))
