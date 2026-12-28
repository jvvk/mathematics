"""Data for the two panels of the paper's figure."""
import sys, os; sys.path.insert(0,os.path.dirname(__file__))
from explore import R_print, R_corr, growth
P=[.001]+[i/40 for i in range(1,40)]+[.99]
f=lambda n,rows: open(os.path.join(os.path.dirname(__file__),'../paper/data',n),'w').write('\n'.join(' '.join('%.5f'%v for v in r) for r in rows)+'\n')
f('printed.dat',[(p,R_print(1,1,1,p)) for p in P]); f('corrected.dat',[(p,R_corr(1,1,1,p)) for p in P])
f('rind.dat',[(p,R_corr(3,.05,1,p)) for p in P]); f('rstar.dat',[(p,growth(3,.05,1,p)[1]) for p in P])
