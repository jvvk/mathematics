import sys
sys.path.insert(0,'round2')
from explore import lp
import numpy as np
def probe(t,both,step=5,l=None,L=None):
 cut=np.array([0,t,90-t,90,90+t,180-t,180])
 if l is None:l=t
 if L is None:L=t
 us=np.unique(np.r_[0,t,t+90,t+180,t+270, np.arange(0,360,step),t+np.arange(0,360,step)])
 print(t,both,l,L)
 lp(t,l,180,L,180,us,both,True)
if __name__=='__main__':
 for t in [27,25,22,19,15,10,5,1]:
    for b in [False,True]:probe(t,b,10)
