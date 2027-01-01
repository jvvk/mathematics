import numpy as np
from scipy.optimize import linprog
def dual(k,step=.02,mx=3):
 t=np.arctan(k);c=np.cos(t);s=np.sin(t);M=np.pi/4+t/2
 w=np.arange(-round(mx/step),round(mx/step)+1)*np.radians(step)
 v=M+w;N=len(w)
 A=np.zeros((N+3,N+2),complex)
 n=lambda v:1j*np.exp(-1j*v)
 A[0,0]=s*c+1j*c*c
 A[1:N+1,2:]=n(v)[:,None]*(np.eye(N)+s*np.eye(N)[::-1])
 A[-2,0]=s*n(np.pi/2-t);A[-2,1]=n(np.pi/2-t)
 A[-1,:2]=[-1j,c-1j*s];A[-1,2:]=c*n(v-t).conj()
 B=A[::-1].cumsum(axis=0)[::-1]
 cond=np.vstack([B.real,-B.imag])
 for it in range(100):
    z=linprog(-np.ones(N+2),cond,np.ones(len(cond)),options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    vec=B@z.x
    act=np.where(abs(vec)>1+1.e-10)[0]
    if len(act)==0:break
    cond=np.vstack((cond,(B[act]*np.exp(-1j*np.angle(vec[act]))[:,None]).real))
 print(k,it,-z.fun,flush=True)
 for i in range(N//2,N,5):
    j=N-i-1
    print('%5.2f %5.2f %5.2f %9.2f %9.2f'%(np.degrees(w[i]),np.mean(z.x[j-2+2:j+3+2])/np.radians(step),np.mean(z.x[i+2-2:i+2+3])/np.radians(step),1.e6*(1-abs(vec[j+1])),1.e6*(1-abs(vec[i+1]))))
if __name__=='__main__':
 for k in [.3635,.365,.3673]:dual(k,.025,3.5)

