"""Figure 1: the (u, v) plane, u = 4xt, v = 4t, with Sun's four points, the three curves through them,
the Cooper-Wan-Zudilin curve v = u^2/4, and the singular curve 27 v = (1-u)^3 of the hypergeometric factor at s = 1."""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
cbrt=np.cbrt
def c34(z): return 4*z*(1-3*z)/(1-4*z), 4*z**4/(1-4*z)
def c2(z):
    A=5*z**2-8*z+4; return z*A/(3*z-2)**2, z**2*(z-1)**3/(3*z-2)**2
def c1(z):
    A=z**2-8*z+8; B=z**2+2*z-4
    return -z*(3*z-4)*(z**2+4*z-8)**2/(2*(z+2)*A**2), z**4*B**3/(8*(z+2)**3*A**2)
z1=(-4+2*np.sqrt(10))/3
r=np.roots([10,-25,20,-4]); z2=[x.real for x in r if abs(x.imag)<1e-12 and 0.29<x.real<0.3][0]
fig,ax=plt.subplots(figsize=(6.2,4.2))
u=np.linspace(-0.75,0.9,400)
ax.plot(u,cbrt(u**2/4),color='0.6',lw=1.2,ls='--',label=r'$v=u^2/4$ (Cooper, Wan, Zudilin)')
uu=np.linspace(-0.75,0.98,400); ax.plot(uu,cbrt((1-uu)**3/27),color='0.75',lw=1,ls=':',label=r'$27v=(1-u)^3$')
for zs,f,lab,col in [(np.linspace(-1/6,1/9,300),c34,'curve for (4), (5)','C0'),(np.linspace(0,z2,300),c2,'curve for (3)','C2'),(np.linspace(0,z1,300),c1,'curve for (2)','C3')]:
    U,V=f(zs); ax.plot(U,cbrt(V),color=col,lw=2,label=lab)
pts={'(2)':(3/4,-1/432),'(3)':(1/2,-1/40),'(4)':(-3/5,1/540),'(5)':(8/15,4/3645)}
for k,(a,b) in pts.items():
    ax.plot(a,cbrt(b),'ko',ms=5); ax.annotate(k,(a,cbrt(b)),textcoords='offset points',xytext=(6,-12 if b<0 else 5),fontsize=10)
ax.plot(0,0,'ks',ms=4); ax.annotate('origin',(0,0),textcoords='offset points',xytext=(5,-12),fontsize=9)
ax.set_xlabel(r'$u=4xt$'); ax.set_ylabel(r'$v^{1/3}$, where $v=4t$')
ax.set_xlim(-0.75,0.95); ax.set_ylim(-0.35,0.45); ax.legend(fontsize=7.5,loc='upper right',frameon=False)
ax.axhline(0,color='0.85',lw=0.6); ax.axvline(0,color='0.85',lw=0.6)
fig.tight_layout(); fig.savefig('curves.pdf'); print('ok', z1, z2)
