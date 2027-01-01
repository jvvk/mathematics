from local import *
def opt2(d,detail=False):
 m=[]
 for A in calc(d):
    a=A[[2,1,0,3,5,4]]
    for i in range(5):
        for j in range(i+1,6):m.append(a[i:j].sum(0))
    m.append(a.sum(0))
 m=np.array(m)
 f=lambda x:abs(m@np.r_[x[:3],4-sum(x[:3])])**2
 r=minimize(lambda x:x[3],np.array([1.,1.,1.,15.]),constraints=[{'type':'ineq','fun':lambda x:x[3]-f(x)},{'type':'ineq','fun':lambda x:4-sum(x[:3])}],bounds=[(0,None)]*4,tol=1e-11)
 w=np.r_[r.x[:3],4-sum(r.x[:3])]
 print(d, np.round(w,5),4*R/np.sqrt(r.fun),np.round(abs(m@w).max(),6),np.where(abs(m@w)>abs(m@w).max()-1e-6)[0])
 if detail:
    for i in np.where(abs(m@w)>3.86)[0]:
        print(i,m[i]@w,abs(m[i]@w))
for d in range(-30,31,2):opt2(d,d==0)
