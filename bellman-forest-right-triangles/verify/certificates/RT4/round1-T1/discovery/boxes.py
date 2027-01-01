from solver import *
def box(x1,x2,y1,y2,g=30,add=(),labels=False):
 m,a,info=dyn(-1,None,g,add,True)
 mask=[]
 for i,(r,k,b) in enumerate(info):
    l,u=(x1,x2) if not r else (y1,y2)
    A= a if not r else [0]+[round(360-tt,8) for tt in a[1:][::-1]]
    if (b==180 and A[A.index(k)-1]<u or b!=180 and k>l):mask.append(i)
 if labels:return m[mask],a,[info[i] for i in mask]
 return m[mask]
def display(*args):
 m,a,info=box(*args,labels=True)
 v,w,p=cut(m)
 print(args,v)
 print([(int(i) if i!='a' else i,round(float(t),6)) for i,t in zip(a+['a'],w) if abs(t)>1e-6])
 print([(tuple(map(float,i)),round(float(u),6),round(float(np.angle(s,deg=True)),4)) for i,u,s in zip(info,p,m@w) if u>1e-6])
if __name__=='__main__':
 for g in (30,15,10):
    for l,u in [(0,30),(30,180)]:
        for k,b in [(0,30),(30,180)]:
            display(l,u,k,b,g)
