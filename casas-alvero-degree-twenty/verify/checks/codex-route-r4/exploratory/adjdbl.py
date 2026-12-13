p='dbl13.py'
s=open(p).read().split('   try:')[0]
s+="""
   print('jac',cols)
   for j in ([0] if w==0 else [2,3]):
    mat=list(zip(*cols))
    # w0 force W8=W9, W10 from E; all others W8=W10 or W14
    mat.append([F.one() if i==0 else -F.one() if i==(j or 1) else F.zero() for i in range(4)])
    mat.append([F.zero(),F.zero(),F(-2),F(2)])
    g=[-c[1] for c in A]+[F.zero(),-7*(Y[2]-w)**2]
    for ii in combinations(range(6),4):
     try:a=matrixsolve([mat[i] for i in ii],[g[i] for i in ii])
     except:continue
     print('solution',ii,a,[(sum(c*b for c,b in zip(l,a))-k) for l,k in zip(mat,g)])
     break
    else:print('deficient')
if __name__=='__main__':run()
"""
open('dd13.py','w').write(s)
