s=open('dd13.py').read().replace('truncate(2)','truncate(4)').split('   print(\'jac')[0]
s+="""
   if w!=9:continue
   for k in [3,4]:
    def eqn(B):
     v,t,q=B
     Z=[W[0],None,v,9+x,t]
     Z[1]=Z[k]
     return ev(Z,q)[1:]+[2*(t-9-x)+7*q*(v-9-x)**2]
    a=[W[2],W[4],P.zero()]
    M=eqn(a)
    cols=[[u[1]-v[1] for u,v in zip(eqn([a[i]+(x if i==j else 0) for i in range(3)]),M)] for j in range(3)]
    for sub in combinations(range(4),3):
     a=[W[2],W[4],P.zero()]
     try:
      for l in [1,2,3]:
       mat=[list(zip(*cols))[i] for i in sub]
       d=matrixsolve(mat,[-eqn(a)[i][l] for i in sub])
       a=[z+u*x**l for z,u in zip(a,d)]
     except:continue
     print(k,sub,a,[r.truncate(4) for r in eqn(a)])
     break
    else:print('def')
if __name__=='__main__':run()
"""
open("ram13.py","w").write(s)
