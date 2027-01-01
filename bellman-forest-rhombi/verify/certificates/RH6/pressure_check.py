from flint import arb,ctx
ctx.prec=90
def q(x):return arb(str(x))
def check(U,V):
 G=(U*U+q('.1849')).sqrt().max(arb(1))
 gamma=q('.13') if not U>q('.90') else q('.065')
 # H at g<=G less than .0965
 if not G*G-q('.9993')*(U**2+V**2)<q('3.985')*q('.0965'):return False
 # g >= G, use root of g^2 - .9993 ((U-gamma*(g-G))^2+V^2)=3.985*.0965
 c=q('.9993')
 # use a smaller linearized square 
 b=G+c*gamma*U
 y=(b**2+q('3.985')*q('.0965')+c*(U**2+V**2)-G**2).sqrt()-b
 if not (y>0 and G+y<q('1.4')):return False
 # guaranteed G+y < U+.5
 if not G+y<U+q('.5'):return False
 # upper on benefit lost in replacing best v0 by .5
 p=q('.501')*G+q('1.998')
 v=q('1.998')/(p+(p**2-4*q('.499')*q('.999')).sqrt())
 # lower bound integral to y 
 h=(q('.9988')*G**2-U**2-q('.25'))/4-q('.0003')
 if not h+q('.9988')*G*y/2>0:return False
 gain=h*y+q('.9988')*(G*y*y/4+y**3/12)+q('.86')*(V-q('.5'))**2
 return gain>q('1.07')*(q('.5')-v)**2
def recurse(i,j,m,n):
 U=q('.75')+arb(2*i+1,1)/(8*m)
 V=q('.396')+q('.104')*arb(2*j+1,1)/n
 if check(U,V):return 1
 assert m*n<100000000,(U,V)
 if m<=n:return sum(recurse(2*i+h,j,2*m,n) for h in [0,1])
 return sum(recurse(i,2*j+h,m,2*n) for h in [0,1])
if __name__=='__main__':
 print('pressure leaves',recurse(0,0,1,1))
