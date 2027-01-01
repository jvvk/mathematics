from verifyover import *
def meeting(sig,m,l,h):
 k=I(m*10**6,(m+1)*10**6)
 test(k,sig,2,2)
 v,box,dx=calc(k,sig,2,True)
 assert sig*dx[8]<0
 for i,b in [(k.l,sig),(k.h,-sig)]:
    x=calc(I(i),sig,2)
    assert all(y.l<a.l and a.h<y.h for a,y in zip(x,box))
    assert b*x[8]>0
 print('central join',sig,m,cover(lambda k:test(k,sig,2),l*10**6,h*10**6,1000))
if __name__=='__main__':
 meeting(1,363156988,363156900,363156988)
 meeting(-1,371504084,371504085,371504100)
