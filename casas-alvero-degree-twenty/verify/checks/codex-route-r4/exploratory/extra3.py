from test11 import *
def checksmall3(S):
 for F,y,T,e in data():
  if F.degree() in (1,2,9,11) and T.degree()==12:
   print('small',F.degree())
   seek(*orb(F,y,T),{3:S[3]})
if __name__=='__main__':checksmall3(sv())
