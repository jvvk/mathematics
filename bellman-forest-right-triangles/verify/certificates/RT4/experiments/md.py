from direct import *
for k in [.34695,.347,.35,.352,.354,.356,.358,.36,.365,.37,.38,.39,.4]:
 try:
    V=guessD(k,6);h=runD(k,V,6,True)
    print(k,np.round(V,5),np.round([np.degrees(np.arccos(h[i][0])) for i in 'start D a b C H A F G'.split()],3),np.degrees(2*np.arctan(k)))
 except Exception as exc:print(k,exc)
