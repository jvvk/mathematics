from explore import *
for t,both in [(25,True),(24,True),(22,True),(21,True),(19,True),(16,True),(12,True),(27,False),(26,False),(25,False)]:
 us=np.unique(np.r_[0,t,180,t+180,t+np.arange(72,100,.5),t+180+np.arange(1,56,2)])
 print(t,both)
 lp(t,t,180,t,180,us.tolist(),both,True)
