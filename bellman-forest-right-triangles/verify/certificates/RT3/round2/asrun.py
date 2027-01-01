from asym import *
assert __debug__
for i in range(521,564):
 print(i,run(i*S//1000,(i+1)*S//1000),flush=True)
