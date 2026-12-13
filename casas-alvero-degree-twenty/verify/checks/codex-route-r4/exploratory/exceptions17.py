from orbits import *
for seq in reversed(list(patterns(12))):
 if str(seq)+' 0\n' in open('parts17.out').read():continue
 s=basis(17,12,7,seq).split('));vdim')[0]+',subst(diff(z*H,z),z,x11)));vdim(I);I;'
 print(seq,singular(s).replace('\n',' '))
