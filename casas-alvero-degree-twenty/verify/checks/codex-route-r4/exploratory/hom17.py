from orbits import *
def run():
 for seq in patterns(12):
  s=basis(17,12,7,seq).split('));vdim')[0]+',a));vdim(I);if(vdim(I)>0){I;}'
  out=singular(s)
  if out!='0':print(seq,out.replace('\n',' ')[:400])
if __name__=='__main__':run()
