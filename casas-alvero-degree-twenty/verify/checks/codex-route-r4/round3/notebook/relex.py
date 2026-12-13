import re
from base import singular
def relex(src):
 for g in re.split('(?m)^(?=[^I\\d]|3\\*)',src):
  if not g:continue
  head,count,*lines=g.strip().splitlines()
  if count=='0': continue
  print(head)
  print(singular('ring R=19,(z,x9,x10,x11,s,a),lp;option(redSB);ideal I=std(ideal('+','.join(l.split('=')[1] for l in lines)+'));vdim(I);I;'))
if __name__=='__main__':relex(open('rr.out').read().split('distinct')[0])
