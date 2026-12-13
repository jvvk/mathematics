from rur import *
s=basis(19,11,7,[8,9,10])
print(singular(s+'ring S=19,(z,a,x10,x9,x8),lp;ideal B=fglm(R,I);int i;for(i=1;i<=size(B);i++){lead(B[i]);size(B[i]);}B[1];',120)[:300])
