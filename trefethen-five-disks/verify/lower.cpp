#include "iv.h"
I ee(I r){return energy(r,root(4-sq(r)));}
int main(){
 tables();init();
 // grid in rho and s/rho
 double m=1;
 for(int i=64;i<1024;i++)for(int j=0;j<1024;j++){
 I r(i/1024.,(i+1)/1024.),s=r*I(j/2048.,(j+1)/2048.);
 I h=root(1-sq(s)),z=root(3)*.5*h+.5*s;
 I val=2*ee(1)-(2-2*h)+h*(r*z-s)-2*ee(root(1+sq(r)-2*r*s*z));
 m=min(m,(val/r).l);
 }
 printf("V lower coefficient >= %.15f minus 1e-14\n",m);
 assert(m>.15);
}
