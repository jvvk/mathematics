// Auxiliary numerical checks. Not used to prove any quadrature error.
#include "iv.h"
#include <random>
int main(){
 tables();init();
 mpfr_t t,z;
 mpfr_inits2(180,t,z,(mpfr_ptr)0);
 int checks=0;
 auto hit=[&](I a){
   assert(a.l<=mpfr_get_d(z,MPFR_RNDD)&&a.h>=mpfr_get_d(z,MPFR_RNDU));++checks;
 };
 mpfr_const_pi(z,MPFR_RNDN);hit(PI);
 std::mt19937_64 gen(90196);
 for(int i=0;i<30000;i++){
   double u=(gen()>>11)*0x1p-53;
   double x=i<512?i/128.:(i%2?u*4:ldexp(1+u,(i%900)-400));
   mpfr_set_d(t,x,MPFR_RNDN);mpfr_atan(z,t,MPFR_RNDN);hit(atanI(x));
   x=(u-.5)*3.142;
   mpfr_set_d(t,x,MPFR_RNDN);mpfr_sin(z,t,MPFR_RNDN);hit(sinI(x));
   mpfr_cos(z,t,MPFR_RNDN);hit(cosI(x));
   x=(i%2?2*u:2-ldexp(u,-(i%55)));
   mpfr_set_d(t,x/2,MPFR_RNDN);mpfr_asin(z,t,MPFR_RNDN);
   mpfr_sqr(t,t,MPFR_RNDN);mpfr_ui_sub(t,1,t,MPFR_RNDN);mpfr_sqrt(t,t,MPFR_RNDN);
   mpfr_mul_d(t,t,x/2,MPFR_RNDN);mpfr_add(z,z,t,MPFR_RNDN);
   hit(energy(x,root(4-sq(I(x)))));
 }
 printf("%d comparisons with 180-bit MPFR passed\n",checks);
 mpfr_clears(t,z,(mpfr_ptr)0);
}
