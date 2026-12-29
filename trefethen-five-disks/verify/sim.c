/* Claude's independent simulation of Trefethen's disk process (no code shared with Codex).
   Halved coordinates: centres in the closed unit disk, pairwise distance >= 1. Each new centre is uniform on the
   admissible region (rejection from the unit disk). Stop when no boundary point is free: by convexity every
   exclusion disk contains the origin, so a free interior point pushes radially to a free boundary point.
   Boundary test is exact: centre (r, a) excludes the open arc |phi - a| < arccos(r/2). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[2] = {0x9E3779B97F4A7C15ull, 0xD1B54A32D192ED03ull};
static inline uint64_t nx(void){uint64_t a=s[0],b=s[1],r=a+b;b^=a;s[0]=((a<<55)|(a>>9))^b^(b<<14);s[1]=(b<<36)|(b>>28);return r;}
static inline double U(void){return (nx()>>11)*0x1.0p-53;}
static double cx[8], cy[8]; static int n;
/* Free arcs of the boundary circle (complement of the excluded open arcs), as [lo,hi] with lo in [0,2pi). */
static int free_arcs(double *flo, double *fhi){
  const double TP = 2*M_PI; double lo[8], hi[8]; int k=0;
  for(int i=0;i<n;i++){ double r=hypot(cx[i],cy[i]); double a=atan2(cy[i],cx[i]), w=acos(r/2);
    double l=fmod(a-w+2*TP,TP); lo[k]=l; hi[k]=l+2*w; k++; }
  /* sort by lo */
  for(int i=1;i<k;i++){ double L=lo[i],H=hi[i]; int j=i-1; while(j>=0&&lo[j]>L){lo[j+1]=lo[j];hi[j+1]=hi[j];j--;} lo[j+1]=L; hi[j+1]=H; }
  /* merge on the line [lo0, lo0+2pi): covered set from lo[0]; anything in hi beyond 2pi wraps */
  int m=0; double cur=hi[0];
  for(int i=1;i<k;i++){ if(lo[i]>cur){ flo[m]=cur; fhi[m]=lo[i]; m++; } if(hi[i]>cur) cur=hi[i]; }
  if(cur < lo[0]+TP){ flo[m]=cur; fhi[m]=lo[0]+TP; m++; }
  return m;
}
int main(int argc, char**argv){
  long T = atol(argv[1]); s[0]^=(uint64_t)atol(argv[2])*0x9E3779B97F4A7C15ull; for(int i=0;i<20;i++) nx();
  long cnt[9]={0}; long capped=0;
  for(long t=0;t<T;t++){
    n=0;
    for(;;){
      double flo[8], fhi[8]; int m=0; double tot=0, rmin=1;
      if(n>0){ m=free_arcs(flo,fhi); for(int j=0;j<m;j++) tot+=fhi[j]-flo[j]; if(m==0||tot<=0) break;
        for(int i=0;i<n;i++){ double r=hypot(cx[i],cy[i]); if(r<rmin) rmin=r; } }
      double r0 = (n>0) ? 1-rmin : 0;   /* |x| >= 1 - |c_i| for every placed centre */
      long tries=0; double x,y;
      for(;;){
        double phi, rr;
        if(n==0){ phi=2*M_PI*U(); }
        else { double u=U()*tot; int j=0; while(j<m-1 && u>fhi[j]-flo[j]){u-=fhi[j]-flo[j]; j++;} phi=flo[j]+u; }
        rr = sqrt(r0*r0 + (1-r0*r0)*U());          /* density proportional to r on [r0,1] */
        x=rr*cos(phi); y=rr*sin(phi); int ok=1;
        for(int i=0;i<n;i++){ double dx=x-cx[i],dy=y-cy[i]; if(dx*dx+dy*dy<1.0){ok=0;break;} }
        if(ok) break; if(++tries>200000000L){capped++; goto done;} }
      cx[n]=x; cy[n]=y; n++;
    }
    done: cnt[n]++;
  }
  printf("trials %ld capped %ld\n", T, capped);
  for(int k=1;k<=7;k++) if(cnt[k]) printf("%d disks: %ld  frac %.7f\n", k, cnt[k], (double)cnt[k]/T);
  double p=(double)cnt[5]/T; printf("p5 = %.7f +- %.7f (SE)\n", p, sqrt(p*(1-p)/T));
  return 0;
}
