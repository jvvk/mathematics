/* Independent recheck: geng -c n | brute. Counts connected alpha-critical graphs, failures of the strong form
   (some maximum independent set has no disjoint partner) and of the weak form (no two disjoint ones). */
#include <stdio.h>
#include <string.h>
int main(void){char s[256];long tot=0,crit=0,st=0,wk=0;static unsigned char a[4096];
while(fgets(s,256,stdin)){int n=s[0]-63,k=0;unsigned N[12]={0};
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1){N[i]|=1u<<j;N[j]|=1u<<i;}
 unsigned F=(1u<<n)-1;tot++;a[0]=0;
 for(unsigned m=1;m<=F;m++){int v=__builtin_ctz(m);unsigned char x=a[m&(m-1)],y=1+a[m&~(N[v]|1u<<v)];a[m]=x>y?x:y;}
 int al=a[F],ok=1;
 for(int u=0;u<n&&ok;u++)for(int v=u+1;v<n;v++)if(N[u]>>v&1)if(a[F&~(N[u]|N[v])]!=al-1){ok=0;break;}
 if(!ok)continue;crit++;int bad=0,good=0;
 for(unsigned m=1;m<=F;m++)if(__builtin_popcount(m)==al&&a[m]==al){if(a[F&~m]==al)good=1;else bad=1;}
 st+=bad;if(!good){wk++;printf("WEAK FAIL %s",s);}}
printf("graphs %ld critical %ld strong-fail %ld weak-fail %ld\n",tot,crit,st,wk);}
