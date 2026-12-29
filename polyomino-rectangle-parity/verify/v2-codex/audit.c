/* Audit a tiling with integer labels 1..N. Uses ../parity.c for
   an independent count of the inventory. cc -O3 audit.c -o audit */
#define main count_main
#include "../parity.c"
#undef main
#include <unistd.h>

static void require(int cond, const char *msg) {
  if (!cond) {fprintf(stderr, "FAIL %s\n",msg); exit(1);}
}
struct tile {int x[MAXN], y[MAXN], size;};
struct shape {int cells[MAXN];};
static int compare(const void *aa,const void *bb) {
  const struct shape *a=aa,*b=bb;
  return memcmp(a->cells,b->cells,sizeof(int)*n);
}
int main(int argc,char **argv){
  alarm(300);
  require(argc==5,"need file n width height");
  n=atoi(argv[2]); int w=atoi(argv[3]),h=atoi(argv[4]);
  require(n>=1 && n<=15 && w>0 && w<10000 && h>0 && h<=4000000 && (long long)w*h<=50000000,"bad dimensions");
  require(w*h%n==0,"area");
  int total=w*h/n;
  FILE *f=fopen(argv[1],"r");
  require(f!=NULL,"file");
  struct tile *tiles=calloc(total,sizeof *tiles);
  struct shape *shapes=calloc(total,sizeof *shapes);
  require(tiles && shapes,"memory");
  for(int y=0;y<h;y++){
    for(int x=0;x<w;x++){
      int t=0;
      require(fscanf(f,"%d",&t)==1 && t>=1 && t<=total,"label");
      struct tile *p=&tiles[t-1];int i=p->size++;
      require(i<n,"oversize");
      p->x[i]=x;p->y[i]=y;
    }
  }
  char ch;require(fscanf(f," %c",&ch)==EOF && feof(f),"trailing content");
  fclose(f);
  for(int t=0;t<total;t++){
    struct tile *p=&tiles[t];
    require(p->size==n,"size");
    unsigned reached=1;
    for(int k=0;k<n;k++)
      for(int i=0;i<n;i++) if(reached>>i&1)
        for(int j=0;j<n;j++)
          if(abs(p->x[i]-p->x[j])+abs(p->y[i]-p->y[j])==1)
            reached|=1u<<j;
    require(reached==(1u<<n)-1,"disconnected");
    for(int op=0;op<8;op++){
      for(int i=0;i<n;i++){
        cx[i]=(op&1?-1:1)*(op&4?p->y[i]:p->x[i]);
        cy[i]=(op&2?-1:1)*(op&4?p->x[i]:p->y[i]);
      }
      if(!op) require(hole_free(),"hole");
      struct shape tmp={{0}};canon(cx,cy,tmp.cells);
      if(!op || compare(&tmp,&shapes[t])<0) shapes[t]=tmp;
    }
  }
  qsort(shapes,total,sizeof *shapes,compare);
  for(int t=1;t<total;t++)require(compare(&shapes[t-1],&shapes[t])!=0,"duplicate");
  printf("%d by %d board has %d distinct valid pieces\n",w,h,total);
  char *args[]={argv[0],argv[2],NULL};
  require(count_main(2,args)==0 && s_hf==8ull*total,"inventory count");
  puts("PASS");
  return 0;
}

