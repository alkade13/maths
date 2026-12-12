#include <stdio.h>
#include "gf64.h"
#include "poly.h"
int main(void){ gf_init(); long nmax=0, nsf=0; FILE *o=fopen("g3_maximal.txt","w");
  int cs[3]={1,EXP[1],EXP[2]};
  for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++)for(int a0=0;a0<64;a0++){
    int f[5]={a0,a1,a2,a3,1}; if(!squarefree(f,4)) continue; nsf++;
    int fv[64]; for(int x=0;x<64;x++) fv[x]=peval(f,4,x);
    for(int k=0;k<3;k++){ int c=cs[k], cnt=1; // infinity is a branch point (deg 4)
      for(int x=0;x<64;x++){ int v=M(c,fv[x]); cnt += v==0 ? 1 : (is_cube(v)?3:0); if(cnt+3*(63-x)<113) break; }
      if(cnt==113){ nmax++; fprintf(o,"%d %d %d %d %d\n",c,a3,a2,a1,a0); } } }
  fclose(o); printf("squarefree monic quartics: %ld ; maximal (f,c) pairs: %ld\n",nsf,nmax); return 0; }
