#include "gadget.h"
int main(){
  // O = {0,49,75,83,98,101,117,119,121,159,269}; index: 0->0, 269->1, then 49,75,83,98,101,117,119,121,159 -> 2..10
  int vals[11]={0,269,49,75,83,98,101,117,119,121,159};
  int n=11, pa[11],pc[11];
  for(int i=2;i<n;i++){ pa[i]=pc[i]=-1;
    for(int a=0;a<n;a++) for(int c=a+1;c<n;c++) if(vals[a]+vals[c]==2*vals[i]){pa[i]=a;pc[i]=c;} }
  fv[0]=0; fv[1]=1; u64 x[MAXN]; printf("valid=%d\n",valid_struct(n,pa,pc,x));
  cm_build(n,pa,pc);
  int u=6,v=8; // 101, 119
  int M[4][4]; transfer(u,v,M);
  for(int s=0;s<4;s++){ for(int t=0;t<4;t++) printf("%d ",M[s][t]); printf("\n"); }
  for(int o=0;o<2;o++){ int R[4][4]; orient(M,o,R); int num,len; double mc=mcm4(R,&num,&len); printf("o=%d mcm=%g (%d/%d) ratio=%g\n",o,mc,num,len,mc/9); }
}
