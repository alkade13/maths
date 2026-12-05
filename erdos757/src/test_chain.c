#include "chain.h"
int main(){
  int vals[11]={0,269,49,75,83,98,101,117,119,121,159};
  int n=11, pa[11],pc[11];
  for(int i=2;i<n;i++){ pa[i]=pc[i]=-1; for(int a=0;a<n;a++) for(int c=a+1;c<n;c++) if(vals[a]+vals[c]==2*vals[i]){pa[i]=a;pc[i]=c;} }
  fv[0]=0; fv[1]=1; u64 x[MAXN]; valid_struct(n,pa,pc,x);
  for(int o=0;o<2;o++) for(int K=2;K<=12;K+=2){ int m; int ok=chain_valid(n,x,6,8,o,K,&m); printf("o=%d K=%d valid=%d m=%d\n",o,K,ok,m); }
}
