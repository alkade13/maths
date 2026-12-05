// exact alpha of a 3-uniform hypergraph read from stdin: n m then m lines "a b c" (n<=64)
#include "core.h"
int main(){ int n,m; if(scanf("%d %d",&n,&m)!=2) return 1; HG h; h.n=n; h.m=m; memset(h.ninc,0,sizeof h.ninc);
  for(int e=0;e<m;e++){ int a,b,c; if(scanf("%d %d %d",&a,&b,&c)!=3) return 1; h.em[e]=(1ULL<<a)|(1ULL<<b)|(1ULL<<c); h.inc[a][h.ninc[a]++]=e; h.inc[b][h.ninc[b]++]=e; h.inc[c][h.ninc[c]++]=e; }
  for(int i=0;i<n;i++) h.order[i]=i;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(h.ninc[h.order[j]]>h.ninc[h.order[i]]){int t=h.order[i];h.order[i]=h.order[j];h.order[j]=t;}
  long c; int a=mis_count(&h,&c,0); printf("%d\n",a); return 0; }
