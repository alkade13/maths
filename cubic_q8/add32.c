// q = 32: y^3 = c * L_W(x), L_W = prod_{w in W}(x - w), W a 4-dim F_2-subspace of F_1024 containing 1.
// Maximal over F_1024 iff #points = 1024 + 1 + 2*15*32 = 1985. Every scaling class of W meets this family.
#include <stdio.h>
#include <stdint.h>
static int EXP[4096], LOG[1024];
static inline int mul(int a,int b){ return (a&&b)?EXP[LOG[a]+LOG[b]]:0; }
static long nW=0, nmax=0; static FILE *out;
static void test(const int *bas){ // bas[0..3] basis of W
  int W[16]; for(int m=0;m<16;m++){int v=0;for(int i=0;i<4;i++) if(m>>i&1) v^=bas[i]; W[m]=v;}
  int Lb[10]; for(int i=0;i<10;i++){ int v=1; for(int m=0;m<16;m++) v=mul(v,(1<<i)^W[m]); Lb[i]=v; } // L_W additive
  int cnt[3]={0,0,0}, z=0, L=0;
  for(int x=0;x<1024;x++){ if(x){ int i=__builtin_ctz(x); L^=Lb[i]; } // Gray-code walk: g = x ^ (x>>1)
    if(!L) z++; else cnt[LOG[L]%3]++; }
  nW++;
  for(int t=0;t<3;t++){ int N = 1 + z + 3*cnt[(3-t)%3]; if(N==1985){ nmax++; fprintf(out,"%d %d %d %d t=%d\n",bas[0],bas[1],bas[2],bas[3],t);} } }
int main(void){ int x=1; for(int i=0;i<1023;i++){EXP[i]=x;LOG[x]=i;x<<=1;if(x&1024)x^=0x409;} for(int i=1023;i<4096;i++)EXP[i]=EXP[i-1023];
  out=fopen("add32_max.txt","w");
  // 3-dim subspaces U of F_2^9 (bits 1..9) in RREF; W = <1> + U
  for(int p1=9;p1>=1;p1--)for(int p2=p1-1;p2>=1;p2--)for(int p3=p2-1;p3>=1;p3--){
    // free positions for row k: bits below p_k (1..p_k-1) excluding later pivots
    int fr[3][9], nf[3]={0,0,0}, piv[3]={p1,p2,p3};
    for(int k=0;k<3;k++) for(int b=piv[k]-1;b>=1;b--) if(b!=p2&&b!=p3) fr[k][nf[k]++]=b;
    for(long m0=0;m0<(1L<<nf[0]);m0++)for(long m1=0;m1<(1L<<nf[1]);m1++)for(long m2=0;m2<(1L<<nf[2]);m2++){
      long mm[3]={m0,m1,m2}; int bas[4]; bas[0]=1;
      for(int k=0;k<3;k++){ int v=1<<piv[k]; for(int j=0;j<nf[k];j++) if(mm[k]>>j&1) v|=1<<fr[k][j]; bas[k+1]=v; }
      test(bas); } }
  fclose(out); printf("subspaces W containing 1: %ld ; maximal (W,c): %ld\n", nW, nmax); return 0; }
