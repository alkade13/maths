#include <stdint.h>
static int EXP[256], LOG[64]; static uint8_t MUL[64][64], INV[64];
static void gf_init(void){ int x=1; for(int i=0;i<63;i++){EXP[i]=x;LOG[x]=i;x<<=1;if(x&64)x^=0x43;}
  for(int i=63;i<256;i++)EXP[i]=EXP[i-63];
  for(int a=0;a<64;a++)for(int b=0;b<64;b++)MUL[a][b]=(a&&b)?EXP[LOG[a]+LOG[b]]:0;
  INV[0]=0; for(int a=1;a<64;a++)INV[a]=EXP[(63-LOG[a])%63]; }
#define M(a,b) MUL[a][b]
static inline int PW(int a,int n){ if(!n) return 1; if(!a) return 0; return EXP[(LOG[a]*n)%63]; }
static inline int is_cube(int a){ return a && LOG[a]%3==0; }
