// Core routines for Erdos #757 search: maximal (4,5)-sets as harmonic midpoint structures.
// Vertices 0,1 are the non-midpoints (values 0 and 1). Vertex i>=2 is the midpoint of (pa[i], pc[i]).
// Validity is checked modulo the Mersenne prime 2^61-1; a mod-p pass is a rigorous certificate
// (nonzero determinant mod p => rational solution reduces to the mod-p one, so any rational
// coincidence would show up mod p).
#pragma once
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
#define MAXN 40
static const u64 P = (1ULL<<61)-1;
static inline u64 mmul(u64 a,u64 b){u128 z=(u128)a*b; u64 lo=(u64)(z&P), hi=(u64)(z>>61); u64 r=lo+hi; if(r>=P) r-=P; return r;}
static inline u64 madd(u64 a,u64 b){u64 r=a+b; if(r>=P) r-=P; return r;}
static inline u64 msub(u64 a,u64 b){return a>=b? a-b : a+P-b;}
static u64 mpow(u64 a,u64 e){u64 r=1; while(e){ if(e&1) r=mmul(r,a); a=mmul(a,a); e>>=1;} return r;}
static inline u64 minv(u64 a){return mpow(a,P-2);}

// solve: returns 0 if singular. x[0]=0, x[1]=1.
static u64 fv[MAXN]; // values of free vertices (fv[0]=0, fv[1]=1)
static int solve_mod(int n, const int*pa, const int*pc, u64*x){
  static int id[MAXN], who[MAXN]; int m=0;
  for(int i=0;i<n;i++){ if(i>=2 && pa[i]>=0){ id[i]=m; who[m]=i; m++; } else id[i]=-1; }
  static u64 A[MAXN][MAXN+1];
  for(int r=0;r<m;r++){ for(int c=0;c<=m;c++) A[r][c]=0; }
  for(int r=0;r<m;r++){ int i=who[r]; A[r][r]=madd(A[r][r],2);
    int nb[2]={pa[i],pc[i]};
    for(int t=0;t<2;t++){ int v=nb[t]; if(id[v]>=0) A[r][id[v]]=msub(A[r][id[v]],1); else A[r][m]=madd(A[r][m],fv[v]); }
  }
  for(int c=0;c<m;c++){ int piv=-1; for(int r=c;r<m;r++) if(A[r][c]){piv=r;break;} if(piv<0) return 0;
    if(piv!=c) for(int k=0;k<=m;k++){u64 t=A[c][k];A[c][k]=A[piv][k];A[piv][k]=t;}
    u64 iv=minv(A[c][c]); for(int k=c;k<=m;k++) A[c][k]=mmul(A[c][k],iv);
    for(int r=0;r<m;r++) if(r!=c && A[r][c]){ u64 f=A[r][c]; for(int k=c;k<=m;k++) A[r][k]=msub(A[r][k],mmul(f,A[c][k])); }
  }
  for(int i=0;i<n;i++) x[i]= id[i]>=0 ? A[id[i]][m] : fv[i];
  return 1;
}
static int cmpu64(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b; return x<y?-1:x>y;}
// full validity check of the assigned structure
static int valid_struct(int n, const int*pa, const int*pc, u64*x){
  for(int i=2;i<n;i++){ if(pa[i]<0) continue; if(pa[i]==i||pc[i]==i||pa[i]==pc[i]) return 0; }
  // linearity of assigned triples
  static unsigned char cnt[MAXN][MAXN]; memset(cnt,0,sizeof cnt);
  for(int i=2;i<n;i++){ if(pa[i]<0) continue; int t[3]={pa[i],i,pc[i]};
    for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){int u=t[a],v=t[b]; if(u>v){int w=u;u=v;v=w;} if(cnt[u][v]++) return 0;} }
  if(!solve_mod(n,pa,pc,x)) return 0;
  static u64 s[MAXN*MAXN]; int k=0;
  for(int i=0;i<n;i++) s[k++]=x[i];
  qsort(s,k,sizeof(u64),cmpu64); for(int i=1;i<k;i++) if(s[i]==s[i-1]) return 0;
  k=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) s[k++]=madd(x[i],x[j]);
  qsort(s,k,sizeof(u64),cmpu64); for(int i=1;i<k;i++) if(s[i]==s[i-1]) return 0;
  // free vertices must not be midpoints: 2x_b not a pair sum
  for(int b=0;b<n;b++){ if(b>=2 && pa[b]>=0) continue; u64 d=madd(x[b],x[b]); if(bsearch(&d,s,k,sizeof(u64),cmpu64)) return 0; }
  return 1;
}

// ---- maximum independent set + count of maximum independent sets (3-uniform) ----
typedef struct { int n,m; uint64_t em[MAXN*2]; int inc[MAXN][MAXN]; int ninc[MAXN]; int order[MAXN]; } HG;
static void hg_build(HG*h,int n,const int*pa,const int*pc){
  h->n=n; h->m=0; memset(h->ninc,0,sizeof h->ninc);
  for(int i=2;i<n;i++){ if(pa[i]<0) continue; int e=h->m++; h->em[e]=(1ULL<<pa[i])|(1ULL<<i)|(1ULL<<pc[i]);
    int t[3]={pa[i],i,pc[i]}; for(int a=0;a<3;a++){int v=t[a]; h->inc[v][h->ninc[v]++]=e;} }
  // order: high degree first
  for(int i=0;i<n;i++) h->order[i]=i;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(h->ninc[h->order[j]]>h->ninc[h->order[i]]){int t=h->order[i];h->order[i]=h->order[j];h->order[j]=t;}
}
static int g_best; static long g_cnt; static long g_nodes; static long g_cap;
static void mis_rec(const HG*h,int pos,uint64_t chosen,int c){
  g_nodes++;
  int rem=h->n-pos;
  if(c+rem<g_best) return;
  if(pos==h->n){ if(c>g_best){g_best=c; g_cnt=1;} else if(c==g_best) g_cnt++; return; }
  int v=h->order[pos]; uint64_t nc=chosen|(1ULL<<v); int ok=1;
  for(int k=0;k<h->ninc[v];k++){ uint64_t e=h->em[h->inc[v][k]]; if((e&nc)==e){ok=0;break;} }
  if(ok) mis_rec(h,pos+1,nc,c+1);
  mis_rec(h,pos+1,chosen,c);
}
// returns alpha, sets *count = number of maximum independent sets
static int mis_count(const HG*h,long*count,int lower){
  g_best=lower; g_cnt=0; g_nodes=0; mis_rec(h,0,0,0); *count=g_cnt; return g_best;
}
