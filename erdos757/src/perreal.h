// Realizability of periodic structures: iterate level by level with generic interface values (mod p).
#pragma once
#include "chain.h"
#include "periodic.h"
// Build K-level truncation values (mod P). Level -1: k interface vertices with values w0 (random).
// Returns number of points N (k + K*p), or 0 if (2I-A0) singular.
static int per_build(const Per*Pp,int K,u64*w0,u64*pts,int*R,int*kout){
  int p=Pp->p; int k=per_interface(Pp,R); *kout=k;
  static u64 A[PMAX][2*PMAX];
  for(int i=0;i<p;i++){ for(int j=0;j<2*p;j++) A[i][j]=0; A[i][i]=2; A[i][p+i]=1; }
  for(int v=0;v<p;v++) for(int t=0;t<2;t++) if(!Pp->el[v][t]) A[v][Pp->eu[v][t]]=msub(A[v][Pp->eu[v][t]],1);
  // invert (2I-A0)
  for(int c=0;c<p;c++){ int piv=-1; for(int r=c;r<p;r++) if(A[r][c]){piv=r;break;} if(piv<0) return 0;
    if(piv!=c) for(int j=0;j<2*p;j++){u64 t=A[c][j];A[c][j]=A[piv][j];A[piv][j]=t;}
    u64 iv=minv(A[c][c]); for(int j=0;j<2*p;j++) A[c][j]=mmul(A[c][j],iv);
    for(int r=0;r<p;r++) if(r!=c&&A[r][c]){ u64 f=A[r][c]; for(int j=0;j<2*p;j++) A[r][j]=msub(A[r][j],mmul(f,A[c][j])); } }
  int pos[PMAX]; for(int u=0;u<p;u++) pos[u]=-1; for(int i=0;i<k;i++) pos[R[i]]=i;
  int N=0; u64 prevI[PMAX]; for(int i=0;i<k;i++){ prevI[i]=w0[i]; pts[N++]=w0[i]; }
  u64 rhs[PMAX], y[PMAX];
  for(int j=0;j<K;j++){
    for(int v=0;v<p;v++){ rhs[v]=0; for(int t=0;t<2;t++) if(Pp->el[v][t]) rhs[v]=madd(rhs[v],prevI[pos[Pp->eu[v][t]]]); }
    for(int v=0;v<p;v++){ u64 s=0; for(int u=0;u<p;u++) s=madd(s,mmul(A[v][p+u],rhs[u])); y[v]=s; pts[N++]=s; }
    for(int i=0;i<k;i++) prevI[i]=y[R[i]];
  }
  return N;
}
static int per_realizable(const Per*Pp,int K,int trials,u64(*rnd)(void),int*mout){
  static u64 pts[MAXV]; int R[PMAX],k; u64 w0[PMAX];
  for(int tr=0;tr<trials;tr++){
    k=per_interface(Pp,R); for(int i=0;i<k;i++) w0[i]=rnd()%P;
    int N=per_build(Pp,K,w0,pts,R,&k); if(!N) return 0;
    if(check45_mod(N,pts,mout)) return 1;
  }
  return 0;
}
