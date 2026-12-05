// Periodic structures: p vertices per level; vertex v at level j is the midpoint of an edge whose other two
// vertices are (lv, u) with lv in {0 (same level), 1 (previous level)}.  Interface R = previous-level vertices referenced.
#pragma once
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <stdlib.h>
#include <stdio.h>
#define PMAX 24
#define KMAX 8
typedef struct { int p; int el[PMAX][2]; int eu[PMAX][2]; } Per; // el = level offset (0/1), eu = vertex
static int per_interface(const Per*P,int*R){ int mask=0; for(int v=0;v<P->p;v++) for(int t=0;t<2;t++) if(P->el[v][t]) mask|=1<<P->eu[v][t]; int k=0; for(int u=0;u<P->p;u++) if(mask>>u&1) R[k++]=u; return k; }
// Transfer matrix M[s][t] (s,t subsets of R as k-bit masks); -1e9 = infeasible
static int per_transfer(const Per*P,int k,const int*R,double*M){
  int p=P->p, N=1<<k; int pos[PMAX]; for(int u=0;u<p;u++) pos[u]=-1; for(int i=0;i<k;i++) pos[R[i]]=i;
  for(int i=0;i<N*N;i++) M[i]=-1e9;
  // per edge: same-level mask (incl. midpoint) and prev-level mask (over R positions)
  uint32_t sm[PMAX], pm[PMAX];
  for(int v=0;v<p;v++){ sm[v]=1u<<v; pm[v]=0; for(int t=0;t<2;t++){ if(P->el[v][t]) pm[v]|=1u<<pos[P->eu[v][t]]; else sm[v]|=1u<<P->eu[v][t]; } }
  static uint32_t forb[PMAX];
  for(uint32_t I=0;I<(1u<<p);I++){
    int nf=0, bad=0;
    for(int v=0;v<p;v++) if((sm[v]&I)==sm[v]){ if(!pm[v]){bad=1;break;} forb[nf++]=pm[v]; }
    if(bad) continue;
    int t=0; for(int i=0;i<k;i++) if(I>>R[i]&1) t|=1<<i;
    int val=__builtin_popcount(I);
    for(int s=0;s<N;s++){ int ok=1; for(int f=0;f<nf;f++) if((forb[f]&s)==forb[f]){ok=0;break;} if(ok && M[s*N+t]<val) M[s*N+t]=val; }
  }
  return N;
}
// Karp max cycle mean
static double karp_mcm(int N,const double*M){
  static double D[(1<<KMAX)+1][1<<KMAX]; double best=-1e18;
  for(int src=0; src<1; src++){}
  // add virtual source connected to all with weight 0: D[0][v]=0
  for(int v=0;v<N;v++) D[0][v]=0;
  for(int kk=1;kk<=N;kk++) for(int v=0;v<N;v++){ double b=-1e18; for(int u=0;u<N;u++){ double w=M[u*N+v]; if(w<-1e8||D[kk-1][u]<-1e17) continue; double c=D[kk-1][u]+w; if(c>b) b=c; } D[kk][v]=b; }
  for(int v=0;v<N;v++){ if(D[N][v]<-1e17) continue; double mn=1e18; for(int kk=0;kk<N;kk++){ if(D[kk][v]<-1e17) continue; double c=(D[N][v]-D[kk][v])/(N-kk); if(c<mn) mn=c; } if(mn<1e17 && mn>best) best=mn; }
  return best;
}
// soft MCM: (1/beta) log spectral radius of exp(beta*(M-shift))
static double soft_mcm(int N,const double*M,double beta){
  double mx=-1e18; for(int i=0;i<N*N;i++) if(M[i]>mx) mx=M[i];
  static double A[(1<<KMAX)*(1<<KMAX)], x[1<<KMAX], y[1<<KMAX];
  for(int i=0;i<N*N;i++) A[i]= M[i]<-1e8?0:exp(beta*(M[i]-mx));
  for(int i=0;i<N;i++) x[i]=1.0/N; double lam=0;
  for(int it=0;it<300;it++){ double s=0; for(int j=0;j<N;j++){ double a=0; for(int i=0;i<N;i++) a+=x[i]*A[i*N+j]; y[j]=a; s+=a; } if(s<=0) return -1e9; for(int j=0;j<N;j++) x[j]=y[j]/s; lam=s; }
  return mx+log(lam)/beta;
}
