#pragma once
#include "gadget.h"
typedef struct { u64 s; int i,j; } SP;
static int cmpsp(const void*a,const void*b){ u64 x=((const SP*)a)->s, y=((const SP*)b)->s; return x<y?-1:x>y; }
// generic (4,5) check mod p of N values. returns 1 if (4,5) certified; *m_out = #3-APs
#define MAXV 400
static int check45_mod(int N,const u64*v,int*m_out){
  static u64 t[MAXV]; memcpy(t,v,sizeof(u64)*N); qsort(t,N,sizeof(u64),cmpu64);
  for(int i=1;i<N;i++) if(t[i]==t[i-1]) return 0;
  static SP s[MAXV*MAXV/2]; int k=0;
  for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ s[k].s=madd(v[i],v[j]); s[k].i=i; s[k].j=j; k++; }
  qsort(s,k,sizeof(SP),cmpsp);
  for(int i=1;i<k;i++) if(s[i].s==s[i-1].s) return 0;
  // APs
  static int ea[MAXV],eb[MAXV],ec[MAXV]; int m=0;
  for(int b=0;b<N;b++){ SP key; key.s=madd(v[b],v[b]); SP*f=bsearch(&key,s,k,sizeof(SP),cmpsp); if(f){ ea[m]=f->i; eb[m]=b; ec[m]=f->j; m++; } }
  // linearity: pairs of vertices in at most one AP; use hash via sorting pair codes
  static long codes[3*MAXV]; int nc=0;
  for(int e=0;e<m;e++){ int tt[3]={ea[e],eb[e],ec[e]}; for(int a=0;a<3;a++) for(int b=a+1;b<3;b++){ int x=tt[a],y=tt[b]; if(x>y){int w=x;x=y;y=w;} codes[nc++]=(long)x*MAXV+y; } }
  for(int i=0;i<nc;i++) for(int j=i+1;j<nc;j++) if(codes[i]==codes[j]) return 0;
  if(m_out) *m_out=m; return 1;
}
// build K levels of the chain; returns number of distinct points, fills pts
static int build_chain(int n,const u64*x,int u,int vv,int o,int K,u64*pts){
  // affine map phi(t)=A+B t
  u64 A,B; if(!o){ A=x[u]; B=msub(x[vv],x[u]); } else { A=x[vv]; B=msub(x[u],x[vv]); }
  static u64 cur[MAXN]; memcpy(cur,x,sizeof(u64)*n); int N=0;
  for(int i=0;i<n;i++) pts[N++]=cur[i];
  for(int j=1;j<K;j++){
    for(int i=0;i<n;i++) cur[i]=madd(A,mmul(B,cur[i]));
    for(int i=2;i<n;i++) pts[N++]=cur[i]; // vertices 0,1 of new level coincide with u,v of previous
  }
  return N;
}
static int chain_valid(int n,const u64*x,int u,int vv,int o,int K,int*m_out){
  static u64 pts[MAXV]; int N=build_chain(n,x,u,vv,o,K,pts); return check45_mod(N,pts,m_out);
}
