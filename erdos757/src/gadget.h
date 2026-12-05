// Transfer-matrix evaluation of 2-point-glued chains of a maximal gadget.
// Gadget: maximal (4,5)-structure on n=p+2 vertices; vertices 0,1 = min,max (in-interface).
// Out pair (u,v); orientation o=0: phi(0)=u, phi(1)=v; o=1: phi(0)=v, phi(1)=u.
#pragma once
#include "core.h"
// constrained MIS: forced-in mask fin, forced-out mask fout; returns max |I \ {0,1}| or -1 if infeasible.
static int cm_n, cm_m; static uint64_t cm_em[MAXN]; static int cm_best;
static int cm_inc[MAXN][MAXN], cm_ninc[MAXN]; static int cm_order[MAXN];
static void cm_build(int n,const int*pa,const int*pc){
  cm_n=n; cm_m=0; memset(cm_ninc,0,sizeof cm_ninc);
  for(int i=2;i<n;i++){ if(pa[i]<0) continue; int e=cm_m++; cm_em[e]=(1ULL<<pa[i])|(1ULL<<i)|(1ULL<<pc[i]);
    int t[3]={pa[i],i,pc[i]}; for(int a=0;a<3;a++) cm_inc[t[a]][cm_ninc[t[a]]++]=e; }
  for(int i=0;i<n;i++) cm_order[i]=i;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(cm_ninc[cm_order[j]]>cm_ninc[cm_order[i]]){int t=cm_order[i];cm_order[i]=cm_order[j];cm_order[j]=t;}
}
static uint64_t cm_fout;
static void cm_rec(int pos,uint64_t ch,int c,int rem){
  if(c+rem<=cm_best) return;
  if(pos==cm_n){ cm_best=c; return; }
  int v=cm_order[pos];
  if(cm_fout>>v&1){ cm_rec(pos+1,ch,c,rem); return; }
  if(ch>>v&1){ cm_rec(pos+1,ch,c,rem); return; } // forced-in already counted
  uint64_t nc=ch|(1ULL<<v); int ok=1;
  for(int k=0;k<cm_ninc[v];k++){ uint64_t e=cm_em[cm_inc[v][k]]; if((e&nc)==e){ok=0;break;} }
  if(ok) cm_rec(pos+1,nc,c+(v>=2),rem-1);
  cm_rec(pos+1,ch,c,rem-1);
}
static int cmis(uint64_t fin,uint64_t fout){
  for(int e=0;e<cm_m;e++) if((cm_em[e]&fin)==cm_em[e]) return -1000;
  int c0=0, rem=0; for(int v=2;v<cm_n;v++){ if(fin>>v&1) c0++; else if(!(fout>>v&1)) rem++; }
  cm_fout=fout; cm_best=-1; cm_rec(0,fin,c0,rem); return cm_best;
}
// 4x4 transfer matrix for out pair (u,v): state bits: bit0 = first vertex chosen, bit1 = second.
static void transfer(int u,int v,int M[4][4]){
  for(int s=0;s<4;s++) for(int t=0;t<4;t++){
    uint64_t fin=0,fout=0;
    if(s&1) fin|=1ULL<<0; else fout|=1ULL<<0;
    if(s&2) fin|=1ULL<<1; else fout|=1ULL<<1;
    if(t&1) fin|=1ULL<<u; else fout|=1ULL<<u;
    if(t&2) fin|=1ULL<<v; else fout|=1ULL<<v;
    M[s][t]=cmis(fin,fout);
  }
}
// max cycle mean of 4x4 max-plus matrix (entries <0 => -inf). Returns as double; also numerator/len.
static double mcm4(int M[4][4],int*num,int*len){
  double best=-1e9; int perm[4]; *num=0;*len=1;
  // enumerate simple cycles by starting at min vertex
  for(int L=1;L<=4;L++){
    // all sequences of L distinct states with first = min
    int seq[4];
    for(int code=0; code<256; code++){
      int c=code, okk=1; for(int i=0;i<L;i++){ seq[i]=c&3; c>>=2; }
      if(code>= (1<<(2*L))) break;
      for(int i=0;i<L&&okk;i++) for(int j=i+1;j<L;j++) if(seq[i]==seq[j]) okk=0;
      if(!okk) continue; for(int i=1;i<L;i++) if(seq[i]<seq[0]) okk=0; if(!okk) continue;
      int sum=0; for(int i=0;i<L;i++){ int a=M[seq[i]][seq[(i+1)%L]]; if(a<0){okk=0;break;} sum+=a; }
      if(!okk) continue;
      double mean=(double)sum/L; if(mean>best+1e-12){best=mean;*num=sum;*len=L;}
    }
  }
  (void)perm; return best;
}
// orientation 1 swaps out bits before feeding back
static void orient(int M[4][4],int o,int R[4][4]){
  for(int s=0;s<4;s++) for(int t=0;t<4;t++){ int tt = o? (((t&1)<<1)|((t>>1)&1)) : t; R[s][tt]=M[s][t]; }
}
