// ABSTRACT periodic SA: minimize MCM/p over periodic linear 3-graphs (p per level, edges spanning 2 levels),
// hereditarily sparse (checked on an L-level truncation via Hall), interface size 2<=k<=kmax.
// usage: sa_perabs p kmax seed iters T0 T1 restarts [L]
#include "periodic.h"
typedef uint64_t u64; static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
#define VMAX 200
static int nv, ne, EV[VMAX][3];
static int match_v[VMAX], seen[VMAX], ecnt; static int ev[3*VMAX][3];
static int aug(int e){ for(int k=0;k<3;k++){int v=ev[e][k]; if(seen[v]) continue; seen[v]=1; if(match_v[v]<0||aug(match_v[v])){match_v[v]=e; return 1;}} return 0; }
static int sparse_ok(){ // e(S)<=|S|-2 for all S: for each edge e0, triple it and find SDR
  for(int e0=0;e0<ne;e0++){ ecnt=0; for(int e=0;e<ne;e++){ int rep=(e==e0)?3:1; for(int r=0;r<rep;r++){ memcpy(ev[ecnt],EV[e],sizeof(int)*3); ecnt++; } }
    for(int v=0;v<nv;v++) match_v[v]=-1; for(int e=0;e<ecnt;e++){ memset(seen,0,sizeof(int)*nv); if(!aug(e)) return 0; } }
  return 1; }
static int linear_ok(){ static unsigned char c[VMAX][VMAX]; for(int i=0;i<nv;i++) memset(c[i],0,nv);
  for(int e=0;e<ne;e++) for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){int u=EV[e][a],v=EV[e][b]; if(u==v) return 0; if(u>v){int t=u;u=v;v=t;} if(c[u][v]++) return 0;} return 1; }
static void build_trunc(const Per*P,int L){ // vertex id: level j in [-1..L-1] -> (j+1)*p+u
  int p=P->p; nv=(L+1)*p; ne=0;
  for(int j=0;j<L;j++) for(int v=0;v<p;v++){ EV[ne][0]=(j+1)*p+v; for(int t=0;t<2;t++) EV[ne][1+t]=(j+1-P->el[v][t])*p+P->eu[v][t]; ne++; }
}
static int p,kmax,Lc=5,forbid_ag=1;
// detect AG(2,3)-2: center c with edges {c,a_i,b_i} (i=1..3) and two disjoint edges each meeting every {a_i,b_i} once
static int has_ag(){
  static int inc[VMAX][16]; static int ninc[VMAX]; for(int v=0;v<nv;v++) ninc[v]=0;
  for(int e=0;e<ne;e++) for(int k=0;k<3;k++){ int v=EV[e][k]; if(ninc[v]<16) inc[v][ninc[v]++]=e; }
  for(int c=0;c<nv;c++){ int d=ninc[c]; if(d<3) continue;
    for(int x=0;x<d;x++) for(int y=x+1;y<d;y++) for(int z=y+1;z<d;z++){
      int es[3]={inc[c][x],inc[c][y],inc[c][z]}; int pr[3][2];
      for(int i=0;i<3;i++){ int q=0; for(int k=0;k<3;k++) if(EV[es[i]][k]!=c) pr[i][q++]=EV[es[i]][k]; }
      // candidate transversal edges: through a vertex of pr[0]
      int cand[64], nc=0;
      for(int a=0;a<2;a++){ int v=pr[0][a]; for(int t=0;t<ninc[v];t++){ int f=inc[v][t]; int ok=1;
          for(int k=0;k<3&&ok;k++) if(EV[f][k]==c) ok=0;
          for(int i=0;i<3&&ok;i++){ int h=0; for(int k=0;k<3;k++) if(EV[f][k]==pr[i][0]||EV[f][k]==pr[i][1]) h++; if(h!=1) ok=0; }
          if(ok && nc<64) cand[nc++]=f; } }
      for(int i=0;i<nc;i++) for(int j=i+1;j<nc;j++){ int dis=1; for(int a=0;a<3;a++) for(int b=0;b<3;b++) if(EV[cand[i]][a]==EV[cand[j]][b]) dis=0; if(dis) return 1; }
    } }
  return 0; }
static int valid(const Per*P){
  for(int v=0;v<p;v++){ for(int t=0;t<2;t++) if(!P->el[v][t] && P->eu[v][t]==v) return 0; if(P->el[v][0]==P->el[v][1] && P->eu[v][0]==P->eu[v][1]) return 0; }
  int R[PMAX]; int k=per_interface(P,R); if(k<2||k>kmax) return 0;
  build_trunc(P,Lc); if(!linear_ok()) return 0; if(forbid_ag && has_ag()) return 0; if(!sparse_ok()) return 0; return 1;
}
static double Mbuf[(1<<KMAX)*(1<<KMAX)];
static double energy(const Per*P,double*hard,int*kk){ int R[PMAX]; int k=per_interface(P,R); *kk=k; int N=per_transfer(P,k,R,Mbuf); *hard=karp_mcm(N,Mbuf); return soft_mcm(N,Mbuf,6.0)/p; }
int main(){ p=11; kmax=4; Per P; P.p=11;
 const char*st="0:^5,.9 1:.5,.4 2:.6,.0 3:.0,^1 4:.8,.3 5:.7,.8 6:.9,.8 7:.10,.6 8:.10,.0 9:.2,.7 10:.2,.3";
 const char*c=st; for(int v=0;v<11;v++){ int vv; int n; sscanf(c,"%d:%n",&vv,&n); c+=n; for(int t=0;t<2;t++){ P.el[vv][t]=(*c=='^'); c++; sscanf(c,"%d%n",&P.eu[vv][t],&n); c+=n; if(*c==',') c++; } while(*c==' ') c++; }
 build_trunc(&P,5); printf("linear=%d has_ag=%d sparse=%d valid=%d\n",linear_ok(),has_ag(),sparse_ok(),valid(&P));
 forbid_ag=0; printf("valid without ag-forbid=%d\n",valid(&P)); }
