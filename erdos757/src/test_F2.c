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
static const int NPAT=9;
static const int PATN[]={7,8,9,9,10,10,10,10,10};
static const int PATM[]={5,6,7,6,8,8,8,8,7};
static const int PATE[][8][3]={{{0,1,4},{0,2,5},{1,3,5},{0,3,6},{2,4,6}},{{0,1,6},{2,3,6},{4,5,6},{0,2,7},{1,4,7},{3,5,7}},{{0,1,6},{2,3,6},{0,2,7},{1,4,7},{0,5,8},{1,2,8},{6,7,8}},{{0,1,6},{2,3,6},{0,4,7},{2,5,7},{1,5,8},{3,4,8}},{{0,1,8},{2,3,8},{4,5,8},{6,7,8},{0,2,9},{1,3,9},{4,6,9},{5,7,9}},{{0,1,7},{2,3,7},{0,2,8},{1,3,8},{4,7,8},{0,3,9},{1,5,9},{6,7,9}},{{0,1,6},{0,2,7},{1,3,7},{0,3,8},{2,4,8},{5,6,8},{2,6,9},{4,5,9}},{{0,1,6},{0,2,7},{1,3,7},{0,4,8},{2,3,8},{5,6,8},{2,6,9},{4,5,9}},{{0,1,6},{0,2,7},{1,3,7},{0,4,8},{2,5,8},{3,5,9},{4,6,9}}};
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

static int pmap[16], hused[VMAX]; static int pinc_n[VMAX]; static int pinc[VMAX][24];
static int pat_rec(int pi,int k){
  if(k==PATM[pi]) return 1;
  const int*pe=PATE[pi][k];
  // candidate host edges: if some pattern vertex already mapped, use its incidences
  int anchor=-1; for(int t=0;t<3;t++) if(pmap[pe[t]]>=0){ anchor=pmap[pe[t]]; break; }
  int lo=0, hi=(anchor>=0)? pinc_n[anchor] : ne;
  for(int q=lo;q<hi;q++){ int he = (anchor>=0)? pinc[anchor][q] : q; const int*H=EV[he];
    static const int perm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    for(int s=0;s<6;s++){ int ok=1, newly[3], nn=0;
      for(int t=0;t<3&&ok;t++){ int pv=pe[t], hv=H[perm[s][t]];
        if(pmap[pv]>=0){ if(pmap[pv]!=hv) ok=0; }
        else { if(hused[hv]) ok=0; else { pmap[pv]=hv; hused[hv]=1; newly[nn++]=pv; } } }
      if(ok && pat_rec(pi,k+1)) { for(int t=0;t<nn;t++){ hused[pmap[newly[t]]]=0; pmap[newly[t]]=-1; } return 1; }
      for(int t=0;t<nn;t++){ hused[pmap[newly[t]]]=0; pmap[newly[t]]=-1; }
    } }
  return 0; }
static int has_forbidden(){
  for(int v=0;v<nv;v++){ pinc_n[v]=0; hused[v]=0; }
  for(int e=0;e<ne;e++) for(int t=0;t<3;t++){ int v=EV[e][t]; if(pinc_n[v]<24) pinc[v][pinc_n[v]++]=e; }
  for(int pi=0;pi<NPAT;pi++){ for(int i=0;i<16;i++) pmap[i]=-1; if(pat_rec(pi,0)) return 1; }
  return 0; }
static int valid(const Per*P){
  for(int v=0;v<p;v++){ for(int t=0;t<2;t++) if(!P->el[v][t] && P->eu[v][t]==v) return 0; if(P->el[v][0]==P->el[v][1] && P->eu[v][0]==P->eu[v][1]) return 0; }
  int R[PMAX]; int k=per_interface(P,R); if(k<2||k>kmax) return 0;
  build_trunc(P,Lc); if(!linear_ok()) return 0; if(forbid_ag && has_forbidden()) return 0; if(!sparse_ok()) return 0; return 1;
}
static double Mbuf[(1<<KMAX)*(1<<KMAX)];
static double energy(const Per*P,double*hard,int*kk){ int R[PMAX]; int k=per_interface(P,R); *kk=k; int N=per_transfer(P,k,R,Mbuf); *hard=karp_mcm(N,Mbuf); return soft_mcm(N,Mbuf,6.0)/p; }
int main(){ p=11; kmax=4; Per P; P.p=11;
 const char*st="0:^5,.9 1:.5,.4 2:.6,.0 3:.0,^1 4:.8,.3 5:.7,.8 6:.9,.8 7:.10,.6 8:.10,.0 9:.2,.7 10:.2,.3";
 const char*c=st; for(int v=0;v<11;v++){ int vv; int n; sscanf(c,"%d:%n",&vv,&n); c+=n; for(int t=0;t<2;t++){ P.el[vv][t]=(*c=='^'); c++; sscanf(c,"%d%n",&P.eu[vv][t],&n); c+=n; if(*c==',') c++; } while(*c==' ') c++; }
 build_trunc(&P,5); printf("has_forbidden=%d valid=%d\n",has_forbidden(),valid(&P));
 Per Q; Q.p=9; p=9; const char*o="0:^4,.3 1:.0,.4 2:.0,.5 3:.1,.7 4:.2,.6 5:.1,.8 6:.5,.7 7:.2,.8 8:.0,^6"; c=o;
 for(int v=0;v<9;v++){ int vv; int n; sscanf(c,"%d:%n",&vv,&n); c+=n; for(int t=0;t<2;t++){ Q.el[vv][t]=(*c=='^'); c++; sscanf(c,"%d%n",&Q.eu[vv][t],&n); c+=n; if(*c==',') c++; } while(*c==' ') c++; }
 #include <time.h>
 { clock_t t0=clock(); int r=0; for(int i=0;i<200;i++){ build_trunc(&Q,5); r+=has_forbidden(); } printf("has_forbidden: %.3f ms\n",(double)(clock()-t0)/CLOCKS_PER_SEC*1000/200);
   t0=clock(); for(int i=0;i<200;i++){ build_trunc(&Q,5); r+=sparse_ok(); } printf("sparse_ok: %.3f ms\n",(double)(clock()-t0)/CLOCKS_PER_SEC*1000/200);
   t0=clock(); for(int i=0;i<200;i++){ build_trunc(&Q,5); r+=linear_ok(); } printf("linear_ok: %.3f ms\n",(double)(clock()-t0)/CLOCKS_PER_SEC*1000/200); }
 build_trunc(&Q,5); printf("O-chain: has_forbidden=%d valid=%d\n",has_forbidden(),valid(&Q)); }
