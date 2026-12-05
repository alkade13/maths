// SA over ABSTRACT linear 3-graphs on n vertices with hereditary sparsity |E(S)|<=|S|-2
// (checked exactly via Hall's theorem: for every edge e, edges with e tripled have an SDR).
// Optional flag forbid_ag: forbid AG(2,3) minus 2 points (7 vertices, 5 edges) sub-configurations? (not implemented: report only)
// usage: sa_abs n seed iters T0 T1 target restarts
#include "core.h"
#include <math.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int n,m; static int E[MAXN][3];
static int match_e[3*MAXN], match_v[MAXN], seen[MAXN], ecnt; static int ev[3*MAXN][3];
static int aug(int e){ for(int k=0;k<3;k++){int v=ev[e][k]; if(seen[v]) continue; seen[v]=1; if(match_v[v]<0||aug(match_v[v])){match_v[v]=e; return 1;}} return 0; }
static int sparse_ok(){
  for(int e0=0;e0<m;e0++){
    ecnt=0; for(int e=0;e<m;e++){ int rep=(e==e0)?3:1; for(int r=0;r<rep;r++){ memcpy(ev[ecnt],E[e],sizeof(int)*3); ecnt++; } }
    for(int v=0;v<n;v++) match_v[v]=-1;
    for(int e=0;e<ecnt;e++){ memset(seen,0,sizeof(int)*n); if(!aug(e)) return 0; }
  }
  return 1;
}
static int linear_ok(){ static unsigned char c[MAXN][MAXN]; memset(c,0,sizeof c);
  for(int e=0;e<m;e++) for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){int u=E[e][a],v=E[e][b]; if(u>v){int t=u;u=v;v=t;} if(c[u][v]++) return 0;} return 1; }
static double energy(int*al,long*cn){ HG h; h.n=n; h.m=m; memset(h.ninc,0,sizeof h.ninc);
  for(int e=0;e<m;e++){ h.em[e]=(1ULL<<E[e][0])|(1ULL<<E[e][1])|(1ULL<<E[e][2]); for(int k=0;k<3;k++){int v=E[e][k]; h.inc[v][h.ninc[v]++]=e;} }
  for(int i=0;i<n;i++) h.order[i]=i;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(h.ninc[h.order[j]]>h.ninc[h.order[i]]){int t=h.order[i];h.order[i]=h.order[j];h.order[j]=t;}
  long c; int a=mis_count(&h,&c,n/2); if(c==0) a=mis_count(&h,&c,0); *al=a; *cn=c; return a+0.12*log((double)c); }
int main(int argc,char**argv){
  n=atoi(argv[1]); rs=strtoull(argv[2],0,10)*2654435761ULL+88172645463325252ULL; long iters=atol(argv[3]); double T0=atof(argv[4]),T1=atof(argv[5]); int target=atoi(argv[6]); int restarts=atoi(argv[7]);
  int gbest=999;
  for(int rr=0;rr<restarts;rr++){
    m=0; int al; long cn; double Ecur=energy(&al,&cn), bestE=Ecur; int besta=al;
    for(long it=0;it<iters;it++){
      double T=T0*pow(T1/T0,(double)it/iters);
      int saveE[MAXN][3]; int savem=m; memcpy(saveE,E,sizeof(int)*3*m);
      int r=rnd()%100; int t[3]; t[0]=rnd()%n; t[1]=rnd()%n; t[2]=rnd()%n; if(t[0]==t[1]||t[0]==t[2]||t[1]==t[2]) continue;
      if(m<n-2 && (r<30||m==0)){ memcpy(E[m],t,sizeof t); m++; }
      else if(r<40 && m>0){ int k=rnd()%m; memcpy(E[k],E[m-1],sizeof t); m--; }
      else { int k=rnd()%m; if(rnd()&1){ int keep=rnd()%3; t[keep]=E[k][keep]; if(t[0]==t[1]||t[0]==t[2]||t[1]==t[2]) continue;} memcpy(E[k],t,sizeof t); }
      if(!linear_ok()||!sparse_ok()){ m=savem; memcpy(E,saveE,sizeof(int)*3*m); continue; }
      int al2; long cn2; double E2=energy(&al2,&cn2);
      if(E2<=Ecur || exp((Ecur-E2)/T) > (double)(rnd()%1000000)/1e6){ Ecur=E2; al=al2; cn=cn2;
        if(Ecur<bestE-1e-12){ bestE=Ecur; if(al<besta) besta=al;
          if(al<gbest || (al<=target&&cn<=3)){ if(al<gbest) gbest=al; printf("n=%d m=%d alpha=%d count=%ld it=%ld rr=%d edges:",n,m,al,cn,it,rr); for(int e=0;e<m;e++) printf(" %d-%d-%d",E[e][0],E[e][1],E[e][2]); printf("\n"); fflush(stdout);} }
      } else { m=savem; memcpy(E,saveE,sizeof(int)*3*m); }
    }
    fprintf(stderr,"restart %d best %d\n",rr,besta);
    if(gbest<=target) break;
  }
}
