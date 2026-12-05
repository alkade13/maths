// ABSTRACT gadget SA: linear 3-graph on n=p+2 vertices (<=p edges), hereditary sparsity e(S)<=|S|-2,
// glued at 2 points: in = {0,1}, out = (u,v). Gluing keeps sparsity; linearity needs: not (some edge
// contains {0,1} and some edge contains {u,v}).  Energy = min soft max-cycle-mean / p.
// usage: sa_absgad p seed iters T0 T1 restarts
#include "gadget.h"
#include <math.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int n,p,m; static int E[MAXN][3];
static int match_v[MAXN], seen[MAXN], ecnt; static int ev[3*MAXN][3];
static int aug(int e){ for(int k=0;k<3;k++){int v=ev[e][k]; if(seen[v]) continue; seen[v]=1; if(match_v[v]<0||aug(match_v[v])){match_v[v]=e; return 1;}} return 0; }
static int sparse_ok(){
  for(int e0=0;e0<m;e0++){ ecnt=0; for(int e=0;e<m;e++){ int rep=(e==e0)?3:1; for(int r=0;r<rep;r++){ memcpy(ev[ecnt],E[e],sizeof(int)*3); ecnt++; } }
    for(int v=0;v<n;v++) match_v[v]=-1; for(int e=0;e<ecnt;e++){ memset(seen,0,sizeof(int)*n); if(!aug(e)) return 0; } }
  return 1; }
static int linear_ok(){ static unsigned char c[MAXN][MAXN]; memset(c,0,sizeof c);
  for(int e=0;e<m;e++) for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){int u=E[e][a],v=E[e][b]; if(u>v){int t=u;u=v;v=t;} if(c[u][v]++) return 0;} return 1; }
static int haspair(int a,int b){ for(int e=0;e<m;e++){ int ca=0,cb=0; for(int k=0;k<3;k++){ if(E[e][k]==a) ca=1; if(E[e][k]==b) cb=1;} if(ca&&cb) return 1;} return 0; }
static void build(){ cm_n=n; cm_m=m; memset(cm_ninc,0,sizeof cm_ninc);
  for(int e=0;e<m;e++){ cm_em[e]=(1ULL<<E[e][0])|(1ULL<<E[e][1])|(1ULL<<E[e][2]); for(int k=0;k<3;k++) cm_inc[E[e][k]][cm_ninc[E[e][k]]++]=e; }
  for(int i=0;i<n;i++) cm_order[i]=i;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(cm_ninc[cm_order[j]]>cm_ninc[cm_order[i]]){int t=cm_order[i];cm_order[i]=cm_order[j];cm_order[j]=t;} }
static double softmcm(int R[4][4],double beta,double*hard){
  double best=-1e9; double acc[64]; int na=0;
  for(int L=1;L<=4;L++){ int seq[4];
    for(int code=0; code<(1<<(2*L)); code++){ int c=code,ok=1; for(int i=0;i<L;i++){seq[i]=c&3;c>>=2;}
      for(int i=0;i<L&&ok;i++) for(int j=i+1;j<L;j++) if(seq[i]==seq[j]) ok=0; if(!ok) continue;
      for(int i=1;i<L;i++) if(seq[i]<seq[0]) ok=0; if(!ok) continue;
      int sum=0; for(int i=0;i<L;i++){ int a=R[seq[i]][seq[(i+1)%L]]; if(a<0){ok=0;break;} sum+=a; } if(!ok) continue;
      double mean=(double)sum/L; acc[na++]=mean; if(mean>best) best=mean; } }
  double s=0; for(int i=0;i<na;i++) s+=exp(beta*(acc[i]-best)); *hard=best; return best+log(s)/beta; }
static int bu,bv,bo; static double bhard;
static double energy(){
  build(); int h01=haspair(0,1); double best=1e9;
  for(int u=2;u<n;u++) for(int v=u+1;v<n;v++){ if(h01 && haspair(u,v)) continue;
    int M[4][4]; transfer(u,v,M);
    for(int o=0;o<2;o++){ int R[4][4]; orient(M,o,R); double h; double s=softmcm(R,12.0,&h); if(s<best){best=s; bu=u;bv=v;bo=o;bhard=h;} } }
  return best/p; }
int main(int argc,char**argv){
  p=atoi(argv[1]); n=p+2; rs=strtoull(argv[2],0,10)*2654435761ULL+88172645463325252ULL; long iters=atol(argv[3]); double T0=atof(argv[4]),T1=atof(argv[5]); int restarts=atoi(argv[6]);
  double gbest=1e9;
  for(int rr=0;rr<restarts;rr++){
    m=0; double Ec=energy(), bestE=Ec;
    for(long it=0;it<iters;it++){
      double T=T0*pow(T1/T0,(double)it/iters);
      int saveE[MAXN][3]; int savem=m; memcpy(saveE,E,sizeof(int)*3*m); int su=bu,sv=bv,so=bo; double sh=bhard;
      int r=rnd()%100; int t[3]; t[0]=rnd()%n; t[1]=rnd()%n; t[2]=rnd()%n; if(t[0]==t[1]||t[0]==t[2]||t[1]==t[2]) continue;
      if(m<p && (r<30||m==0)){ memcpy(E[m],t,sizeof t); m++; }
      else if(r<38 && m>0){ int k=rnd()%m; memcpy(E[k],E[m-1],sizeof t); m--; }
      else { int k=rnd()%m; if(rnd()&1){ int keep=rnd()%3; t[keep]=E[k][keep]; if(t[0]==t[1]||t[0]==t[2]||t[1]==t[2]) continue;} memcpy(E[k],t,sizeof t); }
      if(!linear_ok()||!sparse_ok()){ m=savem; memcpy(E,saveE,sizeof(int)*3*m); continue; }
      double E2=energy();
      if(E2<=Ec || exp((Ec-E2)/T) > (double)(rnd()%1000000)/1e6){ Ec=E2;
        if(Ec<bestE-1e-12){ bestE=Ec; if(bhard/p<gbest-1e-9){ gbest=bhard/p;
          printf("p=%d m=%d hardMCM=%.4f ratio=%.5f out=(%d,%d) o=%d it=%ld rr=%d edges:",p,m,bhard,bhard/p,bu,bv,bo,it,rr); for(int e=0;e<m;e++) printf(" %d-%d-%d",E[e][0],E[e][1],E[e][2]); printf("\n"); fflush(stdout);} }
      } else { m=savem; memcpy(E,saveE,sizeof(int)*3*m); bu=su;bv=sv;bo=so;bhard=sh; }
    }
    fprintf(stderr,"restart %d bestE %.5f global %.5f\n",rr,bestE,gbest);
  }
}
