// SA over gadgets (maximal or not) on n=p+2 vertices; in-interface = vertices 0,1.
// Energy = min over out-pairs (u,v), orientations o, with VALID chain (K levels), of soft max-cycle-mean / p.
// usage: sa_gadget p seed iters T0 T1 restarts [Kcheck]
#include "chain.h"
#include <math.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int n,p,Kc=4; static int pa[MAXN],pc[MAXN]; static u64 x[MAXN];
static double softmcm(int R[4][4],double beta,double*hard){
  double best=-1e9; double acc[64]; int na=0;
  for(int L=1;L<=4;L++){ int seq[4];
    for(int code=0; code<(1<<(2*L)); code++){ int c=code,ok=1; for(int i=0;i<L;i++){seq[i]=c&3;c>>=2;}
      for(int i=0;i<L&&ok;i++) for(int j=i+1;j<L;j++) if(seq[i]==seq[j]) ok=0; if(!ok) continue;
      for(int i=1;i<L;i++) if(seq[i]<seq[0]) ok=0; if(!ok) continue;
      int sum=0; for(int i=0;i<L;i++){ int a=R[seq[i]][seq[(i+1)%L]]; if(a<0){ok=0;break;} sum+=a; } if(!ok) continue;
      double mean=(double)sum/L; acc[na++]=mean; if(mean>best) best=mean; } }
  double s=0; for(int i=0;i<na;i++) s+=exp(beta*(acc[i]-best)); *hard=best; return best+log(s)/beta;
}
typedef struct { double soft, hard; int u,v,o; } Cand;
static int cmpc(const void*a,const void*b){ double x=((const Cand*)a)->soft, y=((const Cand*)b)->soft; return x<y?-1:x>y; }
static int bu,bv,bo; static double bhard;
static double energy(){
  cm_build(n,pa,pc);
  static Cand cs[2*MAXN*MAXN]; int nc=0;
  for(int u=2;u<n;u++) for(int v=u+1;v<n;v++){
    int M[4][4]; transfer(u,v,M);
    for(int o=0;o<2;o++){ int R[4][4]; orient(M,o,R); double h; double s=softmcm(R,12.0,&h); cs[nc].soft=s; cs[nc].hard=h; cs[nc].u=u; cs[nc].v=v; cs[nc].o=o; nc++; }
  }
  qsort(cs,nc,sizeof(Cand),cmpc);
  for(int i=0;i<nc && i<12;i++){ int m; if(chain_valid(n,x,cs[i].u,cs[i].v,cs[i].o,Kc,&m)){ bu=cs[i].u; bv=cs[i].v; bo=cs[i].o; bhard=cs[i].hard; return cs[i].soft/p; } }
  bhard=1e9; return 1e9;
}
static void print_state(double E,long it,int rr){
  int m=0; for(int k=2;k<n;k++) if(pa[k]>=0) m++;
  printf("p=%d m=%d hardMCM=%.4f ratio=%.5f soft=%.5f out=(%d,%d) o=%d it=%ld rr=%d pairs:",p,m,bhard,bhard/p,E,bu,bv,bo,it,rr);
  for(int k=2;k<n;k++){ if(pa[k]<0) printf(" %d:F",k); else printf(" %d:%d,%d",k,pa[k],pc[k]); } printf("\n"); fflush(stdout);
}
int main(int argc,char**argv){
  p=atoi(argv[1]); n=p+2; rs=strtoull(argv[2],0,10)*2654435761ULL+88172645463325252ULL; long iters=atol(argv[3]); double T0=atof(argv[4]),T1=atof(argv[5]); int restarts=atoi(argv[6]); if(argc>7) Kc=atoi(argv[7]);
  double gbest=1e9;
  for(int rr=0;rr<restarts;rr++){
    fv[0]=0; fv[1]=1; for(int i=2;i<n;i++){ pa[i]=-1; pc[i]=-1; fv[i]=rnd()%P; }
    if(!valid_struct(n,pa,pc,x)) continue;
    double E=energy(), bestE=E;
    for(long it=0;it<iters;it++){
      double T=T0*pow(T1/T0,(double)it/iters);
      int i=2+rnd()%(n-2); int oa=pa[i],oc=pc[i]; u64 ofv=fv[i];
      int r=rnd()%100;
      if(pa[i]<0 || r<90){ int a=rnd()%n,c=rnd()%n; if(pa[i]>=0 && (rnd()&1)){ if(rnd()&1) a=oa; else c=oc; } if(a==c||a==i||c==i) continue; pa[i]=a; pc[i]=c; }
      else { pa[i]=-1; pc[i]=-1; fv[i]=rnd()%P; }
      if(!valid_struct(n,pa,pc,x)){ pa[i]=oa; pc[i]=oc; fv[i]=ofv; continue; }
      int su=bu,sv=bv,so=bo; double sh=bhard;
      double E2=energy();
      if(E2<=E || exp((E-E2)/T) > (double)(rnd()%1000000)/1e6){ E=E2;
        if(E<bestE-1e-12){ bestE=E; if(bhard/p < gbest-1e-9 || bhard/p < 5.0/9-1e-9){ if(bhard/p<gbest) gbest=bhard/p; print_state(E,it,rr);} }
      } else { pa[i]=oa; pc[i]=oc; fv[i]=ofv; bu=su; bv=sv; bo=so; bhard=sh; valid_struct(n,pa,pc,x); }
    }
    fprintf(stderr,"restart %d: bestE %.5f  global hard ratio %.5f\n",rr,bestE,gbest);
  }
}
