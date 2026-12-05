// Simulated annealing over maximal (4,5)-sets of size n: minimize (alpha, #max independent sets).
// usage: sa_max n seed iters T0 T1 [target_alpha]
#include "core.h"
#include <math.h>
#include <time.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int n; static int pa[MAXN],pc[MAXN]; static u64 x[MAXN];
static double energy(int*alpha,long*cnt){ HG h; hg_build(&h,n,pa,pc); int lo=n/2; long c; int a=mis_count(&h,&c,lo); if(c==0){a=mis_count(&h,&c,0);} *alpha=a; *cnt=c; return a + 0.12*log((double)c); }
static int init_random(){
  // incremental: new vertex i is midpoint of two earlier vertices; keep only if valid
  for(int tries=0;tries<100000;tries++){
    int okall=1;
    for(int i=2;i<n && okall;i++){
      int ok=0;
      for(int t=0;t<200;t++){ int a=rnd()%i, c=rnd()%i; if(a==c) continue; pa[i]=a; pc[i]=c; if(valid_struct(i+1,pa,pc,x)){ok=1;break;} }
      if(!ok) okall=0;
    }
    if(okall) return 1;
  }
  return 0;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); rs=strtoull(argv[2],0,10)*2654435761ULL+12345; long iters=atol(argv[3]); double T0=atof(argv[4]),T1=atof(argv[5]); int target=argc>6?atoi(argv[6]):0;
  int restarts=argc>7?atoi(argv[7]):1000000;
  int globalbest=999;
  for(int rr=0;rr<restarts;rr++){
    if(!init_random()){ printf("init failed\n"); return 1; }
    int al; long cn; double E=energy(&al,&cn); double bestE=E; int besta=al;
    long nvalid=0, ntry=0;
    for(long it=0;it<iters;it++){
      double T=T0*pow(T1/T0,(double)it/iters);
      int i=2+rnd()%(n-2); int oa=pa[i],oc=pc[i];
      int a=rnd()%n,c=rnd()%n; if(a==c||a==i||c==i) continue;
      // sometimes keep one endpoint
      if(rnd()%2){ if(rnd()%2) a=oa; else c=oc; if(a==c||a==i||c==i) continue; }
      pa[i]=a; pc[i]=c; ntry++;
      if(!valid_struct(n,pa,pc,x)){ pa[i]=oa; pc[i]=oc; continue; }
      nvalid++;
      int al2; long cn2; double E2=energy(&al2,&cn2);
      if(E2<=E || exp((E-E2)/T)*(1<<30) > (rnd()%(1<<30))){ E=E2; al=al2; cn=cn2;
        if(E<bestE-1e-12){ bestE=E; if(al<besta) besta=al;
          if(al<globalbest || (al<=target)){ globalbest = al<globalbest?al:globalbest;
            printf("n=%d alpha=%d count=%ld it=%ld restart=%d  pairs:",n,al,cn,it,rr);
            for(int k=2;k<n;k++) printf(" %d:%d,%d",k,pa[k],pc[k]); printf("\n"); fflush(stdout);
          }
        }
      } else { pa[i]=oa; pc[i]=oc; }
    }
    fprintf(stderr,"restart %d done: best alpha %d (valid %ld/%ld)\n",rr,besta,nvalid,ntry);
    if(target && globalbest<=target) break;
  }
  return 0;
}
