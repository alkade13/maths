// Seeded SA over (4,5)-set structures: start from a given pair structure (e.g. S_K + d free vertices).
// usage: sa_seed seed iters T0 T1 restarts biasNew  < seedfile   (seedfile: n then n-2 tokens "a,c")
#include "core.h"
#include <math.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int n; static int pa[MAXN],pc[MAXN],pa0[MAXN],pc0[MAXN],nfree0; static u64 x[MAXN];
static double energy(int*alpha,long*cnt,int*m){ HG h; hg_build(&h,n,pa,pc); *m=h.m; int lo=n/2; long c; int a=mis_count(&h,&c,lo); if(c==0){a=mis_count(&h,&c,0);} *alpha=a; *cnt=c; return a + 0.12*log((double)c); }
int main(int argc,char**argv){
  rs=strtoull(argv[1],0,10)*2654435761ULL+88172645463325252ULL; long iters=atol(argv[2]); double T0=atof(argv[3]),T1=atof(argv[4]); int restarts=atoi(argv[5]); int bias=atoi(argv[6]);
  if(scanf("%d",&n)!=1) return 1; for(int i=2;i<n;i++){ if(scanf("%d,%d",&pa0[i],&pc0[i])!=2) return 1; }
  int firstnew=n; for(int i=2;i<n;i++) if(pa0[i]<0){ firstnew=i; break; }
  int gbest=999;
  for(int rr=0;rr<restarts;rr++){
    fv[0]=0; fv[1]=1; for(int i=2;i<n;i++){ pa[i]=pa0[i]; pc[i]=pc0[i]; fv[i]=rnd()%P; }
    if(!valid_struct(n,pa,pc,x)){ printf("seed invalid\n"); return 1; }
    int al,m; long cn; double E=energy(&al,&cn,&m); double bestE=E; if(rr==0) printf("seed: n=%d m=%d alpha=%d count=%ld\n",n,m,al,cn);
    for(long it=0;it<iters;it++){
      double T=T0*pow(T1/T0,(double)it/iters);
      int i = (firstnew<n && (int)(rnd()%100)<bias) ? firstnew+rnd()%(n-firstnew) : 2+rnd()%(n-2);
      int oa=pa[i],oc=pc[i]; u64 ofv=fv[i]; int r=rnd()%100;
      if(pa[i]<0 || r<90){ int a=rnd()%n,c=rnd()%n; if(pa[i]>=0 && (rnd()&1)){ if(rnd()&1) a=oa; else c=oc; } if(a==c||a==i||c==i) continue; pa[i]=a; pc[i]=c; }
      else { pa[i]=-1; pc[i]=-1; fv[i]=rnd()%P; }
      if(!valid_struct(n,pa,pc,x)){ pa[i]=oa; pc[i]=oc; fv[i]=ofv; continue; }
      int al2,m2; long cn2; double E2=energy(&al2,&cn2,&m2);
      if(E2<=E || exp((E-E2)/T) > (double)(rnd()%1000000)/1e6){ E=E2; al=al2; cn=cn2; m=m2;
        if(E<bestE-1e-12){ bestE=E; if(al<gbest || (al==gbest && cn<=2)){ gbest=al<gbest?al:gbest;
          printf("n=%d m=%d alpha=%d count=%ld ratio=%.5f it=%ld rr=%d pairs:",n,m,al,cn,(double)al/n,it,rr);
          for(int k=2;k<n;k++){ if(pa[k]<0) printf(" %d:F",k); else printf(" %d:%d,%d",k,pa[k],pc[k]); } printf("\n"); fflush(stdout);} }
      } else { pa[i]=oa; pc[i]=oc; fv[i]=ofv; }
    }
    fprintf(stderr,"restart %d bestE %.4f gbest %d\n",rr,bestE,gbest);
  }
}
