// SA over (4,5)-set structures of size n (free vertices allowed): minimize (alpha, #max indep sets).
// usage: sa_gen n seed iters T0 T1 target restarts
#include "core.h"
#include <math.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int n; static int pa[MAXN],pc[MAXN]; static u64 x[MAXN];
static double energy(int*alpha,long*cnt,int*m){ HG h; hg_build(&h,n,pa,pc); *m=h.m; int lo=n/2; long c; int a=mis_count(&h,&c,lo); if(c==0){a=mis_count(&h,&c,0);} *alpha=a; *cnt=c; return a + 0.12*log((double)c); }
static int greedy_f(int al){ // remove edges greedily keeping alpha; return f=6n-9alpha-m
  int sa[MAXN],sc[MAXN]; u64 sf[MAXN]; memcpy(sa,pa,sizeof pa); memcpy(sc,pc,sizeof pc); memcpy(sf,fv,sizeof fv);
  int ord[MAXN]; int no=0; for(int i=2;i<n;i++) if(pa[i]>=0) ord[no++]=i;
  for(int i=no-1;i>0;i--){ int j=rnd()%(i+1); int t=ord[i]; ord[i]=ord[j]; ord[j]=t; }
  for(int q=0;q<no;q++){ int i=ord[q]; int oa=pa[i],oc=pc[i]; pa[i]=-1; pc[i]=-1; fv[i]=rnd()%P;
    HG h; hg_build(&h,n,pa,pc); long c; int a=mis_count(&h,&c,al); if(c==0||a>al||!valid_struct(n,pa,pc,x)){ pa[i]=oa; pc[i]=oc; } }
  int m=0; for(int i=2;i<n;i++) if(pa[i]>=0) m++; int f=6*n-9*al-m;
  static int bestf=-999; if(f>bestf){ bestf=f; printf("  [conjB] n=%d alpha=%d m_min=%d f=9tau-3n-m=%d  pairs:",n,al,m,f); for(int k=2;k<n;k++){ if(pa[k]<0) printf(" %d:F",k); else printf(" %d:%d,%d",k,pa[k],pc[k]); } printf("\n"); fflush(stdout); }
  memcpy(pa,sa,sizeof pa); memcpy(pc,sc,sizeof pc); memcpy(fv,sf,sizeof fv); valid_struct(n,pa,pc,x);
  return f; }
static void print_state(FILE*f,int al,long cn,int m,long it,int rr){
  fprintf(f,"n=%d m=%d alpha=%d count=%ld it=%ld restart=%d  pairs:",n,m,al,cn,it,rr);
  for(int k=2;k<n;k++){ if(pa[k]<0) fprintf(f," %d:F",k); else fprintf(f," %d:%d,%d",k,pa[k],pc[k]); } fprintf(f,"\n"); fflush(f);
}
int main(int argc,char**argv){
  n=atoi(argv[1]); rs=strtoull(argv[2],0,10)*2654435761ULL+88172645463325252ULL; long iters=atol(argv[3]); double T0=atof(argv[4]),T1=atof(argv[5]); int target=atoi(argv[6]);
  int restarts=atoi(argv[7]);
  int globalbest=999;
  for(int rr=0;rr<restarts;rr++){
    fv[0]=0; fv[1]=1; for(int i=2;i<n;i++){ pa[i]=-1; pc[i]=-1; fv[i]=rnd()%P; }
    if(!valid_struct(n,pa,pc,x)){ continue; }
    int al,m; long cn; double E=energy(&al,&cn,&m); double bestE=E; int besta=al;
    for(long it=0;it<iters;it++){
      double T=T0*pow(T1/T0,(double)it/iters);
      int i=2+rnd()%(n-2); int oa=pa[i],oc=pc[i]; u64 ofv=fv[i];
      int r=rnd()%100;
      if(pa[i]<0 || r<85){
        int a=rnd()%n,c=rnd()%n;
        if(pa[i]>=0 && (rnd()&1)){ if(rnd()&1) a=oa; else c=oc; }
        if(a==c||a==i||c==i) continue;
        pa[i]=a; pc[i]=c;
      } else { pa[i]=-1; pc[i]=-1; fv[i]=rnd()%P; }
      if(!valid_struct(n,pa,pc,x)){ pa[i]=oa; pc[i]=oc; fv[i]=ofv; continue; }
      int al2,m2; long cn2; double E2=energy(&al2,&cn2,&m2);
      if(E2<=E || exp((E-E2)/T) > (double)(rnd()%1000000)/1e6){ E=E2; al=al2; cn=cn2; m=m2;
        if(E<bestE-1e-12){ bestE=E; if(al<besta) besta=al;
          if(al<globalbest){ globalbest=al; print_state(stdout,al,cn,m,it,rr); } if(al<=globalbest) greedy_f(al);
          else if(al<=target && cn<=2) print_state(stdout,al,cn,m,it,rr);
        }
      } else { pa[i]=oa; pc[i]=oc; fv[i]=ofv; }
    }
    fprintf(stderr,"restart %d: best alpha %d\n",rr,besta);
    
  }
  return 0;
}
