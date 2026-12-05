// REALIZABLE periodic SA: minimize MCM/p; validity = generic K-level truncation is a (4,5)-set (mod-p certificate).
// usage: sa_perreal p kmax seed iters T0 T1 restarts [K]
#include "perreal.h"
static u64 rs; static u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int p,kmax,Kc=4;
static int valid(const Per*Q){
  for(int v=0;v<p;v++){ for(int t=0;t<2;t++) if(!Q->el[v][t] && Q->eu[v][t]==v) return 0; if(Q->el[v][0]==Q->el[v][1] && Q->eu[v][0]==Q->eu[v][1]) return 0; }
  int R[PMAX]; int k=per_interface(Q,R); if(k<2||k>kmax) return 0;
  int m; return per_realizable(Q,Kc,2,rnd,&m) && m==Kc*p;
}
static double Mbuf[(1<<KMAX)*(1<<KMAX)];
static double energy(const Per*Q,double*hard,int*kk){ int R[PMAX]; int k=per_interface(Q,R); *kk=k; int N=per_transfer(Q,k,R,Mbuf); *hard=karp_mcm(N,Mbuf); return soft_mcm(N,Mbuf,6.0)/p; }
int main(int argc,char**argv){
  p=atoi(argv[1]); kmax=atoi(argv[2]); rs=strtoull(argv[3],0,10)*2654435761ULL+88172645463325252ULL; long iters=atol(argv[4]); double T0=atof(argv[5]),T1=atof(argv[6]); int restarts=atoi(argv[7]); if(argc>8) Kc=atoi(argv[8]);
  double gbest=1e9; Per Pc; Pc.p=p;
  for(int rr=0;rr<restarts;rr++){
    long tries=0; do{ int kk=2+rnd()%(kmax-1); int Rr[PMAX]; for(int i=0;i<kk;i++) Rr[i]=rnd()%p;
      for(int v=0;v<p;v++) for(int t=0;t<2;t++){ if(rnd()%2){ Pc.el[v][t]=1; Pc.eu[v][t]=Rr[rnd()%kk]; } else { Pc.el[v][t]=0; Pc.eu[v][t]=rnd()%p; } }
      tries++; } while(!valid(&Pc) && tries<2000000);
    if(!valid(&Pc)){ fprintf(stderr,"init fail\n"); continue; }
    double hard; int k; double E=energy(&Pc,&hard,&k), bestE=E;
    for(long it=0;it<iters;it++){
      double T=T0*pow(T1/T0,(double)it/iters);
      Per Q=Pc; int v=rnd()%p, t=rnd()%2;
      if(rnd()%3==0){ int R[PMAX]; int k0=per_interface(&Pc,R); Q.el[v][t]=1; Q.eu[v][t]=(rnd()%2)? R[rnd()%k0] : rnd()%p; } else { Q.el[v][t]=0; Q.eu[v][t]=rnd()%p; }
      if(!valid(&Q)) continue;
      double h2; int k2; double E2=energy(&Q,&h2,&k2);
      if(E2<=E || exp((E-E2)/T) > (double)(rnd()%1000000)/1e6){ Pc=Q; E=E2; hard=h2; k=k2;
        if(E<bestE-1e-12){ bestE=E; if(hard/p<gbest-1e-9 || hard/p<5.0/9-1e-9){ if(hard/p<gbest) gbest=hard/p;
          printf("p=%d k=%d MCM=%.4f ratio=%.5f it=%ld rr=%d struct:",p,k,hard,hard/p,it,rr); for(int w=0;w<p;w++) printf(" %d:%c%d,%c%d",w,Pc.el[w][0]?'^':'.',Pc.eu[w][0],Pc.el[w][1]?'^':'.',Pc.eu[w][1]); printf("\n"); fflush(stdout);} }
      }
    }
    fprintf(stderr,"restart %d bestE %.5f global %.5f\n",rr,bestE,gbest);
  }
}
