// Periodic SA with realizability PENALTY: hard constraints = abstract (linear + hereditary sparse on L levels),
// energy = softMCM/p + mu * (#coincidence violations in generic K-level realization). Reports realizable (viol=0) states.
// usage: sa_perpen p kmax seed iters T0 T1 restarts mu [K]
#include "perreal.h"
static u64 rs; static u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
#define VMAX2 200
static int nv, ne, EV[VMAX2][3];
static int match_v[VMAX2], seen[VMAX2], ecnt; static int ev[3*VMAX2][3];
static int aug(int e){ for(int k=0;k<3;k++){int v=ev[e][k]; if(seen[v]) continue; seen[v]=1; if(match_v[v]<0||aug(match_v[v])){match_v[v]=e; return 1;}} return 0; }
static int sparse_ok(){ for(int e0=0;e0<ne;e0++){ ecnt=0; for(int e=0;e<ne;e++){ int rep=(e==e0)?3:1; for(int r=0;r<rep;r++){ memcpy(ev[ecnt],EV[e],sizeof(int)*3); ecnt++; } }
    for(int v=0;v<nv;v++) match_v[v]=-1; for(int e=0;e<ecnt;e++){ memset(seen,0,sizeof(int)*nv); if(!aug(e)) return 0; } } return 1; }
static int linear_ok(){ static unsigned char c[VMAX2][VMAX2]; for(int i=0;i<nv;i++) memset(c[i],0,nv);
  for(int e=0;e<ne;e++) for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){int u=EV[e][a],v=EV[e][b]; if(u==v) return 0; if(u>v){int t=u;u=v;v=t;} if(c[u][v]++) return 0;} return 1; }
static void build_trunc(const Per*Q,int L){ int p=Q->p; nv=(L+1)*p; ne=0;
  for(int j=0;j<L;j++) for(int v=0;v<p;v++){ EV[ne][0]=(j+1)*p+v; for(int t=0;t<2;t++) EV[ne][1+t]=(j+1-Q->el[v][t])*p+Q->eu[v][t]; ne++; } }
static int count_viol(int N,const u64*v){
  static u64 t[MAXV]; memcpy(t,v,sizeof(u64)*N); qsort(t,N,sizeof(u64),cmpu64); int bad=0;
  for(int i=1;i<N;i++) if(t[i]==t[i-1]) bad+=3;
  static SP s[MAXV*MAXV/2]; int k=0;
  for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ s[k].s=madd(v[i],v[j]); s[k].i=i; s[k].j=j; k++; }
  qsort(s,k,sizeof(SP),cmpsp); for(int i=1;i<k;i++) if(s[i].s==s[i-1].s) bad++;
  static int ea[MAXV],eb[MAXV],ec[MAXV]; int m=0;
  for(int b=0;b<N;b++){ SP key; key.s=madd(v[b],v[b]); SP*f=bsearch(&key,s,k,sizeof(SP),cmpsp); if(f && m<MAXV){ ea[m]=f->i; eb[m]=b; ec[m]=f->j; m++; } }
  static long codes[3*MAXV]; int nc=0;
  for(int e=0;e<m;e++){ int tt[3]={ea[e],eb[e],ec[e]}; for(int a=0;a<3;a++) for(int b=a+1;b<3;b++){ int x=tt[a],y=tt[b]; if(x>y){int w=x;x=y;y=w;} codes[nc++]=(long)x*MAXV+y; } }
  for(int i=0;i<nc;i++) for(int j=i+1;j<nc;j++) if(codes[i]==codes[j]) bad++;
  return bad; }
static int p,kmax,Kc=3; static double mu;
static int valid(const Per*Q){
  for(int v=0;v<p;v++){ for(int t=0;t<2;t++) if(!Q->el[v][t] && Q->eu[v][t]==v) return 0; if(Q->el[v][0]==Q->el[v][1] && Q->eu[v][0]==Q->eu[v][1]) return 0; }
  int R[PMAX]; int k=per_interface(Q,R); if(k<2||k>kmax) return 0;
  build_trunc(Q,4); if(!linear_ok()) return 0; if(!sparse_ok()) return 0; return 1; }
static double Mbuf[(1<<KMAX)*(1<<KMAX)];
static double energy(const Per*Q,double*hard,int*kk,int*viol){ int R[PMAX]; int k=per_interface(Q,R); *kk=k; int N=per_transfer(Q,k,R,Mbuf); *hard=karp_mcm(N,Mbuf);
  static u64 pts[MAXV]; u64 w0[PMAX]; for(int i=0;i<k;i++) w0[i]=rnd()%P; int kk2; int Np=per_build(Q,Kc,w0,pts,R,&kk2); *viol = Np? count_viol(Np,pts) : 1000;
  return soft_mcm(N,Mbuf,6.0)/p + mu*(*viol); }
int main(int argc,char**argv){
  p=atoi(argv[1]); kmax=atoi(argv[2]); rs=strtoull(argv[3],0,10)*2654435761ULL+88172645463325252ULL; long iters=atol(argv[4]); double T0=atof(argv[5]),T1=atof(argv[6]); int restarts=atoi(argv[7]); mu=atof(argv[8]); if(argc>9) Kc=atoi(argv[9]); const char*seedstr = argc>10? argv[10] : 0;
  double gbest=1e9; Per Pc; Pc.p=p;
  for(int rr=0;rr<restarts;rr++){
    if(seedstr){ const char*c=seedstr; for(int v=0;v<p;v++){ int vv,nn; sscanf(c,"%d:%n",&vv,&nn); c+=nn; for(int t=0;t<2;t++){ Pc.el[vv][t]=(*c=='^'); c++; sscanf(c,"%d%n",&Pc.eu[vv][t],&nn); c+=nn; if(*c==',') c++; } while(*c==' ') c++; }
      if(!valid(&Pc)){ fprintf(stderr,"seed invalid\n"); return 1; } }
    else { long tries=0; do{ int kk=2+rnd()%(kmax-1); int Rr[PMAX]; for(int i=0;i<kk;i++) Rr[i]=rnd()%p;
      for(int v=0;v<p;v++) for(int t=0;t<2;t++){ if(rnd()%2){ Pc.el[v][t]=1; Pc.eu[v][t]=Rr[rnd()%kk]; } else { Pc.el[v][t]=0; Pc.eu[v][t]=rnd()%p; } }
      tries++; } while(!valid(&Pc) && tries<2000000);
    if(!valid(&Pc)) continue; }
    double hard; int k,viol; double E=energy(&Pc,&hard,&k,&viol);
    for(long it=0;it<iters;it++){
      double T=T0*pow(T1/T0,(double)it/iters);
      Per Q=Pc; int v=rnd()%p, t=rnd()%2;
      if(rnd()%3==0){ int R[PMAX]; int k0=per_interface(&Pc,R); Q.el[v][t]=1; Q.eu[v][t]=(rnd()%2)? R[rnd()%k0] : rnd()%p; } else { Q.el[v][t]=0; Q.eu[v][t]=rnd()%p; }
      if(!valid(&Q)) continue;
      double h2; int k2,v2; double E2=energy(&Q,&h2,&k2,&v2);
      if(E2<=E || exp((E-E2)/T) > (double)(rnd()%1000000)/1e6){ Pc=Q; E=E2; hard=h2; k=k2; viol=v2;
        if(viol==0){ int m; if(hard/p<gbest-1e-9 && per_realizable(&Pc,5,3,rnd,&m) && m==5*p){ gbest=hard/p;
          printf("REALIZABLE p=%d k=%d MCM=%.4f ratio=%.5f it=%ld rr=%d struct:",p,k,hard,hard/p,it,rr); for(int w=0;w<p;w++) printf(" %d:%c%d,%c%d",w,Pc.el[w][0]?'^':'.',Pc.eu[w][0],Pc.el[w][1]?'^':'.',Pc.eu[w][1]); printf("\n"); fflush(stdout);} }
      }
    }
    fprintf(stderr,"restart %d global %.5f\n",rr,gbest);
  }
}
