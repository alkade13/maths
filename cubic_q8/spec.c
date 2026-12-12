// Exhaustive search for F_64-maximal curves y^3 = c*A(x)*B(x)^2 with A*B squarefree (exponent 1 on the roots of A,
// exponent 2 on the roots of B), c running over the three cube classes of F_64^*.  Usage: spec CASE [lo hi]
// Prints every maximal (c,A,B) found; every hit is re-counted from scratch (RECOUNT MISMATCH would flag a bug).
//   g2a g2b        genus 2, (degA,degB) = (2,1),(1,2), infinity branched
//   g3             genus 3, (4,0), infinity branched (all monic quartics)          -> 1344 hits
//   g4a g4b        genus 4, (5,0),(2,3), infinity branched  (r >= 3 rational branch points)
//   g4c g4d        genus 4, (6,0),(3,3), infinity unbranched (covers r = 0)
//   g5a g5b        genus 5, (5,1),(4,2), infinity branched  (r = 1 mod 3, so r >= 1)
//   g6a g6b g6c    genus 6, (7,0),(6,1),(4,3), infinity branched (r = 2 mod 3); slice lo..hi of one coefficient
//   t1u t3u        positive controls with infinity unbranched (genus 1: 129024 hits, genus 3: 1260 hits)
// Swapped patterns (degB,degA) are isomorphic via y -> y^2/B, so they need no separate search.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "gf64.h"
#include "poly.h"
static int CLS[64]; // 3 = zero, else log mod 3
static long hits=0, nsq_hits=0, tested=0;
static int target, infbr, gen;
static void report(int t,const int *A,int dA,const int *B,int dB){
  int AB[40]={0}; for(int i=0;i<=dA;i++)for(int j=0;j<=dB;j++) AB[i+j]^=M(A[i],B[j]);
  if(!squarefree(AB,dA+dB)){ nsq_hits++; return; }
  { // independent recount straight from F = c*A*B^2
    int c=EXP[t], n=0, F[40]={0}; for(int i=0;i<=dA+2*dB;i++)F[i]=0;
    int B2[40]={0}; for(int i=0;i<=dB;i++)for(int j=0;j<=dB;j++) B2[i+j]^=M(B[i],B[j]);
    for(int i=0;i<=dA;i++)for(int j=0;j<=2*dB;j++) F[i+j]^=M(A[i],B2[j]);
    int dF=dA+2*dB; n += (dF%3)?1:(is_cube(c)?3:0);
    for(int x=0;x<64;x++){int v=M(c,peval(F,dF,x)); n += v==0?1:(is_cube(v)?3:0);}
    int nb = dA+dB+((dF%3)?1:0); if(n!=65+16*(nb-2)||nb-2!=gen){ printf("RECOUNT MISMATCH n=%d nb=%d\n",n,nb); } }
  hits++; printf("MAXIMAL g=%d c=g^%d A=",gen,t); for(int i=dA;i>=0;i--)printf("%d ",A[i]); printf(" B="); for(int i=dB;i>=0;i--)printf("%d ",B[i]); printf("\n");
}
// Inner search: F(x) = P(x) * (Qhi(x)^e + q0^e), q0 over F_64. P,Q given; Q[0] is overwritten.
static void inner(int *Pp,int dP,int eP,int *Qp,int dQ,int e,int PisA){
  int Pv[64],Qh[64]; int save=Qp[0]; Qp[0]=0;
  for(int x=0;x<64;x++){ Pv[x]=peval(Pp,dP,x); if(eP==2) Pv[x]=M(Pv[x],Pv[x]); int u=peval(Qp,dQ,x); Qh[x]= e==2?M(u,u):u; }
  for(int q0=0;q0<64;q0++){ int q0e = e==2?M(q0,q0):q0; tested++;
    int cnt[3]={0,0,0}, z=0, alive=1;
    for(int x=0;x<64;x++){ int v=M(Pv[x],Qh[x]^q0e); int k=CLS[v]; if(k==3) z++; else cnt[k]++;
      // twist t: points = z + 3*cnt[(3-t)%3] + inf(t) ; inf<=3
      int rem=63-x, ok=0; for(int t=0;t<3;t++){ int inf = infbr?1:(t==0?3:0); if(z+3*cnt[(3-t)%3]+inf+4*rem>=target){ok=1;break;} }
      if(!ok){alive=0;break;} }
    if(!alive) continue;
    for(int t=0;t<3;t++){ int inf = infbr?1:(t==0?3:0); if(z+3*cnt[(3-t)%3]+inf==target){
      Qp[0]=q0; if(PisA) report(t,Pp,dP,Qp,dQ); else report(t,Qp,dQ,Pp,dP); } } }
  Qp[0]=save; }
int main(int argc,char**argv){ gf_init(); for(int v=0;v<64;v++) CLS[v]= v?LOG[v]%3:3;
  if(argc<2) return 1;
  const char *cs=argv[1];
  int A[10],B[10];
  int etr=0; for(int v=1;v<64;v++){ int t=v,s=v; for(int i=1;i<6;i++){s=M(s,s);t^=s;} if(t){etr=v;break;} } // trace-1 element
  if(!strcmp(cs,"g2a")){ gen=2; infbr=1; target=65+16*gen; // (dA,dB)=(2,1), B=x
    B[0]=0;B[1]=1; for(int a1=0;a1<64;a1++){A[2]=1;A[1]=a1;A[0]=0; inner(B,1,2,A,2,1,0);} }
  else if(!strcmp(cs,"g2b")){ gen=2; infbr=1; target=65+16*gen; // (1,2), A=x
    A[0]=0;A[1]=1; for(int b1=0;b1<64;b1++){B[2]=1;B[1]=b1;B[0]=0; inner(A,1,1,B,2,2,1);} }
  else if(!strcmp(cs,"g4a")){ gen=4; infbr=1; target=65+16*gen; // (5,0), a4=0 by translation
    B[0]=1; for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){ A[5]=1;A[4]=0;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,0,2,A,5,1,0);} }
  else if(!strcmp(cs,"g4b")){ gen=4; infbr=1; target=65+16*gen; // (2,3), B has b2=0 by translation
    for(int a1=0;a1<64;a1++)for(int a0=0;a0<64;a0++)for(int b1=0;b1<64;b1++){ A[2]=1;A[1]=a1;A[0]=a0; B[3]=1;B[2]=0;B[1]=b1;B[0]=0; inner(A,2,1,B,3,2,1);} }
  else if(!strcmp(cs,"g4c")){ gen=4; infbr=0; target=65+16*gen; // (6,0): a5 in {0,1}; a5=0 => a4=0 ; a5=1 => a4 in {0,etr}
    B[0]=1; for(int a5=0;a5<2;a5++)for(int a4i=0;a4i<(a5?2:1);a4i++)for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){
      A[6]=1;A[5]=a5;A[4]=a4i?etr:0;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,0,2,A,6,1,0);} }
  else if(!strcmp(cs,"g4d")){ gen=4; infbr=0; target=65+16*gen; // (3,3): A in {x^3+1,x^3+g,x^3+g^2} u {x^3+x+a0}, B all monic cubics
    int Al[80][4], nA=0; for(int k=0;k<3;k++){Al[nA][3]=1;Al[nA][2]=0;Al[nA][1]=0;Al[nA][0]=EXP[k];nA++;}
    for(int a0=0;a0<64;a0++){Al[nA][3]=1;Al[nA][2]=0;Al[nA][1]=1;Al[nA][0]=a0;nA++;}
    for(int i=0;i<nA;i++)for(int b2=0;b2<64;b2++)for(int b1=0;b1<64;b1++){ memcpy(A,Al[i],sizeof(int)*4); B[3]=1;B[2]=b2;B[1]=b1;B[0]=0; inner(A,3,1,B,3,2,1);} }
  else if(!strcmp(cs,"g5a")){ gen=5; infbr=1; target=65+16*gen; // (5,1): B=x, a4 in {0,1}
    B[0]=0;B[1]=1; for(int a4=0;a4<2;a4++)for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){A[5]=1;A[4]=a4;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,1,2,A,5,1,0);} }
  else if(!strcmp(cs,"g5b")){ gen=5; infbr=1; target=65+16*gen; // (4,2): B in {x^2+x, x^2+x+etr}
    for(int bi=0;bi<2;bi++){ B[2]=1;B[1]=1;B[0]=bi?etr:0;
      for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){A[4]=1;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,2,2,A,4,1,0);} } }
  else if(!strcmp(cs,"g3")){ gen=3; infbr=1; target=65+16*gen; // sanity: (4,0) with a3 in {0,1}-normalisation skipped: all
    B[0]=1; for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){A[4]=1;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,0,2,A,4,1,0);} }
  else if(!strcmp(cs,"t3u")){ gen=3; infbr=0; target=65+16*gen; // (4,1), B=x, inf unbranched: genus 3 with special point at 0
    B[0]=0;B[1]=1; for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){A[4]=1;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,1,2,A,4,1,0);} }
  else if(!strcmp(cs,"t1u")){ gen=1; infbr=0; target=65+16*gen; // (3,0), inf unbranched
    B[0]=1; for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){A[3]=1;A[2]=a2;A[1]=a1;A[0]=0; inner(B,0,2,A,3,1,0);} }
  else if(!strcmp(cs,"g6a")||!strcmp(cs,"g6b")||!strcmp(cs,"g6c")){ gen=6; infbr=1; target=65+16*gen;
    int lo=atoi(argv[2]),hi=atoi(argv[3]);
    if(cs[2]=='a'){ // (7,0): a6=0 (translation), a5 in {0,1} (scaling)
      B[0]=1; for(int a5=0;a5<2;a5++)for(int a4=lo;a4<hi;a4++)for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){
        A[7]=1;A[6]=0;A[5]=a5;A[4]=a4;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,0,2,A,7,1,0);} }
    else if(cs[2]=='b'){ // (6,1): B=x (translation), a5 in {0,1} (scaling)
      B[0]=0;B[1]=1; for(int a5=0;a5<2;a5++)for(int a4=lo;a4<hi;a4++)for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){
        A[6]=1;A[5]=a5;A[4]=a4;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,1,2,A,6,1,0);} }
    else { // (4,3): B = x^3 + b1 x + b0 (translation kills b2), b1 in {0,1} (scaling); A all monic quartics
      for(int b1=0;b1<2;b1++)for(int b0=lo;b0<hi;b0++)for(int a3=0;a3<64;a3++)for(int a2=0;a2<64;a2++)for(int a1=0;a1<64;a1++){
        B[3]=1;B[2]=0;B[1]=b1;B[0]=b0; A[4]=1;A[3]=a3;A[2]=a2;A[1]=a1;A[0]=0; inner(B,3,2,A,4,1,0);} } }
  fprintf(stderr,"case %s: tested %ld (c-twists x3), maximal squarefree hits %ld, non-squarefree hits %ld\n",cs,tested,hits,nsq_hits);
  return 0; }
