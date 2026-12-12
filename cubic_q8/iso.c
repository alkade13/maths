// Count projective linear maps over F_64 carrying quartic C_s onto C_t (s,t in {new, trace}).
#include <stdio.h>
#include "gf64.h"
static int quart(int w,int x,int y,int z){ // w=0: y^3z+x^4+xz^3 ; w=1: + x^2z^2
  int v = M(PW(y,3),z) ^ PW(x,4) ^ M(x,PW(z,3)); if(w) v ^= M(PW(x,2),PW(z,2)); return v; }
static int P[2][200][3], NP[2];
static int det3(int m[3][3]){ return M(m[0][0],M(m[1][1],m[2][2])^M(m[1][2],m[2][1]))
  ^ M(m[0][1],M(m[1][0],m[2][2])^M(m[1][2],m[2][0])) ^ M(m[0][2],M(m[1][0],m[2][1])^M(m[1][1],m[2][0])); }
static int inv3(int m[3][3], int r[3][3]){ int d=det3(m); if(!d) return 0; int di=INV[d];
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){ int a=(j+1)%3,b=(j+2)%3,c=(i+1)%3,e=(i+2)%3; // cofactor transpose
    r[i][j]=M(di, M(m[a][c],m[b][e])^M(m[a][e],m[b][c])); } return 1; }
int main(void){ gf_init();
  for(int w=0;w<2;w++){ NP[w]=0;
    for(int x=0;x<64;x++)for(int y=0;y<64;y++) if(!quart(w,x,y,1)){P[w][NP[w]][0]=x;P[w][NP[w]][1]=y;P[w][NP[w]][2]=1;NP[w]++;}
    P[w][NP[w]][0]=0;P[w][NP[w]][1]=1;P[w][NP[w]][2]=0;NP[w]++; }
  for(int s=0;s<2;s++)for(int t=0;t<2;t++){
    // frame: first 4 points of C_s with no three collinear
    int fr[4], k=0; int n=NP[s];
    for(int a=0;a<n&&k<4;a++){ fr[k]=a; int ok=1;
      for(int i=0;i<k&&ok;i++)for(int j=i+1;j<k&&ok;j++){ int m[3][3]; for(int c=0;c<3;c++){m[c][0]=P[s][fr[i]][c];m[c][1]=P[s][fr[j]][c];m[c][2]=P[s][a][c];} if(!det3(m)) ok=0; }
      if(k>=1&&ok){ /* also distinct handled by det */ }
      if(ok) k++; }
    int A[3][3],Ai[3][3]; for(int c=0;c<3;c++)for(int j=0;j<3;j++)A[c][j]=P[s][fr[j]][c]; inv3(A,Ai);
    static int E[200][3]; for(int p=0;p<n;p++)for(int i=0;i<3;i++){int v=0;for(int j=0;j<3;j++)v^=M(Ai[i][j],P[s][p][j]);E[p][i]=v;}
    int *c4=E[fr[3]]; long cnt=0;
    for(int a=0;a<NP[t];a++)for(int b=0;b<NP[t];b++)for(int c=0;c<NP[t];c++){
      int B[3][3],Bi[3][3]; for(int r=0;r<3;r++){B[r][0]=P[t][a][r];B[r][1]=P[t][b][r];B[r][2]=P[t][c][r];}
      if(!inv3(B,Bi)) continue;
      for(int d4=0;d4<NP[t];d4++){ int v[3],D[3],ok=1;
        for(int i=0;i<3;i++){v[i]=0;for(int j=0;j<3;j++)v[i]^=M(Bi[i][j],P[t][d4][j]); if(!v[i]) ok=0;}
        if(!ok) continue;
        for(int i=0;i<3;i++) D[i]=M(v[i],INV[c4[i]]);
        for(int p=0;p<n&&ok;p++){ int u[3],img[3]; for(int i=0;i<3;i++)u[i]=M(D[i],E[p][i]);
          for(int r=0;r<3;r++)img[r]=M(B[r][0],u[0])^M(B[r][1],u[1])^M(B[r][2],u[2]);
          if(quart(t,img[0],img[1],img[2])) ok=0; }
        if(ok) cnt++; } }
    printf("#{g in PGL_3(F_64): g(%s) = %s} = %ld\n", s?"trace":"new  ", t?"trace":"new  ", cnt); }
  return 0; }
