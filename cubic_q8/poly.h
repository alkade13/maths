// Polynomials over F_64 as int arrays, p[i] = coeff of x^i; deg tracked.
static int pdeg(const int *p,int n){ while(n>=0&&!p[n]) n--; return n; }
static int pgcd_deg(const int *a0,int da,const int *b0,int db){ // degree of gcd
  int a[40],b[40]; for(int i=0;i<=da;i++)a[i]=a0[i]; for(int i=0;i<=db;i++)b[i]=b0[i];
  da=pdeg(a,da); db=pdeg(b,db);
  while(db>=0){ // a mod b
    while(da>=db && da>=0){ int f=M(a[da],INV[b[db]]); int s=da-db; for(int i=0;i<=db;i++) a[i+s]^=M(f,b[i]); da=pdeg(a,da-1+1); da=pdeg(a,da); }
    int t[40]; for(int i=0;i<=db;i++)t[i]=b[i]; for(int i=0;i<=da;i++)b[i]=a[i]; for(int i=0;i<=db;i++)a[i]=t[i];
    int tt=da; da=db; db=tt; }
  return da; }
static void pderiv(const int *p,int d,int *q){ for(int i=1;i<=d;i++) q[i-1]=(i&1)?p[i]:0; }
static int squarefree(const int *p,int d){ int q[40]; pderiv(p,d,q); int dq=pdeg(q,d-1); if(dq<0) return 0; return pgcd_deg(p,d,q,dq)==0; }
static int peval(const int *p,int d,int x){ int v=0; for(int i=d;i>=0;i--) v=M(v,x)^p[i]; return v; }
