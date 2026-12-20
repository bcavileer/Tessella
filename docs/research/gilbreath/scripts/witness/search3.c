// search top rows over {0,1,2}: (ii) no zero run >= L in any row; (iii) no {0,2} run >= K in rows <= DEP;
// maximize the deepest row that still contains a 2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=880,L=12,K=12,DEP=828; unsigned char a[1000],r[1000];
int eval(int *deep){ int viol=0; *deep=-1; memcpy(r,a,N);
 for(int i=0;i<N;i++){ int n=N-i,z=0,t=0,has2=0;
  for(int j=0;j<n;j++){ int v=r[j]; z=v?0:z+1; t=(v==1)?0:t+1; if(z>=L) viol++; if(i<=DEP && t>=K) viol++; if(v==2) has2=1; }
  if(has2) *deep=i;
  for(int j=0;j+1<n;j++){ int d=r[j]-r[j+1]; r[j]=d<0?-d:d; } }
 return viol; }
int main(int argc,char**argv){ srand(atoi(argv[1])); long iters=atol(argv[2]);
 FILE*f=fopen(argv[3],"r"); for(int j=0;j<N;j++){ int c=fgetc(f); a[j]=c-'0'; } fclose(f);
 int deep; int v=eval(&deep); fprintf(stderr,"start viol=%d deep=%d\n",v,deep); int best=deep;
 for(long it=0;it<iters;it++){ int j=rand()%N, old=a[j]; int nv=rand()%3; if(nv==old) continue; a[j]=nv;
  int d2; int v2=eval(&d2); if(v2==0 && d2>=best){ best=d2; } else a[j]=old; }
 v=eval(&deep); fprintf(stderr,"end viol=%d deep=%d\n",v,deep); for(int j=0;j<N;j++) putchar('0'+a[j]); putchar('\n'); }
