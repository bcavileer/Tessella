// count rows windows with L zeros in the 0/1 Gilbreath (rule 102) triangle; random restarts + flips
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N,L; unsigned char a[8000],r[8000];
int bad(void){ int c=0; memcpy(r,a,N); for(int i=0;i<N;i++){ int n=N-i, run=0; for(int j=0;j<n;j++){ run = r[j]?0:run+1; if(run>=L) c++; } for(int j=0;j+1<n;j++) r[j]^=r[j+1]; } return c; }
int main(int argc,char**argv){ L=atoi(argv[1]); N=73*L+4; srand(atoi(argv[2]));
 for(int j=0;j<N;j++) a[j]=rand()&1; int b=bad();
 for(long it=0; it<200000 && b>0; it++){ int j=rand()%N; a[j]^=1; int c=bad(); if(c<=b) b=c; else a[j]^=1; }
 printf("L=%d N=%d bad=%d\n",L,N,b); if(b==0){ for(int j=0;j<N;j++) putchar('0'+a[j]); putchar('\n'); } }
