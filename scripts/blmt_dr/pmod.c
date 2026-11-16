// Independent p(n) mod M via Euler pentagonal recurrence. usage: pmod N M out.bin
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){ long N=atol(v[1]); uint64_t M=strtoull(v[2],0,10);
 uint32_t *p=malloc((N+1)*sizeof(uint32_t)); p[0]=1%M;
 for(long n=1;n<=N;n++){ int64_t s=0;
  for(long k=1;;k++){ long g1=k*(3*k-1)/2; if(g1>n)break; long g2=k*(3*k+1)/2;
   int64_t t=p[n-g1]; if(g2<=n) t+=p[n-g2];
   if(k&1) s+=t; else s-=t; s%= (int64_t)M; }
  if(s<0)s+=M; p[n]=(uint32_t)s; }
 FILE*f=fopen(v[3],"wb"); fwrite(p,4,N+1,f); fclose(f); return 0; }
