/* Stage 401: DENSITY of the predicted σ₁-dance halting set. The phase-1 map F of Stage 400
   (probes/stage400_sigma1_decoded.py) in C, for speed: for each k, iterate F from (k−1, k−2, k−2, k−3)
   until the clock c reaches 0 and count the k whose ending has a·b = 0 (the halting criterion, exact
   for k ≤ 400 up to k ∈ {4, 6, 15}). Prints the count per bucket and writes halting.txt (k a b d).
   Build and run:  cc -O2 -o /tmp/dance probes/stage401_dance_density.c && /tmp/dance 100000 10000
   Outcome (k ≤ 10^5): 1,549 predicted halting k; per 10^4: 477 190 138 142 130 104 108 102 89 69 —
   H(K) grows like √K, density → 0. No orbit meets the degenerate (a = 0, d = 0) state ("BAD"). */
#include <stdio.h>
#include <stdlib.h>
typedef long long L;
static void T(L p,L q,L s,L*x,L*y){ if(p<=q&&p<=s){*x=q-p;*y=s-p;} else if(q<p&&q<=s){*x=s-q;*y=p-q-1;} else {*x=p-s-1;*y=q-s-1;} }
int main(int argc,char**argv){
  L K=atoll(argv[1]); L cnt=0, bucket=atoll(argv[2]), bc=0;
  FILE*f=fopen("halting.txt","w");
  for(L k=3;k<=K;k++){
    L a=k-1,b=k-2,c=k-2,d=k-3,x,y;
    while(c>0){
      if(a>=1&&b>=1){T(a-1,b-1,c-1,&x,&y);a=x;b=y;c=c-1;}
      else if(a==0&&b>=1){ if(d==0){fprintf(stderr,"BAD k=%lld\n",k);break;} T(b-1,c-1,d-1,&x,&y);a=x;b=y;c=c-1;d=d-1;}
      else if(a==0&&b==0){L na=c,nb=d;a=na;b=nb;c=c-1;d=d-1;}
      else {L na=c,nb=a-1;a=na;b=nb;c=c-1;}
    }
    if(a==0||b==0){cnt++;bc++;fprintf(f,"%lld %lld %lld %lld\n",k,a,b,d);}
    if(k%bucket==0){printf("%lld %lld\n",k,bc);bc=0;}
  }
  fclose(f); printf("total %lld\n",cnt); return 0;
}
