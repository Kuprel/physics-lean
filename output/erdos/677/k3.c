// integral points on y^3 - y = 2(x^3 - x), 2 <= x <= X  (k=3 case of #677: x=n+2 even, y=m+2 odd, y>=x+3)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
int main(int c,char**v){ long X=atol(v[1]); long found=0;
 for(long x=2;x<=X;x++){ i128 R=(i128)2*((i128)x*x*x - x); long y0=(long)cbrtl((long double)R);
   for(long y=y0-2;y<=y0+2;y++){ if(y<0) continue; i128 L=(i128)y*y*y - y; if(L==R){ printf("x=%ld y=%ld  (n=%ld m=%ld)\n",x,y,x-2,y-2); found++; } } }
 printf("done X=%ld found=%ld\n",X,found); }
