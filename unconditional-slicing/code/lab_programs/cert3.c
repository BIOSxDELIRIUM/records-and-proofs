// cert3.c: the original C program of the laboratory notes for Proposition 5.3 of paper.tex.
// Usage: ./cert3 X0 M [THRESHOLD]   (paper: ./cert3 0.08 4000; it prints CERTIFIED)
// Statement checked: no three points (th_j, c_j) in [0,1]^2 with p_j^2 >= 1 + X0 and, for every j,
//   p_j >= sqrt(alpha_i alpha_k)/2  and  Phi(alpha_i, alpha_k; min(1, p_j/sqrt(alpha_i alpha_k))) + z_j >= THRESHOLD (= 5).
// g1, g2, g3 of the family G*(th, c) are formula (3.2) of the paper (function g below).
// Differences from prop_finite_check.py: double precision with a padding of 1e-9 instead of outward
// rounding, M x M rectangles, and a sharper bound for Phi over a box of (alpha_i, alpha_k), which uses
// that for x <= y and eta = p/sqrt(xy) in [1/2,1]:
//   d/dx Phi(x, y; eta) = 1 - eta - (y/x)/(4 eta) <= -(2 eta - 1)^2/(4 eta) <= 0,
//   d/dy Phi(x, y; eta) = 3/2 - 3/(4 eta) - (x/y) eta (2 eta - 1) <= 3/4,
// and Phi = x + y where sqrt(xy) <= p.  (Checked by differentiation; not needed by the paper's proof.)
// Controls: ./cert3 0.08 4000 4.99 and ./cert3 0 4000 must print NOT CERTIFIED.
// Certificate for n=3 (see RESULT.md, Section 5). Shows: there are no three chord laws (th_j,c_j), p_j^2>=1+X0, with for every j
//   p_j >= (1/2) sqrt(al_i al_k)   and   Phi(al_i,al_k; min(1,p_j/sqrt(al_i al_k))) + z_j >= 5 .
// All bounds are one-sided: every rectangle in (th,c) is bounded by monotonicity of g_k; every box in alpha by Lemma 9. PAD covers rounding.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define LEV 12
#define N (1<<LEV)
#define PB 4096
#define PAD 1e-9
static double A0=1.0-1e-6, W; static double P0,PW; static double X0,TH=5;
static void g(double th,double c,double*a,double*b,double*d){ double y=1-th*c,w=1-c,yy=y*y,c2=c*c,c3=c2*c;
 *a=c-th*c2+th*th*c3/3+yy*w/3; *b=c2-4*th*c3/3+th*th*c2*c2/2+2*yy*w*(1./3-w/4); *d=c3-1.5*th*c2*c2+.6*th*th*c2*c3+3*yy*w*(1./3-w/2+w*w/5);}
typedef struct{int n;float*P;float*Z;}lst; static lst*L[LEV+1];
static double lo(int l,int m){return A0+W*(double)m*(N>>l)-PAD;} static double hi(int l,int m){return A0+W*(double)(m+1)*(N>>l)+PAD;}
// upper bound of max over law cell j of Phi+z ; returns 1 if it is <5 for all corners
static int dead(int l,int mj,int mi,int mk){ double li=lo(l,mi),ui=hi(l,mi),lk=lo(l,mk),uk=hi(l,mk); if(mi>mk){double t=li;li=lk;lk=t;t=ui;ui=uk;uk=t;int s=mi;mi=mk;mk=s;}
 double s=sqrt(li*lk),lip=.75*((uk-lk)+(mi==mk?(ui-li):0)); lst*q=&L[l][mj];
 for(int r=0;r<q->n;r++){ double P=q->P[r],Z=q->Z[r]; if(P<.5*s-PAD) continue; double F;
  if(P<=s){double e=P/s; if(e<.5)e=.5; F=li*(1-2*e+2*e*e)+lk*(1.5-.5/e)+lip;} else F=ui+uk;
  if(F+Z+PAD>=TH) return 0;} return 1;}
static long long cnt[LEV+1],bad; static int bl[3];
static void rec(int l,int a,int b,int c){ cnt[l]++; if(!L[l][a].n||!L[l][b].n||!L[l][c].n) return;
 if(dead(l,a,b,c)||dead(l,b,a,c)||dead(l,c,a,b)) return;
 if(l==LEV){ if(!bad){bl[0]=a;bl[1]=b;bl[2]=c;} bad++; return;}
 for(int x=0;x<2;x++)for(int y=0;y<2;y++)for(int z=0;z<2;z++){int p=2*a+x,q=2*b+y,r=2*c+z; if(p<=q&&q<=r&&bad<1000000) rec(l+1,p,q,r);} }
int main(int ac,char**av){ X0=atof(av[1]); int M=atoi(av[2]); if(ac>3)TH=atof(av[3]); W=(10./3-1+2e-6)/N; P0=sqrt(1+X0)-1e-6; PW=(sqrt(2.7)+1e-3-P0)/PB;
 float*Zm=malloc(sizeof(float)*(size_t)N*PB); for(size_t i=0;i<(size_t)N*PB;i++)Zm[i]=-1; long long used=0;
 double*lo_=malloc(sizeof(double)*3*(M+1)),*up_=malloc(sizeof(double)*3*(M+1));
 // row of corners: g at (th_i, c_k)
 double*G0=malloc(sizeof(double)*3*(M+1)),*G1=malloc(sizeof(double)*3*(M+1));
 for(int i=0;i<=M;i++) g((double)i/M,0,&G0[3*i],&G0[3*i+1],&G0[3*i+2]);
 for(int k=0;k<M;k++){ for(int i=0;i<=M;i++) g((double)i/M,(double)(k+1)/M,&G1[3*i],&G1[3*i+1],&G1[3*i+2]);
  for(int i=0;i<M;i++){ double*lw=&G0[3*(i+1)],*up=&G1[3*i]; // g decreasing in th, increasing in c
   double p2=up[2]/(lw[0]*lw[0]*lw[0])+PAD; if(p2<1+X0) continue; double p=sqrt(p2)+PAD; double z=3*up[0]*up[1]/lw[2]+PAD;
   double al=lw[0]/up[2]-PAD, ah=up[0]/lw[2]+PAD; if(al<1)al=1; if(ah>10./3)ah=10./3; if(p>sqrt(2.7))p=sqrt(2.7)+PAD; if(z>3)z=3+PAD;
   int m0=(int)floor((al-A0)/W-1e-6),m1=(int)floor((ah-A0)/W+1e-6); if(m0<0)m0=0; if(m1>N-1)m1=N-1; int pb=(int)floor((p-P0)/PW+1e-6); if(pb<0)pb=0; if(pb>=PB)pb=PB-1;
   float zf=nextafterf((float)z,10.f); used++; for(int m=m0;m<=m1;m++){float*t=&Zm[(size_t)m*PB+pb]; if(zf>*t)*t=zf;} }
  double*t=G0;G0=G1;G1=t; }
 for(int l=LEV;l>=0;l--){ int n=1<<l; L[l]=malloc(sizeof(lst)*n); for(int m=0;m<n;m++){ float*t=&Zm[(size_t)m*PB]; int c=0; float mx=-1; static float TP[PB],TZ[PB];
   for(int b=PB-1;b>=0;b--) if(t[b]>mx){mx=t[b]; TP[c]=nextafterf((float)(P0+PW*(b+1)+PAD),10.f); TZ[c]=mx; c++;}
   L[l][m].n=c; L[l][m].P=malloc(4*c+4); L[l][m].Z=malloc(4*c+4); memcpy(L[l][m].P,TP,4*c); memcpy(L[l][m].Z,TZ,4*c);}
  if(l) for(int m=0;m<n/2;m++) for(int b=0;b<PB;b++){ float u=Zm[(size_t)(2*m)*PB+b],v=Zm[(size_t)(2*m+1)*PB+b]; Zm[(size_t)m*PB+b]=u>v?u:v; } }
 rec(0,0,0,0);
 printf("TH=%g ",TH); printf("X0=%g grid=%d rectangles=%lld nodes per level:",X0,M,used); for(int l=0;l<=LEV;l++)printf(" %lld",cnt[l]); printf("\nunresolved boxes at finest level: %lld\n",bad);
 if(bad)printf("first: alpha %.4f %.4f %.4f\n",lo(LEV,bl[0]),lo(LEV,bl[1]),lo(LEV,bl[2])); printf(bad?"NOT CERTIFIED\n":"CERTIFIED\n"); return 0;}
