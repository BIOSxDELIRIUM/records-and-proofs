/* cert_alt.c: certificate of the second proof of Theorem 1.1 (Remark 5.4 of paper.tex), from the
   laboratory notes.  Usage: ./cert_alt 4.8 1000 2000 0.043 0   (prints CERTIFIED EMPTY)
   Notation of the second proof: for an axis j, L = l_j / E l_j on K_j (so E L = 1), T = sup L = |K_j|/|K|,
   al = E L^2 = rho_2, be = E L^3 = rho_3; the law of L is compared with the piecewise linear profile
   u_{p,h} (linear from (0,1) to (p,h) and from (p,h) to (T,0)), p = (3 - T h^2)/(1+h).
   Step A encloses al, be, S = be/T^2 (= 3 E_K x_j^2 when max x_j = 1), Sigma = 5 - 3 al/be and
   f = C (al-1) be^2 + 4 be - Sigma^2 on cells in (T, h) by interval arithmetic with outward rounding
   (nextafter after every operation), and drops cells with be <= 1 + b0 or f < 0.
   Step B is a branch and bound over S_1 <= S_2 <= S_3 using V^2 <= S_1 S_2 S_3, A_j = T_j V in [1/2,1],
   s_ij <= min(3/2 - 1/(2 A_j), 5 S_i/T_j), s_ij s_kj <= A_j^2 and s_ij/S_i + s_kj/S_k = Sigma_j;
   its floating-point operations are covered by factors 1 + 1e-12 (relative padding).
   The exact algebra it relies on (the family's closed forms, the n = 2 identity and the Bernstein
   coefficients giving be > 1.043 when al > 1) is alt_exact.py.
   Controls: b0 = 0 (no near-cylinder exclusion) or C = 6 must print NOT CERTIFIED. */
/* Certificate for (U), n=3.  usage: cert3 C nT nh b0 delta
   Step A: for cells (T,h) enclose (outward rounding, mean value form) alpha,beta,S=beta/T^2,Sigma=5-3alpha/beta,f=C(alpha-1)beta^2+4beta-Sigma^2.
           Skip cells with beta<=1+b0 (Lemma Q) or f<0.  Tab[T-cell][S-bin]=min lower bound of Sigma.
   Step B: branch and bound over S1<=S2<=S3: a box survives if for each axis j some T-cell allows  max-sum >= Tab.  delta: assumes D>=-delta (V<=e^{delta/2} sqrt(S1S2S3)). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <float.h>
typedef struct {double lo,hi;} I;
static inline double dn(double x){return nextafter(x,-INFINITY);} static inline double up(double x){return nextafter(x,INFINITY);}
static inline I mk(double a,double b){I r={a,b};return r;} static inline I pt(double a){return mk(a,a);}
static inline I add(I a,I b){return mk(dn(a.lo+b.lo),up(a.hi+b.hi));} static inline I sub(I a,I b){return mk(dn(a.lo-b.hi),up(a.hi-b.lo));}
static inline I mul(I a,I b){double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return mk(dn(fmin(fmin(p,q),fmin(r,s))),up(fmax(fmax(p,q),fmax(r,s))));}
static inline I inv(I a){if(a.lo<=0&&a.hi>=0){fprintf(stderr,"div0\n");exit(2);}return mk(dn(1/a.hi),up(1/a.lo));}
static inline I dv(I a,I b){return mul(a,inv(b));}
static inline I q_(int a,int b){return dv(pt(a),pt(b));}                       /* exact rational enclosure */
typedef struct {I v,t,h;} A;                                                   /* value, d/dT, d/dh */
static inline A cst(I c){A r={c,{0,0},{0,0}};return r;}
static inline A Add(A a,A b){A r={add(a.v,b.v),add(a.t,b.t),add(a.h,b.h)};return r;} static inline A Sub(A a,A b){A r={sub(a.v,b.v),sub(a.t,b.t),sub(a.h,b.h)};return r;}
static inline A Mul(A a,A b){A r={mul(a.v,b.v),add(mul(a.t,b.v),mul(a.v,b.t)),add(mul(a.h,b.v),mul(a.v,b.h))};return r;}
static inline A Inv(A a){I i=inv(a.v),m=sub(pt(0),mul(i,i));A r={i,mul(m,a.t),mul(m,a.h)};return r;} static inline A Div(A a,A b){return Mul(a,Inv(b));}
typedef struct {A a,b,S,Sg,f;} F;
static F eval(I T_,I h_,I C){
  A T={T_,{1,1},{0,0}},h={h_,{0,0},{1,1}},one=cst(pt(1)),k=Sub(one,h),h2=Mul(h,h);
  A p=Div(Sub(cst(pt(3)),Mul(T,h2)),Add(one,h)),r=Sub(T,p),k2=Mul(k,k),p2=Mul(p,p),p3=Mul(p2,p);
  A a1=Mul(p2,Add(Sub(one,Mul(cst(q_(4,3)),k)),Mul(cst(q_(1,2)),k2)));                                     /* 2p^2(1/2-2k/3+k^2/4) */
  A a2=Mul(Mul(h2,r),Sub(Mul(cst(q_(2,3)),T),Mul(cst(q_(1,2)),r)));                                         /* 2h^2 r(T/3-r/4) */
  A b1=Mul(p3,Add(Sub(one,Mul(cst(q_(3,2)),k)),Mul(cst(q_(3,5)),k2)));                                     /* 3p^3(1/3-k/2+k^2/5) */
  A b2=Mul(Mul(h2,r),Add(Sub(Mul(T,T),Mul(cst(q_(3,2)),Mul(T,r))),Mul(cst(q_(3,5)),Mul(r,r))));             /* 3h^2 r(T^2/3-Tr/2+r^2/5) */
  F o; o.a=Add(a1,a2);o.b=Add(b1,b2);o.S=Div(o.b,Mul(T,T));o.Sg=Sub(cst(pt(5)),Mul(cst(pt(3)),Div(o.a,o.b)));
  o.f=Sub(Add(Mul(cst(C),Mul(Sub(o.a,one),Mul(o.b,o.b))),Mul(cst(pt(4)),o.b)),Mul(o.Sg,o.Sg)); return o;}
static I mv(A c,A w,double dT,double dh){I e=add(c.v,add(mul(w.t,mk(-dT,dT)),mul(w.h,mk(-dh,dh)))); return mk(fmax(e.lo,w.v.lo),fmin(e.hi,w.v.hi));}
#define LV 12
static int nT,nh; static float *Tab[LV+1]; static double *Tl,*Th; static const double S0=0.25,SW=0.75; static double delta; static long cnt=0,bad=0,lev[LV+1];
static inline double sl(int l,long i){return S0+SW*(double)i/(double)(1L<<l);}
static int axis(int l,long ij,double Sil,double Sih,double Skl,double Skh,double V){
  const double E=1+1e-12; const float*tb=Tab[l]+ij*(long)nT;
  for(int t=0;t<nT;t++){ float sg=tb[t]; if(sg>90) continue; double Ap=Th[t]*V*E; if(Ap<0.5) continue; if(Ap>1)Ap=1;
    double M=(1.5-.5/Ap)*E,Hi=fmin(M,5*Sih/Tl[t]*E),Hk=fmin(M,5*Skh/Tl[t]*E),A2=Ap*Ap*E;
    double L1=Hi/Sil+fmin(Hk,A2/Hi*E)/Skl,L2=Hk/Skl+fmin(Hi,A2/Hk*E)/Sil,L=fmax(L1,L2)*E; if(L>=sg) return 1;} return 0;}
static void rec(int l,long a,long b,long c){ cnt++; lev[l]++;
  double e=1e-15,S1=sl(l,a)-e,S1h=sl(l,a+1)+e,S2=sl(l,b)-e,S2h=sl(l,b+1)+e,S3=sl(l,c)-e,S3h=sl(l,c+1)+e; double V=sqrt(S1h*S2h*S3h)*delta*(1+1e-12); if(V>1)V=1;
  if(!axis(l,a,S2,S2h,S3,S3h,V))return; if(!axis(l,b,S1,S1h,S3,S3h,V))return; if(!axis(l,c,S1,S1h,S2,S2h,V))return;
  if(l==LV){ if(bad<5)printf("SURVIVES S=%.5f %.5f %.5f\n",S1,S2,S3); bad++; return;}
  for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<2;k++){long x=2*a+i,y=2*b+j,z=2*c+k; if(x<=y&&y<=z) rec(l+1,x,y,z); if(bad>200)return;}}
int main(int ac,char**av){ double Cn=atof(av[1]); nT=atoi(av[2]);nh=atoi(av[3]);double b0=atof(av[4]),dl=atof(av[5]); delta=exp(dl/2)*(dl==0?1:1+1e-12);
  I C=q_((int)lround(Cn*10),10); long NB=1L<<LV; Tl=malloc(nT*8);Th=malloc(nT*8); for(int l=0;l<=LV;l++){Tab[l]=malloc(sizeof(float)*(size_t)nT*(1L<<l));for(long i=0;i<(long)nT*(1L<<l);i++)Tab[l][i]=99;}
  long used=0; double bmin=9;
  for(int t=0;t<nT;t++){ Tl[t]=1+2.0*t/nT;Th[t]=1+2.0*(t+1)/nT; double Tc=(Tl[t]+Th[t])/2,dT=up(fmax(Tc-Tl[t],Th[t]-Tc));
    for(int g=0;g<nh;g++){ double hl=(double)g/nh,hh=(double)(g+1)/nh,hc=(hl+hh)/2,dh=up(fmax(hc-hl,hh-hc));
      if(Th[t]*(1+hh+hh*hh)*(1+1e-14)<3) continue; if(Tl[t]*hl*hl*(1-1e-14)>3) continue;
      F w=eval(mk(Tl[t],Th[t]),mk(hl,hh),C),c=eval(pt(Tc),pt(hc),C); I b=mv(c.b,w.b,dT,dh); if(b.hi<=1+b0) continue; I f=mv(c.f,w.f,dT,dh); if(f.hi<0) continue;
      I S=mv(c.S,w.S,dT,dh),Sg=mv(c.Sg,w.Sg,dT,dh); used++; if(b.lo<bmin)bmin=b.lo;
      long i0=(long)floor((S.lo-S0)/SW*NB-1e-9),i1=(long)floor((S.hi-S0)/SW*NB+1e-9); if(i0<0||S.hi>1.0000001){ if(i1<0||S.lo>1.0000001) {fprintf(stderr,"range\n");} } if(i0<0)i0=0; if(i1>NB-1)i1=NB-1;
      float sv=nextafterf((float)Sg.lo,-1e9f); for(long i=i0;i<=i1;i++){float*q=Tab[LV]+i*(long)nT+t; if(sv<*q)*q=sv;}}}
  for(int l=LV-1;l>=0;l--)for(long i=0;i<(1L<<l);i++)for(int t=0;t<nT;t++)Tab[l][i*nT+t]=fminf(Tab[l+1][2*i*nT+t],Tab[l+1][(2*i+1)*nT+t]);
  printf("C=%g nT=%d nh=%d b0=%g delta=%g cells kept %ld, min beta %.5f\n",Cn,nT,nh,b0,dl,used,bmin); fflush(stdout);
  for(long a=0;a<8;a++)for(long b=a;b<8;b++)for(long c=b;c<8;c++)rec(3,a,b,c);
  printf("boxes %ld, surviving at finest level %ld  => %s\n",cnt,bad,bad?"NOT CERTIFIED":"CERTIFIED EMPTY"); printf("levels:");for(int l=3;l<=LV;l++)printf(" %ld",lev[l]);printf("\n"); return bad!=0;}
