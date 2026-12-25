// Grannell-Rosa 1999, the orders 25, 33, 37, 39: a 2-factorization of K_v with M_v - 1 cycles and an automorphism of order 3.
// Points: f fixed (0..f-1), then m orbits {f+3i, f+3i+1, f+3i+2}. v = f + 3m. f = 7 if v = 1 mod 6, f = 9 if v = 3 mod 6.
// Fixed factors: (f-1)/2 = 3 or 4; the last one, S, has a hexagon on two orbits. The others come in threes from base factors found by annealing.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <chrono>
#include <algorithm>
#include <string>
#include <array>
using namespace std; typedef unsigned long long u64; typedef vector<array<int,2>> Edges;
static u64 s0,s1; static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static inline int R(int n){return (int)(((rnd()>>32)*(u64)n)>>32);} static inline double U(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int v,f,m,NO; int oid[40][40];
int rot(int x,int t){return x<f?x:f+(x-f)/3*3+((x-f)%3+t)%3;}
struct Fixed{vector<Edges> fac; vector<char> used;};
bool trans(vector<int> o,Edges&E,vector<char>&used){ // triangles over three orbits, all three rotations
  for(int t=0;t<30;t++){int a=f+3*o[0],b=f+3*o[1]+R(3),c=f+3*o[2]+R(3);int x=oid[a][b],y=oid[b][c],z=oid[a][c];if(used[x]||used[y]||used[z])continue;used[x]=used[y]=used[z]=1;
    for(int r=0;r<3;r++){E.push_back({rot(a,r),rot(b,r)});E.push_back({rot(b,r),rot(c,r)});E.push_back({rot(a,r),rot(c,r)});}return true;}return false;}
bool own(int i,Edges&E,vector<char>&used){int a=f+3*i,x=oid[a][a+1];if(used[x])return false;used[x]=1;E.push_back({a,a+1});E.push_back({a+1,a+2});E.push_back({a,a+2});return true;}
bool hexa(int i,int j,Edges&E,vector<char>&used){int d=R(3),e=(d+1)%3,a=f+3*i,b=f+3*j;int x=oid[a][b+d],y=oid[a][b+e];if(used[x]||used[y])return false;used[x]=used[y]=1;
  for(int r=0;r<3;r++){E.push_back({rot(a,r),rot(b+d,r)});E.push_back({rot(a,r),rot(b+e,r)});}return true;}
vector<Edges> small; // the fixed factors on the fixed points
bool mk(Fixed&F){int k=(f-1)/2;F.used.assign(NO,0);F.fac.assign(k,Edges());
  for(int q=k-1;q>=0;q--){Edges E=small[q];vector<int>p(m);for(int i=0;i<m;i++)p[i]=i;for(int i=m-1;i>0;i--)swap(p[i],p[R(i+1)]);int at=0;
    if(q==k-1){if(!hexa(p[0],p[1],E,F.used))return false;at=2;}
    int left=m-at,singles=left%3+(left>=5&&R(4)==0?3:0);if(singles>left)singles=left%3;
    for(int i=0;i<singles;i++)if(!own(p[at++],E,F.used))return false;
    while(at<m){if(!trans({p[at],p[at+1],p[at+2]},E,F.used))return false;at+=3;}F.fac[q]=E;}
  return true;}
int main(int c,char**a){v=atoi(a[1]);double secs=atof(a[2]);u64 seed=c>3?atoll(a[3]):1;double hot=c>4?atof(a[4]):0.55,cold=c>5?atof(a[5]):0.16;double per=c>6?atof(a[6]):3e7;
  s0=seed*0x9E3779B97F4A7C15ULL+1;s1=seed*0xD1B54A32D192ED03ULL+7;for(int i=0;i<50;i++)rnd();
  f=v%6==1?7:9;m=(v-f)/3;NO=0;for(int i=0;i<f;i++)for(int j=0;j<m;j++){for(int r=0;r<3;r++)oid[i][f+3*j+r]=oid[f+3*j+r][i]=NO;NO++;}
  for(int i=0;i<m;i++){for(int x=0;x<3;x++)for(int y=0;y<3;y++)if(x!=y)oid[f+3*i+x][f+3*i+y]=NO;NO++;for(int j=i+1;j<m;j++)for(int d=0;d<3;d++){for(int x=0;x<3;x++){int A=f+3*i+x,B=f+3*j+(x+d)%3;oid[A][B]=oid[B][A]=NO;}NO++;}}
  if(f==9){int L[4][3][3]={{{0,1,2},{3,4,5},{6,7,8}},{{0,3,6},{1,4,7},{2,5,8}},{{0,4,8},{1,5,6},{2,3,7}},{{0,5,7},{1,3,8},{2,4,6}}};for(auto&q:L){Edges E;for(auto&t:q){E.push_back({t[0],t[1]});E.push_back({t[1],t[2]});E.push_back({t[0],t[2]});}small.push_back(E);}}
  else{ // K_7 = three times (triangle + 4-cycle)
    vector<Edges> all;for(int x=0;x<7;x++)for(int y=x+1;y<7;y++)for(int z=y+1;z<7;z++){vector<int>r;for(int i=0;i<7;i++)if(i!=x&&i!=y&&i!=z)r.push_back(i);int P[3][4]={{0,1,2,3},{0,1,3,2},{0,2,1,3}};for(auto&p:P){Edges E={{x,y},{y,z},{x,z}};for(int i=0;i<4;i++)E.push_back({r[p[i]],r[p[(i+1)%4]]});all.push_back(E);}}
    auto mask=[](const Edges&E){u64 M=0;for(auto&e:E){int x=min(e[0],e[1]),y=max(e[0],e[1]);M|=1ULL<<(x*7+y);}return M;};
    for(size_t i=0;i<all.size()&&small.empty();i++)for(size_t j=i+1;j<all.size()&&small.empty();j++)if(!(mask(all[i])&mask(all[j])))for(size_t k=j+1;k<all.size();k++)if(!((mask(all[i])|mask(all[j]))&mask(all[k]))){small={all[i],all[j],all[k]};break;}
    if(small.empty()){puts("no K7");return 3;}}
  int B=((v-1)/2-(f-1)/2)/3,n=3*m;vector<Edges> tmpl(1); // slots 0..n-1 of a base factor hold moved points, -1-i is the fixed point i
  Edges&T=tmpl[0];int s=0;for(int i=0;i<f;i++){T.push_back({-1-i,s});T.push_back({-1-i,s+1});T.push_back({s,s+1});s+=2;}
  if(f==7){for(int i=0;i<4;i++)T.push_back({s+i,s+(i+1)%4});s+=4;}while(s<n){T.push_back({s,s+1});T.push_back({s+1,s+2});T.push_back({s,s+2});s+=3;}
  vector<vector<int>> nb(n);for(auto&e:T){if(e[0]>=0)nb[e[0]].push_back(e[1]);if(e[1]>=0)nb[e[1]].push_back(e[0]);}
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int best=999;long runs=0;
  while(el()<secs){Fixed F;while(!mk(F));vector<vector<int>> P(B,vector<int>(n));for(auto&p:P){for(int i=0;i<n;i++)p[i]=f+i;for(int i=n-1;i>0;i--)swap(p[i],p[R(i+1)]);}
    vector<int> cnt(NO);for(int o=0;o<NO;o++)cnt[o]=F.used[o];auto pt=[&](vector<int>&p,int x){return x<0?-1-x:p[x];};int cost=0;for(auto&p:P)for(auto&e:T)if(cnt[oid[pt(p,e[0])][pt(p,e[1])]]++)cost++;
    double t=hot;double mul=pow(cold/hot,1.0/(per/4096));runs++;int low=cost;
    for(double it=0;it<per&&cost;it+=4096){double lim[8];for(int d=0;d<8;d++)lim[d]=exp(-d/t);
      for(int z=0;z<4096&&cost;z++){auto&p=P[R(B)];int x=R(n),y=R(n);if(x==y)continue;int px=p[x],py=p[y],d=0;int od[4],nw[4],k=0;
        for(int w:nb[x])if(w!=y){int q=pt(p,w);od[k]=oid[px][q];nw[k++]=oid[py][q];}for(int w:nb[y])if(w!=x){int q=pt(p,w);od[k]=oid[py][q];nw[k++]=oid[px][q];}
        for(int i=0;i<k;i++)if(--cnt[od[i]]>0)d--;for(int i=0;i<k;i++)if(cnt[nw[i]]++>0)d++;
        if(d<=0||(d<8&&U()<lim[d])){p[x]=py;p[y]=px;cost+=d;if(cost<low)low=cost;}else{for(int i=0;i<k;i++)cnt[nw[i]]--;for(int i=0;i<k;i++)cnt[od[i]]++;}}
      t*=mul;if(el()>secs)break;}
    if(low<best){best=low;fprintf(stderr,"v=%d seed=%llu: %d uncovered, run %ld, %.1f s\n",v,seed,best,runs,el());}
    if(!cost){printf("{\"v\": %d, \"factors\": [",v);bool first=true;auto out=[&](const Edges&E){printf("%s[",first?"":", ");first=false;for(size_t i=0;i<E.size();i++)printf("%s[%d, %d]",i?", ":"",min(E[i][0],E[i][1]),max(E[i][0],E[i][1]));printf("]");};
      for(auto&E:F.fac)out(E);for(auto&p:P)for(int r=0;r<3;r++){Edges E;for(auto&e:T)E.push_back({rot(pt(p,e[0]),r),rot(pt(p,e[1]),r)});out(E);}printf("]}\n");fprintf(stderr,"v=%d FOUND, run %ld, %.1f s\n",v,runs,el());return 0;}}
  fprintf(stderr,"v=%d seed=%llu: not found, best %d, runs %ld\n",v,seed,best,runs);return 1;}
