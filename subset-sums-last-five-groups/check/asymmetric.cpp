// Optional second proof of Lemmas 5 and 6 of the note "The last five groups", without Olson's lemma.
//   asymmetric 45    all asymmetric 7-sets X with |Sigma(X)| <= 22 in the two groups of order 45 lie in a subgroup of index 3
//   asymmetric 125   all asymmetric 13-sets X with |Sigma(X)| <= 62 in the three groups of order 125 have 12 elements in a subgroup of index 5
// Sigma(X) is the set of all subset sums, the empty sum included; one element of each pair {x,-x} is enough, because a change of sign shifts Sigma(X).
// No automorphisms are used.  Build and run:  c++ -std=c++17 -O3 -o asymmetric asymmetric.cpp && ./asymmetric 45 && ./asymmetric 125   (about 20 seconds)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <algorithm>
#include <functional>
#include <string>
using namespace std;
typedef unsigned __int128 B;
struct Group{ vector<int> f; int n; vector<vector<int>> add; vector<int> neg;
  Group(vector<int> t):f(t){ n=1; for(int x:f) n*=x; add.assign(n,vector<int>(n)); neg.assign(n,0);
    auto dec=[&](int c){ vector<int> v; for(int x:f){ v.push_back(c%x); c/=x; } return v; };
    auto enc=[&](const vector<int>&v){ int c=0; for(int i=(int)f.size()-1;i>=0;i--) c=c*f[i]+v[i]; return c; };
    for(int a=0;a<n;a++) for(int b=0;b<n;b++){ auto x=dec(a),y=dec(b); for(size_t i=0;i<f.size();i++) x[i]=(x[i]+y[i])%f[i]; add[a][b]=enc(x); if(add[a][b]==0) neg[a]=b; } }
  string name()const{ string s; for(int x:f) s+=(s.empty()?"C":" x C")+to_string(x); return s; } };
static inline int pc(B x){ return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64)); }
// all subgroups of prime index p, as element lists, found as kernels of homomorphisms onto C_p
vector<vector<char>> index_p(const Group&G,int p){ vector<vector<char>> out; int r=0; vector<int> pos; for(size_t i=0;i<G.f.size();i++) if(G.f[i]%p==0){ pos.push_back(i); r++; }
  int tot=1; for(int i=0;i<r;i++) tot*=p;
  for(int c=1;c<tot;c++){ vector<char> k(G.n); int cnt=0; for(int g=0;g<G.n;g++){ int t=g,val=0,cc=c; size_t j=0; for(size_t i=0;i<G.f.size();i++){ int x=t%G.f[i]; t/=G.f[i]; if(j<pos.size()&&pos[j]==(int)i){ val+=x*(cc%p); cc/=p; j++; } } k[g]=(val%p==0); cnt+=k[g]; }
    if(cnt*p!=G.n) abort(); if(find(out.begin(),out.end(),k)==out.end()) out.push_back(k); } return out; }
void asym(const Group&G,int want,int bound,int p,int inside){
  vector<int> cls; for(int g=1;g<G.n;g++) if(g<G.neg[g]) cls.push_back(g); int m=cls.size();
  // translation by bytes
  int by=(G.n+7)/8; vector<B> T((size_t)m*by*256,0);
  for(int i=0;i<m;i++) for(int b=0;b<by;b++) for(int v=0;v<256;v++){ B r=0; for(int k=0;k<8;k++) if(v>>k&1){ int e=8*b+k; if(e<G.n) r|=(B)1<<G.add[e][cls[i]]; } T[((size_t)i*by+b)*256+v]=r; }
  auto H=index_p(G,p); long long leaves=0,bad=0,nodes=0; vector<int> ch;
  function<void(int,B)> go=[&](int from,B S){ if((int)ch.size()==want){ leaves++; int best=0; for(auto&k:H){ int c=0; for(int i:ch) c+=k[cls[i]]; best=max(best,c); } if(best<inside) bad++; return; }
    for(int i=from;i<=m-(want-(int)ch.size());i++){ B R=S; const B*t=&T[(size_t)i*by*256]; B q=S; for(int b=0;b<by;b++){ R|=t[b*256+(int)(q&255)]; q>>=8; } nodes++; if(pc(R)>bound) continue; ch.push_back(i); go(i+1,R); ch.pop_back(); } };
  go(0,(B)1); printf("%-16s sign classes %d, sets with at most %d sums: %lld, subgroups of index %d: %zu, sets with fewer than %d members in one of them: %lld (steps %lld)\n",G.name().c_str(),m,bound,leaves,p,H.size(),inside,bad,nodes); fflush(stdout); if(bad) exit(1); }
int main(int c,char**v){ string w=c>1?v[1]:"";
  if(w=="45"){ asym(Group({45}),7,22,3,7); asym(Group({15,3}),7,22,3,7); }
  else if(w=="125"){ asym(Group({125}),13,62,5,12); asym(Group({25,5}),13,62,5,12); asym(Group({5,5,5}),13,62,5,12); }
  else { puts("usage: asymmetric 45 | 125"); return 2; } }
