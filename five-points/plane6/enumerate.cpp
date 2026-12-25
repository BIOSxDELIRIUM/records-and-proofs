// All pairs of different patterns of equal distances on n points (n = 5 or 6) with the same triangles, where both pass two obvious conditions of the plane:
// no four points with all six distances equal; at most two points at given distances (a, b) from two others. One pattern of each class under renaming.
// usage: enumerate POINTS THREADS [-v] > all.txt     -v leaves the two conditions out (for five points this gives the 52 pairs of plane.py)
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned long long u64; typedef array<unsigned char,15> W;
int n; int m; vector<pair<int,int>> PA; int ix[8][8]; vector<vector<unsigned char>> P; vector<array<int,3>> TR; vector<vector<pair<int,int>>> at; bool all_=false;
u64 enc(const W&w,int len){u64 r=0;for(int i=0;i<len;i++)r=r<<4|w[i];return r|((u64)1<<63);}
static W canon(const W&w,int len,const vector<vector<unsigned char>>&Q){W best;best.fill(255);for(auto&p:Q){unsigned char d[16];memset(d,255,16);int k=0;W r;bool less=false,ok=true;for(int i=0;i<len;i++){unsigned char c=w[p[i]];if(d[c]==255)d[c]=k++;r[i]=d[c];if(!less){if(r[i]>best[i]){ok=false;break;}if(r[i]<best[i])less=true;}}if(ok&&less){for(int i=len;i<15;i++)r[i]=0;best=r;}}return best;}
vector<vector<unsigned char>> perms(int v){vector<vector<unsigned char>>R;vector<int>p(v);iota(p.begin(),p.end(),0);do{vector<unsigned char>q;for(int j=1;j<v;j++)for(int i=0;i<j;i++)q.push_back(ix[p[i]][p[j]]);R.push_back(q);}while(next_permutation(p.begin(),p.end()));return R;}
bool plane(const W&w){if(all_)return true;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){int x=w[ix[a][b]];if(w[ix[a][c]]==x&&w[ix[a][d]]==x&&w[ix[b][c]]==x&&w[ix[b][d]]==x&&w[ix[c][d]]==x)return false;}
 for(int u=0;u<n;u++)for(int v=u+1;v<n;v++){unsigned char k[8];int q=0;for(int z=0;z<n;z++)if(z!=u&&z!=v)k[q++]=w[ix[u][z]]<<4|w[ix[v][z]];for(int i=0;i<q;i++){int c=0;for(int j=0;j<q;j++)c+=k[j]==k[i];if(c>2)return false;}}return true;}
int main(int argc,char**argv){n=atoi(argv[1]);int TH=atoi(argv[2]);all_=argc>3;for(int j=1;j<n;j++)for(int i=0;i<j;i++){ix[i][j]=ix[j][i]=PA.size();PA.push_back({i,j});}m=PA.size();P=perms(n);
 at.resize(m);for(int c=0;c<n;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){int e=ix[b][c];TR.push_back({ix[a][b],ix[a][c],e});at[e].push_back({ix[a][b],ix[a][c]});}
 vector<W>L;{W z;z.fill(0);L.push_back(z);}int len=0;
 for(int v=1;v<n;v++){auto Q=perms(v+1);int nl=v*(v+1)/2;vector<unordered_set<u64>>S(TH);vector<vector<W>>out(TH);vector<thread>T;atomic<size_t>nx(0);
  const int SH=256;vector<unordered_set<u64>>G(SH);vector<mutex>M(SH);vector<vector<W>>O(TH);
  for(int t=0;t<TH;t++)T.emplace_back([&,t]{for(size_t i;(i=nx++)<L.size();){W w=L[i];int k0=0;for(int e=0;e<len;e++)k0=max(k0,w[e]+1);function<void(int,int)>go=[&](int e,int k){if(e==nl){W c=canon(w,nl,Q);u64 x=enc(c,nl);int s=(x*0x9E3779B97F4A7C15ULL)>>56;bool nw;{lock_guard<mutex>g(M[s]);nw=G[s].insert(x).second;}if(nw)O[t].push_back(c);return;}for(int c=0;c<=k;c++){w[e]=c;go(e+1,max(k,c+1));}w[e]=0;};go(len,k0);}});
  for(auto&x:T)x.join();L.clear();for(auto&o:O)L.insert(L.end(),o.begin(),o.end());len=nl;fprintf(stderr,"points %d patterns %zu\n",v+1,L.size());}
 vector<W>F;for(auto&w:L)if(plane(w))F.push_back(w);fprintf(stderr,"pass the two conditions %zu\n",F.size());
 sort(F.begin(),F.end());atomic<size_t>nx(0);mutex mu;set<pair<W,W>>pairs;atomic<u64>sol(0);vector<thread>T;auto key=[](int a,int b,int c){if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);return a<<8|b<<4|c;};
 for(int t=0;t<TH;t++)T.emplace_back([&]{vector<int>D(4096);for(size_t i;(i=nx++)<F.size();){const W&w=F[i];int k=0;for(int e=0;e<m;e++)k=max(k,w[e]+1);fill(D.begin(),D.end(),0);for(auto&t:TR)D[key(w[t[0]],w[t[1]],w[t[2]])]++;
   int left[16]={0};for(int e=0;e<m;e++)left[w[e]]++;int rare=-1;for(int x=0;x<4096;x++)if(D[x]&&(rare<0||D[x]<D[rare]))rare=x;int r3[3]={rare>>8,rare>>4&15,rare&15};
   unordered_set<u64>seen;auto orbit=[&](const W&d){for(auto&p:P){W r;r.fill(0);for(int e=0;e<m;e++)r[e]=d[p[e]];seen.insert(enc(r,m));}};orbit(w);W d;d.fill(0);vector<W>found;
   function<void(int)>go=[&](int e){if(e==m){sol++;if(seen.count(enc(d,m)))return;orbit(d);if(plane(d))found.push_back(d);return;}
     for(int c=0;c<k;c++){if(!left[c]||(e<3&&c!=r3[e]))continue;d[e]=c;int z=0;bool ok=true;int ks[8];for(auto&q:at[e]){int x=key(d[q.first],d[q.second],c);if(D[x]==0){ok=false;break;}D[x]--;ks[z++]=x;}if(ok){left[c]--;go(e+1);left[c]++;}while(z)D[ks[--z]]++;}};go(0);
   if(found.empty())continue;vector<array<unsigned char,16>>ren;for(auto&p:P){array<unsigned char,16>s;s.fill(255);int q=0;bool ok=true;for(int e=0;e<m;e++){int c=w[p[e]];if(s[c]==255)s[c]=q++;if(s[c]!=w[e]){ok=false;break;}}if(ok)ren.push_back(s);}sort(ren.begin(),ren.end());ren.erase(unique(ren.begin(),ren.end()),ren.end());
   for(auto&d:found){W cd=canon(d,m,P);if(cd<w)continue;W best;best.fill(255);for(auto&s:ren)for(auto&p:P){W r;r.fill(0);for(int e=0;e<m;e++)r[e]=s[d[p[e]]];if(r<best)best=r;}
     if(!(cd==w)){lock_guard<mutex>g(mu);pairs.insert({w,best});continue;}
     // both patterns of one class: the pair (w,d) is (d,w) after renaming
     W b2;b2.fill(255);for(auto&p:P){array<unsigned char,16>s;s.fill(255);int q=0;bool ok=true;for(int e=0;e<m;e++){int c=d[p[e]];if(s[c]==255)s[c]=q++;if(s[c]!=w[e]){ok=false;break;}}if(!ok)continue;for(auto&p2:P){W r;r.fill(0);for(int e=0;e<m;e++)r[e]=s[w[p2[e]]];if(r<b2)b2=r;}}
     lock_guard<mutex>g(mu);pairs.insert({w,min(best,b2)});}}});
 for(auto&x:T)x.join();map<int,int>by;for(auto&p:pairs){int k=0;for(int e=0;e<m;e++)k=max(k,p.first[e]+1);by[k]++;for(int e=0;e<m;e++)putchar("0123456789abcdef"[p.first[e]]);putchar(' ');for(int e=0;e<m;e++)putchar("0123456789abcdef"[p.second[e]]);putchar('\n');}
 fprintf(stderr,"pairs %zu, by the number of lengths:",pairs.size());for(auto&b:by)fprintf(stderr," %d:%d",b.first,b.second);fprintf(stderr,"\n");}
