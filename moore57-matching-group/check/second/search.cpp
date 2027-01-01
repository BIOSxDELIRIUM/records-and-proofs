// Reproducible packing search. Compile with -O3 -std=c++17 (keep assertions).
// ./search <group> <degree> <target> <class> <first orbit> <end or -1> [excluded classes ...]
// Group 'half' restricts N to L union FD L, retaining the symmetry group of N.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef __APPLE__
#include <pthread/qos.h>
#endif
using namespace std;
using U=uint64_t;
using Byte=uint8_t;
constexpr int M=56;
int n,target;
bool halfGroup=false;
struct Perm{
    Byte a[M]={};
    Byte operator[](int i) const {return a[i];}
    bool operator==(const Perm& h)const {return !memcmp(a,h.a,M);}
};
struct Hash {
    size_t operator()(const Perm& p)const{
        U v; memcpy(&v,p.a,8); return v*11995408973635179863ULL;
    }
};
Perm operator*(const Perm&g,const Perm&h){
    Perm p;
    for(int x=0;x<n;x++) p.a[x]=g[h[x]];
    return p;
}
Perm inv(const Perm&g){
    Perm p;
    for(int x=0;x<n;x++)p.a[g[x]]=x;
    return p;
}
bool der(const Perm& g){
    for(int x=0;x<n;x++) if(x==g[x])return false;
    return true;
}
vector<Perm> G,I;
unordered_map<Perm,int,Hash> indexOf;
vector<int> cls;
vector<vector<int>> byClass;
int idx(const Perm& p){return indexOf.at(p);}
void load(string name){
    ifstream in(name+".bin",ios::binary);
    assert(in);
    Perm p;
    while(in.read((char*)p.a,n)){
        Perm z=p;
        sort(z.a,z.a+n);
        for(int i=0;i<n;i++)assert(z[i]==i);
        assert(!indexOf.count(p));
        indexOf[p]=G.size();
        G.push_back(p);
        I.push_back(inv(p));
    }
    assert(!G.empty()&&in.gcount()==0);
    for(int i=0;i<n;i++)assert(G[0][i]==i);
    cls.assign(G.size(),-1);
    for(int i=0;i<(int)G.size();i++)if(cls[i]<0){
        int c=byClass.size(); byClass.emplace_back();
        for(int j=0;j<(int)G.size();j++){
            int k=idx(G[j]*G[i]*I[j]);
            if(cls[k]<0){
                byClass.back().push_back(k);
                cls[k]=c;
            }
            assert(cls[k]==c);
        }
    }
    for(int i=0;i<(int)G.size();i++)assert(cls[idx(I[i])]==cls[i] || name!="N");
    if(name=="N"){
        assert(G.size()==80640);
        ifstream file("C.bin",ios::binary);
        for(int i=0;i<(int)G.size();i++)assert(file.get()==cls[i]);
        for(int i=0;i<20160;i++)if(der(G[i]))assert(cls[i]==3||cls[i]==4);
    }
}
struct Iso{
    Perm a,b;
    bool rev;
    int image(int i)const{return idx(a*(rev?I[i]:G[i])*b);}
};
vector<int> V;
vector<int> beginOrbit,orderOrbit;
vector<U> rows;
int m,w;
U *adj(int v){return rows.data()+size_t(v)*w;}
int pc(U a){return __builtin_popcountll(a);}
int lo(U a){return __builtin_ctzll(a);}
vector<Byte> xy[M];
int chosen[M+1];
U used[M+1][M];
vector<U> bits[M+1];
vector<int> active[M+1];
unsigned long long nodes[M+1],tested[M+1];
int deficit;
double t0;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
void report(int h){
    printf("orbit %d time %.3f cpu %.3f nodes",h,now()-t0,double(clock())/CLOCKS_PER_SEC);
    for(int d=3;d<=target && nodes[d];d++)printf(" %llu",nodes[d]);
    printf(" expanded");
    for(int d=3;d<=target && tested[d];d++)printf(" %llu",tested[d]);
    puts(""); fflush(stdout);
}
void prepare(int c,vector<int> forbidden){
    int r=byClass.at(c)[0];
    assert(der(G[r]));
    chosen[0]=0;chosen[1]=r;
    vector<Iso> stab;
    for(int j=0;j<(int)G.size();j++)for(int sw:{0,r})for(bool rev:{false,true}){
        Iso h{G[j],I[j]*G[sw],rev};
        if(h.image(r)==(sw?0:r))stab.push_back(h);
    }
    vector<int> bad;
    vector<bool> ok(G.size());
    for(int i=0;i<(int)G.size();i++)ok[i]=der(G[i]);
    for(int f:forbidden)for(int p:byClass.at(f)){
        bad.push_back(p);
        ok[p]=false;
    }
    for(int i=0;i<(int)G.size();i++)assert(ok[i]==ok[idx(I[i])]);
    assert(ok[r]);
    vector<bool> eligible(G.size()),taken(G.size());
    for(int i=0;i<(int)G.size();i++){
        if(halfGroup && i/20160!=0 && i/20160!=3)continue;
        eligible[i]=ok[i]&&ok[idx(I[r]*G[i])];
    }
    vector<vector<int>> orbits;
    for(int i=0;i<(int)G.size();i++)if(eligible[i]&&!taken[i]){
        vector<int> o;
        for(const auto&h:stab){
            int j=h.image(i);assert(eligible[j]);
            if(!taken[j]){taken[j]=true;o.push_back(j);}
        }
        assert(!o.empty());
        sort(o.begin(),o.end());
        orbits.push_back(std::move(o));
    }
    stable_sort(orbits.begin(),orbits.end(),[](auto& a,auto& b){return a.size()>b.size();});
    for(auto&o:orbits){
        beginOrbit.push_back(V.size());
        V.insert(V.end(),o.begin(),o.end());
    }
    m=V.size();w=(m+63)/64;
    printf("class %d size %zu r %d symmetry %zu candidates %d orbits %zu\n",c,byClass[c].size(),r,stab.size(),m,orbits.size());fflush(stdout);
    vector<int> local(G.size(),-1);
    for(int i=0;i<m;i++)local[V[i]]=i;
    rows.resize(size_t(w)*m);
    vector<U> cell(n*n*w);
    for(int x=0;x<n;x++){
        xy[x].resize(m);
        for(int i=0;i<m;i++){
            int y=xy[x][i]=G[V[i]][x];
            cell[(x*n+y)*w+i/64]|=U(1)<<(i%64);
        }
    }
    for(int i=0;i<m;i++){
        U *a=adj(i);
        for(int x=0;x<n;x++){
            U *b=cell.data()+(x*n+xy[x][i])*w;
            for(int j=0;j<w;j++)a[j]|=b[j];
        }
        for(int p:bad){
            int v=local[idx(G[V[i]]*G[p])];
            if(v>=0)a[v/64]|=U(1)<<(v%64);
        }
        for(int j=0;j<w;j++)a[j]=~a[j];
        if(m%64)a[w-1]&=(U(1)<<(m%64))-1;
    }
    for(int d=0;d<=target;d++){bits[d].resize(w);active[d].resize(m);}
    for(int x=0;x<n;x++)used[2][x]=(U(1)<<x)|(U(1)<<G[r][x]);
    // Least common neighbours first within each orbit size.
    vector<pair<pair<int,int>,int>> rank;
    for(int h=0;h<int(beginOrbit.size());h++){
        int i=beginOrbit[h],s=(h+1<int(beginOrbit.size())?beginOrbit[h+1]:m)-i;
        int count=0;
        for(int j=0;j<w;j++)count+=pc(adj(i)[j]);
        rank.push_back({{-s,count},h});
    }
    sort(rank.begin(),rank.end());
    for(auto k:rank)orderOrbit.push_back(k.second);
    printf("ready %.3f\n",now()-t0);fflush(stdout);
}
void verify(int d){
    if(halfGroup)for(int i=0;i<d;i++)assert(chosen[i]/20160==0||chosen[i]/20160==3);
    for(int i=0;i<d;i++)for(int j=0;j<i;j++)assert(der(I[chosen[i]]*G[chosen[j]]));
    printf("FOUND size %d indices",d);for(int i=0;i<d;i++)printf(" %d",chosen[i]);puts("");
    report(-1);
    exit(0);
}
void explore(int d);
inline void descend(int d,int v){
    chosen[d]=V[v];
    if(d+1==target)verify(d+1);
    U *b=bits[d+1].data(),*a=adj(v),*old=bits[d].data();
    for(int i=0;i<w;i++)b[i]=old[i]&a[i];
    for(int x=0;x<n;x++)used[d+1][x]=used[d][x]|(U(1)<<G[chosen[d]][x]);
    explore(d+1);
}
// Seek a row with a cheap set of deficit+1 unused cells. Early stops only
// influence the choice of row. Even a nonminimal choice gives a valid split.
void explore(int d){
    ++nodes[d];
    int *q=active[d].data(),len=0;
    for(int i=0;i<w;i++)for(U z=bits[d][i];z;z&=z-1)q[len++]=i*64+lo(z);
    if(len<target-d)return;
    int best=len+1,bx=-1;
    U mask=0;
    for(int x=0;x<n;x++){
        if(len<245 && x<5){
            U z=used[d][x],t=0;
            auto y=xy[x].data();
            for(int j=0;j<len;j++){
                U a=U(1)<<y[q[j]];
                t|=a&z;z|=a;
            }
            U left=(U(1)<<n)-1;
            U empty=left^z;
            int k=pc(empty);
            if(k>deficit)return;
            U one=z&~(used[d][x]|t);
            if(pc(one)+k>deficit){
                for(int i=k;i<=deficit;i++){empty|=one&-one;one&=one-1;}
                if(deficit+1-k<best){
                    best=deficit+1-k;mask=empty;bx=x;
                }
                break;
            }
        }
        int f[64]={};
        auto y=xy[x].data();
        for(int j=0;j<len;j++)++f[y[q[j]]];
        U free=((U(1)<<n)-1)^used[d][x];
        int cost=0;U take=0;
        for(int k=0;k<=deficit;k++){
            int low=len+1,b=-1;
            for(U z=free;z;z&=z-1){
                int l=lo(z);
                if(f[l]<low){low=f[l];b=l;if(!low)break;}
            }
            assert(b>=0);
            U z=U(1)<<b;
            free^=z;take|=z;cost+=low;
            if(cost>=best)break;
        }
        if(cost<best){best=cost;bx=x;mask=take;}
        if(!best)return;
        if(best==1 || (best<=2 && len<460) || (best<=3 && len<340))break;
    }
    ++tested[d];
    assert(bx>=0);
    for(int j=0;j<len;j++){
        int v=q[j];
        if((mask>>xy[bx][v])&1){
            bits[d][v/64]&=~(U(1)<<(v%64));
            descend(d,v);
        }
    }
}
int main(int argc,char**argv){
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_DEFAULT,-10);
#endif
    assert(argc>=7);
    t0=now();n=atoi(argv[2]);target=atoi(argv[3]);deficit=n-target;
    assert(n<=56&&target>=2&&target<=n);
    halfGroup=string(argv[1])=="half";
    load(halfGroup?"N":argv[1]);
    int c=atoi(argv[4]),first=atoi(argv[5]),last=atoi(argv[6]);
    vector<int> forbid;
    for(int i=7;i<argc;i++)forbid.push_back(atoi(argv[i]));
    if(halfGroup)assert(c==3||c==4);
    prepare(c,forbid);
    if(target==2)verify(2);
    int end=beginOrbit.size();
    if(last<0||last>end)last=end;
    for(int h=first;h<last;h++){
        int v=beginOrbit[orderOrbit[h]];
        
        fill(bits[2].begin(),bits[2].end(),~U(0));
        for(int l=0;l<h;l++){
            int j=orderOrbit[l],e=j+1<int(beginOrbit.size())?beginOrbit[j+1]:m;
            for(int i=beginOrbit[j];i<e;i++)bits[2][i/64]&=~(U(1)<<(i%64));
        }
        descend(2,v);
        report(h);
    }
    report(last-1);
    printf("EXHAUSTED class %d size %d orbits [%d,%d) of %d\n",c,target,first,last,end);
}
