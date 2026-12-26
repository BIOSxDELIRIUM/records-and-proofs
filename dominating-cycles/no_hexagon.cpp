// c++ -std=c++17 -O3 no_hexagon.cpp -o no_hexagon && ./no_hexagon      Written by GPT-6.3-astra; the README says why this is a proof.
// For m minimum sets forming a cycle, fix their intersection C.
// W = union minus C has w<=m vertices since each enters on some edge.
// Enumerate possible families of S in W with C union S perfect, by
// intersecting truth tables. These sets include ALL the original minima.
// In particular their smallest layer must be exactly the claimed cycle.
// No enumeration of Johnson embeddings, local swap lemmas or host size cap.
#include <iostream>
#include <cassert>
#include <unordered_set>
#include <vector>
using namespace std;
using F=unsigned long long; // bit S indexes an entire subset
int pop(F x){return __builtin_popcountll(x);}
int bit(F x){return __builtin_ctzll(x);}
F singleton(int x){return 1ULL<<x;}
int solve(int m,int w){
    int N=1<<w;
    F layer[7]={},hit[64]={},miss[64]={},contains[6]={},swaps[64]={};
    for(int s=0;s<N;s++){
        layer[pop(s)]|=singleton(s);
        for(int i=0;i<w;i++)if(s>>i&1)contains[i]|=singleton(s);
        for(int b=0;b<N;b++){
            if(pop(s&b)==1)hit[b]|=singleton(s);
            if(!(s&b))miss[b]|=singleton(s);
            if(pop(s)==pop(b)&&pop(s^b)==2)swaps[b]|=singleton(s);
        }
    }
    // Any surviving layer of minima has union W and empty intersection.
    auto possible=[&](F f){
        for(int k=0;k<=w;k++){
            F a=f&layer[k];
            if(pop(a)<m)continue;
            bool ok=true;
            for(int i=0;i<w;i++)if(!(a&contains[i])||!(a&~contains[i]))ok=false;
            if(ok)return true;
        }
        return false;
    };
    unordered_set<F> families;
    // Enumerate every labelled graph on W, then all core contributions
    // 0 or 1 for each x in W (x is absent from some minimum set).
    for(int g=0;g<(1<<(w*(w-1)/2));g++){
        int adj[6]={},p=0;
        for(int i=0;i<w;i++)for(int j=0;j<i;j++)if(g>>p++&1){
            adj[i]|=1<<j;
            adj[j]|=1<<i;
        }
        for(int r=0;r<N;r++){
            F f=miss[0];
            for(int i=0;i<w;i++)f&=contains[i]|((r>>i&1)?miss[adj[i]]:hit[adj[i]]);
            if(possible(f))families.insert(f);
        }
    }
    auto initial=families.size();
    // A vertex outside C and W either sees just one core vertex and
    // none of W (union condition), or requires exactly one hit in B.
    // Repetitions have no effect. Take the closure over every B.
    for(int b=1;b<N;b++){
        vector<F> old(families.begin(),families.end());
        for(F f:old)if(possible(f&hit[b]))families.insert(f&hit[b]);
    }
    int count=0;
    for(F f:families){
        int k=0;
        while(!(f&layer[k]))k++;
        F a=f&layer[k];
        if(pop(a)!=m||!possible(a))continue;
        bool regular=true;
        for(F t=a;t;t&=t-1)if(pop(swaps[bit(t)]&a)!=2)regular=false;
        if(!regular)continue;
        F frontier=a&-a,visited=0;
        while(frontier){
            int s=bit(frontier);
            visited|=singleton(s);
            frontier=(frontier|swaps[s])&a&~visited;
        }
        if(visited==a)count++;
    }
    cout<<"C"<<m<<" w="<<w<<" initial="<<initial<<" closure="<<families.size()<<" surviving families="<<count<<endl;
    return count;
}
int main(){
    for(int m=3;m<=6;m++){
        int total=0;
        for(int w=1;w<=m;w++)total+=solve(m,w);
        assert((total>0)==(m!=6));
    }
}
