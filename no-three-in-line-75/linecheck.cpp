// A second check. Input is a plain text list of x y pairs, no Bielefeld
// decoder. Normalize the unique integer equation A*x+B*y=C for every pair.
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using P=pair<int,int>;
using L=array<int,3>;
static L line(P p,P q) {
    int A=p.second-q.second, B=q.first-p.first;
    int g=gcd(A,B);
    if(g==0)throw runtime_error("coincident points");
    if(A<0||(!A&&B<0))g=-g;
    A/=g;B/=g;
    return {A,B,A*p.first+B*p.second};
}
int main(int argc,char **argv){
    if(argc!=4)return 2;
    int n=stoi(argv[1]), k=stoi(argv[2]);
    if(n<1||n>500||k<1||k>2*n)return 2;
    ifstream in(argv[3]);
    if(!in)return 2;
    set<P> points;
    set<L> seen;
    vector<int> X(n),Y(n);
    int x,y;
    while(in>>x){
        if(!(in>>y)||x<0||x>=n||y<0||y>=n)return 3;
        P p={x,y};
        if(points.count(p))return 4;
        for(auto q:points)if(!seen.insert(line(p,q)).second){cerr<<"repeated line\n";return 5;}
        ++X[x];++Y[y];points.insert(p);
    }
    if(!in.eof()||int(points.size())!=k||2*int(seen.size())!=k*(k-1))return 6;
    for(int i=0;i<n;i++)if(X[i]>2||Y[i]>2)return 7;
    cout<<"side="<<n<<" points="<<k<<" pair-lines="<<seen.size()<<" repetitions=0\n";
}
