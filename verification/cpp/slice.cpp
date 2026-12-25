// Exact slice DP for read-once AND/OR trees. See slice.md.
// Numeric query outcomes 0 and 1 double as terminal IDs.
// Gate g is decided immediately by child g (AND=0, OR=1).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using Count = std::uint64_t;
using Edge = std::pair<int,int>;
using Cell = std::array<Count,3>; // cert-0, cert-1, either
using Row = std::array<Cell,65>;
using Poly = std::array<std::array<Count,65>,65>;
Poly binom{};

struct Node {
    int g,l,r;
    std::vector<Edge> moves;
    bool ready=false;
    Node(int gate,int a,int b):g(gate),l(a),r(b){}
};

struct Graph {
    std::deque<Node> nodes;
    std::map<std::tuple<int,int,int>,int> ids;
    Graph(){
        for(int i=0;i<3;++i) nodes.emplace_back(-1,-1,-1); // 2 = unqueried
    }
    int combine(int g,int l,int r) {
        if(l==g || r==g) return g;
        if(l==1-g) return r;
        if(r==1-g) return l;
        if(l>r) std::swap(l,r);
        const int id=int(nodes.size());
        auto h=ids.emplace(std::make_tuple(g,l,r),id);
        if(h.second) nodes.emplace_back(g,l,r);
        return h.first->second;
    }
    const std::vector<Edge>& choices(int u) {
        Node& a=nodes[u];
        if(a.ready) return a.moves;
        a.ready=true;
        std::set<Edge> uniq;
        if(u==2) uniq.emplace(0,1);
        if(u>2){
            for(auto j:{0,1}){
                int v=j ? a.r:a.l, other=j ? a.l:a.r;
                for(Edge e:choices(v)){
                    int s0=combine(a.g,e.first,other);
                    int s1=combine(a.g,e.second,other);
                    uniq.emplace(s0,s1);
                }
            }
        }
        a.moves.assign(uniq.begin(),uniq.end());
        return a.moves;
    }
    void close(){
        for(int u=0;u<int(nodes.size());++u) choices(u);
    }
};

struct Dfs {
    int leaves=1;
    std::array<Poly,2> hit{}; // exact stopping counts by (time, ones)
    Dfs(){
        hit[0][1][0]=hit[1][1][1]=1;
    }
};

Dfs dfs_gate(int g,const Dfs& a,const Dfs& b) {
    Dfs z;
    z.leaves=a.leaves+b.leaves;
    assert(z.leaves<=64);
    z.hit[g]=a.hit[g];
    z.hit[1-g]=Poly{};
    for(int t=1;t<=a.leaves;++t) for(int i=0;i<=t;++i){
        Count x=a.hit[1-g][t][i];
        if(!x) continue;
        for(int bit=0;bit<2;++bit)
        for(int u=1;u<=b.leaves;++u) for(int j=0;j<=u;++j)
            z.hit[bit][t+u][i+j]+=x*b.hit[bit][u][j];
    }
    return z;
}

Poly cumulative(const Poly& d,int n){
    Poly f{};
    for(int t=0;t<=n;++t) for(int j=0;j<=t;++j){
        f[t][j]=d[t][j];
        if(t>j) f[t][j]+=f[t-1][j];
        if(j>0) f[t][j]+=f[t-1][j-1];
        assert(f[t][j]<=binom[t][j]);
    }
    return f;
}

void audit(int height,int root_gate,bool ternary=false){
    Dfs dfs;
    Graph graph;
    int root=2;
    for(int i=1;i<=height;++i){
        int g=root_gate^((height-i)&1);
        int child=root;
        root=graph.combine(g,child,child);
        dfs=dfs_gate(g,dfs,dfs);
        if(ternary && i==1){
            root=graph.combine(g,root,child);
            dfs=dfs_gate(g,dfs,Dfs{});
        }
    }
    int n=dfs.leaves;
    assert(n<=32);
    graph.close();
    int S=int(graph.nodes.size());
    // Need only b-1 and b. Every node is evaluated for every residual horizon.
    std::vector<Row> prev(S),cur(S);
    const int horizon = n==32 ? 64:n;
    Poly f0=cumulative(dfs.hit[0],horizon), f1=cumulative(dfs.hit[1],horizon);
    std::uint64_t cells=0,root_checks=0;
    for(int b=0;b<=horizon;++b){
        for(int j=0;j<=b;++j){
            cur[0][j]={binom[b][j],0,binom[b][j]};
            cur[1][j]={0,binom[b][j],binom[b][j]};
        }
        for(int u=2;u<S;++u){
            for(int j=0;j<=b;++j){
                Cell& opt=cur[u][j];
                opt=Cell{};
                if(!b) continue;
                for(auto [l,r]:graph.nodes[u].moves){
                    for(int k=0;k<3;++k){
                        Count x=(j<b ? prev[l][j][k]:0)+(j ? prev[r][j-1][k]:0);
                        opt[k]=std::max(opt[k],x);
                    }
                }
                for(int k=0;k<3;++k){
                    // A fresh independent dummy probe burns a step.
                    Count dummy=(j<b ? prev[u][j][k]:0)+(j ? prev[u][j-1][k]:0);
                    opt[k]=std::max(opt[k],dummy);
                    assert(opt[k]<=binom[b][j]);
                    ++cells;
                }
            }
        }
        for(int j=0;j<=b;++j){
            Cell control={f0[b][j],f1[b][j],f0[b][j]+f1[b][j]};
            if(cur[root][j]!=control){
                std::cerr<<"Mismatch: n="<<n<<" b="<<b<<" j="<<j<<"\n";
                std::abort();
            }
            root_checks+=3;
        }
        cur.swap(prev);
    }
    std::cout<<(ternary?"mixed":"binary")<<" height "<<height
        <<" root "<<(root_gate?"OR":"AND")<<" leaves "<<n<<" states "<<S
        <<" residual checks "<<cells<<" DFS slices "<<root_checks<<"\n";

    if(n==32 && root_gate==1){
        Dfs both=dfs_gate(0,dfs,dfs);
        Poly expected=cumulative(both.hit[1],64);
        Poly conv{};
        // D * F, including the hypergeometric padding after a first success.
        f1=cumulative(dfs.hit[1],64);
        for(int b=0;b<=64;++b) for(int j=0;j<=b;++j){
            for(int t=0;t<=std::min(b,32);++t) for(int i=0;i<=std::min(j,t);++i)
                conv[b][j]+=dfs.hit[1][t][i]*f1[b-t][j-i];
            assert(conv[b][j]==expected[b][j]);
        }
        std::cout<<"64-leaf AND success convolution matches 2145 slices (proof in slice.md)\n";
    }
}

int main(){
    for(int n=0;n<=64;++n) for(int j=0;j<=n;++j){
        binom[n][j]=(!j || j==n) ? 1 : binom[n-1][j]+binom[n-1][j-1];
    }
    for(int h=1;h<=5;++h) for(int g=0;g<2;++g) audit(h,g);
    audit(3,0,true);
}

