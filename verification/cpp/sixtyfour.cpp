// Fair prior. Unrestricted exact Bellman upper bound on certification of NO at an AND root.
// Store each 32-leaf child separately. Matrix entries count length-B binary response strings.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <map>
#include <vector>
#include <set>
#include <string>
using namespace std;
using W=uint64_t;
using Pair=pair<int,int>;
struct Node {int op; vector<int> c; vector<Pair> moves; int leaves;};
vector<Node> pool{{0,{},{},0},{1,{},{},0},{2,{},{{0,1}},1}};
map<vector<int>,int> ids;
int combine(int g,const vector<int>&v){
    vector<int> c;
    for(int x:v){
        if(x==g) return g;
        if(x==1-g) continue;
        if(pool[x].op==g) c.insert(c.end(),pool[x].c.begin(),pool[x].c.end());
        else c.push_back(x);
    }
    if(c.empty())return 1-g;
    if(c.size()==1)return c[0];
    sort(c.begin(),c.end());
    auto key=c;key.push_back(g);
    auto it=ids.find(key);
    if(it!=ids.end())return it->second;
    int n=0; for(int u:c)n+=pool[u].leaves;
    int i=pool.size(); pool.push_back({g,c,{},n}); ids[key]=i;
    return i;
}
// Optional upward interval mode. q=P(bit 0) lies between qlo/Q and (qlo+1)/Q.
constexpr W Q=W(1)<<62, qlo=2850178704830799621ULL;
static inline W golden(W a,W b){
    __uint128_t wt=qlo+(a>b);
    return W((wt*a+(Q-wt)*b+Q-1)>>62);
}
int threads=4;
template<class F> void run(int rows,F f){
    atomic<int> next(0); vector<thread> team;
    for(int j=0;j<threads;++j)team.emplace_back([&](){
        int i;while((i=next.fetch_add(1,memory_order_relaxed))<rows)f(i);
    });
    for(auto &th:team)th.join();
}
// DFS outcome polynomials. Count unpadded winning and losing paths, using 128-bit
// intermediates. A leaf result has one word of each type.
using Big=__uint128_t;
struct Dist{Big a[2][65]{};};
Dist dfs(int h){
    Dist out;
    if(!h){out.a[0][1]=out.a[1][1]=1;return out;}
    Dist x=dfs(h-1);int g=h%2;
    for(int i=1;i<=1<<(h-1);i++){
        out.a[g][i]+=x.a[g][i];
        for(int j=1;j<=1<<(h-1);j++)for(int v=0;v<2;v++)
            out.a[v][i+j]+=x.a[1-g][i]*x.a[v][j];
    }
    return out;
}
int main(int argc,char**argv){
    int h=argc>1?atoi(argv[1]):4; if(argc>2)threads=atoi(argv[2]);
    bool interval=(argc>3&&string(argv[3])=="golden");
    assert((h==2||h==4||h==6)&&threads>=1&&threads<=8);
    int root=2; set<int> states{0,1,2};
    for(int k=1;k<h;k++){
        set<int> more; int g=k%2;
        for(int u:states) for(int v:states)if(u<=v)more.insert(combine(g,{u,v}));
        root=combine(g,{root,root});states.swap(more);
    }
    int n=pool.size();assert(n==(int)states.size());
    vector<int> order;for(int i=3;i<n;++i)order.push_back(i);
    sort(order.begin(),order.end(),[](int x,int y){return pool[x].leaves<pool[y].leaves;});
    for(int i:order){
        auto c=pool[i].c;int g=pool[i].op;
        set<Pair> choices;
        for(int k=0;k<(int)c.size();++k){
            if(k&&c[k]==c[k-1])continue;
            int old=c[k];
            for(Pair m:pool[old].moves){
                auto tmp=c;
                tmp[k]=m.first;int a=combine(g,tmp);
                tmp[k]=m.second;int b=combine(g,tmp);
                assert((int)pool.size()==n);
                choices.insert({a,b});
            }
        }
        pool[i].moves.assign(choices.begin(),choices.end());
        assert(!choices.empty());
    }
    int stride=((n+63)/64)*64;
    printf("%d leaves, %d residual states per child, %llu MiB for two layers\n",
           1<<h,n,(unsigned long long)(16ULL*n*stride>>20));fflush(stdout);
    W *p=new W[(size_t)n*stride](),*q=new W[(size_t)n*stride]();
    for(int i=0;i<n;i++)p[i]=p[(size_t)i*stride]=interval?Q:1;
    auto dist=dfs(h);
    Big score=0;
    for(int b=1;b<(1<<h);++b){
        run(n,[&](int i){
            W* row=q+(size_t)i*stride;
            if(i<2){fill(row,row+n,i?0:(interval?Q:(1ULL<<b)));return;}
            const auto& moves=pool[i].moves;
            for(int lo=0;lo<n;lo+=1024){
                int hi=min(n,lo+1024);
                W *l=p+size_t(moves[0].first)*stride,*r=p+size_t(moves[0].second)*stride;
                if(interval){for(int j=lo;j<hi;j++)row[j]=golden(l[j],r[j]);}
                else for(int j=lo;j<hi;j++)row[j]=l[j]+r[j];
                for(size_t k=1;k<moves.size();k++){
                    l=p+size_t(moves[k].first)*stride;r=p+size_t(moves[k].second)*stride;
                    if(interval){for(int j=lo;j<hi;j++)row[j]=max(row[j],golden(l[j],r[j]));}
                    else for(int j=lo;j<hi;j++)row[j]=max(row[j],l[j]+r[j]);
                }
            }
        });
        // Symmetry lets the other child go first too.
        run((n+31)/32,[&](int k){
            for(int l=0;l<=k;++l)
               for(int i=32*k;i<min(n,32*k+32);++i)
                  for(int j=32*l;j<min(i,32*l+32);++j){
                     W& u=q[size_t(i)*stride+j]; W& v=q[size_t(j)*stride+i];
                     u=v=max(u,v);
                  }
        });
        swap(p,q);
        score=score*2+dist.a[0][b];
        W opt=p[size_t(root)*stride+root];
        if(interval){printf("B=%d upper=%llu\n",b,(unsigned long long)opt);fflush(stdout);continue;}
        printf("B=%d NO paths=%llu DFS=%llu %s\n",b,(unsigned long long)opt,(unsigned long long)score,opt==score?"equal":"GAP");
        fflush(stdout);
        if(opt!=score)return 2;
    }
    delete[] p; delete[] q;
    if(interval){puts("Golden upper endpoints in units of 2^-62.");return 0;}
    puts("All nontrivial fair deadlines matched. B=0 and B=N are immediate.");
}
