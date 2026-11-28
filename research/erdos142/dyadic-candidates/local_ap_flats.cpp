// Enumerate maximal ordered AP masks using exact hyperplane sections of cones.
// C++17. The limits below deliberately cover t <= 8 only.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>

using Vec = std::array<int,7>;
using U = std::uint64_t;
int t,d;
std::vector<Vec> rows;
struct Ray { Vec gap; int support; U zero; U positive; };
std::vector<Ray> rays;
std::map<Vec,int> ray_index;
std::unordered_set<U> visited;
std::map<U,Vec> maximal;
U full;

int value(const Vec& row,const Vec& gap){
    int total=0;
    for(int j=0;j<d;++j)total+=row[j]*gap[j];
    return total;
}

int ray_id(Vec v){
    int divisor=0;
    for(int j=0;j<d;++j)divisor=std::gcd(divisor,v[j]);
    assert(divisor>0);
    for(int j=0;j<d;++j)v[j]/=divisor;
    auto it=ray_index.find(v);
    if(it!=ray_index.end())return it->second;
    int support=0;
    for(int j=0;j<d;++j)if(v[j])support|=1<<j;
    U zero=0,positive=0;
    for(int i=0;i<int(rows.size());++i){
        int z=value(rows[i],v);
        if(z==0)zero|=U(1)<<i;
        if(z>0)positive|=U(1)<<i;
    }
    int id=int(rays.size());
    rays.push_back({v,support,zero,positive});
    ray_index.emplace(v,id);
    return id;
}

void explore(U mask,const std::vector<int>& cone){
    if(!visited.insert(mask).second)return;
    U pos=0,neg=0;
    for(int id:cone){
        pos|=rays[id].positive;
        neg|=full&~(rays[id].positive|rays[id].zero);
    }
    U extend=pos&neg;
    if(!extend){
        Vec witness{};
        for(int id:cone)for(int j=0;j<d;++j)witness[j]+=rays[id].gap[j];
        U actual=0;
        for(int i=0;i<int(rows.size());++i)if(!value(rows[i],witness))actual|=U(1)<<i;
        assert(actual==mask && *std::min_element(witness.begin(),witness.begin()+d)>0);
        maximal.emplace(mask,witness);
        return;
    }
    while(extend){
        int i=__builtin_ctzll(extend);
        U bit=U(1)<<i;
        extend^=bit;
        std::vector<int> a,b,candidates;
        for(int id:cone){
            if(rays[id].zero&bit)candidates.push_back(id);
            else if(rays[id].positive&bit)a.push_back(id);
            else b.push_back(id);
        }
        for(int v:a)for(int w:b){
            const Vec x=rays[v].gap, y=rays[w].gap;
            int fx=value(rows[i],x), fy=value(rows[i],y);
            Vec z{};
            for(int j=0;j<d;++j){
                std::int64_t co=std::int64_t(fx)*y[j]-std::int64_t(fy)*x[j];
                assert(0<=co && co<100000000);
                z[j]=int(co);
            }
            candidates.push_back(ray_id(z));
        }
        // In a nonnegative kernel the extreme rays are precisely the rays
        // with inclusion-minimal support. Eject all redundant generators.
        std::sort(candidates.begin(),candidates.end());
        candidates.erase(std::unique(candidates.begin(),candidates.end()),candidates.end());
        std::vector<int> next;
        U next_mask=full;
        for(int v:candidates){
            int sv=rays[v].support;
            bool minimal=true;
            for(int w:candidates){
                int sw=rays[w].support;
                if(sw!=sv && (sw&sv)==sw){minimal=false;break;}
            }
            if(minimal){next.push_back(v);next_mask&=rays[v].zero;}
        }
        assert((next_mask&mask)==mask && (next_mask&bit));
        explore(next_mask,next);
    }
}

int main(int argc,char**argv){
    if((argc!=3 && argc!=4) || (t=std::atoi(argv[1]))<3 || t>8)return 2;
    d=t-1;
    for(int i=0;i<t;++i)for(int j=i+1;j<t;++j)for(int k=j+1;k<t;++k){
        Vec row{};
        for(int s=0;s<d;++s)row[s]=(i<=s && s<j)-(j<=s && s<k);
        rows.push_back(row);
    }
    full=(U(1)<<rows.size())-1;
    std::vector<int> cone;
    for(int i=0;i<d;++i){Vec v{};v[i]=1;cone.push_back(ray_id(v));}
    explore(0,cone);
    std::ofstream out(argv[2]);
    for(const auto& [m,v]:maximal){
        out<<m;
        for(int i=0;i<d;++i)out<<' '<<v[i];
        out<<'\n';
    }
    if(!out)return 1;
    if(argc==4){
        std::vector<U> masks(visited.begin(),visited.end());
        std::sort(masks.begin(),masks.end());
        std::ofstream all(argv[3]);
        for(U mask:masks)all<<mask<<'\n';
        if(!all)return 1;
    }
    std::cout<<"t="<<t<<" ordered masks="<<visited.size()<<" maximal="<<maximal.size()
             <<" cached generating rays="<<rays.size()<<'\n';
}
