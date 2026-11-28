#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Five = std::array<int, 5>;
using Rows = std::array<Mask, 5>;
constexpr int cap[] = {
    0,1,2,3,4,5,5,6,7,8,9,9,10,11,12,13,13,14,15,16,17,17,18,19,20,21,
    22,22,22,23,23,23,24,25,25,26,27,28,28,29,30,31,31,31,32,33,34,34,
    35,36,37,38,38,38,39,39,40,40,41,42,42,43,44
};
static_assert(sizeof(cap)/sizeof(*cap)==63);
int pop(Mask m) { return __builtin_popcountll(m); }
int first(Mask m) { return __builtin_ctzll(m); }
void require(bool test, const char* what) {
    if (!test) { std::cerr << what << '\n'; std::exit(1); }
}
Mask bit(int i) { return Mask(1)<<i; }

struct Enumeration {
    int width, goal;
    bool stop_after_one;
    std::vector<Mask> answers;
    std::vector<Mask> previous[63];
    std::vector<std::pair<Mask,int>> cuts[63];

    Enumeration(int w,int g,bool first_only):width(w),goal(g),stop_after_one(first_only) {
        for (int i=0;i<w;i++) {
            for (int d=1;5*d<=i;d++) {
                Mask earlier=0;
                for (int j=1;j<=5;j++) earlier|=bit(i-j*d);
                previous[i].push_back(earlier);
            }
            // Only strictly shorter intervals. Thus the upper-bound checks are inductive.
            for (int l=6;l<=i+1 && l<w;l++) {
                if (cap[l]<cap[l-1]+1 && (l+1==w || cap[l+1]>cap[l]))
                    cuts[i].push_back({(bit(l)-1)<<(i+1-l),cap[l]});
            }
        }
        walk(0,0,0);
    }
    void walk(int i,int count,Mask chosen) {
        if (stop_after_one && !answers.empty()) return;
        if (count==goal) {answers.push_back(chosen);return;}
        if (i==width || count+width-i<goal) return;
        if (i>0 && count+cap[width-i]<goal) return;
        bool allowed=true;
        for (Mask e:previous[i]) if ((chosen&e)==e) {allowed=false;break;}
        Mask fresh=chosen|bit(i);
        if (allowed) for (auto [m,b]:cuts[i])
            if (pop(fresh&m)>b) {allowed=false;break;}
        if (allowed) walk(i+1,count+1,fresh);
        walk(i+1,count,chosen);
    }
};
using Family=std::vector<Mask>;
std::map<std::pair<int,int>,Family> cache;
const Family& family(int w,int g) {
    auto key=std::make_pair(w,g);
    auto found=cache.find(key);
    if (found==cache.end()) found=cache.emplace(key,Enumeration(w,g,false).answers).first;
    require(!found->second.empty(),"empty row family");
    return found->second;
}

struct Join {
    int n,s,L;
    Five widths{},counts{};
    std::vector<int> dense,positions;
    std::vector<std::vector<Rows>> edges;

    Join(int length,int sparse,int occupancy):n(length),s(sparse),L(occupancy) {
        for (int r=0;r<5;r++) {
            widths[r]=(n-1-r)/5+1;
            if (r!=s) dense.push_back(r);
        }
        for (int y=s;y<n;y+=5) positions.push_back(y);
        // positions are zero-based global coordinates. Each edge here contains y only once.
        for (int y:positions) {
            std::vector<Rows> row;
            for (int j=1;j<5;j++)
                for (int d=1;d<=std::min(y/j,(n-1-y)/(5-j));d++) if (d%5) {
                    Rows edge{};
                    for (int k=0;k<6;k++) if (k!=j) {
                        int p=y+(k-j)*d;
                        edge[p%5]|=bit(p/5);
                    }
                    row.push_back(edge);
                }
            edges.push_back(std::move(row));
        }
    }
    bool pair_ok(int i,int j,const Rows& pat) {
        int a=std::min(positions[i],positions[j]),b=std::max(positions[i],positions[j]);
        int d=(b-a)/5;
        if (d%5==0) return true;
        for (int k=1;k<5;k++) {
            int p=a+k*d;
            if (!(pat[p%5]&bit(p/5))) return true;
        }
        return false;
    }
    bool finishes(int i,Mask old,const Rows& pat) {
        if (L==1) return true;
        if (pop(old)<L-1) return false;
        Mask compatible=0;
        while (old) {
            int j=first(old);old&=old-1;
            if (pair_ok(i,j,pat)) {
                if (L==2) return true;
                Mask rest=compatible;
                while (rest) {
                    int k=first(rest);rest&=rest-1;
                    if (pair_ok(j,k,pat)) return true;
                }
                compatible|=bit(j);
            }
        }
        return false;
    }
    void check_sizes() {
        std::vector<int> fix=dense;
        const int flex=*std::max_element(fix.begin(),fix.end(),[&](int a,int b){
            return family(widths[a],counts[a]).size()<family(widths[b],counts[b]).size();
        });
        fix.erase(std::find(fix.begin(),fix.end(),flex));
        const auto& pool=family(widths[flex],counts[flex]);
        Mask common=~Mask(0);
        for (auto p:pool) common&=p;
        for (Mask a:family(widths[fix[0]],counts[fix[0]]))
        for (Mask b:family(widths[fix[1]],counts[fix[1]]))
        for (Mask c:family(widths[fix[2]],counts[fix[2]])) {
            Rows pat{};pat[fix[0]]=a;pat[fix[1]]=b;pat[fix[2]]=c;
            std::vector<Mask> seen(pool.size());
            for (int i=0;i<int(positions.size());i++) {
                Mask forbidden=0;
                std::vector<Mask> forbidden_pairs;
                for (const auto& e:edges[i]) {
                    bool present=true;
                    for (int r:fix)
                        if ((e[r]&pat[r])!=e[r]) {present=false;break;}
                    if (present) {
                        Mask v=e[flex];
                        if ((v&(v-1))==0) forbidden|=v;
                        else forbidden_pairs.push_back(v);
                    }
                }
                if ((forbidden&common) || pop(forbidden)>widths[flex]-counts[flex]) continue;
                for (std::size_t k=0;k<pool.size();k++) {
                    Mask p=pool[k];if (p&forbidden) continue;
                    bool safe=true;
                    for (Mask pair:forbidden_pairs) if ((p&pair)==pair) {safe=false;break;}
                    if (!safe) continue;
                    pat[flex]=p;
                    require(!finishes(i,seen[k],pat),"found a counterexample");
                    seen[k]|=bit(i);
                }
            }
        }
    }
    void distribute(int index,int missing) {
        if (index==4) {if (!missing) check_sizes();return;}
        int r=dense[index],limit=cap[widths[r]];
        for (int d=0;d<=std::min(missing,limit);d++) {
            counts[r]=limit-d;distribute(index+1,missing-d);
        }
    }
    void check(int target) {
        int available=L;
        for (int r:dense) available+=cap[widths[r]];
        if (available<target) return;
        require(L>=1 && L<=3,"zero occupancy was not excluded by row capacities");
        distribute(0,available-target);
    }
};

int main() {
    for (int w=1;w<=62;w++) {
        require(Enumeration(w,cap[w]+1,true).answers.empty(),"invalid row upper bound");
        require(!Enumeration(w,cap[w],true).answers.empty(),"invalid row lower bound");
    }
    std::cout<<"Exact row capacities verified for lengths 1..62."<<std::endl;
    for (auto [n,g]:std::vector<std::pair<int,int>>{{203,124},{204,125},{249,149},{253,152},{254,153},{309,177}}) {
        for (int s=0;s<5;s++) {
            if (s>(n-1-s)%5) continue; // reflection about the interval midpoint
            int minimum=(n<=204 || s<n%5)?4:3;
            for (int l=0;l<minimum;l++) Join(n,s,l).check(g);
        }
        std::cout<<"Verified interval "<<n<<", target "<<g<<std::endl;
    }
}
