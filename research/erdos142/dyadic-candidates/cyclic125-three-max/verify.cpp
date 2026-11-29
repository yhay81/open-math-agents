// All subsets of Z/125 avoiding five-term progressions with three prescribed
// full-size residue classes modulo 5 and at least one point in each other class.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>
using Word=std::uint32_t;
constexpr Word universe=(1u<<25)-1;
int low(Word w){return std::countr_zero(w);}
Word bit(int j){return 1u<<j;}
struct Pattern {Word bits;std::array<std::array<Word,10>,25> footprints[3]{};};
using Rows=std::array<Word,25>;
std::vector<Pattern> patterns;
std::vector<Word> ap25;
std::vector<int> normalized;
std::uint64_t boards=0;
void setup(){
    // Fix the unique empty mid digit at 0 and the missing top digit above mid 1 at 0.
    for(int row=0;row<5;++row)for(int hole=0;hole<625;++hole){
        Word m=0;int n=hole;
        for(int c=0;c<5;c++)if(c!=row){
            for(int h=0;h<5;++h)if(h!=n%5)m|=bit(c+5*h);
            n/=5;
        }
        if(row==0 && hole%5==0)normalized.push_back(patterns.size());
        patterns.push_back({m});
    }
    int sites[25][25][10][3]{},counts[25][25]{};
    // Generate the ordinary modular progressions by start and difference.
    // Taking a positive representative of the low step up to sign removes reversal.
    for(int st=0;st<125;++st)for(int d=1;d<125;++d)if(d%5==1 || d%5==2){
        int by_residue[5]{};
        for(int j=0;j<5;++j){int x=(st+j*d)%125;by_residue[x%5]=x/5;}
        int a=by_residue[0],b=by_residue[1],t=counts[a][b]++;
        if(t>=10)std::abort();
        for(int r=0;r<3;++r)sites[a][b][t][r]=by_residue[r+2];
    }
    for(auto& p:patterns)for(int a=0;a<25;++a)for(int b=0;b<25;++b){
        if(counts[a][b]!=10)std::abort();
        for(int t=0;t<10;++t)for(int r=0;r<3;++r)
            if(p.bits&bit(sites[a][b][t][r]))p.footprints[r][a][t]|=bit(b);
    }
    for(int a=0;a<25;++a)for(int d=1;d<25;++d){
        Word e=0;for(int j=0;j<5;++j)e|=bit((a+j*d)%25);ap25.push_back(e);
    }
    std::sort(ap25.begin(),ap25.end());ap25.erase(std::unique(ap25.begin(),ap25.end()),ap25.end());
}
Word obstruction(Word m){for(Word e:ap25)if((m&e)==e)return e;return 0;}
bool pick(Word s,int want,Word& sol){
    if(std::popcount(s)<want)return false;
    Word bad=obstruction(s);
    if(!bad){sol=s;return true;}
    for(;bad;bad&=bad-1)if(pick(s^bit(low(bad)),want,sol))return true;
    return false;
}
using Live=std::array<std::array<Word,10>,25>;
Live join(int a,int b){
    Live out{};
    for(int i=0;i<25;++i)for(int t=0;t<10;++t)
        out[i][t]=patterns[a].footprints[0][i][t]&patterns[b].footprints[1][i][t];
    return out;
}
bool enough(const Rows& forward,const Rows& reverse,int target){
    // The larger side has at least ceil(target/2) points. Each of its
    // members must co-occur with every chosen point on the smaller side.
    int large=(target+1)/2;
    Word candidates=0,answer=0;
    for(int i=0;i<25;++i){
        int degree=std::popcount(forward[i]);
        if(degree>=target-1 && pick(forward[i],target-1,answer))return true;
        if(degree>=large)candidates|=bit(i);
    }
    while(candidates){
        int i=low(candidates);candidates^=bit(i);
        for(Word later=candidates;later;later&=later-1){
            Word common=forward[i]&forward[low(later)];
            if(std::popcount(common)<large)continue;
            for(Word ys=common;ys;ys=(ys-1)&common){
                int n=std::popcount(ys);
                if(n<large || n>target-2 || obstruction(ys))continue;
                Word xs=universe;
                for(Word y=ys;y;y&=y-1)xs&=reverse[low(y)];
                if(pick(xs,target-n,answer))return true;
            }
        }
    }
    return false;
}
bool test(const Live& ab,int c,int target){
    Rows left{},right{};
    for(int x=0;x<25;++x){
        Word activated=0;
        for(int t=0;t<10;++t)activated|=ab[x][t]&patterns[c].footprints[2][x][t];
        for(Word m=left[x]=universe^activated;m;m&=m-1)right[low(m)]|=bit(x);
    }
    return enough(left,right,target)||enough(right,left,target);
}
void positive(const char* witness_file){
    std::ifstream input(witness_file);
    if(!input)throw std::runtime_error("cannot open witness");
    std::array<Word,5> f{};int site,total=0;
    while(input>>site){
        if(site<0 || site>=125 || f[site%5]&bit(site/5))throw std::runtime_error("invalid witness");
        f[site%5]|=bit(site/5);++total;
    }
    if(total!=60 || !f[0] || !f[1])throw std::runtime_error("wrong size");
    for(int a=0;a<125;++a)for(int d=1;d<125;++d){
        bool all=true;
        for(int i=0;i<5;++i){int v=(a+i*d)%125;all&=bool(f[v%5]&bit(v/5));}
        if(all)throw std::runtime_error("progression in witness");
    }
    int m[3]{};
    for(int r=0;r<3;++r){
        auto it=std::find_if(patterns.begin(),patterns.end(),[&](auto& p){return p.bits==f[r+2];});
        if(it==patterns.end())throw std::runtime_error("wrong fiber");
        m[r]=it-patterns.begin();
    }
    if(!test(join(m[0],m[1]),m[2],12))throw std::runtime_error("positive control rejected");
    std::cout<<"Checked 60-point witness with residue counts";
    for(Word v:f)std::cout<<' '<<std::popcount(v);
    std::cout<<" and recovered a 12-point completion.\n";
}
int main(int argc,char**argv){
    int first=argc>=4?std::stoi(argv[2]):0,last=argc>=4?std::stoi(argv[3]):124;
    if((argc!=2&&argc!=4)||first<0||last>=125||first>last)return 2;
    setup();positive(argv[1]);
    for(int z=first;z<=last;++z)for(int b:normalized){
        auto ab=join(normalized[z],b);
        for(int c=0;c<3125;++c){
            if(test(ab,c,13))throw std::runtime_error("13-point completion found");
            ++boards;
        }
    }
    std::cout<<"Canonical first mask indices "<<first<<" through "<<last<<": "<<boards<<" configurations, no 13-point completion.\n";
}
