// All subsets of Z/125 avoiding five-term progressions with three prescribed
// full-size residue classes modulo 5 and at least one point in each other class.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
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
std::array<int,5> index_set{},answer_indices{};
std::array<Word,2> exceptions{},best_exceptions{};
int best=1,pair_common=0;
std::uint64_t boards=0,calls=0;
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
void record(Word chosen,Word partners,int side){
    int size=std::popcount(chosen|Word(0))+std::popcount(partners);
    if(size<=best)return;
    best=size;best_exceptions[side]=chosen;best_exceptions[1-side]=partners;
    answer_indices=index_set;
}
void grow(const Rows& a,int side,Word selected,Word later,Word partners){
    ++calls;
    int k=std::popcount(selected),n=std::popcount(partners);
    if(k>n || obstruction(selected))return;
    Word actual=0;
    if(k+n>best && pick(partners,best+1-k,actual)){
        record(selected,actual,side);
        // Search higher ranks in the same candidate mask if the first
        // successful deletion chain left fewer vertices than are feasible.
        while(k+n>best && pick(partners,best+1-k,actual))record(selected,actual,side);
    }
    int threshold=(best+2)/2;
    if(n<threshold || k>=n)return;
    for(Word v=later;v;v&=v-1){
        int i=low(v);Word next=partners&a[i];
        if(std::popcount(next)>=threshold)grow(a,side,selected|bit(i),v^bit(i),next);
    }
}
void inspect(const Rows& a,int side){
    for(int i=0;i<25;++i){
        Word other=0;
        if(1+std::popcount(a[i])>best){
            while(1+std::popcount(a[i])>best && pick(a[i],best,other))record(bit(i),other,side);
        }
    }
    Word keep=0;
    int min_degree=std::min(pair_common+1,(best+2)/2);
    for(int i=0;i<25;++i)if(std::popcount(a[i])>=min_degree)keep|=bit(i);
    while(keep){
        int i=low(keep);keep^=bit(i);
        for(Word rem=keep;rem;rem&=rem-1){
            int j=low(rem);Word both=a[i]&a[j];
            pair_common=std::max(pair_common,std::popcount(both));
            if(std::popcount(both)>=(best+2)/2)grow(a,side,bit(i)|bit(j),rem^bit(j),both);
        }
    }
}
int main(int argc,char**argv){
    int first=argc>1?std::stoi(argv[1]):0,last=argc>2?std::stoi(argv[2]):124;
    setup();
    // Restricting the first two maximum masks independently leaves 125 options each.
    for(int z=first;z<=last;++z){
        int a=normalized.at(z);index_set[2]=a;
        for(int b:normalized){
            index_set[3]=b;
            std::array<std::array<Word,10>,25> live{};
            for(int x=0;x<25;++x)for(int t=0;t<10;++t)
                live[x][t]=patterns[a].footprints[0][x][t]&patterns[b].footprints[1][x][t];
            for(int c=0;c<(int)patterns.size();++c){
                index_set[4]=c;Rows ab{},ba{};
                for(int x=0;x<25;++x){
                    Word blocked=0;
                    for(int t=0;t<10;++t)blocked|=live[x][t]&patterns[c].footprints[2][x][t];
                    for(Word m=ab[x]=universe^blocked;m;m&=m-1)ba[low(m)]|=bit(x);
                }
                inspect(ab,0);inspect(ba,1);++boards;
            }
        }
    }
    std::cout<<"first "<<first<<" last "<<last<<" configurations "<<boards<<" common-neighbor maximum "<<pair_common
             <<" nonempty exceptional total "<<best<<" branch calls "<<calls<<"\n";
    Word chosen[5]={best_exceptions[0],best_exceptions[1],patterns[answer_indices[2]].bits,
                    patterns[answer_indices[3]].bits,patterns[answer_indices[4]].bits};
    for(int a=0;a<125;++a)for(int d=1;d<125;++d){
        bool ok=true;for(int i=0;i<5;++i){int v=(a+i*d)%125;ok&=bool(chosen[v%5]&bit(v/5));}
        if(ok)std::abort();
    }
    std::cout<<"witness";
    for(int i=0;i<125;++i)if(chosen[i%5]&bit(i/5))std::cout<<' '<<i;
    std::cout<<'\n';
}
