// Complete independent proof at length 104. The selection and complement code
// below has no access to any premises at 104 or larger.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <map>
#include <tuple>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using Mask = std::uint64_t;
using Board = unsigned __int128;
using Clause = std::pair<Mask, Mask>;
// Local mod-5 rank implementation from the independently checked parity-fiber calculation.
namespace fiber {
using H=Board;using U=Mask;
using Small=uint32_t;
std::array<std::array<std::array<H,256>,8>,2> fiber_pack;
std::array<Small,8192> dilate;
std::array<std::array<std::vector<unsigned char>,8192>,4> fiber_cache;
std::array<const unsigned char*,5> fiber_rank;
std::array<int,5> fiber_min;
int opposite_parity;
void prepare_fiber_projection(){
 for(Small i=1;i<8192;i++)dilate[i]=dilate[i&(i-1)]|(Small(1)<<(2*std::countr_zero(i)));
 for(int p=0;p<2;p++) for(int i=0;i<64;i++){
   int s=2*i+p,r=s%5,j=(s/5)/2;
   for(int b=0;b<256;b++)if((b>>(i%8))&1)fiber_pack[p][i/8][b]|=H(1)<<(16*r+j);
 }
}
H project(U sites,int parity){ H out=0;for(int i=0;i<8;i++){out|=fiber_pack[parity][i][sites&255];sites>>=8;}return out; }
const unsigned char* ranks_for(Small f,int len,int p){
 auto& rank=fiber_cache[2*(len-25)+p][f];if(!rank.empty())return rank.data();
 int n=1<<((len+p)/2);rank.resize(n);Small fixed=dilate[f]<<p;
 for(Small v=1;v<(Small)n;v++){
  Small both=fixed|(dilate[v]<<(1-p));int result=std::popcount(v);
  for(int d=1;4*d<len;d++){
   Small bad=both&(both>>d)&(both>>(2*d))&(both>>(3*d))&(both>>(4*d));if(!bad)continue;
   int a=std::countr_zero(bad);result=0;
   for(int j=0;j<5;j++){int pos=a+j*d;if((pos%2)!=p)result=std::max(result,int(rank[v^(1u<<(pos/2))]));}
   break;
  }
  rank[v]=result;
 }
 return rank.data();
}
void set_fibers(U fixed,int p,int lower){
 H f=project(fixed,p);opposite_parity=1-p;
 for(int r=0;r<5;r++){Small sub=Small(f)&8191;int width=1+(127-r)/5;
  fiber_rank[r]=ranks_for(sub,width,p^(r&1));fiber_min[r]=lower-std::popcount(sub);f>>=16;
 }
}
bool fiber_possible(U available,int goal){H v=project(available,opposite_parity);int cap=0;
 for(int r=0;r<5;r++){int rank=fiber_rank[r][Small(v)&8191];if(rank<fiber_min[r])return false;cap+=rank;v>>=16;}
 return cap>=goal;
}

}

int domain=128, target=77;
int dense_threshold(){return (target+1)/2;}
int quarter_min(){return dense_threshold()-22;}
constexpr int ranks[65] = {0,  1,  2,  3,  4,  4,  5,  6,  7,  8,  8,  9,  10,
                           11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17, 18,
                           18, 19, 20, 21, 21, 22, 22, 23, 24, 24, 25, 26, 27,
                           28, 28, 29, 30, 31, 32, 32, 32, 32, 32, 33, 33, 34,
                           35, 35, 36, 36, 37, 38, 39, 40, 40, 41, 42, 43, 44};
std::array<unsigned char, 65536> local_rank{};

Mask bit(int position) { return Mask(1) << position; }
Board board_bit(int position) { return Board(1) << position; }
int lo(Mask m) { return std::countr_zero(m); }
int hi(Mask m) { return 63 - std::countl_zero(m); }

void prepare_local_ranks() {
  std::vector<unsigned> aps;
  for (int d = 1; 4 * d < 16; ++d)
    for (int a = 0; a + 4 * d < 16; ++a)
      aps.push_back(
          (1u | 1u << d | 1u << (2 * d) | 1u << (3 * d) | 1u << (4 * d)) << a);
  for (unsigned m = 1; m < local_rank.size(); ++m) {
    local_rank[m] = std::popcount(m);
    for (unsigned e : aps)
      if ((m & e) == e) {
        unsigned char cap = 0;
        for (unsigned rest = e; rest; rest &= rest - 1)
          cap = std::max(cap, local_rank[m ^ (rest & -rest)]);
        local_rank[m] = cap;
        break;
      }
  }
}

int four_chunk_bound(Mask m) {
  return local_rank[m & 65535] + local_rank[(m >> 16) & 65535] +
         local_rank[(m >> 32) & 65535] + local_rank[m >> 48];
}

namespace small_cert {
using Mask = std::uint64_t;
std::array<int, 52> cap{};
std::array<std::vector<Mask>, 52> endings;
std::uint64_t nodes;
int n, target;

bool possible(int i, int used, Mask mask) {
  ++nodes;
  if (used >= target)
    return true;
  if (i == n)
    return false;
  if (i && used + cap[n - i] < target)
    return false;
  Mask bit = Mask(1) << i;
  // The rightmost point n-1 can be assumed present, since this
  // search runs only when target exceeds the proven bound for n-1.
  if (i != n - 1 && i && possible(i + 1, used, mask))
    return true;
  for (Mask rest : endings[i])
    if ((mask & rest) == rest)
      return false;
  Mask after = mask | bit;
  // Any occupied suffix of [0,i] obeys its own previously proved bound.
  for (int l = 1; l <= i + 1 && l < n; l++) {
    Mask segment = ((Mask(1) << l) - 1) << (i + 1 - l);
    if (std::popcount(after & segment) > cap[l])
      return false;
  }
  return possible(i + 1, used + 1, after);
}

int verify() {
  const std::array<int, 52> proposed = {
      0,  1,  2,  3,  4,  4,  5,  6,  7,  8,  8,  9,  10, 11, 12, 12, 13, 14,
      15, 16, 16, 16, 16, 16, 17, 18, 18, 19, 20, 21, 21, 22, 22, 23, 24, 24,
      25, 26, 27, 28, 28, 29, 30, 31, 32, 32, 32, 32, 32, 33, 33, 34};
  if (!std::equal(proposed.begin(), proposed.end(), ranks))
    return 3;
  for (int last = 0; last <= 50; ++last)
    for (int d = 1; 4 * d <= last; ++d) {
      Mask rest = 0;
      for (int k = 1; k <= 4; ++k)
        rest |= Mask(1) << (last - k * d);
      endings[last].push_back(rest);
    }
  for (n = 1; n <= 51; n++) {
    cap[n] = cap[n - 1] + 1;
    if (cap[n] > proposed[n]) {
      target = proposed[n] + 1;
      nodes = 0;
      if (possible(0, 0, 0)) {
        std::printf("failed n=%d upper=%d\n", n, proposed[n]);
        return 1;
      }
      cap[n] = proposed[n];
    }
    if (cap[n] != proposed[n])
      return 2;
  }
  return 0;
}

} // namespace small_cert

int count_board(Board x) {
  return std::popcount(Mask(x)) + std::popcount(Mask(x >> 64));
}
struct Search {
  int parity;
  Mask yes[2]{}, no[2]{}, completion = 0;
  std::vector<Clause> units, pairs, all_edges;
  std::uint64_t leaves = 0, extra = 0, exact_nodes = 0, undecided = 0;
  Search(Board given, Board zeros, int p) : parity(p) {
    for (int i = 0; i < 128; i++) {
      if (given & board_bit(i))
        yes[i % 2] |= bit(i / 2);
      if (zeros & board_bit(i))
        no[i % 2] |= bit(i / 2);
    }
    for (int d = 1; 4 * d < 128; d++)
      for (int a = 0; a + 4 * d < 128; a++) {
        Mask layer[2]{};
        for (int j = 0; j < 5; j++) {
          int pos = a + j * d;
          layer[pos % 2] |= bit(pos / 2);
        }
        if ((layer[0] & no[0]) || (layer[1] & no[1]))
          continue;
        Mask primary = layer[p] & ~yes[p], other = layer[1 - p] & ~yes[1 - p];
        if (!other)
          continue; // The primary lists and their join already enforce this
                    // row.
        all_edges.push_back({primary, other});
        if (std::has_single_bit(other))
          units.push_back({primary, other});
        if (std::popcount(other) == 2 && ((lo(other) ^ hi(other)) & 1))
          pairs.push_back({primary, other});
      }
  }
  bool augment(int l, const std::array<Mask, 64> &adjacency, Mask &seen,
               std::array<int, 64> &partner) const {
    for (Mask m = adjacency[l]; m; m &= m - 1) {
      int r = lo(m);
      if (seen & bit(r))
        continue;
      seen |= bit(r);
      if (partner[r] < 0 || augment(partner[r], adjacency, seen, partner)) {
        partner[r] = l;
        return true;
      }
    }
    return false;
  }

  bool exclude_other(Mask chosen, int need, bool exact=true) {
    Mask unavailable = no[1 - parity];
    for (auto [condition, point] : units)
      if ((chosen & condition) == condition)
        unavailable |= point;
    Mask available = ~unavailable;
    int capacity = std::popcount(available);
    if (capacity < need || four_chunk_bound(available) < need)
      return true;
    std::array<Mask, 64> adjacency{};
    Mask used = unavailable;
    int greedy = 0;
    for (auto [condition, edge] : pairs) {
      if ((edge & unavailable) || (chosen & condition) != condition)
        continue;
      if (!(used & edge)) {
        used |= edge;
        if (capacity - ++greedy < need)
          return true;
      }
      int l = lo(edge), r = hi(edge);
      if (l & 1)
        std::swap(l, r);
      adjacency[l] |= bit(r);
    }
    std::array<int, 64> partner;
    partner.fill(-1);
    for (int l = 0; l < 64; l += 2) {
      Mask seen = 0;
      if (augment(l, adjacency, seen, partner) && --capacity < need)
        return true;
    }
    if(!exact)return false;
    ++extra;
    std::array<std::vector<Mask>, 6> forbidden;
    for (auto [cond, edge] : all_edges)
      if (!(edge & unavailable) && (chosen & cond) == cond)
        forbidden[std::popcount(edge)].push_back(edge);
    // Remove supersets of already forbidden pairs once for this dense mask.
    std::array<Mask,64> neighbor{};
    for(Mask edge:forbidden[2]) {
      int l=lo(edge), r=hi(edge);neighbor[l]|=bit(r);neighbor[r]|=bit(l);
    }
    for(int len:{3,4,5}){
      auto& group=forbidden[len];
      group.erase(std::remove_if(group.begin(),group.end(),[&](Mask e){
        for(Mask b=e;b;b&=b-1)if(neighbor[lo(b)]&e)return true;
        return false;
      }),group.end());
    }
    Mask mandatory=yes[1-parity];
    if(mandatory&~available)return true;
    std::array<Mask,64> compatible;
    std::array<std::vector<Mask>,64> around;
    for(int v=0;v<64;v++)compatible[v]=~(neighbor[v]|bit(v));
    for(int n=3;n<=5;n++)for(Mask e:forbidden[n])
      for(Mask v=e;v;v&=v-1)around[lo(v)].push_back(e);
    fiber::set_fibers(chosen,parity,0);
    if(!fiber::fiber_possible(available,need))return true;
    return !exact_clique(mandatory,available&~mandatory,compatible,around,need,true);
  }

  bool exact_clique(Mask chosen,Mask candidates,const std::array<Mask,64>& graph,
                    const std::array<std::vector<Mask>,64>& around,int need,bool use_fiber=false) {
    ++exact_nodes;
    int target_left=need-std::popcount(chosen);
    if(target_left<=0){completion=chosen;return true;}
    if(std::popcount(candidates)<target_left || four_chunk_bound(chosen|candidates)<need)return false;
    if(use_fiber && !fiber::fiber_possible(candidates|chosen,need))return false;
    // Each greedy color class contains pairwise incompatible points.
    // A clique can use at most one point in each class.
    std::array<int,64> order,upper;
    int used=0,colors=0;
    for(Mask todo=candidates;todo;){
      ++colors;
      for(Mask part=todo;part;){
        int v=lo(part);Mask slot=bit(v);
        order[used]=v;upper[used++]=colors;
        todo^=slot;part&=todo&~graph[v];
      }
    }
    for(int i=used-1;i>=0;i--){
      if(upper[i]<target_left)break;
      int v=order[i];Mask slot=bit(v);
      candidates^=slot;
      Mask next=candidates&graph[v],selected=chosen|slot;
      if(std::popcount(next)<target_left-1)continue;
      auto local=graph;
      bool ok=true;
      // A hyperedge can shrink to a new forbidden pair, a singleton, or
      // the empty set only when its newly selected vertex belongs to it.
      for(Mask e:around[v]){
        if(e&~(next|selected))continue;
        Mask rest=e&~selected;
        if(!rest){ok=false;break;}
        if(std::has_single_bit(rest)){next^=rest;continue;}
        if(std::popcount(rest)==2){
          int a=lo(rest),b=hi(rest);
          local[a]&=~bit(b);local[b]&=~bit(a);
        }
      }
      if(ok && exact_clique(selected,next,local,around,need,use_fiber))return true;
    }
    return false;
  }
};
bool quick_opposite(Mask selected, int p, Mask mandatory, Mask absent,
                    int need) {
  Mask edges[16], blocked = absent;
  for (int t = 0; t < 16; t++) {
    const int d = 2 * t + 1;
    Mask neighbor = selected & (selected >> d);
    Mask pair = (neighbor & (selected >> (2 * d))) << (t + p);
    // The progressions beginning on the other parity have three
    // opposite sites b,b+d,b+2d and two selected sites between them.
    Mask triple = neighbor >> (t + 1 - p);
    Mask h0 = mandatory, h1 = h0 >> d, h2 = h0 >> (2 * d);
    blocked |= (pair & (h0 >> d)) | ((pair & h0) << d);
    blocked |= (triple & h1 & h2) | ((triple & h0 & h2) << d) |
               ((triple & h0 & h1) << (2 * d));
    edges[t] = pair | (triple & h2) | ((triple & h0) << d);
  }
  Mask free = ~blocked;
  int bound = std::popcount(free);
  if (bound < need || four_chunk_bound(free) < need)
    return true;
  constexpr Mask even = 0x5555555555555555ull;
  for (int t = 0; t < 16; t++) {
    const int d = 2 * t + 1;
    Mask left = edges[t] & free & (free >> d) & even;
    free &= ~(left | (left << d));
    Mask other = edges[t] & free & (free >> d) & ~even;
    free &= ~(other | (other << d));
    bound -= std::popcount(left | other);
    if (bound < need)
      return true;
  }
  return false;
}
#include <chrono>
namespace pure_search {
int N,T,side,sites,lower,upper;
std::array<int,65> local_cap{};
std::array<Mask,65> bits_left{};
std::uint64_t nodes, masks, quick, completed;
bool inspect(Mask dense,int count,Search& other) {
    ++masks; int want=T-count;
    if(quick_opposite(dense,side,other.yes[1-side],other.no[1-side],want))return false;
    ++quick;
    if(other.exclude_other(dense,want))return false;
    ++completed;Board whole=0;
    for(int i=0;i<64;i++){
        if(dense&bit(i))whole|=board_bit(2*i+side);
        if(other.completion&bit(i))whole|=board_bit(2*i+1-side);
    }
    if(count_board(whole)!=T || (N<128 && whole>>N))throw std::logic_error("witness cardinality or extent");
    for(int d=1;4*d<N;++d)if(whole&(whole>>d)&(whole>>(2*d))&(whole>>(3*d))&(whole>>(4*d)))throw std::logic_error("witness progression");
    std::cout<<"WITNESS"; for(int i=0;i<N;i++)if(whole&board_bit(i))std::cout<<' '<<i+1;std::cout<<std::endl;
    return true;
}
bool visit(int i,Mask selected,Mask blocked,int count,Search &other) {
    ++nodes;
    // Each admissible subset has a unique last selected position.
    if(i>0 && (selected&bit(i-1)) && count>=lower && inspect(selected,count,other))return true;
    if(count==upper || i>=sites)return false;
    Mask available=bits_left[i]&~blocked;
    if(!available)return false;
    i=lo(available);
    if(count+local_cap[sites-i]<lower || count+four_chunk_bound(available)<lower)return false;
    Mask added=selected|bit(i), forbidden=blocked;
    for(int d=1;3*d<=i && i+d<sites;d++)
        if((selected&bit(i-d)) && (selected&bit(i-2*d)) && (selected&bit(i-3*d)))forbidden|=bit(i+d);
    if(visit(i+1,added,forbidden,count+1,other))return true;
    return visit(i+1,selected,blocked,count,other);
}
}
int main(int argc,char**argv) {
    using namespace pure_search;
    if(argc!=3)return 2;
    N=std::stoi(argv[1]);T=std::stoi(argv[2]);
    if(N<2||N>128||T<2||T>N)return 2;
    prepare_local_ranks();fiber::prepare_fiber_projection();
    if(small_cert::verify())return 2;
    for(int i=1;i<=64;i++) {
        local_cap[i]=i<=51?ranks[i]:local_cap[i-1]+1;
        for(int j=1;j<i;j++)local_cap[i]=std::min(local_cap[i],local_cap[j]+local_cap[i-j]);
    }
    const Board invalid=N==128?0:~(board_bit(N)-1);
    for(side=0;side<(N%2?2:1);side++){
        Search other(0,invalid,side);
        sites=(N+1-side)/2;lower=(T+1)/2;upper=local_cap[sites];
        for(int i=0;i<=sites;i++)bits_left[i]=(sites==64?~Mask(0):bit(sites)-1)&(i==64?0:~(bit(i)-1));
        auto start=std::chrono::steady_clock::now();nodes=0;masks=0;quick=0;completed=0;
        if(visit(0,0,0,0,other))return 1;
        std::chrono::duration<double> elapsed=std::chrono::steady_clock::now()-start;
        std::cout<<"parity="<<side<<" compressed length="<<sites<<" dense sizes "<<lower<<".."<<upper
                 <<" nodes="<<nodes<<" masks="<<masks<<" after quick="<<quick<<" completions="<<completed
                 <<" elapsed="<<elapsed.count()<<std::endl;
    }
    std::cout<<"Verified r5("<<N<<") <= "<<T-1<<" independently of the tables."<<std::endl;
}
