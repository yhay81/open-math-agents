// Ascending certificate chain at n=123, 126, 127 and 128.
// Build with clang++ or g++, -std=c++20 -O3. No libraries or data files.
// Requires the separate prefix certificate through 115, the 120/124 caps, and every preceding stage.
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

// Projection of the 15 end sites onto a fixed parity and its possible complement.
// At a given complete first parity, every boundary pattern of a genuine
// completion has passed this table, independently at the two ends.
namespace border {
constexpr int width=15, statuses=6561;
constexpr unsigned impossible=1u<<30, computed=1u<<31;
using Pattern=unsigned;
std::array<std::array<std::array<bool,256>,256>,2> valid{};
std::array<std::vector<unsigned>,2> memo;
std::array<int,256> trits{},rev{};
struct Side { int p,dense,m,shift; bool right; Mask region; };
std::array<Side,2> sides;
int size_n;
void prepare(int n,int total,const std::array<int,129>& caps) {
    size_n=n;
    for(unsigned x=0;x<256;x++)for(int j=0,weight=1;j<8;j++,weight*=3){
        if((x>>j)&1u){trits[x]+=weight;rev[x]|=1<<(7-j);}
    }
    for(auto &cache:memo)cache.resize(256*statuses);
    for(unsigned mask=0;mask<(1u<<width);mask++){
        bool ok=true;
        for(int j=1;j<=width;j++)
            if(std::popcount(mask&((1u<<j)-1))<total-caps[n-j])ok=false;
        for(int d=1;4*d<width;d++)
            if(mask&(mask>>d)&(mask>>(2*d))&(mask>>(3*d))&(mask>>(4*d)))ok=false;
        if(!ok)continue;
        int parts[2]{};
        for(int j=0;j<width;j++)if(mask&(1u<<j))parts[j%2]|=1<<(j/2);
        for(int p=0;p<2;p++)valid[p][parts[p]][parts[1-p]]=true;
    }
}
int oriented(Mask part,int shift,int count,bool right){
    auto x=unsigned(part>>shift)&((1u<<count)-1);
    return right ? rev[x]>>(8-count) : int(x);
}
void set_fixed(Mask fixed,int global_p){
    for(int side=0;side<2;side++){
        bool right=side;
        int p=global_p^(right?((size_n-1)&1):0);
        int dlen=(width+1-p)/2,olen=width-dlen;
        int shift_d=right?(size_n+1-global_p)/2-dlen:0;
        int shift_o=right?(size_n+global_p)/2-olen:0;
        sides[side]={p,oriented(fixed,shift_d,dlen,right),olen,shift_o,right,
                     ((Mask(1)<<olen)-1)<<shift_o};
    }
}
unsigned permitted(const Side& side,int req,int possible){
    if(req&~possible)return impossible;
    int key=side.dense*statuses+trits[req]+trits[possible];
    unsigned &entry=memo[side.p][key];
    if(entry)return entry;
    unsigned optional=possible^req, support=0, maximum=0;
    bool found=false;
    for(unsigned t=optional;;t=(t-1)&optional){
        unsigned pattern=req|t;
        if(valid[side.p][side.dense][pattern]){
            found=true;support|=pattern;maximum=std::max(maximum,unsigned(std::popcount(pattern)));
        }
        if(!t)break;
    }
    entry=found?(computed|support|(maximum<<8)):impossible;
    return entry;
}
bool restrict_sites(Mask must,Mask& possible,int want){
    int outer=0;Mask regions=0;
    for(const auto &s:sides){
        int need=oriented(must,s.shift,s.m,s.right),avail=oriented(possible,s.shift,s.m,s.right);
        unsigned result=permitted(s,need,avail);
        if(result==impossible)return false;
        unsigned support=result&255;
        if(s.right)support=rev[support]>>(8-s.m);
        possible&=~s.region|(Mask(support)<<s.shift);
        outer+=int((result>>8)&15); regions|=s.region;
    }
    return outer+four_chunk_bound(possible&~regions)>=want;
}
}

// Bounds for the complementary parity, conditional on the chosen parity,
// on disjoint 20-site intervals and on the seven progressions of step 7.
namespace twenty {
using Small=std::uint32_t;
constexpr unsigned all=1023;
std::array<std::array<std::array<unsigned char,1024>,1024>,2> rank{};
std::array<std::array<std::array<Board,256>,8>,2> seven{};
void prepare(){
    std::array<unsigned,1024> dilated{};
    for(unsigned s=1;s<=all;s++)dilated[s]=dilated[s&(s-1)]|(1u<<(2*std::countr_zero(s)));
    for(int p=0;p<2;p++)for(unsigned fixed=0;fixed<=all;fixed++){
        auto &r=rank[p][fixed]; unsigned f=dilated[fixed]<<p;
        for(unsigned v=1;v<=all;v++){
            unsigned both=f|(dilated[v]<<(1-p));int best=std::popcount(v);
            for(int d=1;4*d<20;d++){
                unsigned hits=both&(both>>d)&(both>>(2*d))&(both>>(3*d))&(both>>(4*d));
                if(!hits)continue;
                int first=std::countr_zero(hits);best=0;
                for(int j=0;j<5;j++){
                    int x=first+j*d;
                    if((x%2)!=p)best=std::max(best,int(r[v^(1u<<(x/2))]));
                }
                break;
            }
            r[v]=best;
        }
    }
    for(int p=0;p<2;p++)for(int i=0;i<64;i++){
        int site=2*i+p,r=site%7,j=(site/7)/2;
        for(int v=0;v<256;v++)if((v>>(i%8))&1)seven[p][i/8][v]|=Board(1)<<(16*r+j);
    }
}
Board project(Mask sites,int p){
    Board packed=0;
    for(int i=0;i<8;i++){packed|=seven[p][i][sites&255];sites>>=8;}
    return packed;
}
bool enough(Mask fixed,Mask allowed,int p,int goal){
    int total=0;
    for(int start=0;start<64;start+=10)
        total+=rank[p][(fixed>>start)&all][(allowed>>start)&all];
    if(total<goal)return false;
    // Pad the two partial end intervals by zero to the full 20-site rank.
    total=rank[p][fixed&31][allowed&31];
    for(int start=5;start<64;start+=10)
        total+=rank[p][(fixed>>start)&all][(allowed>>start)&all];
    if(total<goal)return false;
    Board f=project(fixed,p),v=project(allowed,1-p);total=0;
    for(int r=0;r<7;r++){
        total+=rank[p^(r%2)][unsigned(f)&all][unsigned(v)&all];
        f>>=16;v>>=16;
    }
    return total>=goal;
}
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
struct EndCase {
  int left, right;
  Board yes, no;
};
constexpr int prefix_caps[116]={0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17, 18, 18, 19, 20, 21, 21, 22, 22, 23, 24, 24, 25, 26, 27, 28, 28, 29, 30, 31, 32, 32, 32, 32, 32, 33, 33, 34, 35, 35, 36, 36, 37, 38, 39, 40, 40, 41, 42, 43, 44, 44, 45, 46, 47, 48, 48, 48, 48, 48, 48, 48, 49, 50, 51, 52, 52, 53, 54, 55, 56, 56, 57, 58, 59, 60, 60, 61, 62, 63, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67};
std::array<int,129> known_caps(){
  std::array<int,129> caps{};
  for(int k=1;k<domain;k++){
    int value=k<=115?prefix_caps[k]:k;
    for(auto anchor:std::array<std::pair<int,int>,6>{{{120,70},{123,72},{124,73},{125,73},{126,73},{127,73}}}){
        if(anchor.first<domain && k<=anchor.first)value=std::min(value,anchor.second);
    }
    for(int j=1;2*j<=k;j++)value=std::min(value,caps[j]+caps[k-j]);
    caps[k]=value;
  }
  return caps;
}
std::vector<EndCase> end_cases() {
  // Subadditivity follows by partitioning any interval into consecutive
  // intervals. Extra upper bounds used below come from separate transcripts.
  auto bound=known_caps();
  int width=domain-115;
  if(const char* env=std::getenv("WIDTH"))width=std::stoi(env);
  if(width<1 || width>13)throw std::runtime_error("bad endpoint width");
  std::vector<unsigned> patterns;
  for (unsigned m = 0; m < (1u << width); m++) {
    if (std::popcount(m) < target-bound[domain-width])
      continue;
    bool good = true;
    for (int d = 1; 4 * d < width; d++)
      if (m & (m >> d) & (m >> (2 * d)) & (m >> (3 * d)) & (m >> (4 * d)))
        good = false;
    // Every initial subinterval obeys the lower bound supplied by its complement.
    for(int j=1;good && j<=width;j++){
      unsigned prefix=(1u<<j)-1;
      if(std::popcount(m&prefix)<target-bound[domain-j])good=false;
    }
    if(good)patterns.push_back(m);
  }
  if (domain==128 && target==77 && patterns.size() != 34)
    throw std::logic_error("end-pattern count");
  std::vector<std::pair<Board, int>> windows;
  for (int k=5; k<domain; k++) {

    int upper=bound[k];
    bool decomposable=false;
    for(int t=1;2*t<=k;t++)if(bound[t]+bound[k-t]<=upper)decomposable=true;
    if(decomposable)continue;
    for (int d = 1; (k - 1) * d < 128; d++) {
      Board shape = 0;
      for (int z = 0; z < k; z++)
        shape |= board_bit(z * d);
      for (int a = 0; a + (k - 1) * d < 128; a++)
        windows.push_back({shape << a, upper});
    }
  }
  Board first=board_bit(64)-1;
  Board last=first<<(domain-64);
  windows.push_back({first,39});
  windows.push_back({last,39});
  for(int r=0;r<5;r++){
    Board outside=0;
    for(int j=0;j<domain;j++)if(j%5!=r)outside|=board_bit(j);
    windows.push_back({outside,68});
  }
  std::vector<EndCase> cases;
  for (size_t l = 0; l < patterns.size(); l++)
    for (size_t r = l; r < patterns.size(); r++) {
      Board yes = 0, no = domain==128?0:~(board_bit(domain)-1);
      for (int i = 0; i < width; i++) {
        ((patterns[l] >> i) & 1 ? yes : no) |= board_bit(i);
        ((patterns[r] >> i) & 1 ? yes : no) |= board_bit(domain-1-i);
      }
      bool possible = true;
      while (possible) {
        Board old = yes | no;
        for (auto [w, upper] : windows) {
          int present = count_board(yes & w), outside = count_board(~(w | no));
          if (present > upper || outside < target - upper) {
            possible = false;
            break;
          }
          if (present == upper)
            no |= w & ~yes;
          if (outside == target - upper)
            yes |= ~(w | no);
          if (yes & no) {
            possible = false;
            break;
          }
        }
        if (old == (yes | no))
          break;
      }
      if (possible)
        cases.push_back({int(l), int(r), yes, no});
    }
  if (domain==128 && target==77 && cases.size() != 264)
    throw std::logic_error("surviving end count");
  return cases;
}
extern std::array<unsigned char,1u<<21> rank21;
// Derive activated singletons and all activated opposite-parity bipartite
// pairs from the alternating positions of a five-term progression.
struct ActivatedMatching {
  Mask blocked;
  std::array<Mask,16> starts{};
};
ActivatedMatching mixed_matching(Mask dense,int p,Mask mandatory,Mask absent){
    ActivatedMatching out{absent,{}};
    for(int t=0;t<16;t++){
        int d=2*t+1;
        Mask f2=dense&(dense>>d);
        Mask low_pair=(f2&(dense>>(2*d)))<<(t+p);
        Mask triple=f2>>(t+1-p);
        Mask a=mandatory,b=a>>d,c=a>>(2*d);
        out.blocked|=(low_pair&b)|((low_pair&a)<<d);
        out.blocked|=(triple&b&c)|((triple&a&c)<<d)|((triple&a&b)<<(2*d));
        out.starts[t]=low_pair|(triple&c)|((triple&a)<<d);
    }
    return out;
}
std::array<Mask,64> matching_graph(const ActivatedMatching& active,Mask available,
                                  const std::array<Mask,64>& pure_edges){
    std::array<Mask,64> adj{};
    for(int v=0;v<64;v+=2)if(available&bit(v))adj[v]=pure_edges[v]&available;
    for(int t=0;t<16;t++){
        int d=2*t+1;
        for(Mask b=active.starts[t]&available&(available>>d);b;b&=b-1){
            int i=lo(b);int l=(i&1)?i+d:i,r=(i&1)?i:i+d;
            adj[l]|=bit(r);
        }
    }
    return adj;
}

// Enumerate just the APs whose primary sites are all fixed and whose
// complementary sites are still accessible. The compressed gap equals
// the original gap for the alternating positions in either parity.
void active_rows(Mask chosen,Mask available,int p,Mask mandatory,
                 std::array<std::vector<Mask>,6>& rows){
  auto add=[&](Mask row){
    Mask edge=row&~mandatory;
    rows[std::popcount(edge)].push_back(edge);
  };
  for(int t=0;t<16;t++){
    int d=2*t+1;
    Mask f2=chosen&(chosen>>d);
    Mask a2=available&(available>>d);
    Mask pairs=((f2&(chosen>>(2*d)))<<(t+p))&a2;
    for(;pairs;pairs&=pairs-1){Mask x=pairs&-pairs;add(x|(x<<d));}
    Mask triples=(f2>>(t+1-p))&a2&(available>>(2*d));
    for(;triples;triples&=triples-1){Mask x=triples&-triples;add(x|(x<<d)|(x<<(2*d)));}
  }
  for(int d=1;4*d<64;d++){
    Mask hits=available&(available>>d)&(available>>(2*d))&(available>>(3*d))&(available>>(4*d));
    for(;hits;hits&=hits-1){
      Mask x=hits&-hits;
      add(x|(x<<d)|(x<<(2*d))|(x<<(3*d))|(x<<(4*d)));
    }
  }
}

std::array<std::array<Mask,2>,2> half_sites;
void prepare_halves(){
  for(int j=0;j<domain;j++){
    if(j<64)half_sites[0][j%2]|=bit(j/2);
    if(j>=domain-64)half_sites[1][j%2]|=bit(j/2);
  }
}
struct Search {
  std::array<std::vector<Mask>,6> forbidden;
  std::array<std::vector<Mask>,64> around;
  std::array<Mask,32> packed_edges{};
  int packed_count=0;
  Mask pure_units=0;
  std::array<Mask,64> pure_edges{};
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
        if(!layer[p]){
          if(std::has_single_bit(other))pure_units|=other;
          if(std::popcount(other)==2 && ((lo(other)^hi(other))&1)){
            int l=lo(other),r=hi(other);if(l&1)std::swap(l,r);pure_edges[l]|=bit(r);
          }
        }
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

  int half_remaining[2]{};
  bool fits_halves(Mask available, int need) const {
    for(int k=0;k<2;k++){
      Mask side=half_sites[k][1-parity];
      if(half_remaining[k]+four_chunk_bound(available&~side)<need)return false;
    }
    return true;
  }
  bool exclude_other(Mask chosen, int need, bool exact=true) {
    for(int k=0;k<2;k++)half_remaining[k]=39-std::popcount(chosen&half_sites[k][parity]);
    auto active=mixed_matching(chosen,parity,yes[1-parity],no[1-parity]|pure_units);
    Mask unavailable=active.blocked;
    if(yes[1-parity]&unavailable)return true;
    Mask available = ~unavailable;
    border::set_fixed(chosen,parity);
    if(!border::restrict_sites(yes[1-parity],available,need))return true;
    if(!fits_halves(available,need))return true;
    unavailable=~available;
    if(!twenty::enough(chosen,available,parity,need))return true;
    int capacity = std::popcount(available);
    if (capacity < need || four_chunk_bound(available) < need)
      return true;
    auto adjacency=matching_graph(active,available,pure_edges);
    std::array<int,64> partner;partner.fill(-1);
    Mask free_right=available, matched_left=0;
    for(int l=0;l<64;l+=2){
      Mask options=adjacency[l]&free_right;
      if(!options)continue;
      int r=lo(options);partner[r]=l;free_right^=bit(r);matched_left|=bit(l);
      if(--capacity<need)return true;
    }
    for(int l=0;l<64;l+=2){
      if((matched_left&bit(l)) || !adjacency[l])continue;
      Mask seen=0;
      if(augment(l,adjacency,seen,partner) && --capacity<need)return true;
    }
    if(!exact)return false;
    packed_count=0;
    for(int right=0;right<64;right++)if(partner[right]>=0)
      packed_edges[packed_count++]=bit(right)|bit(partner[right]);
    ++extra;
    for(auto& rows:forbidden)rows.clear();
    for(auto& rows:around)rows.clear();
    active_rows(chosen,available,parity,yes[1-parity],forbidden);
    if(!forbidden[0].empty())return true;
    for(Mask single:forbidden[1])available&=~single;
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
    for(int v=0;v<64;v++)compatible[v]=~(neighbor[v]|bit(v));
    for(int n=3;n<=5;n++)for(Mask e:forbidden[n])
      for(Mask v=e;v;v&=v-1)around[lo(v)].push_back(e);
    fiber::set_fibers(chosen,parity,6);
    if(!fiber::fiber_possible(available,need))return true;
    return !exact_clique(mandatory,available&~mandatory,compatible,around,need,true);
  }

  bool exact_clique(Mask chosen,Mask candidates,const std::array<Mask,64>& graph,
                    const std::array<std::vector<Mask>,64>& around,int need,bool use_fiber=false) {
    ++exact_nodes;
    int target_left=need-std::popcount(chosen);
    if(target_left<=0){completion=chosen;return true;}
    if(std::popcount(candidates)<target_left || four_chunk_bound(chosen|candidates)<need)return false;
    if(use_fiber) {
      Mask possible=candidates|chosen;
      if(!border::restrict_sites(chosen,possible,need) || !fiber::fiber_possible(possible,need))return false;
      if(!fits_halves(possible,need))return false;
      candidates &= possible;
    }
    // Each greedy color class contains pairwise incompatible points.
    // A clique can use at most one point in each class.
    std::array<int,64> order,upper;
    Mask singleton_colors=0;
    int used=0,colors=0;
    for(Mask todo=candidates;todo;){
      ++colors;int color_start=used;
      for(Mask part=todo;part;){
        int v=lo(part);Mask slot=bit(v);
        order[used]=v;upper[used++]=colors;
        todo^=slot;part&=todo&~graph[v];
      }
      if(used==color_start+1)singleton_colors|=bit(order[color_start]);
    }
    if(colors<target_left)return false;
    if(colors!=target_left)singleton_colors=0;
    if(packed_count){
      Mask coupled=0;
      int occupied_colors=std::popcount(candidates);
      for(int i=0;i<packed_count;i++){
        Mask edge=packed_edges[i];
        if((edge&candidates)==edge){
          coupled|=edge;
          if(--occupied_colors<target_left)return false;
        }
      }
      if(occupied_colors==target_left)singleton_colors|=candidates&~coupled;
    }
    if(singleton_colors){
      // Every completion must meet every color, hence contains all its singletons.
      Mask selected=chosen|singleton_colors, next=candidates&~singleton_colors;
      auto local=graph;
      for(Mask forced=singleton_colors;forced;forced&=forced-1){
        int v=lo(forced);
        if(singleton_colors&~(graph[v]|bit(v)))return false;
        next&=graph[v];
      }
      if(std::popcount(next|selected)<need)return false;
      for(Mask forced=singleton_colors;forced;forced&=forced-1){
        int v=lo(forced);
        for(Mask e:around[v]){
          if(e&~(next|selected))continue;
          Mask rest=e&~selected;
          if(!rest)return false;
          if(std::has_single_bit(rest)){next&=~rest;continue;}
          if(std::popcount(rest)==2){
            int a=lo(rest),b=hi(rest);
            local[a]&=~bit(b);local[b]&=~bit(a);
          }
        }
      }
      return exact_clique(selected,next,local,around,need,use_fiber);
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
using B = uint32_t;
using H = unsigned __int128;
constexpr int caps[33] = {0,  1,  2,  3,  4,  4,  5,  6,  7,  8,  8,
                          9,  10, 11, 12, 12, 13, 14, 15, 16, 16, 16,
                          16, 16, 17, 18, 18, 19, 20, 21, 21, 22, 22};
struct Quarter {
  B on = 0, off = 0;
  int extent=0, minimum=0;
  std::array<int,33> tail{};
  static std::array<int,33> cap_suffix(B allowed,int len){
    std::array<int,33> result{};
    for(int i=len-1;i>=0;i--){
      int best=caps[len-i];
      for(int k=1;k<=21 && i+k<=len;k++){
        B slice=(allowed>>i)&((B(1)<<k)-1);
        best=std::min(best,int(rank21[slice])+result[i+k]);
      }
      result[i]=best;
    }
    return result;
  }
  std::vector<B> endings[32], groups[33];
  void generate(int x, B chosen, int count) {
    if (x == extent) {
      if (count >= minimum)
        groups[count].push_back(chosen);
      return;
    }
    if (count + tail[x] < minimum)
      return;
    B b = B(1) << x;
    if (!(on & b))
      generate(x + 1, chosen, count);
    if (off & b)
      return;
    for (B e : endings[x])
      if ((chosen & e) == e)
        return;
    generate(x + 1, chosen | b, count + 1);
  }
  Quarter(int p, H fixed, H absent) {
    H layer = 0;
    for (int i = 0; i < 32; i++) {
      H v = H(1) << (4 * i + p);
      layer |= v;
      if (v & fixed)
        on |= B(1) << i;
      if (v & absent)
        off |= B(1) << i;
    }
    for (int d = 1; 4 * d < 128; d++)
      for (int a = 0; a + 4 * d < 128; a++) {
        H e = 0;
        for (int j = 0; j < 5; j++)
          e |= H(1) << (a + j * d);
        if ((e & absent) || (e & ~(layer | fixed)))
          continue;
        B required = 0;
        for (int i = 0; i < 32; i++)
          if (e & (H(1) << (4 * i + p)))
            required |= B(1) << i;
        if (!required)
          throw std::logic_error("infeasible fixed input");
        int last = 31 - std::countl_zero(required);
        endings[last].push_back(required ^ (B(1) << last));
      }
    extent=(domain+3-p)/4;
    const int partner=(p+2)%4;
    int partner_extent=(domain+3-partner)/4;
    B permitted=0;
    for(int i=0;i<partner_extent;i++)
      if(!(absent&board_bit(4*i+partner)))permitted|=B(1)<<i;
    minimum=dense_threshold()-cap_suffix(permitted,partner_extent)[0];
    tail=cap_suffix(~off,extent);
    generate(0, 0, 0);
  }
};
std::uint64_t spread(B x) {
  uint64_t v = x;
  v = (v | (v << 16)) & 0x0000ffff0000ffffULL;
  v = (v | (v << 8)) & 0x00ff00ff00ff00ffULL;
  v = (v | (v << 4)) & 0x0f0f0f0f0f0f0f0fULL;
  v = (v | (v << 2)) & 0x3333333333333333ULL;
  return (v | (v << 1)) & 0x5555555555555555ULL;
}
using Conditions = std::vector<std::pair<B, std::vector<B>>>;
Conditions conditions(int p, int pq, H fixed, H absent) {
  std::unordered_map<B, std::vector<B>> bad;
  for (int d = 1; 4 * d < 128; d++)
    for (int x = 0; x + 4 * d < 128; x++) {
      B local[2]{};
      bool valid = true;
      for (int j = 0; j < 5; j++) {
        int v = x + j * d;
        if (fixed & (H(1) << v))
          continue;
        if ((v & 1) != p || (absent & (H(1) << v))) {
          valid = false;
          break;
        }
        local[(v >> 1) & 1] |= B(1) << (v / 4);
      }
      if (valid && local[0] && local[1])
        bad[local[1 - pq]].push_back(local[pq]);
    }
  Conditions out(bad.begin(), bad.end());
  std::sort(out.begin(), out.end(), [](const auto &a, const auto &b) {
    return std::popcount(a.first) < std::popcount(b.first);
  });
  return out;
}
// A direct bit-parallel packing of the forced holes and disjoint pairs in
// the opposite parity. All indices here are compressed to a 64-site line.
bool quick_opposite(Mask selected, int p, Mask mandatory, Mask absent,
                    int need) {
  Mask edges[16], middle_pairs[16], three_sites[16], blocked = absent;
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
    middle_pairs[t] = triple & h1;
    three_sites[t] = triple;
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
  // Previous disjoint forbidden pairs cost one slot each. On the
  // uncovered sites the pure-parity rank remains available in addition.
  int lost = std::popcount(Mask(~blocked)) - bound;
  int held = lost;
  if (held + four_chunk_bound(free) < need) return true;
  // A mandatory middle site in an activated alternating triple forbids its
  // two outside sites simultaneously. Choose disjoint such pairs.
  for (int t = 0; t < 16; ++t) {
    const int gap = 2 * (2 * t + 1);
    Mask starts = middle_pairs[t] & free & (free >> gap);
    while (starts) {
      Mask first = starts & -starts, second = first << gap;
      free &= ~(first | second);
      starts &= ~(first | second);
      ++held; --bound;
    }
    if (bound < need) return true;
  }
  if (held + four_chunk_bound(free) < need) return true;
  // With the two interleaved primary sites occupied, all three opposite
  // sites form a forbidden triple. Each disjoint triple has capacity two.
  for (int t = 0; t < 16; ++t) {
    const int gap = 2 * t + 1;
    Mask starts = three_sites[t] & free & (free >> gap) & (free >> (2 * gap));
    while (starts) {
      Mask first = starts & -starts;
      Mask used = first | (first << gap) | (first << (2 * gap));
      free &= ~used;
      starts &= ~used;
      held += 2; --bound;
    }
    if (bound < need) return true;
  }
  if (held + four_chunk_bound(free) < need) return true;
  return std::popcount(selected)>=dense_threshold() && !twenty::enough(selected,free,p,need-held);
}
using ProjectedKey=std::tuple<int,Mask,Mask,std::vector<Mask>>;
struct GroupItem{
  EndCase boundary;int parity;int original_left,original_right,original_parity;
  bool owns_tie;
};
int cheaper_tied_parity(const EndCase &c){
  if(domain%2==0 && c.left==c.right)return 0;
  std::array<Board,2> cost{};
  for(int p=0;p<2;p++){
    int count=0,free=0;
    for(int j=p;j<128;j+=2){
      Board point=board_bit(j);
      count+=bool(c.yes&point);
      free+=!((c.yes|c.no)&point);
    }
    int want=target/2-count;
    if(want<0 || want>free)continue;
    cost[p]=1;
    for(int i=1;i<=want;i++)cost[p]=cost[p]*(free+1-i)/i;
  }
  return cost[1]<cost[0]?1:0;
}
Board reflect_inside(Board x){
 Board v=0;for(int j=0;j<domain;j++)if(x&board_bit(j))v|=board_bit(domain-1-j);
 return v;
}
ProjectedKey projection(const GroupItem& x){
 const int p=x.parity;const auto& c=x.boundary;
 Mask on=0,off=0;for(int j=0;j<64;j++){
    if(c.yes&board_bit(2*j+p))on|=bit(j);
    if(c.no&board_bit(2*j+p))off|=bit(j);
 }
 std::vector<Mask> extra;
 for(int d=1;4*d<128;d+=2)for(int a=0;a+4*d<128;a++){
    Mask must=0;bool active=true;
    for(int j=0;j<5;j++){
       int v=a+j*d;if(c.no&board_bit(v)){active=false;break;}
       if(c.yes&board_bit(v))continue;
       if(v%2!=p){active=false;break;}
       must|=bit(v/2);
    }
    if(active)extra.push_back(must);
 }
 std::sort(extra.begin(),extra.end());extra.erase(std::unique(extra.begin(),extra.end()),extra.end());
 return {p,on,off,std::move(extra)};
}
struct Cluster{
 Search common;
 std::vector<Search> cases;
 std::vector<bool> tie;
 std::uint64_t leaves=0;
 Cluster(Board y,Board z,int p,const std::vector<GroupItem>& rows):common(y,z,p){
    for(auto &x:rows){
      cases.emplace_back(x.boundary.yes,x.boundary.no,p);tie.push_back(x.owns_tie);
    }
 }
 void test(Mask dense,int p,int need){
    if(cases.size()>1 && (quick_opposite(dense,p,common.yes[1-p],common.no[1-p],need) || common.exclude_other(dense,need,false)))return;
    for(size_t index=0;index<cases.size();index++){
       if(2*need==target && !tie[index])continue;
       auto& solver=cases[index];
       if(quick_opposite(dense,p,solver.yes[1-p],solver.no[1-p],need)||solver.exclude_other(dense,need))continue;
       Board witness=0;for(int j=0;j<64;j++){
          if(dense&bit(j))witness|=board_bit(2*j+p);
          if(solver.completion&bit(j))witness|=board_bit(2*j+1-p);
       }
       if(count_board(witness)<target)throw std::logic_error("short witness");
       for(int d=1;4*d<128;d++)if(witness&(witness>>d)&(witness>>(2*d))&(witness>>(3*d))&(witness>>(4*d)))throw std::logic_error("bad witness");
       if(domain<128 && (witness>>domain))throw std::logic_error("outside domain");
       std::cout<<"WITNESS";for(int j=0;j<domain;j++)if(witness&board_bit(j))std::cout<<' '<<j+1;std::cout<<std::endl;std::exit(1);
    }
 }
};
struct PartnerTable{
    std::vector<Mask> table, small, large;
    std::vector<unsigned> order;
    int rule_words;
};
PartnerTable partner_table(const std::vector<B>& b,const Conditions& conditions) {
    const size_t words=(b.size()+63)/64, rows=conditions.size(), rc=(rows+63)/64;
    PartnerTable data;
    data.rule_words=rc;data.table.resize(words*rows);data.order.resize(rows);
    std::vector<unsigned> frequency(rows);
    for(unsigned r=0;r<rows;r++)data.order[r]=r;
    auto prepare=[&](int step){
        std::vector<Mask> codes(rc*((words+step-1)/step));
        for(size_t begin=0;begin<words;begin+=step){
          B common=~B(0);
          for(size_t j=begin*64;j<std::min(b.size(),(begin+step)*64);j++)common&=b[j];
          for(size_t r=0;r<rows;r++)if((conditions[r].first&common)==conditions[r].first){
             codes[(begin/step)*rc+r/64]|=bit(r%64);
          }
        }
        return codes;
    };
    data.small=prepare(16);data.large=prepare(512);
    for(size_t w=0;w<words;w++){
        std::array<Mask,32> present{};
        for(size_t i=64*w;i<std::min(b.size(),64*w+64);i++){
            Mask slot=bit(i%64);
            for(B m=b[i];m;m&=m-1)present[std::countr_zero(m)]|=slot;
        }
        for(size_t r=0;r<rows;r++){
            Mask hit=~Mask(0);
            for(B m=conditions[r].first;m;m&=m-1)hit&=present[std::countr_zero(m)];
            data.table[w*rows+r]=hit;frequency[r]+=std::popcount(hit);
        }
    }
    std::stable_sort(data.order.begin(),data.order.end(),[&](unsigned x,unsigned y){return frequency[x]>frequency[y];});
    return data;
}
std::array<unsigned char,1u<<21> rank21;
void build21(){
 for(unsigned m=1;m<rank21.size();m++){
  rank21[m]=std::popcount(m);
  for(int d=1;d<=5;d++){
   unsigned hit=m&(m>>d)&(m>>(2*d))&(m>>(3*d))&(m>>(4*d));
   if(!hit)continue;hit&=-hit;unsigned char k=0;
   for(int j=0;j<5;j++)k=std::max(k,rank21[m^(hit<<(j*d))]);
   rank21[m]=k;break;
  }
 }
}
B compact(Mask m,int q){B k=0;for(int j=0;j<32;j++)if((m>>(2*j+q))&1)k|=B(1)<<j;return k;}
bool quarter_impossible(const Conditions& rules,const std::vector<unsigned>& active,B off,int need){
 B avail=~off;
 for(unsigned r:active)if(std::has_single_bit(rules[r].first))avail&=~rules[r].first;
 int size=std::popcount(avail);
 if(size<need)return true;
 constexpr unsigned mask=(1u<<21)-1;
 if(rank21[avail&mask]+rank21[avail>>21]<need || rank21[avail&((1u<<11)-1)]+rank21[avail>>11]<need)return true;
 B used=~avail;
 for(unsigned r:active){
   B e=rules[r].first;
   if(!(used&e)){used|=e;if(--size<need)return true;}
 }
 return false;
}
void combine(Cluster& S,int p,int q,const std::vector<B>& a,const std::vector<B>& b,
             int total,const Conditions& forbid,const PartnerTable& data,
             size_t begin=0,size_t end=~size_t(0)){
  if(a.empty()||b.empty())return;
  const size_t words=(b.size()+63)/64,rows=forbid.size(); const B other_off=compact(S.common.no[p],1-q);const int bn=std::popcount(b.front());
  std::vector<unsigned> active;std::vector<Mask> active_mask(data.rule_words);
  auto rejected=[&](const Mask* codes){
    for(int j=0;j<data.rule_words;j++)if(codes[j]&active_mask[j])return true;
    return false;
  };
  for (size_t i = begin; i < std::min(end,a.size()); ++i) {
    B A = a[i];
    active.clear();std::fill(active_mask.begin(),active_mask.end(),0);
    for (unsigned r : data.order)
      for (auto e : forbid[r].second)
        if ((e & A) == e) {
          active.push_back(r);active_mask[r/64]|=bit(r%64);
          break;
        }
    if(words>4 && quarter_impossible(forbid,active,other_off,bn))continue;
    uint64_t seed = spread(A) << q;
    if(quick_opposite(seed|S.common.yes[p],p,S.common.yes[1-p],S.common.no[1-p],target-total))continue;
    for (size_t w = 0; w < words; w++) {
      if(!(w%512) && rejected(data.large.data()+(w/512)*data.rule_words)){w+=511;continue;}
      if(!(w%16) && rejected(data.small.data()+(w/16)*data.rule_words)){w+=15;continue;}
      uint64_t ok = (w + 1 < words || b.size() % 64 == 0)
                        ? ~Mask(0)
                        : (bit(b.size() % 64) - 1);
      auto row = data.table.data() + w * rows;
      for (auto r : active) {
        ok &= ~row[r];
        if (!ok)
          break;
      }
      while (ok) {
        B bmask = b[w * 64 + lo(ok)];
        ok &= ok - 1;
        uint64_t dense = seed | (spread(bmask) << (1 - q));
        ++S.leaves;
        S.test(dense,p,target-total);
      }
    }
  }
}

int main(int argc, char **argv) {
  if(argc<3)return 2;domain=std::stoi(argv[1]);target=std::stoi(argv[2]);argc-=2;argv+=2;
  if(domain<125 || domain>128 || target!=74)return 2;
  prepare_halves(); prepare_local_ranks(); build21(); fiber::prepare_fiber_projection();
  if (small_cert::verify() != 0)
    throw std::logic_error("small-interval verification failed");
  if (!std::equal(caps, caps + 33, ranks))
    throw std::logic_error("quarter ranks differ");
  twenty::prepare();
  border::prepare(domain,target,known_caps());
  auto cases = end_cases();
  unsigned expected=0;for(auto &c:cases)expected+=(domain%2==0 && c.left==c.right)?1:2;
  if(argc==2 && std::string(argv[1])=="--estimate"){std::cout<<domain<<" "<<target<<" endpoints "<<cases.size()<<" branches "<<expected<<std::endl;return 0;}
  if (argc == 3 && std::string(argv[1]) == "--rotate") {
    int start = std::stoi(argv[2]);
    if (start < 0 || start >= int(cases.size()))
      return 2;
    std::rotate(cases.begin(), cases.begin() + start, cases.end());
    argc = 1;
  }
  if (argc == 2 && std::string(argv[1]) == "--cases") {
    auto print = [](Board x) {
      const char *h = "0123456789abcdef";
      for (int i = 31; i >= 0; i--)
        std::cout << h[unsigned((x >> (4 * i)) & 15)];
    };
    for (auto c : cases) {
      std::cout << c.left << ':' << c.right << ' ';
      print(c.yes);
      std::cout << ' ';
      print(c.no);
      std::cout << std::endl;
    }
    return 0;
  }
  std::map<ProjectedKey,std::vector<GroupItem>> grouped;
  for(auto c:cases)for(int p=0;p<(domain%2==0 && c.left==c.right?1:2);p++){
       EndCase norm=c;int side=p;
       if(domain%2==0 && p==1){
         norm.left=c.right;norm.right=c.left;norm.yes=reflect_inside(c.yes);
         norm.no=reflect_inside(c.no)|(domain==128?0:~(board_bit(domain)-1));side=0;
       }
       GroupItem row{norm,side,c.left,c.right,p,target%2!=0 || p==cheaper_tied_parity(c)};grouped[projection(row)].push_back(row);
  }
  std::cout<<"GROUPS "<<grouped.size()<<" branches "<<expected<<std::endl;
  if(argc==2 && std::string(argv[1])=="--groups")return 0;
  bool plan=argc==2 && std::string(argv[1])=="--pieces";
  bool streaming=argc==3 && std::string(argv[1])=="--pieces-from";
  bool single_piece=argc==3 && std::string(argv[1])=="--piece";
  streaming|=single_piece;
  size_t skip=streaming?std::stoull(argv[2]):0, piece=0;
  if(!plan && argc!=1 && argc!=3)return 2;
  unsigned done=0;int group_index=-1;
  bool from=argc==3 && std::string(argv[1])=="--from";
  int first=argc==3?std::stoi(argv[2]):0;
  for(auto& [key, rows]:grouped){
      ++group_index;
      if(!streaming && argc==3 && (from ? group_index<first : (std::string(argv[1])!="--group" || group_index!=first)))continue;
      const int p=std::get<0>(key);const auto& c=rows[0].boundary;
      bool tie=std::any_of(rows.begin(),rows.end(),[](const auto &r){return r.owns_tie;});
      int minimum=dense_threshold()+(target%2==0 && !tie);
      int maximum=std::min(40,known_caps()[(domain+1-p)/2]);
      Board y=~Board(0),z=~Board(0);
      for(auto &x:rows){y&=x.boundary.yes;z&=x.boundary.no;}
      Cluster cert(y,z,p,rows);
      Quarter left(p, c.yes, c.no), right(p + 2, c.yes, c.no);
      auto forward = conditions(p, 0, c.yes, c.no),
           reverse = conditions(p, 1, c.yes, c.no);
      for(int q=0;q<2;q++){
          auto& sources=q?right:left;
          auto& partners=q?left:right;
          const auto& rules=q?reverse:forward;
          for(int j=quarter_min();j<=22;j++){
              const auto& b=partners.groups[j];
              if(b.empty())continue;
              std::vector<int> groups;
              for(int i=quarter_min();i<=22;i++){
                  const auto& a=sources.groups[i];
                  if(a.empty() || i+j<minimum || i+j>maximum)continue;
                  if(q==0 ? a.size()<=b.size() : a.size()<b.size())groups.push_back(i);
              }
              if(groups.empty())continue;
              if(!plan && !streaming){
                auto hits=partner_table(b,rules);
                for(int i:groups)combine(cert,p,q,sources.groups[i],b,i+j,rules,hits);
                continue;
              }
              PartnerTable hits;bool ready=false;
              for(int i:groups){
                const auto &a=sources.groups[i];
                for(size_t lo=0;lo<a.size();lo+=1024,++piece){
                  size_t hi=std::min(a.size(),lo+1024);
                  if(!plan && piece<skip)continue;
                  auto base=cert.leaves;
                  if(streaming){
                    if(!ready){hits=partner_table(b,rules);ready=true;}
                    combine(cert,p,q,a,b,i+j,rules,hits,lo,hi);
                  }
                  std::cout<<"PIECE "<<piece<<' '<<group_index<<' '<<q<<' '<<j
                    <<' '<<i<<' '<<lo<<' '<<hi;
                  if(streaming)std::cout<<' '<<cert.leaves-base;
                  std::cout<<std::endl;
                  if(single_piece)return 0;
                }
              }
          }
      }
      done+=rows.size();
      if(plan || streaming)continue;
      for(auto &x:rows)std::cout<<x.original_left<<':'<<x.original_right<<' '<<x.original_parity<<" group="<<group_index<<" primary="<<cert.leaves<<" unresolved=0"<<std::endl;
      if(from)std::cout<<"COMPLETE_GROUP "<<group_index<<" "<<rows.size()<<std::endl;
  }
  if(plan || streaming){
    if(done!=expected || skip>piece)return 2;
    std::cout<<"TOTAL_PIECES "<<piece<<" groups "<<grouped.size()<<" cases "<<done<<std::endl;
    return 0;
  }
  if(argc==3)return done?0:2;
  if (done != expected)
    throw std::logic_error("incomplete proof branches");
  std::cout << "All "<<done<<" branches excluded a set of size "<<target<<"; r_5("<<domain<<") <= "<<target-1<<"."
            << std::endl;
  return 0;
}
