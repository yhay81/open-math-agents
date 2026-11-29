#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using U=uint64_t;U bit(int i){return U(1)<<i;}int pop(U x){return std::popcount(x);}int low(U x){return std::countr_zero(x);}
U reflect64(U x){
 x=((x>>1)&0x5555555555555555ULL)|((x&0x5555555555555555ULL)<<1);
 x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);
 x=((x>>4)&0x0f0f0f0f0f0f0f0fULL)|((x&0x0f0f0f0f0f0f0f0fULL)<<4);
 return __builtin_bswap64(x);
}
struct Edge{U left,right;};
struct Solver{
 int target,k=8;std::array<std::vector<Edge>,9> all;std::array<std::vector<U>,9> rows;
 std::array<U,7> cols{};std::vector<U> required;std::ofstream out;U left;unsigned long long count=0;std::array<uint8_t,65536> rank{};unsigned long long nodes=0,root=0;
 Solver(int target,const char* file):target(target),out(file,std::ios::binary){for(int i=0;i<64;i++)cols[(64+i)%7]|=bit(i);
 for(int d=1;7*d<128;d++)for(int a=std::max(0,64-7*d);a+7*d<128;a++){Edge e{};for(int t=0;t<k;t++){int z=a+t*d;if(z<64)e.left|=bit(z);else e.right|=bit(z-64);}all[pop(e.right)].push_back(e);}
 }
 void finish(U avail,U optional,int n){
  if(!n){if(reflect64(avail)<left)return;for(U r:required)if(!(avail&r))return;out.write((char*)&left,8);out.write((char*)&avail,8);count++;return;}
  for(;optional;optional&=optional-1){if(pop(optional)<n)return;U v=optional&-optional;finish(avail^v,optional^v,n-1);}
 }
 bool rec(U avail,U on,int level){
  nodes++;
  int spare=pop(avail)-target;
  if(spare<0)return false;
  U possible=reflect64(avail);
  if(possible<left)return false;
  U difference=possible-left;
  int width=std::bit_width(difference);
  if(width<64)on|=reflect64(possible&(~U(0)<<width));
  if(pop(on)>target)return false;
  for(U c:required){U w=avail&c;if(!w)return false;if(!(w&(w-1)))on|=w;}
  U used=0,best=0;int least=9,packed=0;
  for(int s=2;s<=8;s++)for(U e:rows[s])if(!(e&~avail)){
   U r=e&~on;if(!r)return false;
   if(!(used&r)){used|=r;if(++packed>spare)return false;}
   int n=pop(r);if(n<least){best=r;least=n;}
  }
  if(!best){finish(avail,avail&~on,spare);return false;}
  for(U q=best;q;q&=q-1){U v=q&-q;if(rec(avail^v,on,level+1))return true;on|=v;}
  return false;
 }
 bool fixed(U x){left=x;
   required.clear();for(int r=0;r<7;r++){U c=0;for(int i=r;i<64;i+=7)c|=bit(i);if(!(c&left))required.push_back(cols[r]);}U avail=~U(0);for(auto e:all[1])if(!(e.left&~left))avail&=~e.right;
   std::array<U,64> pair{};std::array<U,8> unused{};
   U used=0;int packed=0,spare=pop(avail)-target;for(int s=2;s<=8;s++){auto& here=rows[s];here.clear();for(auto e:all[s]){
    if((e.left&~left)||(e.right&~avail))continue;
    if(s>2){bool redundant=false;for(U q=e.right;q;q&=q-1)if(pair[low(q)]&e.right){redundant=true;break;}if(redundant)continue;}
    else{int a=low(e.right),b=low(e.right^bit(a));pair[a]|=bit(b);pair[b]|=bit(a);}
    here.push_back(e.right);if(!(used&e.right)){used|=e.right;if(++packed>spare){root++;return false;}}
   }}
   return rec(avail,0,0);
 }
};

struct Reach {
  Solver solver;
  std::array<int,65> rank{};

  struct Trigger { U required, removed; };
  std::array<std::vector<Trigger>,64> trigger;
  std::array<unsigned char,65536> small{};
  unsigned long long leaves=0, generation=0;
  Reach(const char* out):solver(49,out) {
    std::ifstream in("ranks.log");std::string line;
    while(std::getline(in,line)){int i,r;if(std::sscanf(line.c_str(),"rank %d %d",&i,&r)==2)rank[i]=r;}
    if(rank[64]!=51)std::abort();
    for(int i=0;i<64;i++)for(int d=1;i>=d&&i+6*d<64;d++){
      U m=0;for(int j=1;j<=6;j++)m|=bit(i+j*d);
      trigger[i].push_back({m,bit(i-d)});
    }
    std::vector<unsigned> edges;
    for(int step=1;7*step<16;step++)for(int a=0;a+7*step<16;a++){
      unsigned u=0;for(int j=0;j<8;j++)u|=1u<<(a+j*step);edges.push_back(u);
    }
    for(unsigned u=0;u<65536;u++){
      unsigned e=0;for(auto m:edges)if((u&m)==m){e=m;break;}
      if(!e)small[u]=std::popcount(u);
      else for(unsigned q=e;q;q&=q-1)small[u]=std::max(small[u],small[u^(q&-q)]);
    }
  }
  int capacity(U avail) const {
    return small[avail&65535]+small[(avail>>16)&65535]+small[(avail>>32)&65535]+small[avail>>48];
  }
  U propagate(U future,U chosen,int site) const {
    for(auto t:trigger[site])if((chosen&t.required)==t.required)future&=~t.removed;
    return future;
  }
  void dfs(U selected,U avail,int need){
    generation++;
    if(!need){leaves++;solver.fixed(selected);return;}
    if(std::popcount(avail)<need||capacity(avail)<need)return;
    int site=63-std::countl_zero(avail);
    if(rank[site+1]<need)return;
    avail^=bit(site);
    dfs(selected|bit(site),propagate(avail,selected,site),need-1);
    dfs(selected,avail,need);
  }
  void run(U,int,int need,int depth,unsigned prefix){
    U selected=0,avail=~U(0);
    for(int i=63;i>=64-depth;i--){
      bool include=(prefix&(1u<<(i-64+depth)))!=0;
      if(include&&!(avail&bit(i)))return;
      avail&=~bit(i);
      if(include){avail=propagate(avail,selected,i);selected|=bit(i);need--;}
    }
    dfs(selected,avail,need);
  }
};
int main(int ac,char**av) {
  if(ac!=5)return 2;
  int bitlen=atoi(av[1]),lo=atoi(av[2]),hi=atoi(av[3]);Reach work(av[4]);
  if(bitlen<0||bitlen>20||lo<0||hi>(1<<bitlen)||lo>=hi)return 2;
  for(int x=lo;x<hi;x++){
    if(bitlen>=4 && (x>>(bitlen-4))==15){
      std::cout<<"skipped seam prefix "<<x<<std::endl;
      continue;
    }
    work.run(0,63,49,bitlen,x);
    std::cout<<"prefix "<<x<<" visited "<<work.generation<<" full "<<work.leaves
     <<" right nodes "<<work.solver.nodes<<" kept "<<work.solver.count<<std::endl;
  }
}
