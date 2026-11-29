#define main stage_entry
#include "verify115opt.cpp"
#undef main
#include <random>
int main(){
  prepare_local_ranks();
  std::mt19937_64 random(142128);
  std::uint64_t yes=0,no=0;
  for(int iteration=0;iteration<1500;iteration++){
    Mask host=0;int n=8+random()%6;
    while(std::popcount(host)<n)host|=bit(random()%32);
    std::vector<int> sites;
    for(Mask v=host;v;v&=v-1)sites.push_back(lo(v));
    std::vector<Mask> rows;
    for(int d=1;4*d<32;d++)for(int start=0;start+4*d<32;start++){
      Mask e=0;for(int j=0;j<5;j++)e|=bit(start+j*d);
      if(!(e&~host))rows.push_back(e);
    }
    for(int j=0;j<28;j++){
      int size=2+random()%4;Mask e=0;
      while(std::popcount(e)<size)e|=bit(sites[random()%sites.size()]);
      rows.push_back(e);
    }
    std::array<Mask,64> graph{};
    std::array<std::vector<Mask>,64> around;
    for(int v:sites)graph[v]=host&~bit(v);
    for(Mask edge:rows){
      if(std::popcount(edge)==2){
        int a=lo(edge),b=hi(edge);graph[a]&=~bit(b);graph[b]&=~bit(a);
      }else for(Mask v=edge;v;v&=v-1)around[lo(v)].push_back(edge);
    }
    int optimum=0;
    for(Mask sub=host;sub;sub=(sub-1)&host){
      int value=std::popcount(sub);
      if(value<=optimum)continue;
      bool legal=std::none_of(rows.begin(),rows.end(),[&](Mask e){return (e&sub)==e;});
      if(legal)optimum=value;
    }
    Search s(0,~Board(0),0);
    Mask free=host;
    for(int start:sites){
      if(!(free&bit(start)))continue;
      Mask partners=free&~graph[start]&~bit(start);
      if(!partners)continue;
      Mask edge=bit(start)|bit(lo(partners));
      s.packed_edges[s.packed_count++]=edge;free&=~edge;
    }
    for(int want:{optimum,optimum+1}){
      bool accepts=s.exact_clique(0,host,graph,around,want);
      if(accepts!=(want<=optimum))return 1;
      if(accepts){
        if(std::popcount(s.completion)<want || (s.completion&~host))return 2;
        for(Mask e:rows)if((e&s.completion)==e)return 3;
        ++yes;
      }else ++no;
    }
  }
  std::cout<<"Matching and greedy singleton clique check reproduced "<<yes<<" exact maxima and excluded "<<no<<" next sizes on independent random instances."<<std::endl;
}
