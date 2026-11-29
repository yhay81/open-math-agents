#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using U=uint64_t;U bit(int i){return U(1)<<i;}int pop(U x){return std::popcount(x);}int low(U x){return std::countr_zero(x);}
struct Edge{U left,right;};
struct Solver{
 int target,k=8;std::array<std::vector<Edge>,9> all;std::array<std::vector<U>,9> rows;
 std::array<U,7> cols{};std::vector<U> required;std::ofstream out;U left;unsigned long long count=0;std::array<uint8_t,65536> rank{};unsigned long long nodes=0,root=0;
 Solver(int target,const char* file):target(target),out(file,std::ios::binary){for(int i=0;i<64;i++)cols[(64+i)%7]|=bit(i);
 for(int d=1;7*d<128;d++)for(int a=std::max(0,64-7*d);a+7*d<128;a++){Edge e{};for(int t=0;t<k;t++){int z=a+t*d;if(z<64)e.left|=bit(z);else e.right|=bit(z-64);}all[pop(e.right)].push_back(e);}
 }
 void finish(U avail,U optional,int n){
  if(!n){for(U r:required)if(!(avail&r))return;out.write((char*)&left,8);out.write((char*)&avail,8);count++;return;}
  for(;optional;optional&=optional-1){if(pop(optional)<n)return;U v=optional&-optional;finish(avail^v,optional^v,n-1);}
 }
 bool rec(U avail,U on,int level){
  nodes++;
  int spare=pop(avail)-target;
  if(spare<0)return false;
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
int main(int ac,char**av){if(ac!=6)return 2;int target=atoi(av[1]),first=atoi(av[2]),last=atoi(av[3]),weight=atoi(av[4]);std::ifstream f("half"+std::to_string(weight)+".txt");Solver solver(target,av[5]);U w;int n=0;
 while(n<last&&f>>w){if(n++>=first)solver.fixed(w);if(n%10000==0)std::cout<<n<<" nodes "<<solver.nodes<<" count "<<solver.count<<std::endl;}
 std::cout<<"finished "<<n<<" nodes "<<solver.nodes<<" found "<<solver.count<<" root "<<solver.root<<std::endl;}
