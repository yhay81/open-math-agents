#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using T=uint64_t;using U=__uint128_t;
U bit(int i){return U(1)<<i;}int pop(U x){return std::popcount((T)x)+std::popcount((T)(x>>64));}
int low(U x){return T(x)?std::countr_zero(T(x)):64+std::countr_zero(T(x>>64));}
T rev(T x){x=((x>>1)&0x5555555555555555ull)|((x&0x5555555555555555ull)<<1);x=((x>>2)&0x3333333333333333ull)|((x&0x3333333333333333ull)<<2);x=((x>>4)&0x0f0f0f0f0f0f0f0full)|((x&0x0f0f0f0f0f0f0f0full)<<4);return __builtin_bswap64(x);}
struct Edge{U left,right;};
struct Solver{
 int target,k=8;std::array<std::vector<Edge>,9> all;std::array<std::vector<U>,9> rows;
 std::array<U,7> cols{};std::vector<U> required;std::array<bool,65536> dummy{};U answer=0;unsigned long long nodes=0,root=0;
 Solver(int target):target(target){for(int i=0;i<128;i++)cols[(128+i)%7]|=bit(i);
 for(int d=1;7*d<256;d++)for(int a=std::max(0,128-7*d);a+7*d<256;a++){Edge e{};for(int t=0;t<k;t++){int z=a+t*d;if(z<128)e.left|=bit(z);else e.right|=bit(z-128);}all[pop(e.right)].push_back(e);}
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
  if(!best){answer=avail;return true;}
  for(U q=best;q;q&=q-1){U v=q&-q;if(rec(avail^v,on,level+1))return true;on|=v;}
  return false;
 }
 bool fixed(U left,bool pos){
   required.clear();if(pos)required.assign(cols.begin(),cols.end());U avail=~U(0);for(auto e:all[1])if(!(e.left&~left))avail&=~e.right;
   std::array<U,128> pair{};std::array<U,8> unused{};
   U used=0;int packed=0,spare=pop(avail)-target;for(int s=2;s<=8;s++){auto& here=rows[s];here.clear();for(auto e:all[s]){
    if((e.left&~left)||(e.right&~avail))continue;
    if(s>2){bool redundant=false;for(U q=e.right;q;q&=q-1)if(pair[low(q)]&e.right){redundant=true;break;}if(redundant)continue;}
    else{int a=low(e.right),b=low(e.right^bit(a));pair[a]|=bit(b);pair[b]|=bit(a);}
    here.push_back(e.right);if(!(used&e.right)){used|=e.right;if(++packed>spare){root++;return false;}}
   }}
   return rec(avail,0,0);
 }
};
int main(int ac,char**av){if(ac!=7)return 2;int target=atoi(av[1]),first=atoi(av[2]),last=atoi(av[3]),reflect=atoi(av[4]);std::ifstream f(av[5],std::ios::binary);std::ofstream out(av[6]);Solver s(target);T a,b;int n=0;
 while(f.read((char*)&a,8)&&f.read((char*)&b,8)){for(int i=0;i<=reflect;i++){
  if(n>=last)goto done;U w=i?(U(rev(b))|(U(rev(a))<<64)):(U(a)|(U(b)<<64));bool empty=false;for(int r=0;r<7;r++){bool yes=false;for(int z=r;z<128;z+=7)if(w&bit(z)){yes=true;break;}empty|=!yes;}
  if(n++>=first&&s.fixed(w,empty)){out<<T(w)<<' '<<T(w>>64)<<' '<<T(s.answer)<<' '<<T(s.answer>>64)<<'\n';std::cout<<"found at "<<n<<std::endl;return 0;}
  if(n%10000==0)std::cout<<n<<" nodes "<<s.nodes<<" root "<<s.root<<std::endl;
 }}
 done:std::cout<<"finished "<<n<<" nodes "<<s.nodes<<" root "<<s.root<<std::endl;}
