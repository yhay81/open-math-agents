#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using Half=std::uint64_t;
using Mask=__uint128_t;
Half reverse_bits(Half x){
  x=((x>>1)&0x5555555555555555ULL)|((x&0x5555555555555555ULL)<<1);
  x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);
  x=((x>>4)&0x0f0f0f0f0f0f0f0fULL)|((x&0x0f0f0f0f0f0f0f0fULL)<<4);
  return __builtin_bswap64(x);
}
int main(int argc,char** argv){
 std::vector<Mask> residual;
 for(int d=1;7*d<135;d++){
  for(int a=std::max(0,128-7*d);a+7*d<135;a++){
   Mask e=0;
   for(int k=0;k<8 && a+k*d<128;k++)e|=Mask(1)<<(a+k*d);
   residual.push_back(e);
  }
 }
 auto size=[](Mask x){return std::popcount(Half(x))+std::popcount(Half(x>>64));};
 std::sort(residual.begin(),residual.end(),[&](auto x,auto y){return size(x)<size(y);});
 for(int fi=1;fi<argc;fi++){
  std::ifstream f(argv[fi],std::ios::binary);
  Half l,r;unsigned long long n=0,h=0;
  while(f.read((char*)&l,8)&&f.read((char*)&r,8)){
   for(int t=0;t<2;t++){
    Half a=t?reverse_bits(r):l,b=t?reverse_bits(l):r;
    n++;if((a&127)!=127)continue;h++;
    Mask v=(Mask(b)<<64)|a;
    if(std::none_of(residual.begin(),residual.end(),[&](Mask e){return (v&e)==e;})){
     std::cout<<"witness "<<a<<' '<<b<<" 127\n";
     return 0;
    }
   }
  }
  std::cout<<argv[fi]<<" excluded "<<n<<" oriented, "<<h<<" meet initial seven\n";
 }
}
