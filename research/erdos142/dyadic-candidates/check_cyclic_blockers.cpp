#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Mask = std::uint64_t;

void search(int n, int p, int size) {
  std::set<Mask> progressions;
  for (int x=0; x<n; ++x) for (int d=1; d<n; ++d) {
    Mask a=0;
    for (int i=0; i<p; ++i) a |= Mask{1}<<((x+i*d)%n);
    progressions.insert(a);
  }
  std::map<std::vector<int>,int> counts;
  const Mask end=Mask{1}<<n;
  for (Mask b=(Mask{1}<<size)-1;b<end;) {
    if (std::none_of(progressions.begin(),progressions.end(),[b](Mask a){ return (b&a)==0; })) {
      std::vector<int> col(p,0);
      for(int x=0;x<n;++x) if ((b>>x)&1) ++col[x%p];
      std::sort(col.begin(),col.end());
      ++counts[col];
    }
    Mask lo=b&-b;
    Mask r=b+lo;
    b=r|(((r^b)>>2)/lo);
  }
  for(auto &[col,count]:counts){
    std::cout<<n<<" holes "<<size<<" fibers";
    for(auto c:col) std::cout<<" "<<c;
    std::cout<<" count "<<count<<"\n";
  }
}
int main(){search(9,3,5); search(25,5,9);}
