#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=uint64_t;
U bit(int i){return U(1)<<i;}
struct Search{
 std::array<int,65> r{};std::array<std::vector<U>,64> preds;
 std::ofstream out;int n,k;bool once;long long nodes,found;U first=0;
 Search(){for(int x=0;x<64;x++)for(int d=1;7*d<=x;d++){U m=0;for(int j=1;j<=7;j++)m|=bit(x-j*d);preds[x].push_back(m);}}
 bool rec(int i,int size,U m){
  ++nodes;if(i&&size+r[n-i]<k)return false;
  if(i==n){if(size!=k)return false;if(!found)first=m;found++;if(out)out<<m<<'\n';return once;}
  if(size<k){bool yes=true;for(U p:preds[i])if((m&p)==p){yes=false;break;}if(yes&&rec(i+1,size+1,m|bit(i)))return true;}
  return rec(i+1,size,m);
 }
 void run(int len,int target,bool firstOnly){n=len;k=target;once=firstOnly;nodes=found=0;first=0;rec(0,0,0);}
};
int main(int ac,char**av){Search s;for(int i=1;i<=64;i++){s.run(i,s.r[i-1]+1,true);s.r[i]=s.r[i-1]+(s.found>0);
 std::cout<<"rank "<<i<<" "<<s.r[i]<<" nodes "<<s.nodes<<std::endl;}
 if(ac>1)for(int j=1;j<ac;j++){int k=std::stoi(av[j]);s.out.open("half"+std::to_string(k)+".txt");s.run(64,k,false);s.out.close();s.out.clear();std::cout<<"catalog "<<k<<" "<<s.found<<" nodes "<<s.nodes<<std::endl;}
}
