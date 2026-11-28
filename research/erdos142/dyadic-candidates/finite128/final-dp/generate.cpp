// Integer upper bounds from subadditivity, monotonicity and deletion of q+1 translated intervals.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
int main(int argc,char** argv){
  if(argc!=4)return 2;
  int end=std::stoi(argv[1]);
  if(end<115 || end>50000)return 2;
  std::vector<int> cap(end+1);
  std::iota(cap.begin(),cap.end(),0);
  std::ofstream proof(argv[2]),out(argv[3]);
  if(!proof||!out)return 2;
  int m,r;
  while(std::cin>>m>>r){
    if(m<1||m>end||r<1||r>m)return 2;
    if(cap[m]>r){cap[m]=r;proof<<"given "<<m<<" "<<r<<"\n";}
  }
  for(int pass=0;;pass++){
    int changed=0;
    for(int n=end-1;n>0;n--)if(cap[n+1]<cap[n]){
      cap[n]=cap[n+1];proof<<"mono "<<n<<" "<<cap[n]<<"\n";changed++;
    }
    for(int n=2;n<=end;n++){
      int best=cap[n],cut=0,parts=0;
      for(int t=1;2*t<=n;t++)if(cap[t]+cap[n-t]<best){
        best=cap[t]+cap[n-t];cut=t;parts=0;
      }
      for(int q=4;q+1<n;q++){
        int width=n/q, row=cap[q+1];
        if(row==q+1)continue;
        for(int t=1;t<=width;t++){
          int v=q*cap[t]+(n-q*t)*row/(q+1);
          if(v<best){best=v;cut=t;parts=q;}
        }
      }
      if(best<cap[n]){
        cap[n]=best;changed++;
        if(parts)proof<<"delete "<<n<<" "<<best<<" "<<cut<<" "<<parts<<"\n";
        else proof<<"add "<<n<<" "<<best<<" "<<cut<<"\n";
      }
    }
    // For each order statistic, bound its possible position in a full block.
    std::vector<int> first(end+1,end+1);
    int reached=0;
    for(int v=1;v<=end;v++){
      while(reached<cap[v])first[++reached]=v;
    }
    for(int m=1;5*m<=end;m++){
      int score=end+1,ordinal=0,r=cap[m];
      for(int j=1;j<=r;j++){
        int width=m+2-first[j]-first[r+1-j];
        if(width<score){score=width;ordinal=j;}
      }
      if(score<=0)continue;
      int blocks=4*score+1;
      long long n=(long long)blocks*m;
      if(n<=end && blocks*r-1<cap[n]){
        cap[n]=blocks*r-1;changed++;
        proof<<"order "<<n<<" "<<cap[n]<<" "<<m<<" "<<blocks<<" "<<ordinal<<"\n";
      }
    }
    std::cerr<<"pass "<<pass<<": "<<changed<<" improvements\n";
    if(!changed)break;
  }
  for(int n=0;n<=end;n++)out<<n<<" "<<cap[n]<<"\n";
}
