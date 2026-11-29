#define main stage_entry
#include "verify115opt.cpp"
#undef main
#include <random>
int main(){
  std::mt19937_64 random(142005);
  for(int trial=0;trial<6000;trial++){
    int n=85+random()%44,p=trial%2;
    Mask f=random(),v=random(),m=random()&v;
    int nf=(n+1-p)/2,nv=(n+p)/2;
    if(nf<64)f&=bit(nf)-1;
    if(nv<64){v&=bit(nv)-1;m&=v;}
    std::array<std::vector<Mask>,6> rows,reference;
    active_rows(f,v,p,m,rows);
    for(int d=1;4*d<n;d++)for(int a=0;a+4*d<n;a++){
      Mask primary=0,other=0;
      for(int j=0;j<5;j++){
        int x=a+j*d;
        ((x%2)==p?primary:other)|=bit(x/2);
      }
      if(!other || (primary&~f) || (other&~v))continue;
      Mask e=other&~m;
      reference[std::popcount(e)].push_back(e);
    }
    for(int i=0;i<=5;i++){
      std::sort(rows[i].begin(),rows[i].end());std::sort(reference[i].begin(),reference[i].end());
      if(rows[i]!=reference[i]){std::cerr<<"Mismatch trial "<<trial<<" length "<<n<<" size "<<i<<std::endl;return 1;}
    }
  }
  std::cout<<"All conditional AP rows, including empty and forced singleton rows, matched ordinary-coordinate enumeration on 6,000 random partial boards."<<std::endl;
}
