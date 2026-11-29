#define main search_program
#include "verify.cpp"
#undef main
int main(int argc,char**argv) {
    if(argc!=3)return 2;
    domain=std::stoi(argv[1]);target=std::stoi(argv[2]);
    Board chosen=0;int x;
    while(std::cin>>x){if(x<1||x>domain||(chosen&board_bit(x-1)))return 3;chosen|=board_bit(x-1);}
    if(count_board(chosen)!=target)return 4;
    for(int d=1;4*d<domain;d++)if(chosen&(chosen>>d)&(chosen>>(2*d))&(chosen>>(3*d))&(chosen>>(4*d)))return 5;
    prepare_halves();prepare_local_ranks();build21();fiber::prepare_fiber_projection();twenty::prepare();border::prepare(domain,target,known_caps());
    for(int p=0;p<2;p++){
        Mask d=0,other=0;for(int j=0;j<domain;j++)if(chosen&board_bit(j))((j%2)==p?d:other)|=bit(j/2);
        if(std::popcount(d)>=dense_threshold()){
            for(int k=0;k<2;k++){
                int residue=p+2*k;Quarter list(residue,0,~chosen);
                B wanted=compact(d,k);
                auto& options=list.groups[std::popcount(wanted)];
                if(std::find(options.begin(),options.end(),wanted)==options.end())return 7;
            }
        }
        Search query(0,~chosen,p);int need=std::popcount(other);
        if(quick_opposite(d,p,query.yes[1-p],query.no[1-p],need) || query.exclude_other(d,need) || query.completion!=other)return 6;
    }
    std::cout<<"Actual "<<target<<"-point witness recovered in [1,"<<domain<<"] in both parity orientations."<<std::endl;
}
