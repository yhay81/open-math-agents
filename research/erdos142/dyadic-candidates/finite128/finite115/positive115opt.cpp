#define main verify_entry
#include "verify115opt.cpp"
#undef main
int main(){
    domain=115;target=67;Board witness=0;int v;
    while(std::cin>>v){
        if(v<1||v>domain||(witness&board_bit(v-1)))return 2;
        witness|=board_bit(v-1);
    }
    if(count_board(witness)!=target)return 3;
    for(int d=1;4*d<domain;d++)if(witness&(witness>>d)&(witness>>(2*d))&(witness>>(3*d))&(witness>>(4*d)))return 4;
    prepare_local_ranks();build21();fiber::prepare_fiber_projection();
    border::prepare(domain,target,known_caps());twenty::prepare();
    for(int p=0;p<2;p++){
        Mask dense=0,complement=0;
        for(int j=0;j<domain;j++)if(witness&board_bit(j))((j%2)==p?dense:complement)|=bit(j/2);
        Search solver(0,~witness,p);
        int need=std::popcount(complement);
        if(quick_opposite(dense,p,solver.yes[1-p],solver.no[1-p],need) ||
           solver.exclude_other(dense,need) || solver.completion!=complement)return 5;
    }
    std::cout<<"The 67-point witness in [1,115] was recovered in both parity orientations."<<std::endl;
}
