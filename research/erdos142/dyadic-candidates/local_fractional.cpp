// Check all fractional colorings and dual vertex weights by exact integer LP.
// Read maximal masks produced by local_ap_flats.cpp, one per line.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using Int=std::int64_t;
struct Color {
    Int value,den;
    std::vector<Int> weights,cover;
    std::vector<int> sets;
};

Color solve(int t,const std::vector<int>& edges){
    int cube=1<<t;
    std::vector<bool> good(cube,true);
    for(int s=0;s<cube;++s)for(int e:edges)if((s&e)==e){good[s]=false;break;}
    bool two_colorable=false;
    for(int red=0;red<cube/2;++red)
        if(good[red] && good[(cube-1)^red]){two_colorable=true;break;}
    assert(two_colorable);
    std::vector<int> independent;
    for(int s=0;s<cube;++s)if(good[s]){
        bool maximal=true;
        for(int i=0;i<t;++i)if(!(s&(1<<i)) && good[s|(1<<i)]){maximal=false;break;}
        if(maximal)independent.push_back(s);
    }
    int m=int(independent.size()),cols=t+m,rhs=cols;
    std::vector<std::vector<Int>> T(m+1,std::vector<Int>(cols+1));
    std::vector<int> basis(m);
    for(int i=0;i<m;++i){
        for(int j=0;j<t;++j)T[i][j]=(independent[i]>>j)&1;
        T[i][t+i]=1;
        T[i][rhs]=1;
        basis[i]=t+i;
    }
    for(int j=0;j<t;++j)T[m][j]=-1;
    Int den=1;
    // Bland's rule, with a single positive denominator for the whole tableau.
    for(int iteration=0;;++iteration){
        assert(iteration<100000);
        int enter=0;
        while(enter<cols && T[m][enter]>=0)++enter;
        if(enter==cols)break;
        int leave=-1;
        for(int i=0;i<m;++i)if(T[i][enter]>0){
            if(leave<0){leave=i;continue;}
            Int l=T[i][rhs]*T[leave][enter],r=T[leave][rhs]*T[i][enter];
            if(l<r || (l==r && basis[i]<basis[leave]))leave=i;
        }
        assert(leave>=0);
        Int pivot=T[leave][enter];
        for(int i=0;i<=m;++i)if(i!=leave){
            Int factor=T[i][enter];
            for(int j=0;j<=cols;++j){
                assert(std::abs(T[i][j])<100000000 && std::abs(T[leave][j])<100000000);
                Int numerator=T[i][j]*pivot-factor*T[leave][j];
                assert(numerator%den==0);
                T[i][j]=numerator/den;
            }
        }
        basis[leave]=enter;
        den=pivot;
    }
    Color out{T[m][rhs],den,std::vector<Int>(t),std::vector<Int>(m),independent};
    for(int i=0;i<m;++i)if(basis[i]<t)out.weights[basis[i]]=T[i][rhs];
    for(int i=0;i<m;++i)out.cover[i]=T[m][t+i];
    // Prove the result independently of how the simplex tableau was obtained.
    assert(*std::min_element(out.weights.begin(),out.weights.end())>=0);
    assert(*std::min_element(out.cover.begin(),out.cover.end())>=0);
    assert(std::accumulate(out.weights.begin(),out.weights.end(),Int(0))==out.value);
    assert(std::accumulate(out.cover.begin(),out.cover.end(),Int(0))==out.value);
    for(int i=0;i<t;++i){
        Int covered=0;
        for(int j=0;j<m;++j)if(independent[j]&(1<<i))covered+=out.cover[j];
        assert(covered>=den);
    }
    for(int s=0;s<cube;++s)if(good[s]){
        Int w=0;
        for(int i=0;i<t;++i)if(s&(1<<i))w+=out.weights[i];
        assert(w<=den);
    }
    return out;
}

int main(int argc,char**argv){
    bool masks_only=argc>=4 && std::string(argv[3])=="--masks";
    if(argc!=3 && !(masks_only && (argc==4 || argc==5)))return 2;
    int t=std::atoi(argv[1]);
    if(t<3 || t>8)return 2;
    std::ifstream in(argv[2]);
    std::ofstream optimal;
    if(argc==5)optimal.open(argv[4]);
    std::uint64_t mask,total=0,bestmask=0;
    Color best{0,1,{},{},{}};
    std::vector<int> points(t),bestpoints;
    std::map<std::pair<Int,Int>,int> counts;
    const std::array<int,7> pattern{0,2,3,4,5,6,8};
    std::vector<std::uint64_t> seven_copies;
    std::uint64_t consecutive=0;
    if(t==7 || t==8){
        for(int subset=0;subset<1<<t;++subset)if(__builtin_popcount(unsigned(subset))==7){
            std::vector<int> model(t);
            int rank=0;
            for(int i=0;i<t;++i)if(subset&(1<<i))model[i]=pattern[rank++];
            std::uint64_t copy=0;
            int e=0;
            for(int i=0;i<t;++i)for(int j=i+1;j<t;++j)for(int k=j+1;k<t;++k,++e){
                int triple=(1<<i)|(1<<j)|(1<<k);
                if((subset&triple)==triple && model[i]+model[k]==2*model[j])
                    copy|=std::uint64_t(1)<<e;
                if(j==i+1 && k==j+1)consecutive|=std::uint64_t(1)<<e;
            }
            seven_copies.push_back(copy);
        }
    }
    int seven_extremal=0,eight_interval_extremal=0;
    while(in>>mask){
        if(!masks_only)for(int i=1;i<t;++i){
            int gap;in>>gap;assert(gap>0);points[i]=points[i-1]+gap;
        }
        std::vector<int> edges;
        int e=0;
        for(int i=0;i<t;++i)for(int j=i+1;j<t;++j)for(int k=j+1;k<t;++k,++e){
            bool present=(mask>>e)&1;
            if(!masks_only)assert(present==(points[i]+points[k]==2*points[j]));
            if(present)edges.push_back((1<<i)|(1<<j)|(1<<k));
        }
        Color result=solve(t,edges);
        if(t==7 || t==8){
            int copies=0;
            for(auto required:seven_copies)if((mask&required)==required)++copies;
            bool interval=t==8 && (mask&consecutive)==consecutive;
            assert(copies<=1 && !(copies && interval));
            assert((result.value==2*result.den)==bool(copies || interval));
            seven_extremal+=copies;
            eight_interval_extremal+=interval;
        }
        if(argc==5 && result.value==2*result.den)optimal<<mask<<'\n';
        Int g=std::gcd(result.value,result.den);
        counts[{result.value/g,result.den/g}]++;
        if(result.value*best.den>best.value*result.den ||
           (result.value*best.den==best.value*result.den && points.back()<bestpoints.back())){
            best=result;bestpoints=points;bestmask=mask;
        }
        ++total;
    }
    assert(in.eof() && total);
    if(argc==5 && !optimal)return 1;
    if(t==7 || t==8)std::cout<<"extremal masks: seven-point copy="<<seven_extremal
                              <<" eight-point interval="<<eight_interval_extremal<<"\n";
    std::cout<<"t="<<t<<" masks checked="<<total<<" spectrum";
    for(auto [v,n]:counts)std::cout<<" "<<v.first<<"/"<<v.second<<"("<<n<<")";
    std::cout<<"\nbest mask="<<bestmask;
    if(!masks_only){
        std::cout<<" points";
        for(int p:bestpoints)std::cout<<" "<<p;
    }
    std::cout<<" weights";
    for(Int w:best.weights)std::cout<<" "<<w;
    std::cout<<" independent_max="<<best.den<<" total="<<best.value<<" cover";
    for(size_t i=0;i<best.cover.size();++i)if(best.cover[i])std::cout<<" "<<best.sets[i]<<":"<<best.cover[i];
    std::cout<<"\n";
}
