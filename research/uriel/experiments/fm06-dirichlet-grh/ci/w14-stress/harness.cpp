// W14C: call the archived implementation without modifying its arithmetic.
#define main fm06_archived_main
#include "odd_harmonic.cpp"
#undef main
int main() {
  try {
    constexpr U cap=100000000000ULL, budget=1000000ULL;
    Sieve s(cap,budget);
    Work w(s);
    char kind;
    while(std::cin>>kind){
      if(kind=='P'){
        U a,e,m; if(!(std::cin>>a>>e>>m)||m<2||m>cap||e>cap||(m>UINT32_MAX&&m%2==0))return 2;
        std::cout<<"P "<<powmod(a,e,m)<<'\n';
      }else if(kind=='D'){
        U g,v,l,p;if(!(std::cin>>g>>v>>l>>p)||p>cap||l<3||l>p)return 3;
        std::cout<<"D "<<w.dlog(g,v,l,p)<<'\n';
      }else if(kind=='F'||kind=='T'){
        U n,l=0;if(!(std::cin>>n)||n<3||n>cap)return 4;
        if(kind=='F'&&!(std::cin>>l))return 5;
        w.cache.reset(n,n);w.factor(n);
        if(kind=='F'){
          std::cout<<"F "<<unsigned(w.full(n,l))<<" "<<w.nf;
          for(unsigned i=0;i<w.nf;++i)std::cout<<" "<<w.fac[i]<<" "<<w.ex[i];
        }else{
          std::cout<<"T "<<w.nf;
          for(unsigned i=0;i<w.nf;++i){
            U p=w.fac[i];std::vector<std::pair<U,U>> v;
            w.cache.factors(p-1,[&](U q,U a){v.emplace_back(q,a);});
            std::cout<<" "<<p<<" "<<w.ex[i]<<" "<<v.size();
            for(auto [q,a]:v)std::cout<<" "<<q<<" "<<a;
          }
        }
        std::cout<<'\n';
      }else return 6;
    }
    return std::cin.eof()?0:7;
  }catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 8;}
}
