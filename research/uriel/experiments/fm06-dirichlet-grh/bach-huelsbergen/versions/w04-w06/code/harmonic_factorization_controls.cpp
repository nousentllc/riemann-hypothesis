#define main fm06_run_main
#include "odd_harmonic.cpp"
#undef main
#include <random>
int main(){
 Sieve s(100000000000ULL,500000000ULL);HarmonicCache cache(s);
 std::mt19937_64 rng(202612090600ULL);
 // Test actual cached factorizations of n and of p-1 in dispersed high blocks.
 for(unsigned j=0;j<24;++j){
  U a=(j==0?10000000001ULL:j==1?99999000001ULL:10000000001ULL+(rng()%89998000000ULL));
  U b=a+999999;cache.reset(a,b);
  for(unsigned i=0;i<60;++i){U n=a+rng()%(b-a+1);cache.anchor=n;
   std::vector<U> ps;
   auto emit=[&](U x,bool collect){std::cout<<n<<','<<x;cache.factors(x,[&](U p,U e){std::cout<<','<<p<<':'<<e;if(collect)ps.push_back(p);});std::cout<<'\n';};
   emit(n,true);for(U p:ps)emit(p-1,false);
  }
 }
}
