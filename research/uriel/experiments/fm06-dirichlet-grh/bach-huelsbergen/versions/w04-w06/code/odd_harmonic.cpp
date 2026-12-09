// Fixed-cutoff exclusion of odd-prime-order character obstructions via minimal conductor moduli.
// Exhaustive in the specified interval, conditional only on integer computation and stated reductions.
// For each n minimal for an obstruction, n=f*product of suppressed primes <= CUTOFF.
// f for an odd prime order l is squarefree except optional l^2, every other prime divisor of f is 1 mod l.
// Therefore 4∤n; at most one squared odd prime; all primes > CUTOFF divide the conductor.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using U=uint64_t;using W=uint64_t;using DW=__uint128_t;
#ifndef CUTOFF
#define CUTOFF 139
#endif
constexpr U Y=CUTOFF;
static const std::vector<U> P=[](){std::vector<U> ps;for(U p=2;p<=Y;++p){bool prime=true;for(U d:ps){if(d*d>p)break;if(p%d==0){prime=false;break;}}if(prime)ps.push_back(p);}return ps;}();
static U mulmod(U a,U b,U m){return m<=UINT32_MAX?(a*b)%m:U(DW(a)*b%m);}
static U powmod(U a,U e,U m){if(m<=UINT32_MAX){U z=1,x=a%m;for(;e;e>>=1){if(e&1)z=z*x%m;if(e>1)x=x*x%m;}return z;}
 // R=2^64 Montgomery representation; m is odd and below 10^11.
 // t+u*m fits in 128 bits since t<m^2 and u<R.
 U inv=m;for(int i=0;i<6;++i)inv*=2-m*inv;U neg=0-inv;
 auto red=[&](DW t){U u=U(t)*neg;U z=U((t+DW(u)*m)>>64);return z>=m?z-m:z;};
 U z=U((DW(1)<<64)%m),x=U((DW(a%m)<<64)%m);
 for(;e;e>>=1){if(e&1)z=red(DW(z)*x);if(e>1)x=red(DW(x)*x);}return red(z);
}
// A large residual x is a divisor of n or of p-1 (p|n).
// Thus n=k*x+j, where 0<=j<=k and k<=n/x. If x>cap>sqrt(hi),
// k=floor(n/x). For n in [a,b], floor(a/k)-1<=x<=floor(b/k).
// Cache those segmented SPF intervals lazily. Small residuals use a wheel SPF table.
struct Sieve{
 U cap;std::vector<uint16_t>t;std::vector<U>primes;
 static constexpr std::array<unsigned,8> residues={1,7,11,13,17,19,23,29};
 std::array<unsigned,30>idx{};
 explicit Sieve(U hi,U budget):cap(std::min(hi,budget)),t((cap/30+1)*8,0){
  if(!cap||hi/cap>=cap)throw std::runtime_error("harmonic cap must exceed sqrt(hi)");
  for(unsigned i=0;i<8;++i)idx[residues[i]]=i;
  U lim=1;while((lim+1)*(lim+1)<=hi)++lim;
  std::vector<bool> mark(lim+1,true);mark[0]=mark[1]=false;
  for(U p=2;p<=lim;++p)if(mark[p]){primes.push_back(p);if(p*p<=lim)for(U j=p*p;j<=lim;j+=p)mark[j]=false;}
  if(primes.size()>=65535)throw std::runtime_error("prime index overflow");
  for(unsigned i=3;i<primes.size()&&primes[i]*primes[i]<=cap;++i){U p=primes[i];
   for(U r:residues){U k=p+((r+30-p%30)%30),j=p*k;
    U pos=(j/30)*8+idx[j%30],step=8*p;
    for(;j<=cap;j+=30*p,pos+=step)if(!t[pos])t[pos]=uint16_t(i+1);}}
 }
 U small(U n)const{if(n>cap)throw std::runtime_error("SPF out of range");auto i=t[(n/30)*8+idx[n%30]];return i?primes[i-1]:n;}
 void segment(U lo,U hi,std::vector<uint16_t>&out)const{if(hi<lo){out.clear();return;}out.assign((hi-lo)/2+1,0);for(unsigned i=1;i<primes.size();++i){U p=primes[i];if(p*p>hi)break;U a=std::max(p*p,((lo+p-1)/p)*p);if(!(a&1))a+=p;for(U j=a;j<=hi;j+=2*p){auto&v=out[(j-lo)/2];if(!v)v=uint16_t(i+1);}}}
};
struct HarmonicCache{const Sieve&s;U a=0,b=0,anchor=0;struct Segment{U lo=0,hi=0;std::vector<uint16_t>v;};std::vector<Segment> segs;
 explicit HarmonicCache(const Sieve&ss):s(ss){}
 void reset(U aa,U bb){a=aa;b=bb;segs.resize(b/s.cap+2);for(auto&z:segs){z.lo=0;z.hi=0;z.v.clear();}}
 U sp(U x){if(x%2==0)return 2;if(x%3==0)return 3;if(x%5==0)return 5;if(x<=s.cap)return s.small(x);U k=anchor/x;if(!k||k>=segs.size())throw std::runtime_error("harmonic ratio");auto&z=segs[k];if(!z.lo){z.lo=std::max(s.cap+1,a/k-1)|1ULL;z.hi=b/k;s.segment(z.lo,z.hi,z.v);}if(x<z.lo||x>z.hi||(x-z.lo)%2)throw std::runtime_error("harmonic interval");auto i=z.v[(x-z.lo)/2];return i?s.primes[i-1]:x;}
 template<typename F>void factors(U x,F f){while(x>1){U p=sp(x),e=0;do{x/=p;++e;}while(x%p==0);f(p,e);}}
};
struct Char{U p,mod,exp;bool wild;};
struct Work{const Sieve&s;HarmonicCache cache;std::array<U,12>fac{},ex{};unsigned nf=0;std::array<U,31>eligible{};unsigned ne=0;std::array<Char,12>cs{};unsigned nc=0;explicit Work(const Sieve&x):s(x),cache(x){}
 void factor(U n){nf=0;cache.anchor=n;cache.factors(n,[&](U p,U e){fac.at(nf)=p;ex.at(nf++)=e;});}
 U val(Char c,U a,U l)const{U v=powmod(a,c.exp,c.mod);return c.wild?(v-1)/c.p:v;}
 bool nonzero(Char c,U a,U l)const{return val(c,a,l)!=(c.wild?0:1);}
 U dlog(U root,U y,U ell,U mod)const{if(y==1)return 0;if(ell<=257){W z=1;for(U k=0;k<ell;++k,z=mulmod(z,root,mod))if(z==y)return k;}else{U m=1;while(W(m)*m<ell)++m;std::vector<std::pair<U,U>>baby;baby.reserve(m);W z=1;for(U k=0;k<m;++k,z=mulmod(z,root,mod))baby.emplace_back(U(z),k);std::sort(baby.begin(),baby.end());U inv=powmod(root,(ell-m%ell)%ell,mod);z=y;for(U k=0;k<=m;++k,z=mulmod(z,inv,mod)){auto it=std::lower_bound(baby.begin(),baby.end(),std::make_pair(U(z),U(0)));if(it!=baby.end()&&it->first==z){U r=(W(k)*m+it->second)%ell;if(powmod(root,r,mod)==y)return r;}}}throw std::runtime_error("root logarithm failed");}
 bool full(U n,U l){nc=0;for(unsigned i=0;i<nf;++i){U p=fac[i];if((p-1)%l==0)cs[nc++]={p,p,(p-1)/l,false};if(p==l&&ex[i]>=2)cs[nc++]={p,p*p,p-1,true};}if(nc==0)return true;if(nc==1){for(U a:P)if(n%a&&nonzero(cs[0],a,l))return true;return false;}
 U roots[12]={},basis[12][12]={};bool piv[12]={};unsigned rank=0;for(U a:P){if(n%a==0)continue;U v[12]={};for(unsigned j=0;j<nc;++j){auto c=cs[j];U w=val(c,a,l);if(c.wild)v[j]=w;else if(w!=1){if(!roots[j])roots[j]=w;v[j]=dlog(roots[j],w,l,c.mod);}}for(unsigned j=0;j<nc;++j){if(!v[j])continue;if(!piv[j]){U inv=powmod(v[j],l-2,l);for(unsigned k=j;k<nc;++k)basis[j][k]=mulmod(v[k],inv,l);piv[j]=true;++rank;break;}U scale=l-v[j];for(unsigned k=j;k<nc;++k)v[k]=(v[k]+mulmod(scale,basis[j][k],l))%l;}if(rank==nc)return true;}return false;}
 // return: 0 shape exclusion; 1 incompatible conductor; 2 tested; 3 actual odd obstruction.
 unsigned check(U n,U& tests,U&badell){if(n%4==0)return 0;factor(n);U sq=0,g=0;for(unsigned i=0;i<nf;++i){U p=fac[i],e=ex[i];if(e>2)return 0;if(e==2){if(sq)return 0;sq=p;}else if(p>Y)g=std::gcd(g,p-1);}if(sq){if(g&&g%sq)return 1;++tests;if(!full(n,sq)){badell=sq;return 3;}return 2;}
 std::array<U,30>ls{};unsigned nl=0;auto add=[&](U p,U){if(p>2&&std::find(ls.begin(),ls.begin()+nl,p)==ls.begin()+nl)ls.at(nl++)=p;};if(g){while(!(g&1))g>>=1;if(g==1)return 1;cache.factors(g,add);}else for(unsigned i=0;i<nf;++i)cache.factors(fac[i]-1,add);if(!nl)return 1;for(unsigned i=0;i<nl;++i){++tests;if(!full(n,ls[i])){badell=ls[i];return 3;}}return 2;}
};
int main(int argc,char**argv){try{if(argc!=6)return 2;U first=std::stoull(argv[1]),last=std::stoull(argv[2]);unsigned nt=std::stoul(argv[3]);if(first<3||last<first||last>100000000000ULL||!nt||nt>16)return 2;U st=137;for(int i=0;i<100000;++i){st=st*6364136223846793005ULL+1;U m=(4294967297ULL+st%95705032702ULL)|1ULL;st=st*6364136223846793005ULL+1;U a=st%m;st=st*6364136223846793005ULL+1;U e=st%100000000000ULL;U z=1,x=a;for(U k=e;k;k>>=1){if(k&1)z=U(DW(z)*x%m);if(k>1)x=U(DW(x)*x%m);}if(powmod(a,e,m)!=z)throw std::runtime_error("Montgomery selftest failed");}auto start=std::chrono::steady_clock::now();auto sec=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};Sieve s(last,std::stoull(argv[5]));std::cout<<"sieve cap="<<s.cap<<" seconds="<<sec()<<std::endl;std::ofstream out(argv[4]);out<<"first,last,shape_excluded,incompatible,tested,odd_obstructions,ell_tests\n";std::atomic<W>next(first);std::atomic<bool>error(false);std::mutex mu;std::vector<std::thread>ts;W done=0,shape=0,inc=0,checked=0,fail=0,ells=0;constexpr W batch=1000000;for(unsigned t=0;t<nt;++t)ts.emplace_back([&]{try{Work w(s);while(!error){W a=next.fetch_add(batch);if(a>last)break;U hi=std::min<W>(last,a+batch-1);w.cache.reset(a,hi);W counts[4]={},et=0;for(U n=a;n<=hi;++n){U ntst=0,badell=0;unsigned k=w.check(n,ntst,badell);++counts[k];et+=ntst;if(k==3){std::lock_guard<std::mutex>lk(mu);std::cout<<"OBSTRUCTION n="<<n<<" ell="<<badell<<std::endl;}}{std::lock_guard<std::mutex>lk(mu);out<<a<<','<<hi<<','<<counts[0]<<','<<counts[1]<<','<<counts[2]<<','<<counts[3]<<','<<et<<'\n';out.flush();done+=W(hi)-a+1;shape+=counts[0];inc+=counts[1];checked+=counts[2];fail+=counts[3];ells+=et;if(done%100000000<1000000||hi==last)std::cout<<"covered="<<done<<" / "<<W(last)-first+1<<" sec="<<sec()<<std::endl;}}}catch(const std::exception&e){error=true;std::lock_guard<std::mutex>lk(mu);std::cerr<<e.what()<<std::endl;}});for(auto&t:ts)t.join();std::cout<<"done="<<done<<" shape_excluded="<<shape<<" incompatible="<<inc<<" tested="<<checked<<" odd_obstructions="<<fail<<" ell_tests="<<ells<<" seconds="<<sec()<<std::endl;return error||fail||done!=W(last)-first+1?1:0;}catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}}
