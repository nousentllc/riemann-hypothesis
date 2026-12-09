// Fixed-cutoff exclusion of odd-prime-order character obstructions via minimal conductor moduli.
// Exhaustive in the specified interval, conditional only on integer computation and stated reductions.
// For each n minimal for an obstruction, n=f*product of suppressed primes <=127.
// f for an odd prime order l is squarefree except optional l^2, every other prime divisor of f is 1 mod l.
// Therefore 4∤n; at most one squared odd prime; all primes >127 divide the conductor.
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
using U=uint32_t;using W=uint64_t;
constexpr std::array<U,31>P={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127};
static U powmod(U a,U e,U m){W z=1,x=a%m;for(;e;e>>=1){if(e&1)z=z*x%m;if(e>1)x=x*x%m;}return U(z);}
struct Sieve{U cap;std::vector<uint16_t>t;std::vector<U>primes;explicit Sieve(U hi):cap(hi/2+1),t((cap>>1)+1,0){for(U p=3;W(p)*p<=cap;p+=2)if(!t[p>>1])for(W j=W(p)*p;j<=cap;j+=2*p)if(!t[j>>1])t[j>>1]=uint16_t(p);for(U p=3;W(p)*p<=hi;p+=2)if(!t[p>>1])primes.push_back(p);} U sp(U n)const{if(!(n&1))return 2;if(n>cap)throw std::runtime_error("SPF out of range");return t[n>>1]?t[n>>1]:n;}
 template<typename F>void factors(U x,F f)const{while(x>1){U p=sp(x),e=0;do{x/=p;++e;}while(x%p==0);f(p,e);}}
 void segment(U lo,U hi,std::vector<uint16_t>&out)const{out.assign((W(hi)-lo)/2+1,0);for(U p:primes){W a=std::max(W(p)*p,((W(lo)+p-1)/p)*p);if(!(a&1))a+=p;for(W j=a;j<=hi;j+=2*p){auto&v=out[(j-lo)/2];if(!v)v=p;}}}
};
struct Char{U p,mod,exp;bool wild;};
struct Work{const Sieve&s;std::array<U,12>fac{},ex{};unsigned nf=0;std::array<U,31>eligible{};unsigned ne=0;std::array<Char,12>cs{};unsigned nc=0;explicit Work(const Sieve&x):s(x){}
 void factor(U n,U lo,const std::vector<uint16_t>&seg){nf=0;U x=n;if(x>s.cap&&(x&1)){U p=seg[(W(x)-lo)/2];if(!p)p=x;U e=0;do{x/=p;++e;}while(x%p==0);fac[nf]=p;ex[nf++]=e;}s.factors(x,[&](U p,U e){fac.at(nf)=p;ex.at(nf++)=e;});}
 U val(Char c,U a,U l)const{U v=powmod(a,c.exp,c.mod);return c.wild?(v-1)/c.p:v;}
 bool nonzero(Char c,U a,U l)const{return val(c,a,l)!=(c.wild?0:1);}
 U dlog(U root,U y,U ell,U mod)const{if(y==1)return 0;if(ell<=257){W z=1;for(U k=0;k<ell;++k,z=z*root%mod)if(z==y)return k;}else{U m=1;while(W(m)*m<ell)++m;std::vector<std::pair<U,U>>baby;baby.reserve(m);W z=1;for(U k=0;k<m;++k,z=z*root%mod)baby.emplace_back(U(z),k);std::sort(baby.begin(),baby.end());U inv=powmod(root,(ell-m%ell)%ell,mod);z=y;for(U k=0;k<=m;++k,z=z*inv%mod){auto it=std::lower_bound(baby.begin(),baby.end(),std::make_pair(U(z),U(0)));if(it!=baby.end()&&it->first==z){U r=(W(k)*m+it->second)%ell;if(powmod(root,r,mod)==y)return r;}}}throw std::runtime_error("root logarithm failed");}
 bool full(U n,U l){nc=0;for(unsigned i=0;i<nf;++i){U p=fac[i];if((p-1)%l==0)cs[nc++]={p,p,(p-1)/l,false};if(p==l&&ex[i]>=2)cs[nc++]={p,p*p,p-1,true};}if(nc==0)return true;if(nc==1){for(U a:P)if(n%a&&nonzero(cs[0],a,l))return true;return false;}
 U roots[12]={},basis[12][12]={};bool piv[12]={};unsigned rank=0;for(U a:P){if(n%a==0)continue;U v[12]={};for(unsigned j=0;j<nc;++j){auto c=cs[j];U w=val(c,a,l);if(c.wild)v[j]=w;else if(w!=1){if(!roots[j])roots[j]=w;v[j]=dlog(roots[j],w,l,c.mod);}}for(unsigned j=0;j<nc;++j){if(!v[j])continue;if(!piv[j]){U inv=powmod(v[j],l-2,l);for(unsigned k=j;k<nc;++k)basis[j][k]=W(v[k])*inv%l;piv[j]=true;++rank;break;}U scale=l-v[j];for(unsigned k=j;k<nc;++k)v[k]=(v[k]+W(scale)*basis[j][k])%l;}if(rank==nc)return true;}return false;}
 // return: 0 shape exclusion; 1 incompatible conductor; 2 tested; 3 actual odd obstruction.
 unsigned check(U n,U lo,const std::vector<uint16_t>&seg,U& tests,U&badell){if(n%4==0)return 0;factor(n,lo,seg);U sq=0,g=0;for(unsigned i=0;i<nf;++i){U p=fac[i],e=ex[i];if(e>2)return 0;if(e==2){if(sq)return 0;sq=p;}else if(p>127)g=std::gcd(g,p-1);}if(sq){if(g&&g%sq)return 1;++tests;if(!full(n,sq)){badell=sq;return 3;}return 2;}
 std::array<U,30>ls{};unsigned nl=0;auto add=[&](U p,U){if(p>2&&std::find(ls.begin(),ls.begin()+nl,p)==ls.begin()+nl)ls.at(nl++)=p;};if(g){while(!(g&1))g>>=1;if(g==1)return 1;s.factors(g,add);}else for(unsigned i=0;i<nf;++i)s.factors(fac[i]-1,add);if(!nl)return 1;for(unsigned i=0;i<nl;++i){++tests;if(!full(n,ls[i])){badell=ls[i];return 3;}}return 2;}
};
int main(int argc,char**argv){try{if(argc!=5)return 2;U first=std::stoull(argv[1]),last=std::stoull(argv[2]);unsigned nt=std::stoul(argv[3]);if(first<3||last<first||last>4000000000U||!nt||nt>16)return 2;auto start=std::chrono::steady_clock::now();auto sec=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};Sieve s(last);std::cout<<"sieve cap="<<s.cap<<" seconds="<<sec()<<std::endl;std::ofstream out(argv[4]);out<<"first,last,shape_excluded,incompatible,tested,odd_obstructions,ell_tests\n";std::atomic<W>next(first);std::atomic<bool>error(false);std::mutex mu;std::vector<std::thread>ts;W done=0,shape=0,inc=0,checked=0,fail=0,ells=0;constexpr W batch=1000000;for(unsigned t=0;t<nt;++t)ts.emplace_back([&]{try{Work w(s);std::vector<uint16_t>seg;while(!error){W a=next.fetch_add(batch);if(a>last)break;U lo=U(a)|1,hi=std::min<W>(last,a+batch-1);if(hi>=lo&&hi>s.cap)s.segment(lo,hi,seg);else seg.clear();W counts[4]={},et=0;for(U n=a;n<=hi;++n){U ntst=0,badell=0;unsigned k=w.check(n,lo,seg,ntst,badell);++counts[k];et+=ntst;if(k==3){std::lock_guard<std::mutex>lk(mu);std::cout<<"OBSTRUCTION n="<<n<<" ell="<<badell<<std::endl;}}{std::lock_guard<std::mutex>lk(mu);out<<a<<','<<hi<<','<<counts[0]<<','<<counts[1]<<','<<counts[2]<<','<<counts[3]<<','<<et<<'\n';out.flush();done+=W(hi)-a+1;shape+=counts[0];inc+=counts[1];checked+=counts[2];fail+=counts[3];ells+=et;if(done%100000000<1000000||hi==last)std::cout<<"covered="<<done<<" / "<<W(last)-first+1<<" sec="<<sec()<<std::endl;}}}catch(const std::exception&e){error=true;std::lock_guard<std::mutex>lk(mu);std::cerr<<e.what()<<std::endl;}});for(auto&t:ts)t.join();std::cout<<"done="<<done<<" shape_excluded="<<shape<<" incompatible="<<inc<<" tested="<<checked<<" odd_obstructions="<<fail<<" ell_tests="<<ells<<" seconds="<<sec()<<std::endl;return error||fail||done!=W(last)-first+1?1:0;}catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}}
