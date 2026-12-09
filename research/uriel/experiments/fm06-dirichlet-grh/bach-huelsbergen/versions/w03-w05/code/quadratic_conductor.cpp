// Exhaustive order-two minimal obstruction search, not a complete all-order G(n) sweep.
// Usage: executable B y workers prefix. B <= 10^12, y >=19 and prime.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
using U=uint64_t;
constexpr U W=16ULL*3*5*7*11*13*17*19;
constexpr std::array<int,8> wheel={2,3,5,7,11,13,17,19};
struct Candidate{int sign;U f,prod;unsigned next;};
std::vector<int> primes;
std::array<std::vector<int8_t>,10001> leg;
int mod(int s,U f,unsigned p){int r=f%p;return s==1||r==0?r:p-r;}
int sym(int s,U f,unsigned p){if(p==2){unsigned r=f%8;if(!(r&1))return 0;return r==1||r==7?1:-1;}return leg[p][mod(s,f,p)];}
bool squarefree(U d,const std::vector<unsigned>&sieve){for(U p:sieve){if(p*p>d)break;if(d%(p*p)==0)return false;}return true;}
int main(int argc,char**argv){if(argc!=5)return 2;U B=std::stoull(argv[1]);unsigned y=std::stoul(argv[2]),nt=std::stoul(argv[3]);std::string prefix=argv[4];if(B<3||B>1000000000000ULL||y<19||y>=5000||!nt)return 2;
std::vector<bool> is(10001,true);is[0]=is[1]=false;for(int p=2;p<=10000;++p)if(is[p]){primes.push_back(p);if(p*p<=10000)for(int j=p*p;j<=10000;j+=p)is[j]=false;if(p>2){leg[p].assign(p,-1);leg[p][0]=0;for(int i=1;i<p;++i)leg[p][(i*i)%p]=1;}}if(!is[y])return 2;
std::vector<unsigned> sp;std::vector<bool> sv(1000001,true);for(unsigned p=2;p<=1000000;++p)if(sv[p]){sp.push_back(p);if(U(p)*p<=1000000)for(U j=U(p)*p;j<=1000000;j+=p)sv[j]=false;}
auto start=std::chrono::steady_clock::now();std::atomic<U> next(0);std::mutex mu;std::vector<Candidate> cs;U classes=0,screened=0,pass=0,nonfund=0;std::vector<std::thread> ts;bool exhausted=false;
for(unsigned t=0;t<nt;++t)ts.emplace_back([&]{U lc=0,ls=0,lp=0,ln=0;std::vector<Candidate> local;while(true){U lo=next.fetch_add(65536);if(lo>=2*W)break;U hi=std::min(2*W,lo+65536);for(U rr=lo;rr<hi;++rr){int s=rr<W?1:-1;U r=rr%W,rm=s==1?r%16:(16-r%16)%16;if(!((rm%4==1)||rm==8||rm==12))continue;U c=1;for(auto p:wheel)if(sym(s,r,p)==-1)c*=p;U first=r?r:W,lim=B/c;if(first>lim)continue;++lc;ls+=(lim-first)/W+1;
for(U f=first;f<=lim;f+=W){if(s==1&&f==1)continue;U prod=c;bool ok=true;for(unsigned p:primes){if(p<=19)continue;if(p>y)break;if(sym(s,f,p)==-1){if(prod>B/f/p){ok=false;break;}prod*=p;}}if(!ok)continue;++lp;U d=f%4==0?f/4:f;if(!squarefree(d,sp)){++ln;continue;}unsigned hit=0;for(unsigned p:primes)if(p>y&&sym(s,f,p)==-1){hit=p;break;}local.push_back({s,f,prod,hit});}
}}std::lock_guard<std::mutex>lk(mu);classes+=lc;screened+=ls;pass+=lp;nonfund+=ln;cs.insert(cs.end(),local.begin(),local.end());});for(auto&t:ts)t.join();std::sort(cs.begin(),cs.end(),[](auto a,auto b){return a.f*a.prod<b.f*b.prod||(a.f*a.prod==b.f*b.prod&&(a.f<b.f||(a.f==b.f&&a.sign<b.sign)));});
std::ofstream out(prefix+"-candidates.csv");out<<"signed_D,conductor,suppression_product,N_y,next_nonresidue\n";for(auto c:cs)out<<(c.sign<0?"-":"")<<c.f<<','<<c.f<<','<<c.prod<<','<<c.f*c.prod<<','<<c.next<<'\n';
std::ofstream mins(prefix+"-minima.csv");mins<<"cutoff,min_obstruction,signed_D,characters_feasible\n";for(unsigned p:primes){if(p<y)continue;U best=B+1;int64_t bd=0;U count=0;for(auto&c:cs){if(p>y&&c.prod<=B/c.f&&sym(c.sign,c.f,p)==-1){if(c.prod>B/c.f/p)c.prod=B+1;else c.prod*=p;}if(c.prod<=B/c.f){++count;U n=c.f*c.prod;if(n<best){best=n;bd=int64_t(c.f)*c.sign;}}}mins<<p<<','<<(count?std::to_string(best):"none")<<','<<bd<<','<<count<<'\n';if(!count){exhausted=true;break;}}
auto seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();std::cout<<"B="<<B<<" y="<<y<<" wheel="<<W<<" residue_classes="<<classes<<" screened="<<screened<<" passed_cost="<<pass<<" nonfundamental="<<nonfund<<" feasible="<<cs.size()<<" all_eliminated="<<exhausted<<" seconds="<<seconds<<"\n";return exhausted?0:1;}
