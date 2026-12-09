/* Independently implemented fixed-envelope verifier. No original sweep code or threshold array. */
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
constexpr U LIMIT=999999999;
constexpr std::array<U,19> R={3,4,6,12,20,24,70,714,1364,2706,26220,53570,67044,164220,2225685,3442296,5053620,47973864,313114620};
constexpr std::array<U,19> G={2,3,5,7,11,13,19,31,37,43,47,53,59,71,73,79,97,103,127};
constexpr std::array<U,31> P={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127};
static U powmod(U a,U e,U m){W z=1,x=a%m;for(;e;e>>=1){if(e&1)z=z*x%m;if(e>1)x=x*x%m;}return U(z);}
struct Sieve{std::vector<uint16_t>t;explicit Sieve(U n):t((n>>1)+1,0){for(U p=3;W(p)*p<=n;p+=2)if(!t[p>>1])for(W j=W(p)*p;j<=n;j+=2*p)if(!t[j>>1])t[j>>1]=uint16_t(p);} U sp(U n)const{return (n&1)?(t[n>>1]?t[n>>1]:n):2;} template<typename F>void factors(U x,F f)const{while(x>1){U p=sp(x),e=0;do{x/=p;++e;}while(x%p==0);f(p,e);}}};
struct Quadratic{uint8_t tab[31][128]{};Quadratic(){for(unsigned j=1;j<P.size();++j)for(U r=1;r<P[j];++r)tab[j][r]=powmod(r,(P[j]-1)/2,P[j])==P[j]-1;} unsigned bit(unsigned j,U p)const{U a=P[j];if(a==2){U r=p&7;return r==3||r==5;}return tab[j][p%a]^(((a&3)==3)&&((p&3)==3));}};
static const Quadratic QUAD;
enum Mode:uint8_t{TAME,WILD,SIGN,FIVE};struct Char{U ell,p,mod,exp;Mode mode;};
struct Work{const Sieve&s;std::array<Char,30>cs;unsigned nc=0;std::array<unsigned,31>eligible;unsigned ne=0;explicit Work(const Sieve&v):s(v){}void push(Char c){if(nc>=cs.size())throw std::runtime_error("coordinate capacity");cs[nc++]=c;}
 bool prepare(U n,U bound){nc=ne=0;bool canonical=true;s.factors(n,[&](U p,U e){if(p==2){if(e>3)canonical=false;if(e>=2)push({2,2,4,0,SIGN});if(e>=3)push({2,2,8,0,FIVE});}else{if(e>2)canonical=false;s.factors(p-1,[&](U l,U){push({l,p,p,(p-1)/l,TAME});});if(e>=2)push({p,p,p*p,p-1,WILD});}});for(unsigned j=0;j<P.size()&&P[j]<=bound;++j)if(n%P[j]!=0)eligible[ne++]=j;std::sort(cs.begin(),cs.begin()+nc,[](auto a,auto b){return a.ell<b.ell;});return canonical;}
 U val(const Char&c,unsigned j)const{U a=P[j];switch(c.mode){case SIGN:return(a&3)==3;case FIVE:return(a&7)==3||(a&7)==5;case WILD:return(powmod(a,c.exp,c.mod)-1)/c.p;default:if(c.ell==2)return QUAD.bit(j,c.p);return powmod(a,c.exp,c.mod);}}
 bool nz(const Char&c,unsigned j)const{U v=val(c,j);return c.mode==TAME&&c.ell!=2?v!=1:v!=0;}
 bool binary(unsigned first,unsigned last,unsigned k)const{U piv[31]={};unsigned rank=0;for(unsigned i=first;i<last;++i){U row=0;for(unsigned j=0;j<k;++j)row|=val(cs[i],eligible[j])<<j;while(row){unsigned j=__builtin_ctz(row);if(!piv[j]){piv[j]=row;++rank;break;}row^=piv[j];}if(!row)return false;}return rank==last-first;}
 U logroot(U root,U y,U ell,U mod)const{if(y==1)return 0;if(ell<=257){W z=1;for(U k=0;k<ell;++k,z=z*root%mod)if(z==y)return k;}else{U m=1;while(W(m)*m<ell)++m;std::vector<std::pair<U,U>>baby;baby.reserve(m);W z=1;for(U k=0;k<m;++k,z=z*root%mod)baby.emplace_back(U(z),k);std::sort(baby.begin(),baby.end());U inv=powmod(root,(ell-m%ell)%ell,mod);z=y;for(U k=0;k<=m;++k,z=z*inv%mod){auto it=std::lower_bound(baby.begin(),baby.end(),std::make_pair(U(z),U(0)));if(it!=baby.end()&&it->first==z){U r=(W(k)*m+it->second)%ell;if(powmod(root,r,mod)==y)return r;}}}throw std::runtime_error("root logarithm failed");}
 bool oddrank(unsigned first,unsigned last,unsigned k)const{U ell=cs[first].ell;U mat[30][31]{};for(unsigned i=first;i<last;++i){auto&c=cs[i];U root=0;for(unsigned j=0;j<k;++j){U v=val(c,eligible[j]);if(c.mode==WILD)mat[i-first][j]=v;else{if(v!=1&&!root)root=v;mat[i-first][j]=v==1?0:logroot(root,v,ell,c.mod);}}}unsigned rank=0;for(unsigned j=0;j<k&&rank<last-first;++j){unsigned i=rank;while(i<last-first&&!mat[i][j])++i;if(i==last-first)continue;for(unsigned l=j;l<k;++l)std::swap(mat[rank][l],mat[i][l]);U inv=powmod(mat[rank][j],ell-2,ell);for(unsigned l=j;l<k;++l)mat[rank][l]=W(mat[rank][l])*inv%ell;for(unsigned r=rank+1;r<last-first;++r){U a=mat[r][j];if(a)for(unsigned l=j;l<k;++l)mat[r][l]=(mat[r][l]+W(ell-a)*mat[rank][l])%ell;}++rank;}return rank==last-first;}
 bool check()const{for(unsigned i=0;i<nc;){unsigned j=i+1;while(j<nc&&cs[j].ell==cs[i].ell)++j;unsigned d=j-i;if(d>ne)return false;if(d==1){bool good=false;for(unsigned k=0;k<ne;++k)if(nz(cs[i],eligible[k])){good=true;break;}if(!good)return false;}else{unsigned k=std::min(ne,d+2);auto full=[&](unsigned t){return cs[i].ell==2?binary(i,j,t):oddrank(i,j,t);};if(!full(k)&&(k==ne||!full(ne)))return false;}i=j;}return true;}
 bool direct(U n,U b){prepare(n,b);return check();}};
static bool closure(U n,U y){std::vector<uint8_t>seen(n,0);std::vector<U>q{1};seen[1]=1;for(size_t i=0;i<q.size();++i)for(U p:P){if(p>y)break;if(n%p==0)continue;U v=W(q[i])*p%n;if(!seen[v]){seen[v]=1;q.push_back(v);}}U phi=0;for(U x=1;x<n;++x)phi+=std::gcd(x,n)==1;return q.size()==phi;}
static unsigned rec(U n){return unsigned(std::upper_bound(R.begin(),R.end(),n)-R.begin()-1);}
int main(int argc,char**argv){try{if(argc!=4){std::cerr<<"usage: verifier LAST WORKERS CSV (starts at 3)\n";return 2;}U hi=std::stoul(argv[1]);unsigned threads=std::stoul(argv[2]);if(hi<3||hi>LIMIT||!threads||threads>32)return 2;const auto start=std::chrono::steady_clock::now();auto sec=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};Sieve sieve(std::max(hi,U(2000)));Work test(sieve);U self=0;
 for(U n=3;n<=512;++n)for(U y:P){if(test.direct(n,y)!=closure(n,y))throw std::runtime_error("closure selftest failed n="+std::to_string(n));++self;}unsigned records=0;for(unsigned i=0;i<R.size()&&R[i]<=hi;++i){if(!test.direct(R[i],G[i])||test.direct(R[i],G[i]-1))throw std::runtime_error("record endpoint failed");++records;}
 std::cout<<"selftest "<<self<<" direct record endpoints "<<records<<" time "<<sec()<<std::endl;
 std::ofstream out(argv[3],std::ios::out|std::ios::trunc);if(!out)throw std::runtime_error("output open");out<<"first,last,direct,divisor_covered,exponent_reduced,failures\n";out.flush();std::atomic<U>next(3);std::atomic<bool>bad(false);std::mutex mutex;std::vector<std::thread>workers;std::atomic<W>direct(0),covered(0),capped(0),fails(0),done(0);constexpr U BATCH=1000000;
 for(unsigned tid=0;tid<threads;++tid)workers.emplace_back([&]{try{Work w(sieve);while(!bad){U a=next.fetch_add(BATCH);if(a>hi)break;U z=std::min(hi,a+BATCH-1),i=rec(a);W d=0,c=0,e=0,f=0;for(U n=a;n<=z;++n){if(i+1<R.size()&&n==R[i+1])++i;U upper=std::min(hi,i+1<R.size()?R[i+1]-1:LIMIT);
 if(n%16==0){++e;continue;}if(n%8!=0&&n<=upper/2){bool canon=true;sieve.factors(n,[&](U p,U k){if((p==2&&k>3)||(p!=2&&k>2))canon=false;});if(!canon){++e;continue;}++c;continue;}
 if(!w.prepare(n,G[i])){++e;continue;}++d;if(!w.check()){++f;std::lock_guard<std::mutex>lk(mutex);std::cerr<<"FAIL n="<<n<<" bound="<<G[i]<<std::endl;}}
 {std::lock_guard<std::mutex>lk(mutex);out<<a<<","<<z<<","<<d<<","<<c<<","<<e<<","<<f<<"\n";out.flush();}direct+=d;covered+=c;capped+=e;fails+=f;W tot=done.fetch_add(W(z)-a+1)+W(z)-a+1;if(tot%10000000<1000000||z==hi){std::lock_guard<std::mutex>lk(mutex);std::cout<<"covered "<<tot<<" / "<<W(hi)-2<<" elapsed "<<sec()<<std::endl;}}}catch(const std::exception&e){bad=true;std::lock_guard<std::mutex>lk(mutex);std::cerr<<e.what()<<std::endl;}});
 for(auto&t:workers)t.join();std::cout<<"total="<<done<<" direct="<<direct<<" divisor="<<covered<<" capped="<<capped<<" failures="<<fails<<" seconds="<<sec()<<std::endl;return bad||fails||done!=W(hi)-2?1:0;
 }catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}}
