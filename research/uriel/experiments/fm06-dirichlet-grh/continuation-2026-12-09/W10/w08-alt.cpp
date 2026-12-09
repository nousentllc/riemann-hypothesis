#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using U=uint64_t;
constexpr U W=16ULL*3*5*7*11*13;
const std::array<int,6> wheel={2,3,5,7,11,13};
std::vector<int> ps,tail,sp; std::array<std::vector<int>,114> leg;
struct D{int s;U f,c;};
void init(U B){U lim=std::max<U>(113,std::sqrt((long double)B)+2);std::vector<bool>a(lim+1,true);a[0]=a[1]=false;for(U p=2;p<=lim;++p)if(a[p]){sp.push_back(p);if(p*p<=lim)for(U j=p*p;j<=lim;j+=p)a[j]=false;if(p<=113){ps.push_back(p);if(p>47)tail.push_back(p);if(p>2){leg[p].assign(p,-1);leg[p][0]=0;for(U i=1;i<p;++i)leg[p][i*i%p]=1;}}}}
int sym(int s,U f,int p){if(p==2){int r=f%8;return r%2==0?0:(r==1||r==7?1:-1);}int r=f%p;return leg[p][s<0&&r?p-r:r];}
bool shape(int s,U f){int r=f%16;if(s<0)r=(16-r)%16;return r%4==1||r==8||r==12;}
bool fundamental(int s,U f){if(!shape(s,f)||(s==1&&f==1)||!f)return false;U d=f%4==0?f/4:f;for(U p:sp){if(p*p>d)break;if(d%(p*p)==0)return false;}return true;}
U cost(int s,U f,U B,int from=2,U c=1){for(int p:ps){if(p<from)continue;if(p>47)break;if(sym(s,f,p)==-1){if(c>B/f/p)return 0;c*=p;}}return c;}
std::vector<D> census(U B){std::vector<D>out;for(int s:{1,-1})for(U r=0;r<W;++r){if(!shape(s,r))continue;U c=1;for(int p:wheel)if(sym(s,r,p)==-1)c*=p;U lim=B/c;for(U f=r?r:W;f<=lim;f+=W){U z=cost(s,f,B,17,c);if(z&&fundamental(s,f))out.push_back({s,f,z*f});}}return out;}
void control(){auto got=census(10000000);std::set<std::pair<int,U>>a,b;for(auto d:got)a.emplace(d.s,d.f);if(a.size()!=got.size())throw std::runtime_error("duplicate");for(int s:{1,-1})for(U f=1;f<=10000000;++f)if(fundamental(s,f)&&cost(s,f,10000000))b.emplace(s,f);if(a!=b)throw std::runtime_error("wheel control failed");std::cerr<<"wheel_vs_direct=PASS candidates="<<a.size()<<"\n";}
int main(int argc,char**argv){if(argc!=3&&argc!=4)return 2;U A=std::stoull(argv[1]),B=std::stoull(argv[2]);if(A<3||B<A||B>2000000000ULL)return 2;init(std::max<U>(B,100000));control();std::vector<long double>q(tail.size(),0.5L);if(argc==4){std::ifstream in(argv[3]);for(size_t j=0;j<tail.size();++j){int p;U e,h;if(!(in>>p>>e>>h)||p!=tail[j]||h>e)return 3;q[j]=(h+1.0L)/(e+2.0L);}std::string extra;if(in>>extra)return 3;}
auto ds=census(B);std::vector<U>eligible(tail.size()),hits(tail.size()),obs(tail.size());std::vector<long double>m1(tail.size()),m2(tail.size());U base=0,conductors=0;std::set<U>distinct97;for(auto d:ds){U lo=(A+d.c-1)/d.c,hi=B/d.c;if(lo>hi)continue;++conductors;std::vector<int>symbols;for(int p:tail)symbols.push_back(sym(d.s,d.f,p));for(U k=lo;k<=hi;++k){U n=k*d.c;++base;bool alive=true;long double x=1,y=1;for(size_t j=0;j<tail.size();++j){int p=tail[j];bool el=n%p!=0;if(el){x*=0.5L;y*=q[j];}m1[j]+=x;m2[j]+=y;if(alive&&el){++eligible[j];if(symbols[j]==1)++hits[j];else if(symbols[j]==-1)alive=false;else throw std::runtime_error("zero symbol eligible");}if(alive){++obs[j];if(p==97)distinct97.insert(n);}}}}
std::cout<<"# A="<<A<<" B="<<B<<" cutoff47_witnesses="<<base<<" conductors="<<conductors<<" distinct97="<<distinct97.size()<<"\n"<<"prime eligible_at_risk eligible_survived observed_witnesses M1 M2\n"<<std::setprecision(15);for(size_t j=0;j<tail.size();++j)std::cout<<tail[j]<<' '<<eligible[j]<<' '<<hits[j]<<' '<<obs[j]<<' '<<m1[j]<<' '<<m2[j]<<'\n';}
