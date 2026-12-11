#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
// Independent brute subgroup closure. No primitive-cost/rank/suppression helpers.
int main(){const int B=10000;std::vector<int> primes;for(int p=2;p<=B;p++){bool ok=true;for(int d=2;d*d<=p;d++)if(p%d==0){ok=false;break;}if(ok)primes.push_back(p);}
int record=0,viol=0;double maxratio=0;int argmax=0;std::cout<<"n,G\n";for(int n=3;n<=B;n++){int phi=0;for(int a=1;a<n;a++)phi+=std::gcd(a,n)==1;std::vector<unsigned char> has(n);std::vector<int> H{1};has[1]=1;int g=0;for(int p:primes){if(p>=n)break;if(std::gcd(p,n)!=1)continue;if(!has[p%n]){int m=H.size();long long q=p%n;while(!has[q]){for(int i=0;i<m;i++){int t=q*H[i]%n;if(has[t])return 2;has[t]=1;H.push_back(t);}q=q*(p%n)%n;}}if((int)H.size()==phi){g=p;break;}}if(!g)return 3;double cap=2*std::pow(std::log(n)/std::log(3.),2);if((n==3 && g!=2)||(n>3 && !(g<cap)))viol++;if(n>3&&g/cap>maxratio){maxratio=g/cap;argmax=n;}if(g>record){record=g;std::cout<<n<<","<<g<<"\n";}}
std::cerr<<"moduli="<<B-2<<" violations="<<viol<<" max_ratio_above3="<<maxratio<<" at_n="<<argmax<<"\n";return viol?1:0;}
