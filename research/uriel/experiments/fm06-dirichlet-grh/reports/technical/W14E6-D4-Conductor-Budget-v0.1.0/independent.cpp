#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int B=10000000;
using F=vector<pair<int,int>>;
vector<int> spf(B+1),primes;
vector<unsigned char> squarefree(B+1);
vector<vector<int>> symbols(168);
unordered_map<U,U> rootcache;
void need(bool b,const char *s){if(!b)throw runtime_error(s);}
U power(U a,U k,U p){U v=1;for(;k;k>>=1,a=a*a%p)if(k&1)v=v*a%p;return v;}
int rem(int a,int p){int r=a%p;return r<0?r+p:r;}
void sieve(){for(int p=2;p<=B;p++)if(!spf[p]){spf[p]=p;if(p<=167)primes.push_back(p);if(U(p)*p<=B)for(U j=U(p)*p;j<=B;j+=p)if(!spf[j])spf[j]=p;}
 squarefree[1]=1;for(int i=2;i<=B;i++){int p=spf[i],a=i/p;squarefree[i]=squarefree[a]&&a%p!=0;}
 for(int p:primes)if(p>2){symbols[p].assign(p,-1);symbols[p][0]=0;for(int x=1;x<p;x++)symbols[p][x*x%p]=1;}}
F factors(int n){F f;while(n>1){int p=spf[n],e=0;do{n/=p;++e;}while(n%p==0);f.emplace_back(p,e);}return f;}
vector<int> orders(const F& fs){int w=0,g=0;for(auto [p,e]:fs){if(p==2||e>2||(e==2&&w))return {};if(e==2)w=p;else g=gcd(g,p-1);}if(w)return g==0||g%w==0?vector<int>{w}:vector<int>{};vector<int> l;if(g>1)for(auto [p,e]:factors(g))if(p>2)l.push_back(p);return l;}
U root(int p,int l){U key=U(p)*(B+1)+l;auto it=rootcache.find(key);if(it!=rootcache.end())return it->second;for(int a=2;a<p;++a){U g=power(a,(p-1)/l,p);if(g!=1){need(power(g,l,p)==1,"root");return rootcache[key]=g;}}throw runtime_error("root absent");}
vector<int> row(int p,int l,const F& fs){vector<int> a;for(auto [q,e]:fs){if(e==2){U v=power(p,l-1,U(q)*q);need(v>=1&&(v-1)%l==0,"wild");a.push_back((v-1)/l);}else{U v=power(p,(q-1)/l,q),g=root(q,l),z=1;int d=0;for(;z!=v&&d<l;d++)z=z*g%q;need(d<l,"log");a.push_back(d);}}return a;}
bool insert(vector<vector<int>>& b,vector<int> a,int l){int k=a.size();for(int j=0;j<k;j++)if(a[j]){if(b[j].empty()){U inv=power(a[j],l-2,l);for(int t=j;t<k;t++)a[t]=U(a[t])*inv%l;b[j]=a;return true;}int c=a[j];for(int t=j;t<k;t++)a[t]=(a[t]+l-U(c)*b[j][t]%l)%l;}return false;}
struct Stats{U f=0,pairs=0,failed=0,bases=0,labels=0,rows=0;map<int,U> byrank,bybasis;U minlower=~U(0);};
void test(int f,int l,const F& fs,int cap,int y,Stats& st){int k=fs.size();U c=f;vector<int> p;for(int a:primes)if(a<=y&&f%a)p.push_back(a);reverse(p.begin(),p.end());vector<vector<int>> cache(p.size());vector<bool> used(p.size(),false);int nb=0;while(c<=U(cap)){vector<vector<int>> basis(k);vector<int> sel;for(int i=0;i<int(p.size());i++)if(!used[i]){if(cache[i].empty()){int a=p[i];cache[i]=k==1?vector<int>{int(fs[0].second==2?power(a,l-1,f)!=1:power(a,(f-1)/l,f)!=1)}:row(a,l,fs);st.rows++;}if(insert(basis,cache[i],l)){sel.push_back(i);if(int(sel.size())==k)break;}}if(int(sel.size())<k)break;for(int i:sel)used[i]=true;c*=p[sel.back()];nb++;st.bases++;st.labels+=sel.size();}st.pairs++;st.byrank[k]++;st.bybasis[nb]++;if(c<=U(cap))st.failed++;else st.minlower=min(st.minlower,c);}
int sym(int D,int p){if(p==2){int r=rem(D,8);return r%2==0?0:r==1||r==7?1:-1;}return symbols[p][rem(D,p)];}
int cost(int D,int a,int cap,int y){for(int p:primes){if(p>y)break;if(sym(D,p)==-1){if(a>cap/p)return 0;a*=p;}}return a;}
bool fund(int D){int a=abs(D);return a>=3&&(a%2?squarefree[a]&&rem(D,4)==1:a%4==0&&squarefree[a/4]&&(rem(D/4,4)==2||rem(D/4,4)==3));}
int main(){sieve();for(auto [A,b,y,Y]:vector<array<int,4>>{{3,3,2,2},{4,5,3,3},{6,11,5,5},{12,19,7,7},{20,69,13,13},{70,713,29,29},{714,22901,71,71},{22902,B,97,167}}){Stats s;for(int f=3;f<=b;f+=2){auto fs=factors(f);auto ls=orders(fs);if(ls.empty())continue;s.f++;for(int l:ls)test(f,l,fs,b,Y,s);}U shape=0,bad=0;for(int a=3;a<=b;a++)for(int sign:{-1,1}){int D=sign*a,c=cost(D,a,b,y);if(c&&b/c*c>=A){shape++;if(fund(D))bad++;}}
 cout<<A<<" "<<b<<" "<<y<<" "<<Y<<" conductors="<<s.f<<" pairs="<<s.pairs<<" failed="<<s.failed<<" bases="<<s.bases<<" labels="<<s.labels<<" rows="<<s.rows<<" minlower="<<(s.pairs?s.minlower:0)<<" shape="<<shape<<" survivors="<<bad<<" ranks=";for(auto [k,v]:s.byrank)cout<<k<<":"<<v<<",";cout<<" basecounts=";for(auto [k,v]:s.bybasis)cout<<k<<":"<<v<<",";cout<<endl;need(!s.failed&&!bad,"band failure");}
 U count=0;for(int a=3;a<=B;a++)for(int s:{-1,1}){int D=s*a,c=cost(D,a,B,89);if(c&&B/c*c>=22902&&fund(D)){cout<<"positive_control "<<D<<" "<<c<<endl;count++;}}need(count==1,"control count");}
