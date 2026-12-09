// W09 finite upper coverage: independent exact primitive-cost candidate sweep.
// No external libraries; all products fit uint64_t at B=10^7.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using F=vector<pair<int,int>>;
constexpr int B=10000000,Y=167;
vector<int> spf(B+1), small;
vector<unsigned char> sf(B+1);
vector<vector<unsigned char>> qr;
void need(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
int rem(int x,int p){int r=x%p;return r<0?r+p:r;}
U powm(U x,U e,U m){U z=1;for(;e;e>>=1,x=x*x%m)if(e&1)z=z*x%m;return z;}
void sieve(){
 for(int i=2;i<=B;i++)if(!spf[i]){
   spf[i]=i;if(i<=Y)small.push_back(i);
   if(U(i)*i<=B)for(U j=U(i)*i;j<=B;j+=i)if(!spf[j])spf[j]=i;
 }
 sf[1]=1;for(int n=2;n<=B;n++){int p=spf[n],q=n/p;sf[n]=sf[q]&&q%p!=0;}
 qr.resize(Y+1);for(int p:small)if(p!=2){qr[p].resize(p);for(int a=1;a<p;a++)qr[p][a*a%p]=1;}
}
F factor(int n){F out;while(n>1){int p=spf[n],e=0;do{n/=p;e++;}while(n%p==0);out.emplace_back(p,e);}return out;}
int phi(int n,const F& f){for(auto [p,e]:f)n-=n/p;return n;}
vector<int> oddOrders(int x){vector<int> a;for(auto [p,e]:factor(x))if(p>2)a.push_back(p);return a;}
vector<int> candidates(const F& f){
 int sq=0;for(auto [p,e]:f){if(e>2||(p==2&&e>1))return {};if(e==2){if(sq)return {};sq=p;}}
 if(sq)return {sq};
 vector<int> a;for(auto [p,e]:f)for(int l:oddOrders(p-1))a.push_back(l);
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());return a;
}
struct Coord{int p;bool wild;U root;};
bool full(int n,int ell,int y,const F& f){
 vector<Coord> cs;for(auto [p,e]:f){
   if((p-1)%ell==0)cs.push_back({p,false,0});
   if(p==ell&&e>=2)cs.push_back({p,true,0});
 }
 int k=cs.size();if(!k)return true;
 if(k==1){
   auto c=cs[0];for(int p:small){if(p>y)break;if(n%p==0)continue;
     U v=c.wild?powm(p,ell-1,U(ell)*ell):powm(p,(c.p-1)/ell,c.p);
     if(v!=1)return true;
   }return false;
 }
 for(auto& c:cs)if(!c.wild){
   for(int a=2;a<c.p;a++){U r=powm(a,(c.p-1)/ell,c.p);if(r!=1){c.root=r;break;}}
   need(c.root!=0,"tame root");
 }
 vector<vector<int>> basis(k);int rank=0;
 for(int p:small){
   if(p>y)break;if(n%p==0)continue;
   vector<int> row(k);
   for(int j=0;j<k;j++){
     auto c=cs[j];
     if(c.wild){
       U v=powm(p,ell-1,U(ell)*ell);
       need(v>=1&&(v-1)%ell==0,"wild coordinate");
       row[j]=(v-1)/ell;
     }else{
       U v=powm(p,(c.p-1)/ell,c.p),z=1;int d=0;
       while(z!=v&&d<ell){z=z*c.root%c.p;d++;}
       need(d<ell,"discrete log");row[j]=d;
     }
   }
   for(int j=0;j<k;j++)if(row[j]){
     if(basis[j].empty()){
       U inv=powm(row[j],ell-2,ell);for(int i=j;i<k;i++)row[i]=U(row[i])*inv%ell;
       basis[j]=row;if(++rank==k)return true;break;
     }
     int v=row[j];for(int i=j;i<k;i++)row[i]=(row[i]+ell-U(v)*basis[j][i]%ell)%ell;
   }
 }
 return false;
}
bool direct(int n,int ell,int y){
 vector<int> h;vector<unsigned char> seen(n);
 for(int u=1;u<n;u++)if(gcd(u,n)==1){int v=powm(u,ell,n);if(!seen[v]){seen[v]=1;h.push_back(v);}}
 for(int p:small){if(p>y)break;if(n%p==0)continue;int old=h.size(),z=p%n;while(!seen[z]){
   for(int j=0;j<old;j++){int t=U(h[j])*z%n;need(!seen[t],"coset overlap");seen[t]=1;h.push_back(t);}z=U(z)*p%n;
 }}
 return int(h.size())==phi(n,factor(n));
}
int chi(int D,int p){if(p==2){if(D%2==0)return 0;int r=rem(D,8);return r==1||r==7?1:-1;}int r=rem(D,p);return r==0?0:qr[p][r]?1:-1;}
bool fundamental(int D){int a=abs(D);return D!=0&&D!=1&&((rem(D,4)==1&&sf[a])||(a%4==0&&(rem(D/4,4)==2||rem(D/4,4)==3)&&sf[a/4]));}
int cost(int D,int y,int cap){int c=abs(D);for(int p:small){if(p>y)break;if(chi(D,p)==-1){if(c>cap/p)return cap+1;c*=p;}}return c;}
vector<pair<int,int>> quadratic(int cap,int y,bool wheel,U& visited,U& fundamentals){
 vector<pair<int,int>> out;visited=fundamentals=0;
 auto examine=[&](int D){visited++;if(!fundamental(D))return;fundamentals++;int c=cost(D,y,cap);if(c<=cap)out.emplace_back(D,c);};
 if(!wheel){for(int a=1;a<=cap;a++)for(int s:{1,-1})examine(s*a);}
 else {constexpr int W=240240;for(int s:{1,-1})for(int r=0;r<W;r++){
   int K=1;for(int p:small){if(p>13||p>y)break;if(chi(s*r,p)==-1)K*=p;}
   for(int a=r?r:W;a<=cap/K;a+=W)examine(s*a);
 }}
 sort(out.begin(),out.end());return out;
}
int main(){
 sieve();U rankControls=0,routeControls=0;
 for(int y:{2,7,13,31}){
   vector<vector<int>> deficient(513);
   for(int m=3;m<=512;m++){
     F f=factor(m);auto orders=oddOrders(phi(m,f));
     for(int l:orders){bool v=full(m,l,y,f);need(v==direct(m,l,y),"rank vs direct");rankControls++;if(!v)deficient[m].push_back(l);}
   }
   for(int n=3;n<=512;n++)for(int l:oddOrders(phi(n,factor(n)))){
     bool bad=find(deficient[n].begin(),deficient[n].end(),l)!=deficient[n].end(),pred=false;
     for(int m=3;m<=n;m++)if(n%m==0){
       auto c=candidates(factor(m));if(find(c.begin(),c.end(),l)!=c.end()&&find(deficient[m].begin(),deficient[m].end(),l)!=deficient[m].end())pred=true;
     }need(bad==pred,"cost route vs full direct");routeControls++;
   }
 }
 need(!full(31,3,2,factor(31)),"known deficient pair");
 U v1=0,v2=0,f1=0,f2=0;auto q1=quadratic(100000,13,false,v1,f1),q2=quadratic(100000,13,true,v2,f2);
 need(q1==q2&&q1.size()==5235,"quadratic control census");
 cout<<"CONTROL_PASS rank="<<rankControls<<" route="<<routeControls<<" quadratic="<<q1.size()<<endl;
 U pairs=0,moduli=0,pruned=0,def=0;
 for(int n=3;n<=B;n++){
   F f=factor(n);auto cs=candidates(f);if(cs.empty())pruned++;else moduli++;
   for(int l:cs){pairs++;if(!full(n,l,Y,f)){def++;if(def<=20)cout<<"ODD_DEFICIT "<<n<<" "<<l<<endl;}}
   if(n%1000000==0)cout<<"ODD_PROGRESS n="<<n<<" pairs="<<pairs<<" deficits="<<def<<endl;
 }
 U bd=0,wd=0,bf=0,wf=0;auto brute=quadratic(B,Y,false,bd,bf),wheel=quadratic(B,Y,true,wd,wf);
 need(brute==wheel,"full quadratic wheel/brute discrepancy");
 for(auto [D,c]:wheel)cout<<"QUADRATIC_DEFICIT "<<D<<" "<<c<<endl;
 cout<<"FINAL cap="<<B<<" cutoff="<<Y<<" odd_candidate_moduli="<<moduli<<" no_candidate_moduli="<<pruned<<" odd_pairs="<<pairs<<" odd_deficits="<<def<<" brute_visited="<<bd<<" brute_fundamental="<<bf<<" wheel_visited="<<wd<<" wheel_fundamental="<<wf<<" quadratic_survivors="<<wheel.size()<<endl;
 if(def||!wheel.empty()){cout<<"INCOMPLETE_OR_COUNTEREXAMPLE"<<endl;return 2;}
 cout<<"PASS exact bounded integer route only; no Lean full coverage claim"<<endl;
}
