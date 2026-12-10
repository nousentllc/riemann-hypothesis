// Independent C++17 arithmetic stress test: closure index vs coordinate rank and witnesses.
// Not the historical Lean checker or its serialized input. No timing extrapolation.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std; using I=int64_t;
int mod(I a,int p){a%=p;return a<0?a+p:a;}
int powm(int a,int k,int p){I r=1;while(k){if(k&1)r=r*a%p;a=I(a)*a%p;k>>=1;}return r;}
vector<int> primes(int n){vector<int>p;for(int k=2;k<=n;k++){bool b=1;for(int q:p){if(q*q>k)break;if(k%q==0){b=0;break;}}if(b)p.push_back(k);}return p;}
vector<pair<int,int>> factor(int n,const vector<int>&p){vector<pair<int,int>>f;for(int q:p){if(q*q>n)break;if(n%q==0){int e=0;do{e++;n/=q;}while(n%q==0);f.emplace_back(q,e);}}if(n>1)f.emplace_back(n,1);return f;}
using Mat=vector<vector<int>>;
struct Cert{bool full;vector<int>selected;Mat inverse;vector<int>w;};
Cert produce(Mat A,int r,int ell){Mat R=A;vector<int> piv;int k=0;for(int j=0;j<r;j++){int i=k;while(i<(int)R.size()&&!R[i][j])i++;if(i==(int)R.size())continue;swap(R[k],R[i]);int inv=powm(R[k][j],ell-2,ell);for(int c=0;c<r;c++)R[k][c]=mod(I(R[k][c])*inv,ell);for(int t=0;t<(int)R.size();t++)if(t!=k){int m=R[t][j];for(int c=0;c<r;c++)R[t][c]=mod(R[t][c]-I(m)*R[k][c],ell);}piv.push_back(j);k++;}
 if(k<r){int f=0;while(find(piv.begin(),piv.end(),f)!=piv.end())f++;vector<int>w(r);w[f]=1;for(int i=0;i<k;i++)w[piv[i]]=mod(-R[i][f],ell);return {false,{}, {},w};}
 // Select original rows greedily, keeping an echelon basis and their actual labels.
 Mat basis;vector<int>idx,bp;for(int i=0;i<(int)A.size()&&(int)idx.size()<r;i++){auto v=A[i];for(int j=0;j<(int)basis.size();j++){int c=bp[j],m=v[c];for(int h=0;h<r;h++)v[h]=mod(v[h]-I(m)*basis[j][h],ell);}int c=0;while(c<r&&!v[c])c++;if(c==r)continue;int z=powm(v[c],ell-2,ell);for(int h=0;h<r;h++)v[h]=mod(I(v[h])*z,ell);basis.push_back(v);bp.push_back(c);idx.push_back(i);}
 assert((int)idx.size()==r);Mat aug(r,vector<int>(2*r));for(int i=0;i<r;i++){for(int j=0;j<r;j++)aug[i][j]=A[idx[i]][j];aug[i][r+i]=1;}
 for(int j=0;j<r;j++){int i=j;while(i<r&&!aug[i][j])i++;assert(i<r);swap(aug[j],aug[i]);int z=powm(aug[j][j],ell-2,ell);for(int c=0;c<2*r;c++)aug[j][c]=mod(I(aug[j][c])*z,ell);for(int i=0;i<r;i++)if(i!=j){int m=aug[i][j];for(int c=0;c<2*r;c++)aug[i][c]=mod(aug[i][c]-I(m)*aug[j][c],ell);}}
 Mat B(r,vector<int>(r));for(int i=0;i<r;i++)for(int j=0;j<r;j++)B[i][j]=aug[i][r+j];return {true,idx,B,{}};
}
bool verify(const Mat&A,int r,int ell,const Cert&c){if(c.full){if((int)c.selected.size()!=r||(int)c.inverse.size()!=r)return false;auto ids=c.selected;sort(ids.begin(),ids.end());if(adjacent_find(ids.begin(),ids.end())!=ids.end())return false;for(int i:ids)if(i<0||i>=(int)A.size())return false;for(auto&row:c.inverse){if((int)row.size()!=r)return false;for(int v:row)if(v<0||v>=ell)return false;}for(int i=0;i<r;i++)for(int j=0;j<r;j++){I z=0;for(int h=0;h<r;h++)z=(z+I(A[c.selected[i]][h])*c.inverse[h][j])%ell;if(z!=(i==j))return false;}return true;}else{if((int)c.w.size()!=r||all_of(c.w.begin(),c.w.end(),[](int x){return x==0;}))return false;for(int v:c.w)if(v<0||v>=ell)return false;for(auto&row:A){I z=0;for(int h=0;h<r;h++)z=(z+I(row[h])*c.w[h])%ell;if(z)return false;}return true;}}
struct Group{int n;vector<int>h;vector<char>in;Group(int n):n(n),h{1},in(n){in[1]=1;}void add(int p){if(gcd(p,n)!=1||in[p%n])return;size_t sz=h.size();int v=p%n;while(!in[v]){for(size_t i=0;i<sz;i++){int u=I(v)*h[i]%n;assert(!in[u]);in[u]=1;h.push_back(u);}v=I(v)*p%n;}}};
int main(){auto P=primes(22901);map<pair<int,int>,pair<int,vector<int>>> cache;map<pair<int,int>,I> sums;I total=0,full=0,def=0,roots=0,rows=0,mut_inv=0,mut_def=0,band=0;int maxr=0;
 for(int n=3;n<=22901;n++){auto fac=factor(n,P);int phi=n;for(auto [p,e]:fac)phi=phi/p*(p-1);Group H(n);int yband=n<=3?2:n<=5?3:n<=11?5:n<=19?7:n<=69?13:n<=713?29:71;int last=0;for(int y:{13,139}){for(int p:P){if(p>y)break;if(p>last)H.add(p);}last=y;assert(phi%H.h.size()==0);int index=phi/H.h.size();if(n>20000)continue;for(auto [ell,e]:factor(phi,P)){if(ell==2)continue;vector<pair<int,int>>active;for(auto [p,a]:fac){if((p-1)%ell==0)active.emplace_back(p,0);if(p==ell&&a>=2)active.emplace_back(p,1);}int r=active.size();assert(r>0);maxr=max(maxr,r);Mat A;for(int q:P){if(q>y)break;if(n%q==0)continue;vector<int>v;for(auto [p,wild]:active){if(wild){int a=powm(q,p-1,p*p);assert(a%p==1);v.push_back((a-1)/p);}else{auto key=make_pair(p,ell);if(!cache.count(key)){int g=1;for(int a=2;a<p;a++){g=powm(a,(p-1)/ell,p);if(g!=1)break;}assert(g!=1&&powm(g,ell,p)==1);vector<int>table(p,-1);int x=1;for(int j=0;j<ell;j++){assert(table[x]==-1);table[x]=j;x=I(x)*g%p;}assert(x==1);cache.emplace(key,make_pair(g,move(table)));roots++;}auto& [g,t]=cache[key];int x=powm(q,(p-1)/ell,p),d=t[x];assert(d>=0&&powm(g,d,p)==x);v.push_back(d);}}A.push_back(v);}rows+=A.size();auto c=produce(A,r,ell);assert(verify(A,r,ell,c));bool want=index%ell!=0;assert(want==c.full);sums[{y,c.full}]++;total++;if(c.full){full++;if(!mut_inv){auto z=c;z.inverse[0][0]=(z.inverse[0][0]+1)%ell;assert(!verify(A,r,ell,z));mut_inv++;}}else{def++;if(!mut_def){auto z=c;fill(z.w.begin(),z.w.end(),0);assert(!verify(A,r,ell,z));mut_def++;}}}}
 Group Hband(n);for(int p:P){if(p>yband)break;Hband.add(p);}assert(Hband.h.size()==(size_t)phi);band++;
 }
 assert(total==82020&&sums[make_pair(13,0)]==117&&sums[make_pair(139,0)]==0&&band==22899);cout<<"{\n  \"domain\":[3,20000],\n  \"cutoffs\":[13,139],\n  \"pairs\":"<<total<<",\n  \"full\":"<<full<<",\n  \"deficient\":"<<def<<",\n  \"cutoff13_full\":"<<sums[{13,1}]<<",\n  \"cutoff13_deficient\":"<<sums[{13,0}]<<",\n  \"cutoff139_full\":"<<sums[{139,1}]<<",\n  \"cutoff139_deficient\":"<<sums[{139,0}]<<",\n  \"coordinate_rows\":"<<rows<<",\n  \"cached_tame_roots\":"<<roots<<",\n  \"max_rank_dimension\":"<<maxr<<",\n  \"rank_witness_mutations_rejected\":"<<mut_inv+mut_def<<",\n  \"direct_small_band_moduli\":"<<band<<",\n  \"disagreements\":0,\n  \"scope\":\"Independent executable classification and matrix witnesses; no Lean or historical certificate parser replay.\"\n}\n";
}
