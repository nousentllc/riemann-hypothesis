// bh_sweep.cpp -- least prime generating bound G(n) for (Z/nZ)^*, n <= N.
//
// G(n) = least prime x such that the primes p <= x with p not dividing n
// generate (Z/nZ)^*.  (Bach--Huelsbergen 1993, Table 1 convention: G(3)=2.)
//
// Method: a subset S of a finite abelian group A generates A iff, for every
// prime l dividing |A|, the image of S spans the F_l-vector space A/A^l
// (Frattini/Burnside basis theorem for abelian groups).  For
// A = (Z/nZ)^* = prod over p^k || n of (Z/p^kZ)^*, the space A/A^l has one
// coordinate for every cyclic factor of order divisible by l:
//   * odd p^k, l | p-1 : discrete log of a^((p-1)/l) mod p in mu_l,
//   * odd p^k, k >= 2, l = p : ((a^(p-1) mod p^2) - 1)/p mod p,
//   * 2^2 : [a = 3 mod 4];  2^k, k >= 3 : [a = 3 mod 4] and [a = 3,5 mod 8].
// Primes are added in increasing order and an echelon basis over F_l is
// maintained for each l; G(n) is the first prime at which every l-rank is full.
//
// Usage: bh_sweep N  > output.   Prints records and summary lines;
// writes the raw little-endian uint16 array G[0..N] to g_values.bin.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <algorithm>
using namespace std;
typedef uint64_t u64; typedef unsigned __int128 u128;

static u64 pw(u64 b, u64 e, u64 m){ u64 r=1%m; b%=m; while(e){ if(e&1) r=(u128)r*b%m; b=(u128)b*b%m; e>>=1;} return r; }
static vector<uint32_t> spf;
static vector<pair<u64,int>> factor(u64 n){ vector<pair<u64,int>> f; while(n>1){ u64 p=spf[n]; int k=0; while(n%p==0){n/=p;k++;} f.push_back({p,k}); } return f; }
static map<u64,u64> proot_cache;
static u64 proot(u64 p){ // least primitive root mod odd prime p
  auto it=proot_cache.find(p); if(it!=proot_cache.end()) return it->second;
  auto f=factor(p-1);
  for(u64 g=2;;g++){ bool ok=true; for(auto&pr:f) if(pw(g,(p-1)/pr.first,p)==1){ok=false;break;} if(ok){proot_cache[p]=g; return g;} }
}
static u64 invmod(u64 a, u64 l){ return pw(a, l-2, l); } // l prime

struct Coord { int kind; u64 p; int k; }; // kind 0: odd p, l|p-1 ; 1: odd p^k, l=p ; 2: 2-adic sign ; 3: 2-adic 5-power parity
struct LSpace { u64 l; vector<Coord> coords; vector<vector<u64>> basis; vector<int> piv; };

int main(int argc, char** argv){
  u64 N = argc>1 ? strtoull(argv[1],0,10) : 10000000ULL;
  spf.assign(N+2,0);
  for(u64 i=2;i<=N+1;i++) if(!spf[i]) for(u64 j=i;j<=N+1;j+=i) if(!spf[j]) spf[j]=i;
  vector<u64> P; for(u64 q=2;q<5000;q++){ bool pr=true; for(u64 d=2;d*d<=q;d++) if(q%d==0){pr=false;break;} if(pr) P.push_back(q);}
  vector<uint16_t> G(N+1,0);
  u64 best=0;
  printf("# n G(n)  (strict records, n>=3)\n");
  for(u64 n=3;n<=N;n++){
    auto f=factor(n);
    map<u64,LSpace> sp; // l -> space
    auto add=[&](u64 l, Coord c){ auto &s=sp[l]; s.l=l; s.coords.push_back(c); };
    for(auto&pk:f){ u64 p=pk.first; int k=pk.second;
      if(p==2){ if(k==2) add(2,{2,2,k}); else if(k>=3){ add(2,{2,2,k}); add(2,{3,2,k}); } }
      else { auto fp=factor(p-1); for(auto&lq:fp) add(lq.first,{0,p,k}); if(k>=2) add(p,{1,p,k}); }
    }
    if(sp.empty()){ G[n]=1; continue; }
    int full=0, need=sp.size();
    u64 g=0;
    for(u64 q:P){
      if(n%q==0) continue;
      for(auto &kv:sp){ LSpace &s=kv.second; int r=s.coords.size(); if((int)s.basis.size()==r) continue;
        u64 l=s.l; vector<u64> v(r,0);
        for(int i=0;i<r;i++){ Coord&c=s.coords[i];
          if(c.kind==0){ u64 y=pw(q,(c.p-1)/l,c.p); if(y==1) v[i]=0; else if(r==1) v[i]=1; else {
              u64 z=pw(proot(c.p),(c.p-1)/l,c.p); u64 t=1; u64 e=0; while(t!=y){ t=(u128)t*z%c.p; e++; if(e>l){fprintf(stderr,"dlog fail\n");exit(1);} } v[i]=e%l; } }
          else if(c.kind==1){ u64 m=c.p*c.p; u64 y=pw(q,c.p-1,m); v[i]=((y+m-1)%m)/c.p % c.p; }
          else if(c.kind==2){ v[i]=(q%4==3); }
          else { u64 r8=q%8; v[i]=(r8==3||r8==5); }
        }
        // reduce against basis
        for(size_t b=0;b<s.basis.size();b++){ int pc=s.piv[b]; if(v[pc]){ u64 f2=v[pc]; for(int j=0;j<r;j++) v[j]=(v[j]+ (l- f2)%l * s.basis[b][j])%l; } }
        int pc=-1; for(int j=0;j<r;j++) if(v[j]){pc=j;break;}
        if(pc>=0){ u64 iv=invmod(v[pc],l); for(int j=0;j<r;j++) v[j]=(u128)v[j]*iv%l;
          for(size_t b=0;b<s.basis.size();b++){ u64 f2=s.basis[b][pc]; if(f2) for(int j=0;j<r;j++) s.basis[b][j]=(s.basis[b][j]+(l-f2)%l*v[j])%l; }
          s.basis.push_back(v); s.piv.push_back(pc); if((int)s.basis.size()==r) full++; }
      }
      if(full==need){ g=q; break; }
    }
    if(!g){ fprintf(stderr,"prime list exhausted at n=%llu\n",(unsigned long long)n); return 1; }
    G[n]=(uint16_t)g;
    if(g>best){ best=g; printf("%llu %llu\n",(unsigned long long)n,(unsigned long long)g); fflush(stdout); }
  }
  FILE* fo=fopen("g_values.bin","wb"); fwrite(G.data(),2,G.size(),fo); fclose(fo);
  u64 mx=0; for(u64 n=3;n<=N;n++) mx=max<u64>(mx,G[n]);
  printf("# N=%llu max G=%llu\n",(unsigned long long)N,(unsigned long long)mx);
  return 0;
}
