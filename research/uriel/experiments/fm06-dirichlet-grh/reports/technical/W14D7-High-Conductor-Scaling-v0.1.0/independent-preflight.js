"use strict";
function pilotInventory(specs){
 const t0=Date.now(), M=Math.max(...specs.map(x=>x.B)),sp=new Uint32Array(M+1);
 for(let n=2;n<=M;n++){if(!sp[n]){sp[n]=n;if(n*n<=M)for(let j=n*n;j<=M;j+=n)if(!sp[j])sp[j]=n}}
 const factor=n=>{let a=[];while(n>1){let p=sp[n],e=0;while(n%p===0){n/=p;e++}a.push([p,e])}return a};
 const gcd=(a,b)=>{while(b){let c=a%b;a=b;b=c}return a};
 const mod=(a,m)=>((a%m)+m)%m;
 function mul(a,b,m){const x=a*b;if(!Number.isSafeInteger(x))throw Error("unsafe product");return mod(x,m)}
 function exp(a,e,m){let z=1;a=mod(a,m);if(!Number.isSafeInteger(e)||e<0)throw Error("exponent");while(e){if(e%2)z=mul(z,a,m);a=mul(a,a,m);e=Math.floor(e/2)}return z}
 function rank(rows,l,d){let a=rows.map(r=>r.slice()),i=0;for(let j=0;j<d&&i<a.length;j++){let q=i;while(q<a.length&&a[q][j]===0)q++;if(q===a.length)continue;[a[i],a[q]]=[a[q],a[i]];let z=exp(a[i][j],l-2,l);for(let k=j;k<d;k++)a[i][k]=mul(a[i][k],z,l);for(let q=i+1;q<a.length;q++){let z=a[q][j];for(let k=j;k<d;k++)a[q][k]=mod(a[q][k]-mul(z,a[i][k],l),l)}i++;}return i}
 const cache=new Map();
 function roots(p,l){let key=p+":"+l;if(cache.has(key))return cache.get(key);for(let a=2;a<p;a++){let z=exp(a,(p-1)/l,p);if(z!==1){if(exp(z,l,p)!==1)throw Error("order");cache.set(key,z);return z}}throw Error("no root")}
 const results=[];
 for(const {B,y,k,groups,width} of specs){
  let start=Date.now(),lo=3+Math.floor((B-2)*k/groups),hi=2+Math.floor((B-2)*(k+1)/groups),P=[];for(let p=y;p>=2;p--)if(sp[p]===p)P.push(p);
  let stat={B,y,k,groups,width,lo,hi,slots:hi-lo+1,leaves:Math.ceil((hi-lo+1)/width),pairs:0,distinctConductors:0,bases:0,labels:0,minLower:null,rankHistogram:{},basisHistogram:{},failures:[]};
  for(let f=lo;f<=hi;f++){
   let fs=factor(f);if(fs.reduce((a,[p,e])=>a*p**e,1)!==f)throw Error("factor");if(fs.some(([p,e])=>p===2||e>2)||fs.filter(([p,e])=>e===2).length>1)continue;
   let sq=fs.find(([p,e])=>e===2),g=fs.filter(([p,e])=>e===1).reduce((a,[p])=>gcd(a,p-1),0);
   let orders=sq?(g===0||g%sq[0]===0?[sq[0]]:[]):g>1?factor(g).map(x=>x[0]).filter(l=>l>2):[];
   if(orders.length)stat.distinctConductors++;
   for(let l of orders){
    stat.pairs++;let d=fs.length,used=new Set(),budget=f,blocks=0,rowcache=new Map();
    stat.rankHistogram[d]=(stat.rankHistogram[d]||0)+1;
    function row(a){if(rowcache.has(a))return rowcache.get(a);let v=fs.map(([p,e])=>{if(e===2){let x=exp(a,l-1,p*p);if((x-1)%p!==0)throw Error("wild");return (x-1)/p}let x=exp(a,(p-1)/l,p);if(d===1)return +(x!==1);let h=roots(p,l),z=1,j=0;while(z!==x&&j<l){z=mul(z,h,p);j++}if(j===l)throw Error("log");return j});rowcache.set(a,v);return v}
    while(budget<=B){let rows=[],labels=[];for(let a of P)if(f%a!==0&&!used.has(a)){let v=row(a);if(rank([...rows,v],l,d)>rows.length){rows.push(v);labels.push(a);if(rows.length===d)break}}if(rows.length!==d){stat.failures.push({f,l,budget,blocks,rank:rows.length});break}if(rank(rows,l,d)!==d)throw Error("rank");for(let a of labels){if(used.has(a)||f%a===0||sp[a]!==a)throw Error("label");used.add(a)}budget*=Math.min(...labels);if(!Number.isSafeInteger(budget))throw Error("budget");blocks++;stat.bases++;stat.labels+=d}
    if(budget>B){stat.minLower=stat.minLower===null?budget:Math.min(stat.minLower,budget);stat.basisHistogram[blocks]=(stat.basisHistogram[blocks]||0)+1}
   }
  }stat.elapsed_ms=Date.now()-start;results.push(stat);
 }
 return {schema:"fm06-independent-numerical-pilot-v1",method:"Independent exact integer sieve, modular exponentiation, direct rank recomputation, disjoint greedy labels; no kernel proof or producer equivalence implied.",results,elapsed_ms:Date.now()-t0}
}
const specs = [
  {
    "B": 20000,
    "y": 167,
    "k": 0,
    "groups": 1,
    "width": 64
  },
  {
    "B": 1000000,
    "y": 167,
    "k": 0,
    "groups": 100,
    "width": 64
  },
  {
    "B": 1000000,
    "y": 167,
    "k": 49,
    "groups": 100,
    "width": 64
  },
  {
    "B": 1000000,
    "y": 167,
    "k": 99,
    "groups": 100,
    "width": 64
  },
  {
    "B": 10000000,
    "y": 167,
    "k": 0,
    "groups": 1000,
    "width": 64
  },
  {
    "B": 10000000,
    "y": 167,
    "k": 499,
    "groups": 1000,
    "width": 64
  },
  {
    "B": 10000000,
    "y": 167,
    "k": 999,
    "groups": 1000,
    "width": 64
  }
];
console.log(JSON.stringify(pilotInventory(specs),null,2));
