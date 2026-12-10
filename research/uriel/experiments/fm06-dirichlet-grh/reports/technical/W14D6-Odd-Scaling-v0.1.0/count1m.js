"use strict";
function inventory(B,G){
 const spf=new Uint32Array(B+1);
 for(let p=2;p<=B;p++)if(!spf[p]){spf[p]=p;if(p*p<=B)for(let j=p*p;j<=B;j+=p)if(!spf[j])spf[j]=p}
 function factor(n){let a=[];while(n>1){let p=spf[n],e=0;while(n%p===0){n/=p;e++}a.push([p,e])}return a}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 let rank={},pairs=0,distinct=0,gs=[];
 for(let k=0;k<G;k++){let g={k,lo:3+Math.floor((B-2)*k/G),hi:2+Math.floor((B-2)*(k+1)/G),pairs:0,distinct:0,largestPrimeFactor:0};for(let f=g.lo;f<=g.hi;f++){
   if(f%2===0)continue;let fs=factor(f),sq=fs.filter(t=>t[1]===2);if(fs.some(t=>t[1]>2)||sq.length>1)continue;
   let ls=sq.length?(fs.every(([p,e])=>e===2||(p-1)%sq[0][0]===0)?[sq[0][0]]:[]):factor(fs.reduce((a,[p])=>gcd(a,p-1),0)).map(t=>t[0]).filter(p=>p>2);
   if(ls.length){g.distinct++;g.pairs+=ls.length;g.largestPrimeFactor=Math.max(g.largestPrimeFactor,fs.at(-1)[0]);rank[fs.length]=(rank[fs.length]||0)+ls.length}
 }pairs+=g.pairs;distinct+=g.distinct;gs.push(g)}
 return {B,G,slots:B-2,pairs,distinct,rank,groups:gs};
}
console.log(JSON.stringify(inventory(1000000,100),null,2));
