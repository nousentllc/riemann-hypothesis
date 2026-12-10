"use strict";
function independentCount(B){
  const spf=new Uint32Array(B+1);
  for(let p=2;p<=B;p++)if(!spf[p]){spf[p]=p;if(p*p<=B)for(let j=p*p;j<=B;j+=p)if(!spf[j])spf[j]=p}
  function factor(n){let a=[];while(n>1){let p=spf[n],e=0;while(n%p===0){n/=p;e++}a.push([p,e])}return a}
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  let count=0,distinct=0,rank={},groups=Array.from({length:20},(_,k)=>({k,lo:3+Math.floor((B-2)*k/20),hi:2+Math.floor((B-2)*(k+1)/20),pairs:0,distinct:0}));
  for(let g of groups)for(let n=g.lo;n<=g.hi;n++){
    if(n%2===0)continue;
    let fs=factor(n),sq=fs.filter(t=>t[1]===2);if(fs.some(t=>t[1]>2)||sq.length>1)continue;
    let orders;
    if(sq.length)orders=fs.every(([p,e])=>e===2||(p-1)%sq[0][0]===0)?[sq[0][0]]:[];
    else orders=factor(fs.reduce((a,[p])=>gcd(a,p-1),0)).map(t=>t[0]).filter(p=>p>2);
    if(orders.length){g.distinct++;distinct++;g.pairs+=orders.length;count+=orders.length;rank[fs.length]=(rank[fs.length]||0)+orders.length}
  }
  return {B,slots:B-2,pairs:count,distinct,rank,groups};
}
console.log(JSON.stringify(independentCount(100000),null,2));
