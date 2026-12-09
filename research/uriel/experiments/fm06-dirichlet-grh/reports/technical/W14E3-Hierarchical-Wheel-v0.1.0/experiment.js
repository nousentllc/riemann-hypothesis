"use strict";
function hierarchicalAudit(){
  const B=10000000,A=22902,pr=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97],prefix=pr.slice(0,8);
  const need=(v,m)=>{if(!v)throw Error(m)}, mod=(x,n)=>((x%n)+n)%n;
  function power(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r}
  const tab=new Map(),euler=new Map();
  for(let p of pr.filter(p=>p>2)){let s=new Int8Array(p).fill(-1);s[0]=0;for(let j=1;j<p;j++)s[j*j%p]=1;let t=new Int8Array(p);for(let j=1;j<p;j++){let e=power(j,(p-1)/2,p);need(e===1||e===p-1,"Euler");t[j]=e===1?1:-1}need(s.every((v,j)=>v===t[j]),"sign table");tab.set(p,s);euler.set(p,t)}
  function sign(s,a,p,t){if(p===2){let r=mod(s*a,8);return r%2===0?0:r===1||r===7?1:-1}return t.get(p)[mod(s*a,p)]}
  let sq=new Uint8Array(B+1).fill(1);sq[0]=0;
  for(let p=2;p*p<=B;p++){let prime=true;for(let d=2;d*d<=p;d++)if(p%d===0){prime=false;break}if(prime)for(let n=p*p;n<=B;n+=p*p)sq[n]=0}
  function fund(s,a){if(a<3)return false;return a%2?!!sq[a]&&mod(s*a,4)===1:a%4===0&&!!sq[a/4]&&[2,3].includes(mod(s*a/4,4))}
  function first(r,M){return r>=3?r:r+M}
  function count(r,M,K){let lo=first(r,M),hi=Math.floor(B/K);return hi<lo?0:Math.floor((hi-lo)/M)+1}
  function tail(s,a,K,start,y,t){let c=a*K;if(c>B)return 0;for(let p of pr){if(p<=start)continue;if(p>y)break;if(sign(s,a,p,t)===-1){c*=p;if(c>B)return 0}}return c}
  const stages=prefix.map(p=>({p,modulus:0,branchTests:0,pruned:0,activeResidues:0,magnitudeVisits:0}));let tree89=[],tree97=[],direct89=[],direct97=[],leafFund=0,flatEligible=0,compared=0;
  for(let s of [-1,1]){
    let M=1,states=[[0,1]], leaf=new Uint8Array(B+1);
    for(let i=0;i<prefix.length;i++){
      let p=prefix[i],q=p===2?8:p,N=M*q,next=[],z=stages[i];z.modulus=N;
      for(let [r,K] of states){
        for(let j=0;j<q;j++){
          let r2=r+M*j;z.branchTests++;
          let K2=K*(sign(s,r2,p,tab)===-1?p:1),c=count(r2,N,K2);
          if(!c){z.pruned++;continue}
          z.activeResidues++;z.magnitudeVisits+=c;
          if(i===prefix.length-1){
            need(c===1&&r2>=3&&r2<=B&&leaf[r2]===0,"leaf uniqueness");
            leaf[r2]=1;
            if(fund(s,r2)){leafFund++;for(let y of [89,97]){let C=tail(s,r2,K2,19,y,tab);if(C&&Math.floor(B/C)*C>=A)(y===89?tree89:tree97).push([s*r2,C])}}
          }else next.push([r2,K2])
        }
      }
      M=N;states=next;
    }
    // Completely separate flat prefix membership using Euler tables.
    for(let a=3;a<=B;a++){
      let c=tail(s,a,1,1,19,euler),ok=c!==0;compared++;need(ok===!!leaf[a],`missing/extraneous leaf ${s*a}`);
      if(ok){flatEligible++;if(fund(s,a)){let K=c/a;need(Number.isInteger(K),"prefix integer");for(let y of [89,97]){let C=tail(s,a,K,19,y,euler);if(C&&Math.floor(B/C)*C>=A)(y===89?direct89:direct97).push([s*a,C])}}}
    }
  }
  const order=a=>a.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
  need(JSON.stringify(order(tree89))===JSON.stringify(order(direct89)),"positive mismatch");
  need(JSON.stringify(order(tree97))===JSON.stringify(order(direct97)),"negative mismatch");
  need(JSON.stringify(tree89)===JSON.stringify([[-5053620,5053620]])&&tree97.length===0,"control");
  need(stages.at(-1).activeResidues===flatEligible,"leaf count");
  need(stages.every((x,i)=>i===0||x.magnitudeVisits<=stages[i-1].magnitudeVisits),"monotonic count");
  let broken=tree89.slice(1);need(JSON.stringify(broken)!==JSON.stringify(direct89),"omission control");
  return {status:"PASS",domain:[3,B],interval:[A,B],prefix,stage:stages,comparedSignedMagnitudes:compared,leafFundamental:leafFund,flatEligible,cutoff89:tree89,cutoff97:tree97,omissionRejected:true,scope:"exact finite prefix membership; tree square-table signs vs flat Euler-table signs; shared prime-square sieve; not formal proof"};
}
console.log(JSON.stringify(hierarchicalAudit(),null,2));
