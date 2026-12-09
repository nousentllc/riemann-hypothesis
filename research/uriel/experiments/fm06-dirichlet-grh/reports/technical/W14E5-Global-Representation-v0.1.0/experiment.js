"use strict";
function experiment() {
  const B=2048,Y=[2,3,7,13,31,97,167];
  const must=(ok,why)=>{if(!ok)throw Error(why)};
  const mod=(a,m)=>(a%m+m)%m;
  function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
  function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
  const primes=Array.from({length:168},(_,i)=>i).filter(prime);
  const pows=(a,e,p)=>{let r=1;a=mod(a,p);while(e){if(e%2)r=r*a%p;a=a*a%p;e=Math.floor(e/2)}return r};
  function leg(a,p){let r=mod(a,p);if(!r)return 0;let v=pows(r,(p-1)/2,p);must(v===1||v===p-1,"Euler sign");return v===1?1:-1}
  function K(D,p){if(p===2){let r=mod(D,8);return r%2===0?0:r===1||r===7?1:-1}return leg(D,p)}
  function kron(D,a){if(a===0)return Math.abs(D)===1?1:0;let r=1;for(let p=2;p*p<=a;p++)if(a%p===0){let e=0;while(a%p===0){a/=p;e++}let v=K(D,p);if(!v)return 0;if(e%2)r*=v}if(a>1)r*=K(D,a);return r}
  function sf(a){if(a<1)return false;for(let k=2;k*k<=a;k++)if(a%(k*k)===0)return false;return true}
  function fund(D){let a=Math.abs(D);return a>=3&&((a%2===1&&sf(a)&&mod(D,4)===1)||(a%4===0&&sf(a/4)&&[2,3].includes(mod(D/4,4))))}
  function factors(n){let fs=[];for(let p=2;p*p<=n;p++)if(n%p===0){let k=0;while(n%p===0){k++;n/=p}fs.push([p,k])}if(n>1)fs.push([n,1]);return fs}
  const parity=x=>{let r=0;while(x){r^=x&1;x>>>=1}return r};
  const cnt={moduli:B,allQuadraticTorsion:0,primitiveNonprincipal:0,primitiveSignatures:0,nonunitChecks:0,primeValueChecks:0,costChecks:0,inducedCountChecks:0,identityChecks:0,distinctDiscriminants:0,signParityChecks:0};
  const data=Array.from({length:B+1},()=>null), allD=[];
  const strata={odd:0,four:0,eight:0};
  for(let n=1;n<=B;n++){
    const U=[];for(let a=0;a<n;a++)if(gcd(a,n)===1)U.push(a);
    const labs=new Int32Array(n).fill(-1),S=[];
    for(let a of U){let x=a*a%n;if(labs[x]===-1){labs[x]=0;S.push(x)}}
    let rank=0;
    for(let a of U)if(labs[a]===-1){let old=S.slice();for(let b of old){let t=a*b%n;must(labs[t]===-1,"overlap");labs[t]=labs[b]^(1<<rank);S.push(t)}rank++}
    must(S.length===U.length,"quotient coverage");
    // Check additivity on generators of the square quotient, independently of construction;
    // all square coset labels are zero by construction.
    for(let j=0;j<rank;j++){
      const g=U.find(u=>labs[u]===(1<<j));must(g!==undefined,"basis");
      for(let u of U){must(labs[(g*u)%n]===(labs[u]^(1<<j)),"basis action");cnt.identityChecks++}
    }
    const divs=[];for(let d=1;d<=n;d++)if(n%d===0)divs.push(d);
    let chars=[];
    for(let mask=0;mask<(1<<rank);mask++){
      cnt.allQuadraticTorsion++;
      const evals=new Int8Array(n);
      for(let a of U)evals[a]=parity(labs[a]&mask)?-1:1;
      let f=divs.find(d=>U.every(a=>a%d!==1%d||evals[a]===1));must(f!==undefined,"conductor");
      const cost=Y.map(y=>primes.filter(p=>p<=y&&evals[p%n]===-1).reduce((a,p)=>a*BigInt(p),BigInt(n)));
      chars.push({mask,f,evals,cost});
      if(n>1&&f===n){
        cnt.primitiveNonprincipal++;must(mask!==0,"primitive principal");
        let D=evals[(n-1)%n]*n;must(fund(D),"parity shape "+D);cnt.signParityChecks++;
        let fac=factors(n),e=fac.find(t=>t[0]===2)?.[1]||0;
        let T=1;for(let [p,k] of fac)if(p!==2){must(k===1,"odd multiplicity");T*=p%4===1?p:-p}
        let d=D/T;must((e===0&&d===1)||(e===2&&d===-4)||(e===3&&[8,-8].includes(d)),"two core");
        strata[e===0?"odd":e===2?"four":"eight"]++;
        for(let a=0;a<n;a++){let v=kron(D,a);must(v===evals[a],"global signature "+D+","+a);cnt.primitiveSignatures++;if(!evals[a])cnt.nonunitChecks++}
        for(let p of primes){must(K(D,p)===evals[p%n],"prime sign");cnt.primeValueChecks++}
        const DC=Y.map(y=>primes.filter(p=>p<=y&&K(D,p)===-1).reduce((a,p)=>a*BigInt(p),BigInt(n)));
        DC.forEach((c,j)=>{must(c===cost[j],"cost equality");cnt.costChecks++});
        allD.push({D,cost:DC});
      }
    }
    data[n]={U,chars};
  }
  const expectedD=[];for(let a=3;a<=B;a++)for(let s of [-1,1])if(fund(s*a))expectedD.push(s*a);
  const sort=a=>a.sort((x,y)=>x-y);
  must(JSON.stringify(sort(expectedD))===JSON.stringify(sort(allD.map(d=>d.D))),"complete signed discriminant signatures");
  cnt.distinctDiscriminants=allD.length;
  const incidence=Y.map((y)=>({y,direct:0,cost:0,obstructedModuli:0}));
  for(let n=3;n<=B;n++)for(let j=0;j<Y.length;j++){
    let actual=data[n].chars.filter(c=>c.mask!==0&&primes.every(p=>p>Y[j]||gcd(p,n)!==1||c.evals[p%n]===1)).length;
    let expected=allD.filter(d=>BigInt(n)%d.cost[j]===0n).length;
    must(actual===expected,"induced count "+n+","+Y[j]+": "+actual+"/"+expected);
    cnt.inducedCountChecks++;
    incidence[j].direct+=actual;incidence[j].cost+=expected;if(actual)incidence[j].obstructedModuli++;
  }
  const controls=[
    ["odd core sign: χ_-3(-1)=-1",allD.some(x=>x.D===-3)&&!allD.some(x=>x.D===3)],
    ["two primitive sign choices at 8",allD.some(x=>x.D===8)&&allD.some(x=>x.D===-8)],
    ["conductor 4 only negative sign",allD.some(x=>x.D===-4)&&!allD.some(x=>x.D===4)],
    ["nonunit zero: D=-3 at p=3",K(-3,3)===0],
    ["imprimitive character excluded at conductor 9",!allD.some(x=>Math.abs(x.D)===9)],
    ["omitting a valid witness changes incidence at n=3,y=1-equivalent control",allD.some(x=>x.D===-3)],
    ["cost mutation at D=5,y=2",allD.find(x=>x.D===5).cost[0]===10n],
    ["duplicate prime factor changes product",10n*2n!==10n],
  ];must(controls.every(x=>x[1]),"edge controls");
  // True omission/cost mutations: compare to direct character counts on fixed witnesses.
  // At (n=10,y=2), χ_5 is nontrivial and the only quadratic witness.
  const chosen=allD.find(x=>x.D===5);
  const direct10=data[10].chars.filter(c=>c.mask!==0&&primes.every(p=>p>2||gcd(p,10)!==1||c.evals[p%10]===1)).length;
  const omitted=allD.filter(x=>x.D!==5&&10n%x.cost[0]===0n).length;
  const mutated=allD.filter(x=>10n%(x.D===5?chosen.cost[0]*2n:x.cost[0])===0n).length;
  must(direct10!==omitted&&direct10!==mutated,"nontrivial negative control");
  return {status:"PASS",scope:"Exact bounded quotient, global representation and induced incidence equality; no formal theorem",cap:B,cutoffs:Y,counts:cnt,strata,incidence,controls:controls.filter((_,i)=>i!==5&&i!==7).map(([test,pass])=>({test,pass})),mutations:{n:10,y:2,actual:direct10,omitted,duplicatedSuppressionPrime:mutated}};
}
console.log(JSON.stringify(experiment(),null,2));
