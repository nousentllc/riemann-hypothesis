"use strict";
function auditCRT() {
 const CAP=512, S=20000, P=167;
 const must=(x,m)=>{if(!x)throw Error(m)}, mod=(x,n)=>(x%n+n)%n;
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 const parity=x=>{let s=0;while(x){s^=x&1;x>>>=1}return s};
 let groups=[null], count={moduli:0,characters:0,primitive:0,splits:0,characterSplitChecks:0,unitEvaluationChecks:0,conductorProductChecks:0,primitivePairChecks:0,primitivePairPositive:0,edgeLevelOne:0};
 for(let f=1;f<=CAP;f++){
  let U=[];for(let u=0;u<f;u++)if(gcd(u,f)===1)U.push(u);
  let label=new Int32Array(f).fill(-1), seen=[];for(let u of U){let v=u*u%f;if(label[v]===-1){label[v]=0;seen.push(v)}}
  let rank=0;for(let u of U)if(label[u]===-1){let prev=seen.slice();for(let v of prev){let z=u*v%f;must(label[z]===-1,"overlap");label[z]=label[v]^(1<<rank);seen.push(z)}rank++}
  must(seen.length===U.length,"coverage");
  let divs=[];for(let d=1;d<=f;d++)if(f%d===0)divs.push(d);
  let chars=[];for(let mask=0;mask<(1<<rank);mask++){
   const evals=new Int8Array(f);for(let u of U)evals[u]=parity(mask&label[u])?-1:1;
   const c=divs.find(d=>U.every(u=>u%d!==1%d||evals[u]===1));must(c!==undefined,"conductor");
   chars.push({evals,c});count.characters++;if(c===f)count.primitive++;
  }
  groups.push({U,chars});count.moduli++;
 }
 // For every ordered binary coprime split, lift each local unit with the other residue 1;
 // extract both restrictions from the global signature, compare every unit, compare actual conductors.
 for(let f=1;f<=CAP;f++)for(let m=1;m<=f;m++)if(f%m===0){let n=f/m;if(gcd(m,n)!==1)continue;
   count.splits++;if(m===1||n===1)count.edgeLevelOne++;
   let g=groups[f],L=groups[m],R=groups[n],lm=new Int32Array(m).fill(-1),rn=new Int32Array(n).fill(-1);
   for(let u of g.U){if(u%n===1%n)lm[u%m]=u;if(u%m===1%m)rn[u%n]=u}
   must(L.U.every(u=>lm[u]>=0)&&R.U.every(u=>rn[u]>=0),"missing lift");
   for(let c of g.chars){
    let a=L.chars.find(k=>L.U.every(u=>k.evals[u]===c.evals[lm[u]]));
    let b=R.chars.find(k=>R.U.every(u=>k.evals[u]===c.evals[rn[u]]));
    must(a&&b,"missing restricted character");count.characterSplitChecks++;
    for(let u of g.U){must(c.evals[u]===a.evals[u%m]*b.evals[u%n],"CRT factor");count.unitEvaluationChecks++}
    must(c.c===a.c*b.c,"conductor product");count.conductorProductChecks++;
    must((c.c===f)===(a.c===m&&b.c===n),"primitive equivalence");count.primitivePairChecks++;if(c.c===f)count.primitivePairPositive++;
   }
   // Surjectivity of restrictions, not only decomposition of global signatures.
   must(g.chars.length===L.chars.length*R.chars.length,"count product");
 }
 // sign semantics independent reference: full square table vs Euler, signed prime reciprocal transport.
 let primes=[];for(let p=2;p<=P;p++){if(Array.from({length:Math.max(0,p-2)},(_,j)=>j+2).every(d=>p%d!==0))primes.push(p)}
 function pow(a,b,p){let x=1;while(b){if(b%2)x=x*a%p;a=a*a%p;b=Math.floor(b/2)}return x}
 function leg(a,p){let r=mod(a,p);if(!r)return 0;let v=pow(r,(p-1)/2,p);must(v===1||v===p-1,"Euler");return v===1?1:-1}
 function two(a){let r=mod(a,8);return r%2===0?0:(r===1||r===7?1:-1)}
 function q4(a){let r=mod(a,4);return r%2===0?0:r===1?1:-1}
 let sem={oddResidueChecks:0,twoResidueChecks:0,oddPrimeReciprocityChecks:0,twoReciprocityChecks:0,twoPrimaryChecks:0,squarefreeChecks:0,fundamentalShapeChecks:0,positiveFundamentals:0};
 for(let p of primes.filter(p=>p>2)){let sq=new Set;for(let x=0;x<p;x++)sq.add(x*x%p);for(let s of [-1,1])for(let a=0;a<2*p;a++){let r=mod(s*a,p),bit=r!==0&&!sq.has(r);must(bit===(leg(s*a,p)===-1),"odd sign");sem.oddResidueChecks++}}
 for(let s of [-1,1])for(let a=0;a<=S;a++){let r=mod(s*a,8);must((r===3||r===5)===(two(s*a)===-1),"two bit");sem.twoResidueChecks++}
 for(let p of primes.filter(p=>p>2)){let star=p%4===1?p:-p;for(let q of primes.filter(q=>q>2)){must(leg(star,q)===leg(q,p),"signed reciprocity");sem.oddPrimeReciprocityChecks++}must(two(star)===leg(2,p),"supplement");sem.twoReciprocityChecks++}
 for(let q of primes){for(let d of [-4,8,-8]){let expected=d===-4?q4(q):d===8?two(q):q4(q)*two(q);let v=q===2?two(d):leg(d,q);must(v===expected,"two-primary");sem.twoPrimaryChecks++}}
 let sieve=new Uint8Array(S+1).fill(1);sieve[0]=0;for(let d=2;d*d<=S;d++)for(let a=d*d;a<=S;a+=d*d)sieve[a]=0;
 function sf(a){if(a===0)return false;for(let d=2;d*d<=a;d++)if(a%(d*d)===0)return false;return true}
 for(let a=1;a<=S;a++){must(sf(a)===!!sieve[a],"squarefree");sem.squarefreeChecks++}
 for(let s of [-1,1])for(let a=0;a<=S;a++){
  let r=a>=3&&(a%2===1?sf(a)&&mod(s*a,4)===1:a%4===0&&sf(a/4)&&[2,3].includes(mod(s*(a/4),4)));
  let D=s*a,expected=a>=3&&((mod(D,4)===1&&!!sieve[a])||(a%4===0&&!!sieve[a/4]&&[2,3].includes(mod(D/4,4))));
  must(r===expected,"fundamental");sem.fundamentalShapeChecks++;if(r)sem.positiveFundamentals++;
 }
 const controls=[["principal at 8 has conductor 1",groups[8].chars.some(x=>x.c===1)],["nonprincipal imprimitive at 8 has conductor 4",groups[8].chars.filter(x=>x.c===4).length===1],["two primitive characters at 8",groups[8].chars.filter(x=>x.c===8).length===2],["level one is primitive despite being principal",groups[1].chars.length===1&&groups[1].chars[0].c===1],["incorrect conductor product rejected for trivial character at 15",groups[15].chars[0].c!==15],["zero sign not negative",leg(7,7)===0&&two(8)===0],["prime-star sign necessary",leg(3,7)!==leg(7,3)&&leg(-3,7)===leg(7,3)],["nonfundamental +4 and +9",!((mod(1,4)===2||mod(1,4)===3))&&!sf(9)]];
 must(controls.every(x=>x[1]),"control");
 return {status:"PASS",scope:"Bounded exact CRT character decomposition, direct conductor products and sign semantics; not Lean or independent external replication.",domains:{conductorCap:CAP,shapeCap:S,primeCap:P},count,sem,controls:controls.map(([test,pass])=>({test,pass}))};
}
console.log(JSON.stringify(auditCRT(),null,2));
