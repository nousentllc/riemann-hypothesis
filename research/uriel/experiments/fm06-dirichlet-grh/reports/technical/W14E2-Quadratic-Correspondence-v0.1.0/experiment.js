"use strict";
function campaign() {
  const Bmax=10000000, localCap=512, W=120120;
  function need(b,m){if(!b)throw Error(m)}
  function mod(x,m){let r=x%m;return r<0?r+m:r}
  function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
  function factors(n){let a=[];for(let p=2;p*p<=n;p+=(p===2?1:2)){if(n%p===0){let e=0;while(n%p===0){n/=p;e++}a.push([p,e])}}if(n>1)a.push([n,1]);return a}
  function powmod(a,b,m){let v=1%m;a=mod(a,m);while(b){if(b%2)v=v*a%m;a=a*a%m;b=Math.floor(b/2)}return v}
  function parity(x){let a=0;while(x){a^=x&1;x>>>=1}return a}
  const ps=[];for(let p=2;p<=167;p++)if(factors(p).length===1&&factors(p)[0][0]===p)ps.push(p);
  const tables=new Map(ps.filter(p=>p>2).map(p=>{let t=new Int8Array(p).fill(-1);t[0]=0;for(let x=1;x<p;x++)t[x*x%p]=1;return [p,t]}));
  const sq=new Uint8Array(Bmax+1).fill(1);sq[0]=0;
  for(let d=2;d*d<=Bmax;d++){let q=d*d;for(let n=q;n<=Bmax;n+=q)sq[n]=0}
  function fundamental(s,f){if(f<3)return false;if(f%2===1)return !!sq[f]&&mod(s*f,4)===1;if(f%4!==0)return false;let d=f/4;return !!sq[d]&&(mod(s*d,4)===2||mod(s*d,4)===3)}
  function sign(s,f,p){if(p===2){let r=mod(s*f,8);return r%2===0?0:r===1||r===7?1:-1}let t=tables.get(p);if(t)return t[mod(s*f,p)];let a=mod(s*f,p);if(!a)return 0;let z=powmod(a,(p-1)/2,p);need(z===1||z===p-1,"Euler residue");return z===1?1:-1}
  function localSign(D,n){let f=Math.abs(D);if(gcd(n,f)!==1)return 0;let a=1,dp=1,e=0;
    for(let [p,k] of factors(f)){if(p===2){e=k;continue}need(k===1,"odd square");dp*=p%4===1?p:-p;let v=powmod(n,(p-1)/2,p);need(v===1||v===p-1,"local Euler");a*=v===1?1:-1}
    let d2=D/dp;
    if(e===0)need(d2===1,"odd sign");
    if(e===2){need(d2===-4,"mod4 sign");a*=n%4===1?1:-1}
    if(e===3){need(d2===8||d2===-8,"mod8 sign");a*=n%8===1||n%8===7?1:-1;if(d2===-8)a*=n%4===1?1:-1}
    return a;
  }
  function kron(D,n){if(n===0)return 0;let a=1;for(let [p,e] of factors(n)){let v=sign(D<0?-1:1,Math.abs(D),p);if(v===0)return 0;if(e%2)a*=v}return a}
  let local={cap:localCap,moduli:0,unitProducts:0,quadraticCharacters:0,primitiveCharacters:0,discriminants:0,valueChecks:0,nonunitChecks:0,primitiveKernelTests:0,countsByTwoExponent:{"0":0,"2":0,"3":0}};
  for(let f=3;f<=localCap;f++){
    const us=[];for(let x=1;x<f;x++)if(gcd(x,f)===1)us.push(x);
    let labs=new Int32Array(f).fill(-1), assigned=[];
    for(let u of us){let v=u*u%f;if(labs[v]===-1){labs[v]=0;assigned.push(v)}}
    let rank=0;
    for(let u of us)if(labs[u]===-1){let before=assigned.slice();for(let v of before){let w=u*v%f;need(labs[w]===-1,"coset overlap");labs[w]=labs[v]^(1<<rank);assigned.push(w)}rank++}
    need(assigned.length===us.length,"coset count");
    for(let u of us)for(let v of us){need(labs[u*v%f]===(labs[u]^labs[v]),"coset hom");local.unitProducts++}
    let actual=[];
    const primes=factors(f).map(z=>z[0]);
    for(let mask=1;mask<(1<<rank);mask++){
      local.quadraticCharacters++;let primitive=true;
      for(let p of primes){let d=f/p;local.primitiveKernelTests++;if(!us.some(u=>u%d===1%d&&parity(mask&labs[u])===1)){primitive=false;break}}
      if(primitive){local.primitiveCharacters++;actual.push(us.map(u=>parity(mask&labs[u])).join(""))}
    }
    let expected=[];
    for(let s of [-1,1])if(fundamental(s,f)){
      let D=s*f;local.discriminants++;let e=factors(f).find(x=>x[0]===2)?.[1]||0;local.countsByTwoExponent[e]++;
      let a=[];for(let u=0;u<f;u++){let v=localSign(D,u),z=kron(D,u);need(v===z,`local/reciprocity ${D}/${u}`);local.valueChecks++;if(gcd(u,f)!==1){need(v===0,"nonunit zero");local.nonunitChecks++}else a.push(v===-1?1:0)}
      expected.push(a.join(""));
    }
    need(JSON.stringify(actual.sort())===JSON.stringify(expected.sort()),`primitive signature mismatch ${f}`);
    local.moduli++;
  }
  const bands=[[3,3,2],[4,5,3],[6,11,5],[12,19,7],[20,69,13],[70,713,29],[714,22901,71],[22902,Bmax,97]];
  const prefix=ps.filter(p=>p<=13);
  function calc(s,f,B,y,skip=0){let c=f;for(let p of ps){if(p>y)break;if(p<=skip)continue;if(sign(s,f,p)===-1){c*=p;if(c>B)return {cross:p,c}}}return {cross:0,c}}
  function direct(A,B,y){let survivors=[],funds=0,first={};for(let s of [-1,1])for(let f=3;f<=B;f++)if(fundamental(s,f)){funds++;let z=calc(s,f,B,y);if(z.cross){first[z.cross]=(first[z.cross]||0)+1}else if(Math.ceil(A/z.c)<=Math.floor(B/z.c))survivors.push([s*f,z.c])}return {funds,first,survivors}}
  function wheel(A,B,y){let candidates=0,funds=0,survivors=[],prefixPrimeList=prefix.filter(p=>p<=y);for(let s of [-1,1])for(let r=0;r<W;r++){
      let K=1;for(let p of prefixPrimeList)if(sign(s,r,p)===-1)K*=p;
      let max=Math.floor(B/K);for(let f=r===0?W:r;f<=max;f+=W){if(f<3)continue;candidates++;if(!fundamental(s,f))continue;funds++;
        let c=f*K;for(let p of ps){if(p>y)break;if(p<=13)continue;if(sign(s,f,p)===-1){c*=p;if(c>B)break}}
        if(c<=B&&Math.ceil(A/c)<=Math.floor(B/c))survivors.push([s*f,c]);
      }
    }return {candidates,funds,survivors:survivors.sort((a,b)=>a[0]-b[0])}
  }
  let results=[];
  for(let [A,B,y] of bands){let d=direct(A,B,y),w=wheel(A,B,y);d.survivors.sort((a,b)=>a[0]-b[0]);need(JSON.stringify(d.survivors)===JSON.stringify(w.survivors),"band route mismatch");need(d.survivors.length===0,"band deficit");results.push({A,B,y,directFundamentals:d.funds,wheelVisits:w.candidates,wheelFundamentals:w.funds,survivors:0,...(B===Bmax?{firstCrossing:d.first}: {})})}
  let d89=direct(22902,Bmax,89),w89=wheel(22902,Bmax,89);d89.survivors.sort((a,b)=>a[0]-b[0]);need(d89.survivors.length>0,"positive control empty");need(JSON.stringify(d89.survivors)===JSON.stringify(w89.survivors),"89 control mismatch");
  let crossing97=0;for(let [D,C] of d89.survivors){let z=calc(D<0?-1:1,Math.abs(D),Bmax,97);need(z.cross===97,"wrong crossing control");crossing97++}
  need(!fundamental(1,4)&&fundamental(-1,4)&&!fundamental(1,9)&&fundamental(1,8)&&fundamental(-1,8),"classification controls");
  need(sign(1,5,2)===-1&&sign(-1,7,2)===1&&sign(-1,8,2)===0,"two signs");
  let tests=[{id:"missing survivor",rejected:JSON.stringify(w89.survivors.slice(1))!==JSON.stringify(d89.survivors)},{id:"corrupt cost",rejected:JSON.stringify(w89.survivors.map((v,i)=>i===0?[v[0],v[1]+1]:v))!==JSON.stringify(d89.survivors)},{id:"wrong signed modulus-four discriminant",rejected:!fundamental(1,4)},{id:"nonfundamental square",rejected:!fundamental(1,9)},{id:"zero not a negative sign",rejected:sign(-1,8,2)!==-1}];need(tests.every(x=>x.rejected),"negative control");
  return {status:"PASS",scope:"bounded arithmetic; direct quotient/classical correspondence cross-check and exact signed cost enumeration, no Lean proof",local,wheel:W,bands:results,control89:{A:22902,B:Bmax,y:89,directFundamentals:d89.funds,wheelVisits:w89.candidates,wheelFundamentals:w89.funds,survivors:d89.survivors,allCrossAt97:crossing97},controls:tests};
}
console.log(JSON.stringify(campaign(),null,2));
