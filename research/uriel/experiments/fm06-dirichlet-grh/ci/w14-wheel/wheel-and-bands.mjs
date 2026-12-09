// FM-06 W14E/W09 exact bounded independent preflight. Node >= 20.
function runPreflight(){
 const ensure=(v,msg)=>{if(!v)throw Error(msg)};
 const mod=(x,m)=>((x%m)+m)%m;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const primeList=n=>{const a=new Uint8Array(n+1);a.fill(1,2);for(let i=2;i*i<=n;i++)if(a[i])for(let j=i*i;j<=n;j+=i)a[j]=0;return Array.from({length:n+1},(_,i)=>i).filter(i=>a[i])};
 const ps=primeList(100000), primes=ps.filter(p=>p<=139), prefix=[2,3,5,7], W=1680, B=100000;
 const sf=new Uint8Array(B+1);sf.fill(1,1);for(const p of ps){if(p*p>B)break;for(let j=p*p;j<=B;j+=p*p)sf[j]=0}
 const fundamental=D=>{const a=Math.abs(D);return D!==0&&D!==1&&((mod(D,4)===1&&sf[a]===1)||(a%4===0&&[2,3].includes(mod(D/4,4))&&sf[a/4]===1))};
 const qr=new Map(primes.filter(p=>p!==2).map(p=>[p,new Set(Array.from({length:p-1},(_,i)=>((i+1)*(i+1))%p))]));
 const kr=(D,p)=>{if(p===2)return D%2===0?0:([1,7].includes(mod(D,8))?1:-1);const r=mod(D,p);return r===0?0:qr.get(p).has(r)?1:-1};
 function factor(n){let q=n,r=[];for(const p of ps){if(p*p>q)break;if(q%p===0){let e=0;while(q%p===0){q/=p;e++}r.push([p,e])}}if(q>1)r.push([q,1]);return r}
 const signed=[];
 for(let d=1;d<=B;d++)for(const s of [1,-1])if(fundamental(s*d))signed.push(s*d);
 const observedByF=new Map();for(const D of signed){const f=Math.abs(D);if(!observedByF.has(f))observedByF.set(f,[]);observedByF.get(f).push(D)}
 let classification=0,signChecks=0,periodChecks=0;
 const pow=(a,k,n)=>{let z=1;while(k){if(k%2)z=z*a%n;a=a*a%n;k=Math.floor(k/2)}return z};
 for(let f=1;f<=B;f++){
   const fac=factor(f), e=fac.find(x=>x[0]===2)?.[1]??0, odd=fac.filter(x=>x[0]!==2);
   let candidate=[];
   if([0,2,3].includes(e)&&odd.every(x=>x[1]===1)){
     const d=odd.reduce((v,[p])=>v*(p%4===1?p:-p),1);
     candidate=(e===0?[1]:e===2?[-4]:[8,-8]).map(t=>t*d).filter(D=>D!==1);
   }
   const sort=a=>a.slice().sort((x,y)=>x-y).join(",");
   ensure(sort(candidate)===sort(observedByF.get(f)??[]),"conductor classification "+f);classification++;
   if(f<=20000)for(const D of candidate)for(const p of primes){
     let v=1;
     if(f%p===0)v=0;
     else{
       if(e){const d2=D/odd.reduce((z,[q])=>z*(q%4===1?q:-q),1);
         const eps4=p%4===1?1:-1,eps8=[1,7].includes(p%8)?1:-1;
         v=d2===-4?eps4:d2===8?eps8:eps4*eps8;
       }
       for(const [q] of odd){const a=pow(p%q,(q-1)/2,q);ensure(a===1||a===q-1,"Euler value");v*=a===1?1:-1}
     }
     ensure(v===kr(D,p),"local sign "+D+" "+p);signChecks++;
   }
 }
 for(let D=-B;D<=B;D++)for(const p of prefix){ensure(kr(D,p)===kr(D+W,p),"period");periodChecks++}
 function cost(D,y){let c=Math.abs(D);for(const p of primes){if(p>y)break;if(kr(D,p)===-1){if(c>Math.floor(B/p))return B+1;c*=p}}return c}
 const records=[], byY={};
 for(const y of [2,7,13,31,47,97,139]){
   const direct=signed.map(D=>[D,cost(D,y)]).filter(x=>x[1]<=B);
   const wheel=[];let visits=0;
   for(const s of [1,-1])for(let r=0;r<W;r++){
     let k=1;for(const p of prefix)if(p<=y&&kr(s*r,p)===-1)k*=p;
     for(let a=r===0?W:r;a<=Math.floor(B/k);a+=W){
       visits++;const D=s*a;if(!fundamental(D))continue;const c=cost(D,y);if(c<=B)wheel.push([D,c])
     }
   }
   const canonical=a=>JSON.stringify(a.slice().sort((x,y)=>x[0]-y[0]));
   ensure(canonical(direct)===canonical(wheel),"wheel mismatch "+y);
   ensure(new Set(wheel.map(x=>x[0])).size===wheel.length,"duplicate discriminant");
   records.push({cutoff:y,brute_fundamental:signed.length,wheel_visits:visits,surviving_conductors:wheel.length,incidences:wheel.reduce((z,[D,c])=>z+Math.floor(B/c),0)});byY[y]=direct;
 }
 function subgroup(n,y,squares){
   const seen=new Uint8Array(n), h=[1];seen[1]=1;
   if(squares)for(let u=1;u<n;u++)if(gcd(u,n)===1){const v=u*u%n;if(!seen[v]){seen[v]=1;h.push(v)}}
   for(const p of primes){if(p>y)break;if(n%p===0)continue;const old=h.length;let z=p%n;while(!seen[z]){for(let i=0;i<old;i++){const t=h[i]*z%n;ensure(!seen[t],"coset overlap");seen[t]=1;h.push(t)}z=z*p%n}}
   return h.length;
 }
 let annihilatorChecks=0;for(let n=3;n<=512;n++){let phi=0;for(let u=1;u<n;u++)if(gcd(u,n)===1)phi++;for(const y of [2,7,13,31]){const size=subgroup(n,y,true);ensure(phi%size===0,"index integer");const actual=byY[y].filter(([D,c])=>c<=n&&n%c===0).length;ensure(actual===phi/size-1,"quadratic character count "+n+" "+y);annihilatorChecks++}}
 // Independent directed arithmetic: scale 2^128; 96 atanh terms, explicit positive remainder.
 const Q=1n<<128n,M=96;
 const ceil=(a,b)=>(a+b-1n)/b;
 function logRatio(a,b){
   const u=a-b,v=a+b;let lo=0n,hi=0n,p=u,q=v;
   for(let i=0;i<M;i++){const num=2n*Q*p,den=BigInt(2*i+1)*q;lo+=num/den;hi+=ceil(num,den);p*=u*u;q*=v*v}
   hi+=ceil(2n*Q*p*v*v,BigInt(2*M+1)*q*(v*v-u*u));return [lo,hi]
 }
 const l2=logRatio(2n,1n);
 function logBounds(n){const a=BigInt(n);let b=1n,k=0n;while(2n*b<=a){b*=2n;k++}const [l,u]=logRatio(a,b);return [l+k*l2[0],u+k*l2[1]]}
 const bands=[[3,3,2],[4,5,3],[6,11,5],[12,19,7],[20,69,13],[70,713,29],[714,22901,71],[22902,10000000,167]];
 const [,u3]=logBounds(3);
 const boundRows=bands.map(([a,b,y],i)=>{ensure(i===0||bands[i-1][1]+1===a,"band continuity");const [l]=logBounds(a);const slack=2n*l*l-BigInt(y)*u3*u3;ensure(a===3?y===2:slack>0n,"log lower bound at "+a);return {lo:a,hi:b,cutoff:y,directed_positive:a===3?"symbolic equality":true,slack_numerator:a===3?null:slack.toString(),slack_denominator:(Q*Q).toString()}})
 // Direct full group generation up to 22901, not a Lean certificate.
 const cap=22901, phi=new Uint32Array(cap+1);for(let i=0;i<=cap;i++)phi[i]=i;for(let p=2;p<=cap;p++)if(phi[p]===p)for(let j=p;j<=cap;j+=p)phi[j]-=phi[j]/p;
 let finiteChecks=0, visitedUnits=0;
 for(const [a,b,y] of bands.slice(0,7))for(let n=a;n<=b;n++){let h=subgroup(n,y,false);ensure(h===phi[n],"full generation "+n+" cutoff "+y);finiteChecks++;visitedUnits+=h}
 const rejectionControls=[];
 function reject(name,fn){try{fn()}catch{rejectionControls.push(name);return}throw Error("negative control not rejected "+name)}
 reject("omitted wheel survivor",()=>ensure(byY[13].slice(1).length===byY[13].length,"missing"));
 reject("wrong 2-primary sign",()=>ensure(kr(8,3)===1,"sign"));
 reject("inadequate cutoff n=24,y=11",()=>ensure(subgroup(24,11,false)===phi[24],"deficit"));
 reject("unsafe logarithmic band n=4,y=5",()=>{const [l]=logBounds(4);ensure(2n*l*l-5n*u3*u3>0n,"log")});
 return {status:"PASS",quadratic:{domain:B,wheel:W,conductor_classifications:classification,fundamental_discriminants:signed.length,local_sign_checks:signChecks,periodicity_checks:periodChecks,annihilator_count_checks:annihilatorChecks,rows:records},finite:{cap,moduli_checked:finiteChecks,visited_units:visitedUnits,bands:boundRows,remaining_band:[22902,10000000,167]},rejection_controls:rejectionControls,scope:"Exact bounded integer preflight; directed rational logarithm checks; no Lean or global finite proof."};
}
console.log(JSON.stringify(runPreflight(),null,2));
