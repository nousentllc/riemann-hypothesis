"use strict";
function campaign(){
 const B=10000000, bands=[[3,3,2,2],[4,5,3,3],[6,11,5,5],[12,19,7,7],[20,69,13,13],[70,713,29,29],[714,22901,71,71],[22902,B,97,167]];
 const need=(b,m)=>{if(!b)throw Error(m)}, mod=(x,n)=>((x%n)+n)%n;
 function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
 const spf=new Uint32Array(B+1),sf=new Uint8Array(B+1);sf[1]=1;
 for(let n=2;n<=B;n++){if(!spf[n]){spf[n]=n;if(n*n<=B)for(let k=n*n;k<=B;k+=n)if(!spf[k])spf[k]=n}let p=spf[n],q=n/p;sf[n]=sf[q]&&q%p!==0?1:0}
 const small=[];for(let p=2;p<=167;p++)if(spf[p]===p)small.push(p);
 function factors(n){let a=[];while(n>1){let p=spf[n],e=0;do{n/=p;e++}while(n%p===0);a.push([p,e])}return a}
 function power(a,k,p){let z=1;a=mod(a,p);while(k){if(k%2)z=z*a%p;a=a*a%p;k=Math.floor(k/2)}return z}
 const table=new Map,etab=new Map;
 for(let p of small.filter(x=>x!==2)){let t=new Int8Array(p).fill(-1),e=new Int8Array(p);t[0]=0;for(let i=1;i<p;i++)t[i*i%p]=1;for(let i=1;i<p;i++){let v=power(i,(p-1)/2,p);need(v===1||v===p-1,"Euler");e[i]=v===1?1:-1}need(t.every((v,i)=>v===e[i]),"sign table");table.set(p,t);etab.set(p,e)}
 function sign(D,p,t){if(p===2){let r=mod(D,8);return r%2===0?0:r===1||r===7?1:-1}return t.get(p)[mod(D,p)]}
 function fund(D){let a=Math.abs(D);return a>=3&&(a%2?sf[a]&&mod(D,4)===1:a%4===0&&sf[a/4]&&(mod(D/4,4)===2||mod(D/4,4)===3))}
 function slowFund(D){let a=Math.abs(D),m=a%2?a:a%4===0?a/4:0;if(a<3||!m)return false;for(let d=2;d*d<=m;d++)if(m%(d*d)===0)return false;return a%2?mod(D,4)===1:[2,3].includes(mod(D/4,4))}
 function boundedCost(D,c,ps,cap,t){for(let p of ps)if(sign(D,p,t)===-1){if(c>Math.floor(cap/p))return 0;c*=p}return c}
 function quad(A,cap,y,W=120120){const ps=small.filter(p=>p<=Math.min(13,y)),ts=small.filter(p=>p>13&&p<=y),all=ps.concat(ts);let direct=[],wheel=[],dv=0,wv=0,df=0,wf=0,costEligible=0,shapeChecks=0;
   for(let a=3;a<=cap;a++)for(let s of [-1,1]){dv++;let c=boundedCost(s*a,a,all,cap,etab);if(c&&Math.floor(cap/c)*c>=A){costEligible++;shapeChecks++;if(fund(s*a))direct.push([s*a,c])}}
   for(let s of [-1,1])for(let r=0;r<W;r++){let K=boundedCost(s*r,1,ps,cap,table);if(!K)continue;let hi=Math.floor(cap/K);for(let a=r>=3?r:r+W;a<=hi;a+=W){wv++;let c=boundedCost(s*a,a*K,ts,cap,table);if(c&&Math.floor(cap/c)*c>=A){wf++;if(slowFund(s*a))wheel.push([s*a,c])}}}
   const sorted=x=>x.sort((a,b)=>a[0]-b[0]);need(JSON.stringify(sorted(direct))===JSON.stringify(sorted(wheel)),"quadratic routes");return {A,B:cap,y,W,directVisits:dv,wheelVisits:wv,directCostEligible:costEligible,wheelCostEligible:wf,shapeChecks,survivors:direct}
 }
 const Wsmall=[8,24,120,840,120120,120120,120120,120120];
 const quadBands=bands.map((b,i)=>{let q=quad(b[0],b[1],b[2],Wsmall[i]);need(q.survivors.length===0,"quad band");return q});
 const control=quad(22902,B,89);need(JSON.stringify(control.survivors)===JSON.stringify([[-5053620,5053620]]),"positive control");
 const roots=new Map;
 function orders(f){let fs=factors(f),wild=0,g=0;for(let [p,e] of fs){if(p===2||e>2||e===2&&wild)return [];if(e===2)wild=p;else g=gcd(g,p-1)}if(wild)return g===0||g%wild===0?[wild]:[];if(g<=1)return [];return factors(g).filter(x=>x[0]>2).map(x=>x[0])}
 function root(p,l){let key=p+":"+l;if(!roots.has(key)){let z=0;for(let a=2;a<p;a++){let t=power(a,(p-1)/l,p);if(t!==1){z=t;break}}need(z>1&&power(z,l,p)===1,"root");roots.set(key,z)}return roots.get(key)}
 function row(p,ell,fs){return fs.map(([q,e])=>{if(e===2){let z=power(p,ell-1,q*q);need(z>=1&&(z-1)%ell===0,"wild");return (z-1)/ell}let t=power(p,(q-1)/ell,q),g=root(q,ell),z=1,d=0;while(z!==t&&d<ell){z=z*g%q;d++}need(d<ell,"log");return d})}
 function insert(basis,v,l){let a=v.slice();for(let j=0;j<a.length;j++)if(a[j]){if(!basis[j]){let inv=power(a[j],l-2,l);for(let k=j;k<a.length;k++)a[k]=a[k]*inv%l;basis[j]=a;return true}let u=a[j];for(let k=j;k<a.length;k++)a[k]=mod(a[k]-u*basis[j][k],l)}return false}
 function determinant(M,l){let n=M.length;if(n===1)return M[0][0]%l;let a=0;for(let j=0;j<n;j++){let sub=M.slice(1).map(r=>r.filter((_,k)=>k!==j));a=mod(a+(j%2?-1:1)*M[0][j]*determinant(sub,l),l)}return a}
 function certificate(f,l,y,cap,stats){let fs=factors(f),k=fs.length,ps=small.filter(p=>p<=y&&f%p!==0).reverse(),remaining=ps.slice(),basisBlocks=[],lower=f,rows=new Map,used=new Set;
   function get(p){if(!rows.has(p)){let v=k===1?[fs[0][1]===2?(power(p,l-1,f)!==1?1:0):(power(p,(f-1)/l,f)!==1?1:0)]:row(p,l,fs);rows.set(p,v);stats.rowEvaluations++}return rows.get(p)}
   while(lower<=cap){let basis=Array(k).fill(null),labels=[];for(let p of remaining)if(insert(basis,get(p),l)){labels.push(p);if(labels.length===k)break}if(labels.length!==k)break;
     const M=labels.map(p=>get(p));need(determinant(M,l)!==0,"independent determinant");need(labels.every(p=>p<=y&&f%p!==0&&!used.has(p)),"basis label");labels.forEach(p=>used.add(p));stats.basisChecks++;stats.labelChecks+=labels.length;let min=Math.min(...labels);lower*=min;basisBlocks.push(labels);remaining=remaining.filter(p=>!used.has(p))
   }
   return {ok:lower>cap,lower,bases:basisBlocks,k,rows};
 }
 function oddBand(A,cap,y){let st={A,B:cap,y,conductorPairs:0,distinctConductors:0,passed:0,failed:0,rankHistogram:{},basesHistogram:{},rowEvaluations:0,basisChecks:0,labelChecks:0,failures:[],minFinalRatio:null};let ratio=Infinity;
   for(let f=3;f<=cap;f+=2){let os=orders(f);if(!os.length)continue;st.distinctConductors++;for(let l of os){st.conductorPairs++;let c=certificate(f,l,y,cap,st);st.rankHistogram[c.k]=(st.rankHistogram[c.k]||0)+1;st.basesHistogram[c.bases.length]=(st.basesHistogram[c.bases.length]||0)+1;if(c.ok){st.passed++;ratio=Math.min(ratio,c.lower/cap)}else{st.failed++;if(st.failures.length<32)st.failures.push({f,l,lower:c.lower,bases:c.bases})}}}
   st.minFinalRatio=Number.isFinite(ratio)?ratio:null;return st
 }
 const oddBands=bands.map(b=>oddBand(b[0],b[1],b[3]));
 let controls={checked:0,soundPositive:0,inconclusive:0,knownDeficit:false,mutations:[]};
 for(let f=3;f<=512;f+=2)for(let l of orders(f))for(let y of [2,7,13,31,167]){
   let st={rowEvaluations:0,basisChecks:0,labelChecks:0},cert=certificate(f,l,y,512,st);controls.checked++;
   let U=[];for(let a=1;a<f;a++)if(gcd(a,f)===1)U.push(a);
   let lab=new Int32Array(f).fill(-1),seen=[];for(let u of U){let z=power(u,l,f);if(lab[z]===-1){lab[z]=0;seen.push(z)}}
   let k=0;for(let u of U)if(lab[u]===-1){let old=seen.slice(),v=u;for(let e=1;e<l;e++){for(let w of old){let z=w*v%f;need(lab[z]===-1,"quotient overlap");lab[z]=lab[w]+e*l**k;seen.push(z)}v=v*u%f}k++}need(seen.length===U.length&&k===factors(f).length,"quotient dimension");
   let min=Infinity;for(let m=1;m<l**k;m++){let c=f;for(let p of small.filter(p=>p<=y&&f%p!==0)){let a=lab[p%f],v=m,d=0;for(let j=0;j<k;j++){d+=(a%l)*(v%l);a=Math.floor(a/l);v=Math.floor(v/l)}if(d%l!==0){c*=p;if(c>512)break}}min=Math.min(min,c)}
   if(cert.ok){need(min>512,"false exclusion");controls.soundPositive++}else controls.inconclusive++;
   if(f===31&&l===3&&y===2){need(min<=512&&!cert.ok,"deficit");controls.knownDeficit=true}
 }
 function checkLabels(blocks,k,l,f,y){let used=new Set;return blocks.every(bs=>bs.length===k&&bs.every(p=>{if(!small.includes(p)||p>y||f%p===0||used.has(p))return false;used.add(p);return true})&&determinant(bs.map(p=>row(p,l,factors(f))),l)!==0)}
 let sample=certificate(91,3,167,10000000,{rowEvaluations:0,basisChecks:0,labelChecks:0});
 need(sample.ok&&sample.bases.length>=2&&checkLabels(sample.bases,2,3,91,167),"valid sample");
 let dup=sample.bases.map(b=>b.slice());dup[1][0]=dup[0][0];
 let corrupt=sample.bases.map(b=>b.slice());corrupt[0][0]=7;
 controls.mutations=[{id:"reused prime",rejected:!checkLabels(dup,2,3,91,167)},{id:"nonunit row label",rejected:!checkLabels(corrupt,2,3,91,167)},{id:"omitted entire basis no longer meets budget",rejected:(()=>{let p=91;for(let b of sample.bases.slice(0,-1))p*=Math.min(...b);return p<=10000000})()}];need(controls.knownDeficit&&controls.mutations.every(x=>x.rejected),"controls");
 return {status:oddBands.every(b=>b.failed===0)?"PASS":"PARTIAL",scope:"Exact bounded arithmetic, full signed quadratic and primitive odd-conductor budget search. Not a Lean finite certificate.",quadraticBands:quadBands,control89:control,oddBands,controls,sample:{f:91,l:3,bases:sample.bases,lower:sample.lower},cachedTameRoots:roots.size};
}
console.log(JSON.stringify(campaign(),null,2));
