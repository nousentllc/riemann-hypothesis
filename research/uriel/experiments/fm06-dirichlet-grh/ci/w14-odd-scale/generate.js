"use strict";
function generate(B=20000,y=167,k=0,groups=8,width=64) {
 const must=(v,m)=>{if(!v)throw Error(m)},mod=(a,p)=>(a%p+p)%p;
 must(Number.isSafeInteger(B)&&3<=B&&B<=1e7&&Number.isSafeInteger(y)&&y<=167&&y>=2&&groups>=1&&k>=0&&k<groups&&width>0,"domain");
 const lo=3+Math.floor((B-2)*k/groups),hi=2+Math.floor((B-2)*(k+1)/groups);
 must(lo<=hi,"empty group");
 const tag=`B${B}Y${y}G${k}`,ns=`FM06.OddScale.${tag}`,dataModule=`OddScaleData${tag}`,proofModule=`OddScaleProof${tag}`;
 const spf=new Uint32Array(B+1);
 for(let p=2;p<=B;p++)if(!spf[p]){spf[p]=p;if(p*p<=B)for(let j=p*p;j<=B;j+=p)if(!spf[j])spf[j]=p}
 const primes=[];for(let p=2;p<=y;p++){let ok=true;for(let d=2;d*d<=p;d++)if(p%d===0){ok=false;break}if(ok)primes.push(p)}
 function factor(n){let fs=[];must(n>=1&&n<=B,"factor outside domain");while(n>1){let p=spf[n],e=0;must(p>=2,"spf");do{n/=p;e++}while(n%p===0);fs.push([p,e])}return fs}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function pow(a,e,p){let z=1;a=mod(a,p);while(e){if(e%2)z=z*a%p;a=a*a%p;e=Math.floor(e/2)}return z}
 function orderKeys(fs){let wild=0,g=0;for(let [p,e] of fs){if(p===2||e>2||e===2&&wild)return [];if(e===2)wild=p;else g=gcd(g,p-1)}return wild?(g===0||g%wild===0?[wild]:[]):g>1?factor(g).filter(z=>z[0]>2).map(z=>z[0]):[]}
 function inverse(M,l){let n=M.length,a=M.map((r,i)=>r.concat(Array.from({length:n},(_,j)=>Number(i===j))));for(let i=0;i<n;i++){let t=a.findIndex((r,j)=>j>=i&&r[i]!==0);must(t>=0,"singular");[a[i],a[t]]=[a[t],a[i]];let v=pow(a[i][i],l-2,l);a[i]=a[i].map(z=>z*v%l);for(let j=0;j<n;j++)if(j!==i){let v=a[j][i];a[j]=a[j].map((z,h)=>mod(z-v*a[i][h],l))}}return a.map(r=>r.slice(n))}
 function insert(basis,row,l){let a=row.slice();for(let j=0;j<a.length;j++)if(a[j]){if(!basis[j]){let v=pow(a[j],l-2,l);for(let t=j;t<a.length;t++)a[t]=a[t]*v%l;basis[j]=a;return true}let v=a[j];for(let t=j;t<a.length;t++)a[t]=mod(a[t]-v*basis[j][t],l)}return false}
 const stat={B,y,k,groups,width,lo,hi,conductors:hi-lo+1,pairs:0,distinctAdmissible:0,bases:0,labels:0,rankHistogram:{},basisHistogram:{},minLower:null,tableEntries:0};
 const rootCache=new Map;
 function cert(n,fs,l){
   let d=fs.length,ks=fs.map(t=>t[0]),ps=primes.filter(p=>n%p!==0).reverse(),used=new Set,cache=new Map,bs=[],budget=n;
   const roots0=fs.map(([p,e])=>{if(e===2||d===1)return 0;let key=p+":"+l;if(rootCache.has(key))return rootCache.get(key);for(let a=2;a<p;a++){let g=pow(a,(p-1)/l,p);if(g!==1){rootCache.set(key,g);return g}}throw Error("missing root")});
   function row(p){if(cache.has(p))return cache.get(p);const a=fs.map(([q,e],i)=>{if(e===2){let t=pow(p,l-1,q*q);must(t>=1&&(t-1)%l===0,"wild quotient");return (t-1)/l}let v=pow(p,(q-1)/l,q);if(d===1)return v===1?0:1;let z=1,j=0;while(z!==v&&j<l){z=z*roots0[i]%q;j++}must(j<l,"log");return j});cache.set(p,a);return a}
   while(budget<=B){
     let basis=Array(d).fill(null),S=[],M=[];
     for(let p of ps)if(!used.has(p)){let a=row(p);if(insert(basis,a,l)){S.push(p);M.push(a);if(S.length===d)break}}
     must(S.length===d,`no basis ${n},${l},${y},${B}`);
     const roots=roots0.slice();if(d===1&&fs[0][1]===1)roots[0]=pow(S[0],(ks[0]-1)/l,ks[0]);
     const I=inverse(M,l),low=Math.min(...S);
     for(let i=0;i<d;i++){must(!used.has(S[i])&&gcd(S[i],n)===1&&S[i]<=y&&primes.includes(S[i]),"eligibility");used.add(S[i]);
       for(let j=0;j<d;j++){must(M[i][j]>=0&&M[i][j]<l&&I[i][j]>=0&&I[i][j]<l,"entry bounds");
         if(fs[j][1]===2)must(pow(S[i],l-1,ks[j]**2)===1+ks[j]*M[i][j],"wild check");
         else must(roots[j]>1&&roots[j]<ks[j]&&pow(roots[j],l,ks[j])===1&&pow(roots[j],M[i][j],ks[j])===pow(S[i],(ks[j]-1)/l,ks[j]),"tame check");
         must(M[i].reduce((a,v,h)=>a+v*I[h][j],0)%l===Number(i===j),"matrix inverse");
       }}
     bs.push({low,roots:ks.map((p,i)=>[p,roots[i]]),labels:ks.map((p,i)=>[p,S[i]]),rows:ks.map((p,i)=>[p,ks.map((q,j)=>[q,M[i][j]])]),inverse:ks.map((p,i)=>[p,ks.map((q,j)=>[q,I[i][j]])])});
     budget*=low;stat.bases++;stat.labels+=d;
   }
   must(budget>B,"lower budget");stat.pairs++;stat.rankHistogram[d]=(stat.rankHistogram[d]||0)+1;stat.basisHistogram[bs.length]=(stat.basisHistogram[bs.length]||0)+1;stat.minLower=stat.minLower===null?budget:Math.min(stat.minLower,budget);return [l,bs]
 }
 const pair=(a,b)=>`(${a},${b})`,list=xs=>`[${xs.join(",")}]`,fp=xs=>list(xs.map(([a,b])=>pair(a,b))),mp=xs=>list(xs.map(([a,b])=>pair(a,fp(b))));
 const blk=b=>`⟨${b.low},${fp(b.roots)},${fp(b.labels)},${mp(b.rows)},${mp(b.inverse)}⟩`;
 const L=[`import OddScaleCommon`,`namespace ${ns}`,`open FM06.OddScale FM06.Raw FM06.Fast FM06.OddExecution`,`set_option maxRecDepth 100000`,`set_option maxHeartbeats 0`],P=[`import ${dataModule}`,`namespace ${ns}`,`open FM06.OddScale FM06.Raw FM06.Fast FM06.OddExecution FM06.Obstruction`,`set_option maxHeartbeats 0`,`set_option maxRecDepth 100000`],roots=[],shards=[];
 function add(where,name,body,proof=null,no_choice=true){where.push(proof===null?`def ${name} ${body}`:`theorem ${name} ${body} := by\n  ${proof.replaceAll("\n","\n  ")}`);roots.push({name:ns+"."+name,module:where===L?"data":"proof",no_choice})}
 for(let a=lo;a<=hi;a+=width){
   let z=Math.min(a+width-1,hi),name=`data${a}`,F=[],C=[],tables=new Map;
   for(let n=a;n<=z;n++){let fs=factor(n);must(fs.reduce((p,[q,e])=>p*q**e,1)===n,"factor product");F.push(fs);
     // tableCheck validates gcd factorization when squareKeys is empty and shape passes.
     // Provide this table even for pruned squarefree conductors; extras are harmless.
     if(fs.every(t=>t[1]===1)){let g=fs.reduce((x,t)=>gcd(x,t[0]-1),0);if(g>0&&!tables.has(g))tables.set(g,factor(g));}
     let os=orderKeys(fs);if(os.length)stat.distinctAdmissible++;C.push(os.map(l=>cert(n,fs,l)));
   }
   stat.tableEntries+=tables.size;
   const source=`: ShardData := ⟨${a},#[\n${F.map(fp).join(",\n")}\n],${mp([...tables.entries()].sort((a,b)=>a[0]-b[0]))},#[\n${C.map(xs=>list(xs.map(([l,bs])=>pair(l,list(bs.map(blk)))))).join(",\n")}\n]⟩`;
   add(L,name,source);
   let th=`check${a}_${z}`;
   add(P,th,`: blockBudget ${a} ${z} ${B} ${y} (${name}.factors) (${name}.table) (${name}.supply)=true`,"decide +kernel");
   shards.push({lo:a,hi:z,data:name,theorem:th});
 }
 function cover(ss){if(ss.length===1){let q=ss[0];return `exact blockBudgetSound ${q.theorem} (by omega) (by omega) χ hl hl3 ho hp`}let m=ss.length>>1;return `by_cases hcut : f < ${ss[m].lo}\n· ${cover(ss.slice(0,m)).replaceAll("\n","\n  ")}\n· ${cover(ss.slice(m)).replaceAll("\n","\n  ")}`}
 add(P,"excluded",`{f l : ℕ} [NeZero f] (hlo : ${lo} ≤ f) (hhi : f ≤ ${hi}) (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3 ≤ l) (ho : orderOf χ=l) (hp : χ.IsPrimitive) : ${B} < obstructionCost f ${y} χ`,cover(shards),false);
 if(B>=91&&lo<=91&&91<=hi){
   let d=shards.find(q=>q.lo<=91&&91<=q.hi).data;
   add(P,"validControl",`: budgetCheck 91 3 ${y} ${B} ${d}.factors (${d}.supply 91 3)=true`,"decide +kernel"); // corrected factor argument below
   P[P.length-1]=P[P.length-1].replace(`${d}.factors (`, `(${d}.factors 91) (`);
   add(P,"missingRank",`: budgetCheck 91 3 ${y} ${B} (${d}.factors 91) []=false`,"decide +kernel");
   add(P,"reusedLabels",`: budgetCheck 91 3 ${y} ${B} (${d}.factors 91) (${d}.supply 91 3 ++ ${d}.supply 91 3)=false`,"decide +kernel");
   add(P,"corruptInverse",`: budgetCheck 91 3 ${y} ${B} (${d}.factors 91) ((${d}.supply 91 3).map (fun b => {b with rank := {b.rank with inverse := fun _ _ => 0}}))=false`,"decide +kernel");
   add(P,"corruptLower",`: budgetCheck 91 3 ${y} ${B} (${d}.factors 91) ((${d}.supply 91 3).map (fun b => {b with low := ${y+1}}))=false`,"decide +kernel");
 }
 if(lo<=7&&7<=hi){
   let d=shards.find(q=>q.lo<=7&&7<=q.hi).data;
   add(P,"missingFactor",`: blockBudget 7 7 ${B} ${y} (fun _ => ⟨[],fun _ => 0⟩) ${d}.table ${d}.supply=false`,"decide +kernel");
   add(P,"missingOrderTable",`: blockBudget 7 7 ${B} ${y} ${d}.factors (fun _ => ⟨[],fun _ => 0⟩) ${d}.supply=false`,"decide +kernel");
 }
 for(let x of roots)(x.module==="data"?L:P).push("#print axioms "+x.name);
 L.push("end "+ns);P.push("end "+ns);
 const data=L.join("\n\n")+"\n",proof=P.join("\n\n")+"\n";
 return {data,proof,plan:{...stat,tag,namespace:ns,dataModule,proofModule,shards,roots,sourceChars:{data:data.length,proof:proof.length}}};
}
if(require.main===module){const fs=require("fs"),o=process.argv[7]||".";fs.mkdirSync(o,{recursive:true});const x=generate(...process.argv.slice(2,7).map(Number));fs.writeFileSync(o+"/"+x.plan.dataModule+".lean",x.data);fs.writeFileSync(o+"/"+x.plan.proofModule+".lean",x.proof);fs.writeFileSync(o+"/plan.json",JSON.stringify(x.plan,null,2)+"\n");}module.exports=generate;
