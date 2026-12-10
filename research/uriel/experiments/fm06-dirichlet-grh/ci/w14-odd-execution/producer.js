"use strict";
function produce(cap=512,y=167) {
  const must=(b,m)=>{if(!b)throw Error(m)},mod=(a,p)=>(a%p+p)%p;
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  function power(a,k,p){let z=1;a=mod(a,p);while(k){if(k%2)z=z*a%p;a=a*a%p;k=Math.floor(k/2)}return z}
  function factor(n){let fs=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;do{n/=p;e++}while(n%p===0);fs.push([p,e])}if(n>1)fs.push([n,1]);return fs}
  const primes=Array.from({length:y+1},(_,i)=>i).filter(n=>n>=2&&factor(n).length===1&&factor(n)[0][1]===1&&factor(n)[0][0]===n);
  function orders(fs){let sq=0,g=0;for(let [p,e] of fs){if(p===2||e>2||e===2&&sq)return [];if(e===2)sq=p;else g=gcd(g,p-1)}return sq?(g===0||g%sq===0?[sq]:[]):g>1?factor(g).filter(t=>t[0]>2).map(t=>t[0]):[]}
  function inv(M,l){let k=M.length,a=M.map((r,i)=>r.concat(Array.from({length:k},(_,j)=>Number(i===j))));for(let j=0;j<k;j++){let q=a.findIndex((r,i)=>i>=j&&r[j]!==0);must(q>=0,"singular");[a[q],a[j]]=[a[j],a[q]];let v=power(a[j][j],l-2,l);a[j]=a[j].map(x=>x*v%l);for(let i=0;i<k;i++)if(i!==j){let v=a[i][j];a[i]=a[i].map((x,h)=>mod(x-v*a[j][h],l))}}return a.map(r=>r.slice(k))}
  function insert(bs,r,l){let a=r.slice();for(let j=0;j<a.length;j++)if(a[j]){if(!bs[j]){let v=power(a[j],l-2,l);for(let k=j;k<a.length;k++)a[k]=a[k]*v%l;bs[j]=a;return true}let v=a[j];for(let k=j;k<a.length;k++)a[k]=mod(a[k]-v*bs[j][k],l)}return false}
  const F=Array.from({length:cap+1},(_,i)=>factor(i));
  const stats={cap,y,pairs:0,bases:0,labels:0,rankHistogram:{},mutations:[]};
  const C=F.map((fs,n)=>{
    if(n<3)return [];
    return orders(fs).map(l=>{
      stats.pairs++;let k=fs.length;stats.rankHistogram[k]=(stats.rankHistogram[k]||0)+1;
      let ks=fs.map(z=>z[0]),ps=primes.filter(p=>n%p!==0).reverse(),used=new Set,root0=fs.map(([p,e])=>{if(e===2||k===1)return 0;for(let a=2;a<p;a++){let g=power(a,(p-1)/l,p);if(g!==1)return g}throw Error("no root")}),bs=[],budget=n;
      function row(p){return fs.map(([q,e],i)=>{if(e===2)return (power(p,l-1,q*q)-1)/l;let v=power(p,(q-1)/l,q);if(k===1)return v===1?0:1;let z=1,d=0;while(z!==v&&d<l){z=z*root0[i]%q;d++}must(d<l,"log");return d})}
      while(budget<=cap){
        let basis=Array(k).fill(null),S=[],M=[];for(let p of ps)if(!used.has(p)){let a=row(p);if(insert(basis,a,l)){S.push(p);M.push(a);if(S.length===k)break}}
        must(S.length===k,"no full basis "+n+" "+l);
        let roots=root0.slice();if(k===1&&fs[0][1]===1)roots[0]=power(S[0],(ks[0]-1)/l,ks[0]);
        let B=inv(M,l),low=Math.min(...S);
        for(let i=0;i<k;i++){must(!used.has(S[i])&&gcd(S[i],n)===1&&S[i]<=y&&primes.includes(S[i]),"label");used.add(S[i]);for(let j=0;j<k;j++){
          must(M[i][j]>=0&&M[i][j]<l&&B[i][j]>=0&&B[i][j]<l,"bounds");
          if(fs[j][1]===2)must(power(S[i],l-1,ks[j]**2)===1+ks[j]*M[i][j],"wild row");
          else must(roots[j]>1&&power(roots[j],l,ks[j])===1&&power(roots[j],M[i][j],ks[j])===power(S[i],(ks[j]-1)/l,ks[j]),"tame row");
          must(M[i].reduce((a,v,h)=>a+v*B[h][j],0)%l===Number(i===j),"inverse");
        }}
        bs.push({low,roots:ks.map((p,i)=>[p,roots[i]]),labels:ks.map((p,i)=>[p,S[i]]),rows:ks.map((p,i)=>[p,ks.map((q,j)=>[q,M[i][j]])]),inverse:ks.map((p,i)=>[p,ks.map((q,j)=>[q,B[i][j]])])});
        stats.bases++;stats.labels+=k;budget*=low;
      }
      return [l,bs];
    })
  });
  const pair=(a,b)=>`(${a},${b})`,list=xs=>`[${xs.join(",")}]`,fp=xs=>list(xs.map(([a,b])=>pair(a,b))),mp=xs=>list(xs.map(([a,b])=>pair(a,fp(b))));
  const blk=b=>`⟨${b.low},${fp(b.roots)},${fp(b.labels)},${mp(b.rows)},${mp(b.inverse)}⟩`;
  let L=[`import OddExecution`,`namespace FM06.OddPilot`,`open FM06.Raw FM06.Fast FM06.OddExecution FM06.Obstruction`,`set_option maxHeartbeats 0`,`set_option maxRecDepth 100000`,String.raw`structure PackedBlock where
  low : ℕ
  roots : List (ℕ × ℕ)
  labels : List (ℕ × ℕ)
  rows : List (ℕ × List (ℕ × ℕ))
  inverse : List (ℕ × List (ℕ × ℕ))

def lookup {α : Type} (xs : List (ℕ × α)) (i : ℕ) (d : α) : α :=
  ((xs.find? (fun x => x.1 == i)).map Prod.snd).getD d

def decode (b : PackedBlock) : BudgetBlock :=
  ⟨b.low,⟨fun p => lookup b.roots p 0,fun i => lookup b.labels i 0,
    fun i j => lookup (lookup b.rows i []) j 0,
    fun i j => lookup (lookup b.inverse i []) j 0⟩⟩`,
  `def factorData : Array (List (ℕ × ℕ)) := #[\n${F.map(fp).join(",\n")}\n]`,
  `def certificateData : Array (List (ℕ × List PackedBlock)) := #[\n${C.map(xs=>list(xs.map(([l,bs])=>pair(l,list(bs.map(blk)))))).join(",\n")}\n]`,
  String.raw`def factors (n : ℕ) : Factors :=
  let f := factorData[n]?.getD []
  ⟨f.map Prod.fst,fun p => lookup f p 0⟩

def supply (n l : ℕ) : List BudgetBlock :=
  (lookup (certificateData[n]?.getD []) l []).map decode`];
  let roots=["PackedBlock","lookup","decode","factorData","certificateData","factors","supply"].map(n=>({name:n,no_choice:true}));
  let shards=[];function th(name,statement,proof,no_choice=true){L.push(`theorem ${name} ${statement} := by\n  `+proof.replaceAll("\n","\n  "));roots.push({name,no_choice})}
  for(let lo=3;lo<=cap;lo+=32){let hi=Math.min(cap,lo+31),name=`chunk_${lo}_${hi}`;th(name,`: blockBudget ${lo} ${hi} ${cap} ${y} factors factors supply=true`,"decide +kernel");shards.push({lo,hi,name})}
  function cover(xs){if(xs.length===1){let z=xs[0];return `exact ⟨${z.lo},${z.hi},by omega,by omega,${z.name}⟩`}let m=xs.length>>1;return `by_cases hh : f < ${xs[m].lo}\n· ${cover(xs.slice(0,m)).replaceAll("\n","\n  ")}\n· ${cover(xs.slice(m)).replaceAll("\n","\n  ")}`}
  th("cover",`(f : ℕ) (hlo : 3≤f) (hhi : f≤${cap}) : ∃ lo hi, lo≤f ∧ f≤hi ∧ blockBudget lo hi ${cap} ${y} factors factors supply=true`,cover(shards),false);
  th("completeOdd",`{f l : ℕ} [NeZero f] (hf : f≤${cap}) (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3≤l) (ho : orderOf χ=l) (hp : χ.IsPrimitive) : ${cap}<obstructionCost f ${y} χ`,`exact coveredOddBudgets factors factors supply cover hf χ hl hl3 ho hp`,false);
  th("validControl",`: budgetCheck 91 3 ${y} ${cap} (factors 91) (supply 91 3)=true`,"decide +kernel");
  th("missingRank",`: budgetCheck 91 3 ${y} ${cap} (factors 91) []=false`,"decide +kernel");
  th("reusedLabels",`: budgetCheck 91 3 ${y} ${cap} (factors 91) (supply 91 3 ++ supply 91 3)=false`,"decide +kernel");
  th("corruptInverse",`: budgetCheck 91 3 ${y} ${cap} (factors 91) ((supply 91 3).map (fun b => {b with rank := {b.rank with inverse := fun _ _ => 0}}))=false`,"decide +kernel");
  th("corruptLower",`: budgetCheck 91 3 ${y} ${cap} (factors 91) ((supply 91 3).map (fun b => {b with low := ${y+1}}))=false`,"decide +kernel");
  th("missingFactor",`: blockBudget 7 7 ${cap} ${y} (fun _ => ⟨[],fun _ => 0⟩) factors supply=false`,"decide +kernel");
  th("missingOrderTable",`: blockBudget 7 7 ${cap} ${y} factors (fun _ => ⟨[],fun _ => 0⟩) supply=false`,"decide +kernel");
  for(let r of roots)L.push("#print axioms "+r.name);L.push("end FM06.OddPilot");
  return {source:L.join("\n\n")+"\n",plan:{...stats,shards,roots}};
}
const fs=require("fs"),p=process.argv[4]||".";fs.mkdirSync(p,{recursive:true});const x=produce(Number(process.argv[2]||512),Number(process.argv[3]||167));fs.writeFileSync(p+"/OddPilot.lean",x.source);fs.writeFileSync(p+"/pilot-plan.json",JSON.stringify(x.plan,null,2)+"\n");
