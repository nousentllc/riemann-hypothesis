// W14D.2 small independent integer routing and subgroup-closure preflight.
// Every operation is within the exact safe-integer range (n <= 63).
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const prime=n=>n>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(d=>n%d!==0);
function fac(n){const a=[];for(let p=2;p*p<=n;p++){let e=0;while(n%p===0){e++;n/=p}if(e)a.push([p,e])}if(n>1)a.push([n,1]);return a}
function pow(a,e,n){let z=1;while(e){if(e%2)z=z*a%n;e=Math.floor(e/2);a=a*a%n}return z}
function route(n,y){const f=fac(n),sq=f.filter(([p,a])=>a>=2).map(([p])=>p),g=f.filter(([p,a])=>p>y&&a===1).reduce((z,[p])=>gcd(z,p-1),0);let ls=sq.length?sq.filter(l=>l>=3&&g%l===0):g?fac(g).map(([p])=>p).filter(p=>p>=3):[...new Set(f.flatMap(([p])=>fac(p-1).map(([q])=>q)))].filter(p=>p>=3);return {shape:n%4!==0&&f.every(([p,a])=>a<=2)&&sq.length<=1,ls}}
function full(n,l,y){const u=Array.from({length:n-1},(_,i)=>i+1).filter(a=>gcd(a,n)===1),h=new Set(u.map(a=>pow(a,l,n)));for(let p=2;p<=y;p++){if(!prime(p)||gcd(p,n)!==1)continue;const before=[...h];let z=p%n;while(!h.has(z)){for(const a of before)h.add(a*z%n);z=z*p%n}}return h.size===u.length}
export function preflight(){
  let all=0,routed=0,checked=0,skipped=0,missing=[],fail=[],byOrder={};
  for(let n=3;n<=63;n++){
    const phi=Array.from({length:n-1},(_,i)=>i+1).filter(a=>gcd(a,n)===1).length;
    const order=fac(phi).map(([p])=>p).filter(p=>p>=3);all+=order.length;
    const q=route(n,13);
    for(const l of q.ls){
      routed++;
      if(!q.shape){skipped++;continue}
      checked++;byOrder[l]=(byOrder[l]||0)+1;
      if(!order.includes(l))missing.push([n,l]);
      if(!full(n,l,13))fail.push([n,l]);
    }
  }
  return {domain:[3,63],cutoff:13,allRelevantPairs:all,listedPairs:routed,shapePrunedPairs:skipped,actualChecks:checked,byOrder,missingSuppliedPairs:missing,rankFailures:fail,method:"direct subgroup closure and independent small-integer routing; not Lean kernel verdict"}
}
console.log(JSON.stringify(preflight(),null,2));
