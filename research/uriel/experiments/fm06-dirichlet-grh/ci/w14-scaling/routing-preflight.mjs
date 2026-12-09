// D.3 integer routing preflight. Run: node routing-preflight.mjs
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function prime(n){if(!Number.isSafeInteger(n)||n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true}
function factor(n){if(!Number.isSafeInteger(n)||n<1)throw Error("factor domain");const f=[];for(let p=2;p*p<=n;p++){let a=0;while(n%p===0){n/=p;a++}if(a)f.push([p,a])}if(n>1)f.push([n,1]);return f}
function need(ok,msg){if(!ok)throw Error(msg)}
function validate(n,f){need(Array.isArray(f),"missing factorization");let x=1,prev=1;for(const pair of f){need(Array.isArray(pair)&&pair.length===2,"pair");const[p,a]=pair;need(prime(p)&&p>prev&&Number.isSafeInteger(a)&&a>0&&a<=Math.floor(Math.log2(Math.max(1,n))),"factor entry");x*=p**a;need(Number.isSafeInteger(x)&&x<=n,"product bounds");prev=p}need(x===n,"factor product")}
function sorted(a){return [...new Set(a)].sort((x,y)=>x-y)}
function reference(n,y){const f=factor(n),s=f.filter(([p,a])=>a>=2).map(([p])=>p),g=f.filter(([p,a])=>p>y&&a===1).reduce((z,[p])=>gcd(z,p-1),0);const shape=n%4!==0&&f.every(([p,a])=>a<=2)&&s.length<=1;
const ls=s.length?s.filter(l=>l>=3&&g%l===0):g?factor(g).map(([p])=>p).filter(p=>p>=3):sorted(f.flatMap(([p])=>factor(p-1).map(([q])=>q))).filter(p=>p>=3);
return {shape,ls,branch:s.length?"square":g?"gcd":"union"}}
function supplied(n,y,f,getPm,getGcd){validate(n,f);const keys=f.map(x=>x[0]),s=keys.filter(p=>n%(p*p)===0),g=keys.filter(p=>p>y&&n%(p*p)!==0).reduce((z,p)=>gcd(z,p-1),0);
const shape=n%4!==0&&keys.every(p=>n%(p*p*p)!==0)&&s.length<=1;let ls,branch;
if(s.length){branch="square";ls=s.filter(l=>l>=3&&(g===0||g%l===0))}
else if(g===0){branch="union";ls=sorted(keys.flatMap(p=>{const v=getPm(p-1);validate(p-1,v);return v.map(x=>x[0])})).filter(p=>p>=3)}
else {branch="gcd";const v=getGcd(g);validate(g,v);ls=v.map(x=>x[0]).filter(p=>p>=3)}
return {shape,ls,branch}}
function run(cap,y){const cache=new Map(),roles={modulus:new Map(),minus:new Map(),gcd:new Map()};let factorBuilds=0,listed=0,retained=0,pruned=0,shapes=0,branches={square:0,union:0,gcd:0},byOrder={};
function get(n,role){roles[role].set(n,(roles[role].get(n)||0)+1);if(!cache.has(n)){cache.set(n,factor(n));factorBuilds++}return cache.get(n)}
for(let n=3;n<=cap;n++){const f=get(n,"modulus"),a=reference(n,y),b=supplied(n,y,f,k=>get(k,"minus"),k=>get(k,"gcd"));need(JSON.stringify(a)===JSON.stringify(b),"route mismatch "+n+" "+y);
const phi=f.reduce((z,[p,e])=>z*p**(e-1)*(p-1),1);branches[b.branch]++;listed+=b.ls.length;
if(!b.shape){pruned+=b.ls.length;continue}shapes++;retained+=b.ls.length;for(const l of b.ls){need(prime(l)&&l>=3&&phi%l===0,"order outside unit cardinality");byOrder[l]=(byOrder[l]||0)+1}}
const count=m=>[...m.values()].reduce((a,b)=>a+b,0);
const requests=Object.values(roles).reduce((a,m)=>a+count(m),0);
return {cap,cutoff:y,moduli:cap-2,shapeAcceptedModuli:shapes,branches,listedPairs:listed,shapePrunedPairs:pruned,retainedPairs:retained,byOrder:Object.fromEntries(Object.entries(byOrder).filter(([k])=>Number(k)<=29)),factorRequests:requests,uniqueFactorizations:factorBuilds,cacheHits:requests-factorBuilds,roles:Object.fromEntries(Object.entries(roles).map(([k,v])=>[k,{requests:count(v),unique:v.size}]))}}
function controls(){const bad=()=>[[4,1]],good=factor,out=[];
function reject(name,fn){let rejected=false;try{fn()}catch(e){rejected=true}need(rejected,"accepted "+name);out.push(name)}
reject("wrong modulus product",()=>supplied(21,139,[[3,1]],good,good));
reject("bad p-1 table",()=>supplied(7,139,factor(7),bad,good));
reject("bad gcd table",()=>supplied(31,13,factor(31),good,bad));
reject("missing required table",()=>supplied(7,139,factor(7),()=>undefined,good));
need(JSON.stringify(supplied(9,13,factor(9),bad,bad))===JSON.stringify(reference(9,13)),"unused table");
return {rejected:out,unusedSquareBranchPassed:true}}
console.log(JSON.stringify({status:"PASS",scope:"integer routing only; no Lean or performance verdict",results:[64,512,20000].flatMap(cap=>[13,139].map(y=>run(cap,y))),controls:controls()},null,2));
