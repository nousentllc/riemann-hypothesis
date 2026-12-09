// W09 directed upper-tail audit. Node >=20.
function checkTail(){
 const Q=1n<<128n,M=96,ceil=(a,b)=>(a+b-1n)/b, max=(a,b)=>a>b?a:b;
 function logRatio(a,b){const u=a-b,v=a+b;let lo=0n,hi=0n,p=u,q=v;for(let i=0;i<M;i++){const num=2n*Q*p,den=BigInt(2*i+1)*q;lo+=num/den;hi+=ceil(num,den);p*=u*u;q*=v*v}hi+=ceil(2n*Q*p*v*v,BigInt(2*M+1)*q*(v*v-u*u));return [lo,hi]}
 const l2=logRatio(2n,1n);
 function logBound(a,b=1n){let k=0n;while(2n*b<=a){b*=2n;k++}const [l,u]=logRatio(a,b);return [l+k*l2[0],u+k*l2[1]]}
 const ps=[];for(let n=2;n<=200;n++)if(ps.every(p=>p*p>n||n%p))ps.push(n);
 const logs=ps.map(p=>logBound(BigInt(p))), P=[0n],S=[0n];for(let i=0;i<ps.length;i++){P.push(P[i]+logs[i][0]);S.push(S[i]+ceil(logs[i][1],BigInt(ps[i]-1)))}
 const U3=logBound(3n)[1];let maxR=0n,maxCell=null,maxK=0;const rows=[];
 for(let a=464;a<800;a++){
  const k=P.reduce((v,x,i)=>8n*x<=BigInt(a+1)*Q?i:v,0);if(k>=ps.length)throw Error("primorial bound truncated");
  const [la]=logBound(BigInt(a),8n),[,ub]=logBound(BigInt(a+1),8n);
  const A=max(0n,2n*la-ceil(8n*Q,5n)-S[k]);
  const B=max(0n,2n*ub+3n*Q+ceil(16n*BigInt(k)*ub*ub,BigInt(a)*Q)-2n*A);
  const R=Q+ceil(8n*B,BigInt(a));if(R*R*U3*U3>=2n*Q**4n)throw Error("tail cell "+a);
  if(R>maxR){maxR=R;maxCell=[a,a+1]}maxK=Math.max(k,maxK);
  rows.push({a8:a,b8:a+1,k,ratio_upper_numerator:(R*R).toString(),ratio_denominator:(Q*Q).toString()});
 }
 if(31n*P[32]<=3200n*Q)throw Error("primorial32 lower bound");
 const L=logBound(100n)[1],B=2n*L+3n*Q+ceil(62n*L*L,100n*Q),R=Q+ceil(B,100n);
 if(R*R*U3*U3>=2n*Q**4n)throw Error("tail 100");
 return {status:"PASS",precision_bits:128,cells:rows.length,max_cell_eighths:maxCell,max_k:maxK,max_ratio_upper:Number(maxR)/Number(Q)*Number(maxR)/Number(Q),tail_at_100_upper:(Number(R)/Number(Q))**2,primorial32_lower_check:true,all_rows:rows,scope:"Directed rational arithmetic conditional on LLS Theorem 1.1(1) under GRH; no Lean real-log formalization."};
}
console.log(JSON.stringify(checkTail(),null,2));
