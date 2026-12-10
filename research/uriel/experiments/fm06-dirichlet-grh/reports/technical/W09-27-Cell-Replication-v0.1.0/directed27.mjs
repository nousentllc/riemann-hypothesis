// Run: node directed-middle.mjs cells.json
import fs from 'node:fs';
import {createHash} from 'node:crypto';

// Fixed-input replay. Freeze the actual bytes, including decimal spellings,
// duplicate keys and number tokens that JSON.parse alone cannot distinguish.
const frozenSHA256='f506904c2a231a1b17c136ae8fca19833a7c2b1dfbeafd5fe111622046a1fa0c';
function compute(rawInput, phaseChecks) {
  "use strict";
  const rows=JSON.parse(rawInput.toString('utf8'));
  const U=10n**32n, scale12=10n**12n;
  function need(x,m){if(!x)throw Error(m);}
  const fdiv=(a,b)=>{if(b<0n){a=-a;b=-b;}need(b>0n,"denominator");let q=a/b;return a%b<0n?q-1n:q};
  const cdiv=(a,b)=>-fdiv(-a,b);
  const min=(...xs)=>xs.reduce((a,b)=>a<b?a:b),max=(...xs)=>xs.reduce((a,b)=>a>b?a:b);
  class I{
    constructor(l,h){need(l<=h,"reversed interval");this.l=l;this.h=h;}
    static q(a,b=1n){return new I(fdiv(BigInt(a)*U,BigInt(b)),cdiv(BigInt(a)*U,BigInt(b)))}
    static d(s){
      need(typeof s==="string" && s.length<=64 &&
           /^(?:0|[1-9][0-9]*)(?:\.[0-9]+)?$/.test(s),"decimal syntax");
      const [a,b=""]=s.split(".");
      return I.q(BigInt(a+b),10n**BigInt(b.length));
    }
    add(b){return new I(this.l+b.l,this.h+b.h);}
    neg(){return new I(-this.h,-this.l);}
    sub(b){return this.add(b.neg());}
    mul(b){let xs=[this.l*b.l,this.l*b.h,this.h*b.l,this.h*b.h];return new I(fdiv(min(...xs),U),cdiv(max(...xs),U));}
    div(b){need(b.l>0n||b.h<0n,"zero divisor");let xs=[fdiv(this.l*U,b.l),fdiv(this.l*U,b.h),fdiv(this.h*U,b.l),fdiv(this.h*U,b.h)],ys=[cdiv(this.l*U,b.l),cdiv(this.l*U,b.h),cdiv(this.h*U,b.l),cdiv(this.h*U,b.h)];return new I(min(...xs),max(...ys));}
    sq(){let hi=max(this.l*this.l,this.h*this.h);let lo=this.l<=0n&&this.h>=0n?0n:min(this.l*this.l,this.h*this.h);return new I(fdiv(lo,U),cdiv(hi,U));}
    abs(){return new I(this.l<=0n&&this.h>=0n?0n:min(this.l<0n?-this.l:this.l,this.h<0n?-this.h:this.h),max(this.l<0n?-this.l:this.l,this.h<0n?-this.h:this.h));}
    min(b){return new I(min(this.l,b.l),min(this.h,b.h));}
    max(b){return new I(max(this.l,b.l),max(this.h,b.h));}
    bounds12(){return [fdiv(this.l*scale12,U).toString(),cdiv(this.h*scale12,U).toString()];}
  }
  const q=n=>I.q(n),zero=q(0),one=q(1),two=q(2),four=q(4);
  const inv=x=>one.div(x);
  function isqrt(n){need(n>=0n,"sqrt");if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
  function sqrt(x){need(x.l>=0n,"sqrt domain");let a=isqrt(x.l*U),b=isqrt(x.h*U);return new I(a,b*b===x.h*U?b:b+1n);}
  function sym(x){return new I(-x.h,x.h);}
  function atanhLog(t){need(t.abs().h<U,"atanh domain");let sum=zero,z=t,tt=t.sq();for(let i=0;i<32;i++){sum=sum.add(z.div(q(2*i+1)));z=z.mul(tt);}
    // Omitted absolute sum <= |t|^(65)/(1-|t|²). z encloses t^65.
    return two.mul(sum.add(sym(z.abs().div(one.sub(tt)))));}
  const ln2=atanhLog(I.q(1,3));
  function log(x){need(x.l>0n,"log positive");let m=(x.l+x.h)/2n,e=0;while(m>=2n*U){m/=2n;e++;}while(m<U){m*=2n;e--;}
    let y=e>=0?x.div(q(1n<<BigInt(e))):x.mul(q(1n<<BigInt(-e)));
    let t=y.sub(one).div(y.add(one));return atanhLog(t).add(q(e).mul(ln2));}
  function exp(x){let k=0,y=x;while(y.abs().h>U/2n){y=y.div(two);k++;}
    let term=one,sum=one;for(let i=1;i<=36;i++){term=term.mul(y).div(q(i));sum=sum.add(term);}
    // |y|<=1/2, exponential tail <= 2 |y|^37/37!.
    let tail=term.mul(y).div(q(37)).abs().mul(two);let a=sum.add(sym(tail));need(a.l>0n,"exp positivity");
    for(let i=0;i<k;i++)a=a.sq();return a;}
  function atan(t){need(t.l>=0n&&t.h<U,"atan domain");let z=t,sum=zero,tt=t.sq();for(let j=0;j<32;j++){let a=z.div(q(2*j+1));sum=j%2?sum.sub(a):sum.add(a);z=z.mul(tt);}
    return sum.add(sym(z.div(q(65)).abs()));}
  const pi=q(16).mul(atan(I.q(1,5))).sub(q(4).mul(atan(I.q(1,239)))),logpi=log(pi);
  const ln3=log(q(3)),c=two.div(ln3.sq());
  const logs=new Map([[1,zero],[2,ln2],[3,ln3]]);
  function ln(n){if(!logs.has(n))logs.set(n,log(q(n)));return logs.get(n);}
  const sieve=new Uint8Array(4200);const primes=[];for(let n=2;n<sieve.length;n++)if(!sieve[n]){primes.push(n);for(let j=n*n;j<sieve.length;j+=n)sieve[j]=1;}
  const N=1024, G=512;
  function zetaLogDerivs(s,a){let m0=zero,m1=zero,m2=zero;for(let n=1;n<N;n++){let l=ln(n),t=exp(s.neg().mul(l));m0=m0.add(t);m1=m1.add(l.mul(t));m2=m2.add(l.sq().mul(t));}
    let l=ln(N);need(s.mul(l).l>2n*U,"tail monotonicity");
    let v=exp(a.neg().mul(l)),f=exp(s.neg().mul(l)),ia=inv(a);
    const i0=v.mul(ia),i1=v.mul(l.mul(ia).add(ia.sq())),i2=v.mul(l.sq().mul(ia).add(two.mul(l).mul(ia.sq())).add(two.mul(ia.sq()).mul(ia)));
    function tail(t,f){return new I(t.l,t.add(f).h);}
    m0=m0.add(tail(i0,f));m1=m1.add(tail(i1,l.mul(f)));m2=m2.add(tail(i2,l.sq().mul(f)));
    let mu=m1.div(m0);return [mu.neg(),m2.div(m0).sub(mu.sq())];
  }
  function psi(z){if(z.h<0n)return psi(z.add(one)).sub(inv(z));need(z.l>0n,"digamma domain");let t=z.add(q(G)),s=zero;for(let n=0;n<G;n++)s=s.add(inv(z.add(q(n))));let l=log(t);return new I(l.sub(inv(t)).l,l.h).sub(s);}
  function trigamma(z){if(z.h<0n)return trigamma(z.add(one)).add(inv(z.sq()));need(z.l>0n,"trigamma domain");let t=z.add(q(G)),s=zero;for(let n=0;n<G;n++)s=s.add(inv(z.add(q(n)).sq()));let tail=inv(t);return s.add(new I(tail.l,tail.add(tail.sq()).h));}
  need(Array.isArray(rows)&&rows.length===27,"cell count");
  const inputs=rows.map((row,i)=>{
    need(row!==null && typeof row==="object" && !Array.isArray(row) &&
         Object.keys(row).sort().join(",")==="L_hi,L_lo,a,k","cell schema");
    const low=I.d(row.L_lo),high=I.d(row.L_hi),a=I.d(row.a);
    need(low.l>0n && low.h<high.l,"endpoint order");
    need(a.l>0n && a.h<U,"smoothing");
    need(Number.isSafeInteger(row.k)&&row.k>0,"primorial type");
    if(i>0)need(row.L_lo===rows[i-1].L_hi,"cell adjacency");
    const x=c.mul(low.sq());
    need(x.l>U,"x domain");
    need(x.h<BigInt(sieve.length)*U,"prime sieve coverage");
    const nx=Number(fdiv(x.l,U));
    need(nx>=2 && x.l>BigInt(nx)*U && x.h<BigInt(nx+1)*U,"integer floor");
    let k=0,lpSum=zero;
    for(const p of primes){
      const z=lpSum.add(ln(p));
      if(z.l>high.h)break;
      need(z.h<=high.l,"primorial ambiguity");
      lpSum=z;k++;
    }
    need(k<primes.length,"primorial sieve coverage");
    need(k===row.k,"prime-count mismatch "+i);
    return {row,low,high,a,x,nx,k};
  });
  need(inputs[0].low.h<ln(22902).l && inputs.at(-1).high.l>58n*U,"coverage");
  need(createHash("sha256").update(rawInput).digest("hex")===frozenSHA256,"frozen input digest");
  const result=[];
  for(let i=0;i<inputs.length;i++){
    const {row,high,a,x,nx,k}=inputs[i],s=one.add(a);
    let ell=log(x),K=two.mul(sqrt(x)).div(two.mul(a).add(one)),E=exp(a.neg().mul(ell)),cond=K.div(two).add(E.mul(ell));
    let F1=zero,F2=zero,co=[],pa=[],od=[],qo=[];
    for(let p of primes){if(p>nx)break;let lp=ln(p),z=exp(s.neg().mul(lp)),v=inv(z),S1=inv(v.sub(one)),S2=v.mul(S1.sq());F1=F1.add(lp.mul(S1));F2=F2.add(lp.sq().mul(S2));
      let F=lp.mul(K.add(E.mul(ell)).mul(S1).add(E.mul(lp).mul(S2)));
      let Z2=z.sq(),O1=z.div(one.sub(Z2)),O2=z.mul(one.add(Z2)).div(one.sub(Z2).sq());
      let OF=lp.mul(K.add(E.mul(ell)).mul(O1).add(E.mul(lp).mul(O2)));
      let w=[];
      for(let j=1;j<=2;j++){let jlp=q(j).mul(lp),weight=K.add(E.mul(jlp.add(ell))).mul(exp(s.neg().mul(jlp)));if(p**j<=nx){let h=jlp.sub(ell);weight=weight.add(exp(a.mul(h)).mul(h.neg()));}w.push(lp.mul(weight));}
      for(let power=p,j=1;power<=nx;power*=p,j++){let h=q(j).mul(lp).sub(ell),t=lp.mul(exp(a.mul(h)).mul(h.neg()));F=F.add(t);if(j%2)OF=OF.add(t);}
      let tax=cond.mul(lp),[w1,w2]=w;need(w2.l>0n,"positive angular weight");
      let fm=w1.l>=four.mul(w2).h?two.mul(w1):w1.add(two.mul(w2)).add(w1.sq().div(q(8).mul(w2)));
      // paired bounds Q_all = sup over every angle, for either parity.
      // In parity 1, chi(-1)=-1. A character of prime order then has
      // order 2, so its actual phases at primes outside the conductor
      // lie in {0,pi}. Only those quadratic phases use Q_2=2*OF.
      // Characters of odd prime order have parity 0 and use the
      // unrestricted paired cost, with 2F as the sensitivity bound.
      let paired=fm.add(two.mul(F.sub(w1).sub(w2))).min(two.mul(F));
      let oddParityQuadratic=paired.min(two.mul(OF));
      if((i===15 && p===11) || (i===25 && p===23)){
        // H(d) sums the positive coefficients with d dividing the exponent.
        // Include both the infinite geometric sum and finite smoothing terms.
        function H(d){
          const dl=q(d).mul(lp),r=exp(s.neg().mul(dl)),u=one.sub(r);
          let acc=lp.mul(K.add(E.mul(ell)).mul(r.div(u)).add(E.mul(dl).mul(r.div(u.sq()))));
          for(let j=d;p**j<=nx;j+=d){
            const h=q(j).mul(lp).sub(ell);
            acc=acc.add(lp.mul(exp(a.mul(h)).mul(h.neg())));
          }
          return acc;
        }
        const all=H(1),evens=H(2),dpi=two.mul(all.sub(evens));
        const test=p===11 ? all.add(evens).sub(two.mul(H(4))) : I.q(3,2).mul(all.sub(H(3)));
        need(dpi.l<=two.mul(OF).h && two.mul(OF).l<=dpi.h,"quadratic cost identity");
        need(test.l>dpi.h && test.h<=paired.h,"phase regression");
        phaseChecks.push({cell:i+1,p,theta:p===11?"pi/2":"2pi/3",
          Dpi_1e12:dpi.bounds12(),Dtheta_1e12:test.bounds12(),excess_1e12:test.sub(dpi).bounds12()});
      }
      co.push(F.max(two.mul(F).sub(tax)).h);pa.push(F.max(paired.sub(tax)).h);od.push(F.max(oddParityQuadratic.sub(tax)).h);qo.push(F.max(two.mul(OF).sub(tax)).h);
    }
    function top(xs){let h=xs.sort((a,b)=>a>b?-1:a<b?1:0).slice(0,k).reduce((s,v)=>s+v,0n);return new I(h,h);}
    let top0=top(co),topP=top(pa),topO=top(od),topQ=top(qo);
    let [dz,ddz]=zetaLogDerivs(s,a);
    let v0=s.div(two),u0=a.neg().div(two),psv0=psi(v0);
    let X2=exp(q(-2).mul(ell)),tz=X2.div(q(2).sub(a).sq()).div(one.sub(X2));
    let resultRow={cell:i+1,L_lo:row.L_lo,L_hi:row.L_hi,a:row.a,k,nx,x_bounds_1e12:x.bounds12(),paired_margin_lower_1e12:[],unpaired_margin_lower_1e12:[],odd_parity_prime_order_lower_1e12:null,odd_parity_quadratic_only_lower_1e12:null};
    for(let parity=0;parity<2;parity++){
      let u=q(parity).sub(a).div(two),v=s.add(q(parity)).div(two),psv=parity?psi(v):psv0;
      let gammaD=zero,gammaDD=zero;
      if(parity){gammaD=psi(u).sub(psi(u0)).add(psv.sub(psv0)).div(two);gammaDD=trigamma(u).sub(trigamma(u0)).add(trigamma(v0).sub(trigamma(v))).div(four);}
      // Reflected zeta log derivative cancels negative-s gamma terms at even parity.
      let B=K.mul(logpi.neg().add(inv(s)).add(inv(a)).add(psv0.add(psv).div(two)).sub(two.mul(F1)));
      B=B.add(E.mul(two.mul(ddz.sub(F2)).add(two.mul(dz.neg().sub(F1)).add(gammaD).mul(ell)).add(gammaDD)));
      B=B.add(tz).sub(exp(q(-parity).mul(ell)).div(q(parity).sub(a).sq()));
      let raw=x.div(s.sq()).sub(B).sub(cond.mul(high));
      let unpaired=raw.sub(top0),paired=raw.sub(topP),refined=raw.sub(topO);
      need(paired.l>0n,"nonpositive paired lower bound cell "+(i+1)+" parity "+parity);if(parity===0)need(unpaired.l>0n,"nonpositive unrestricted even sensitivity");
      resultRow.paired_margin_lower_1e12.push(paired.bounds12()[0]);resultRow.unpaired_margin_lower_1e12.push(unpaired.bounds12()[0]);
      if(parity){need(refined.l>0n,"nonpositive refined");resultRow.odd_parity_prime_order_lower_1e12=refined.bounds12()[0];const quadratic=raw.sub(topQ);need(quadratic.l>0n,"nonpositive odd-parity quadratic bound");resultRow.odd_parity_quadratic_only_lower_1e12=quadratic.bounds12()[0];}
    }
    result.push(resultRow);
  }
  return {status:"PASS",level:"N",interval_scale:U.toString(),series_terms:{log:32,exp:36,atan:32,zeta_direct_terms:N-1,digamma_recurrence_terms:G,trigamma_direct_terms:G},margin_scale:scale12.toString(),pi_bounds_1e12:pi.bounds12(),log3_bounds_1e12:ln3.bounds12(),cells:result,scope:"Independent directed BigInt interval arithmetic; no Arb, floating point transcendental calls, or unproved numerical oracle. Analytic explicit formula, reflection and inequalities remain classical premises, not Lean formalized."};
}
const phaseChecks=[];
const verdict=compute(fs.readFileSync(process.argv[2]),phaseChecks);
if(phaseChecks.length!==2)throw Error("missing phase counterexample");
console.log(JSON.stringify(process.argv[3]==="--phases"?phaseChecks:verdict,null,2));
