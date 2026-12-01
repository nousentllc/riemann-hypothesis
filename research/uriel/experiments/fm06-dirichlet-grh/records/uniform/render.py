"""Render bounded shared exact sums and block proofs using untrusted candidate values."""
import argparse
from fractions import Fraction as F
from pathlib import Path
from select_block import PRIMES, logs


def literal(r):
    return f"({r.numerator}/{r.denominator} : Rat)"


def generate_table(x, path):
    ps=[p for p in PRIMES if p<=x]
    es=", ".join(f"({p}, {literal(logs(p,1024)[0])})" for p in ps)
    pieces=[f"""import UniformTools
namespace W03Uniform.X{x}
open LLS.Check W03Analytic W03Uniform
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 10000
def primes : List Nat := {ps}
def entries : List (Nat × Rat) := [{es}]
theorem primes_eq : primesL.filter (· ≤ {x}) = primes := by
  rw [primes_bounded {x} (by decide)]
  decide +kernel
theorem entries_eq : logEntries primes = entries := by decide +kernel
"""]
    vals=[F(0) for _ in range(x+1)]
    for p in ps:
        n=p
        while n<=x:
            vals[n]=logs(p,1024)[0]*(F(1,n)-F(1,x))
            n*=p
    def emit(i,n):
        name=f"s_{i}_{n}"
        result=literal(sum(vals[i:i+n],F(0)))
        intro=f"theorem {name} : terms {x} entries {i} {n} = {result} := by"
        if n<=32:
            pieces.extend([intro,"  decide +kernel"])
        else:
            k=n//2
            left,right=emit(i,k),emit(i+k,n-k)
            pieces.extend([intro,f"  rw [terms_split {x} entries {i} {k} {n-k}, {left}, {right}]", "  decide +kernel"])
        return name
    root=emit(0,x+1)
    pieces.extend([f"theorem cesaro : cesLo {x} = {literal(sum(vals,F(0)))} := by",
                   f"  rw [ces_terms, primes_eq, entries_eq]",f"  exact {root}",f"end W03Uniform.X{x}"])
    path.write_text('\n'.join(pieces)+'\n')


def observations(raw):
    obs={}
    for line in raw.splitlines():
        key,_,s=line.partition(' ')
        if key=='range':
            a,b=map(int,s.split());obs[a]={'a':a,'b':b}
        elif key in ('s1','s2','l1','l2','La','Lb','Pc'):
            n,d=map(int,s.split());obs[a][key]=F(n,d)
        elif key=='x':obs[a][key]=int(s)
    return obs


def generate_block(obs,path):
    a,b,x=obs['a'],obs['b'],obs['x']
    data=', '.join([str(x)]+[literal(obs[k]) for k in ('s1','s2','l1','l2','La','Lb','Pc')])
    path.write_text(f"""import Table{x}
namespace W03Uniform.B{a}
open LLS.Check W03Uniform
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 10000

def data : BD := ⟨{data}⟩
theorem threshold : (2 * logLo {a} 1024 * logLo {a} 1024).floor.toNat = {x} := by decide +kernel
theorem data_eq : mkBD 1024 {a} {b} = data := by
  unfold mkBD
  simp only [threshold, show {x} < NP by decide, ite_true, X{x}.cesaro]
  unfold data
  congr 1 <;> decide +kernel
theorem side : sideOK data = true := by decide +kernel
theorem budget : unifOK data = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem uniform_ok : unifOK (mkBD 1024 {a} {b}) = true := by rw [data_eq]; exact budget
theorem block_ok : blockOK 1024 {a} {b} = true := by
  exact via_uniform data_eq (by decide +kernel) (by decide +kernel) (by decide) side budget
#print axioms uniform_ok
#print axioms block_ok
end W03Uniform.B{a}
""")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('observations',type=Path)
    p.add_argument('start',type=int)
    args=p.parse_args()
    obs=observations(args.observations.read_text())[args.start]
    x=obs['x']
    generate_table(x,Path(f'Table{x}.lean'))
    generate_block(obs,Path(f"Block{args.start}.lean"))


if __name__=='__main__':
    main()
