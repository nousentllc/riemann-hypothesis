import math,json
P=[3,5,7,11,13,17,19,23,29,31];checks=0;moduli=0
for p in P:
 for n in range(p**3,1000001,p**3):
  moduli+=1
  for a in range(p):
   v=1+a*(n//(p*p));u=(1+a*(n//p))%n
   assert math.gcd(v,n)==1 and pow(v,p,n)==u
   checks+=1
neg=[]
for p,n,u in [(2,8,5),(3,9,4),(5,25,6),(7,49,8)]:
 assert u%(n//p)==1 and all(pow(v,p,n)!=u for v in range(n) if math.gcd(v,n)==1)
 neg.append({'p':p,'n':n,'u':u,'root_exists':False})
r={'bound':1000000,'primes':P,'moduli_prime_pairs':moduli,'root_checks':checks,'negative_controls':neg}
print(json.dumps(r,indent=2))
