"""Independent recount of the census of Theorem 3 witnesses for p <= 10^7 with PARI.

Needs the Python package cypari. Run: python3 check_census_pari.py
For every prime p = 3 mod 4, 3 < p <= 10^7, and every l in {3,...,23} with l not dividing 2pm, m = (p-1)/2:
count the pair if d = gcd over primes q | m of ord_q(l) exceeds 1 and the l-part of Cl(Q(sqrt(-p))) is not cyclic.
quadclassunit is proved correct only under GRH.
"""
from cypari import pari

pari.allocatemem(2 * 10 ** 8)
pari("""census(hi) = {my(L = [3,5,7,11,13,17,19,23], C = vector(8), n = 0, R = List());
 forprime(p = 5, hi, if(p % 4 != 3, next); n++;
  my(c = quadclassunit(-p)[2]); if(#c < 2, next);
  my(m = (p-1)/2, F = factor(m)[,1]);
  for(j = 1, 8, my(l = L[j]); if(c[2] % l || m % l == 0, next);
   my(d = 0); for(k = 1, #F, d = gcd(d, znorder(Mod(l, F[k]))));
   if(d > 1, C[j]++; if(#c >= 3 && c[3] % l == 0, listput(R, [p, l])))));
 [n, C, Vec(R)]}""".replace("\n", " "))
n, counts, rank3 = pari("census(10^7)")
print("primes:", n, "witnesses by l:", counts, "total:", sum(int(c) for c in counts), "l-rank 3:", rank3)
assert int(n) == 332397 and [int(c) for c in counts] == [1328, 240, 41, 14, 4, 2, 1, 0]
assert [int(r[0]) for r in rank3] == [4019207, 8124503, 9487991]
print("ok")
