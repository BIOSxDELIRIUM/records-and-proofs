module
public import FourfoldProof.FivefoldArithmetic
@[expose] public section

namespace FivefoldBridge
open FivefoldArithmetic

/-- Number of residues for a planar difference set of size n. -/
def orderV (n : Int) : Int := n*n-n+1

/--
Cleared, conditional Fourier estimate, NOT a theorem about complex Fourier transforms.
If b=|2E|=m(m+1)/2 and c is the number of ordered triples from (2E,2E,E)
summing to a chosen residue, the standard analytic Fourier estimate would give
  deficit ≤ b*T*√(n-1),
where deficit=b*L-2*v*c. When deficit is positive, squaring removes the radical.
This predicate explicitly assumes that sign-or-square bound. -/
def RepBound (n m b : Int) (c : Nat) : Prop :=
  let deficit := b*L n m-2*orderV n*(c:Int)
  deficit ≤ 0 ∨ deficit*deficit ≤ (n-1)*(b*T n m)*(b*T n m)

/-- The arithmetic criterion forces every nonnegative count satisfying
the assumed Fourier estimate to be strictly positive. -/
theorem criterion_rep_positive (n m b : Int) (c : Nat)
    (hb : 0 < b) (hL : 0 < L n m)
    (hP : (n-1)*T n m*T n m < L n m*L n m)
    (hBound : RepBound n m b c) : 0 < c := by
  by_cases hc : c=0
  · subst c
    have hpos : 0 < b*L n m := Int.mul_pos hb hL
    have h1 := Int.mul_lt_mul_of_pos_right hP hb
    have h2 := Int.mul_lt_mul_of_pos_right h1 hb
    have e1 : ((n-1)*T n m*T n m)*b*b=(n-1)*(b*T n m)*(b*T n m) := by
      grind only []
    have e2 : (L n m*L n m)*b*b=(b*L n m)*(b*L n m) := by
      grind only []
    have hbad : b*L n m ≤ 0 ∨
        (b*L n m)*(b*L n m) ≤ (n-1)*(b*T n m)*(b*T n m) := by
      simpa [RepBound] using hBound
    rcases hbad with ha|ha <;> omega
  · omega

/-- Conditional quarter-deletion coverage: if the count for each residue
satisfies the stated Fourier estimate, all counts are positive. This proves
the arithmetic implication only; it does not establish the estimate itself. -/
theorem quarter_counts_positive {S : Type} (n m b : Int) (count : S → Nat)
    (hn : 481 ≤ n) (hm : 3*n ≤ 4*m) (hmn : m ≤ n) (hb : 0 < b)
    (hB : 2*b=m*(m+1))
    (hBound : ∀ t : S, RepBound n m b (count t)) :
    ∀ t : S, 0 < count t := by
  obtain ⟨hL,hP⟩ := quarter_exact n m hn hm hmn
  intro t
  exact criterion_rep_positive n m b (count t) hb hL hP (hBound t)

#print axioms criterion_rep_positive
#print axioms quarter_counts_positive
end FivefoldBridge
