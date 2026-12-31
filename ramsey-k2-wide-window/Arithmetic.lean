/- Rational numerical middle lemmas. Inputs and proof boundaries in README. -/
namespace RationalMiddle

variable {V : Type}
def Z (L : List V) (f : V → Int) := (L.map f).sum

theorem cons (v : V) (L : List V) (f : V → Int) :
    Z (v::L) f = f v + Z L f := by simp [Z]

theorem product_parity {s x y t : Int} (hs : s % 2 = 1) (balance : s*x = t*y) :
    x*y % 2 = x % 2 := by
  have h := congrArg (fun z : Int => z%2) balance
  change (s*x)%2 = (t*y)%2 at h
  rw [Int.mul_emod s x, Int.mul_emod t y, hs, Int.one_mul] at h
  rw [Int.mul_emod x y]
  rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with hy|hy
  · rw [hy,Int.mul_zero] at h
    rw [hy,Int.mul_zero]
    omega
  · rw [hy,Int.mul_one]; omega

theorem row_parity {s : Int} (hs : s%2=1) {L : List V} {x y t : V → Int}
    (h : ∀ i ∈ L, s*x i = t i*y i) :
    Z L (fun i => x i * y i) % 2 = Z L x % 2 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hi := product_parity hs (h i (by simp))
    have ht := ih (fun j hj => h j (by simp [hj]))
    rw [cons,cons]
    omega

theorem odd_square {x : Int} (h : x%2=1) : (x*x)%8=1 := by
  rw [Int.mul_emod]
  rcases (show x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 by omega)
    with a|a|a|a <;> rw [a] <;> decide

/-- L indexes the other components, x,y are half the opposite block sums,
    s,t are the half orders, d is the diagonal quotient entry. -/
theorem diag_residue {q d s : Int} (hq : q%2=1) (hs : s%2=1)
    (L : List V) (x y t : V → Int)
    (balance : ∀ i ∈ L, s*x i = t i*y i)
    (row : d + 2 * Z L x = -q)
    (norm : d*d + 4 * Z L (fun i => x i * y i) = q*q) :
    (d+q)%4 = 0 := by
  have hd : d%2=1 := by omega
  have h1 := odd_square hd
  have h2 := odd_square hq
  have h3 := row_parity hs balance
  omega

end RationalMiddle

#print axioms RationalMiddle.cons
#print axioms RationalMiddle.product_parity
#print axioms RationalMiddle.row_parity
#print axioms RationalMiddle.odd_square
#print axioms RationalMiddle.diag_residue
