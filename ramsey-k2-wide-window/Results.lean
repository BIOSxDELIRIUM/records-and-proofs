import Exact
import Seeds

namespace BiRamsey.Ordinary
open SumColour

/-- A set of r+m residues in the cyclic group of order r+b+2m whose
    nonzero shifts overlap it in at most r positions proves sharpness. -/
theorem sharpSum (r b m mask n : Nat) (lo : 3≤r) (ord : r≤b) (prod : r*b=m^2+1)
    (seed : Design (r+b+2*m) mask (r+m) r) :
    Forced n (r+1) (b+1) ↔ r+b+2*m+1≤n := by
  refine ⟨?_,square_plus_one r b m n lo ord prod⟩
  intro h
  apply Nat.le_of_not_lt;intro below
  exact lower (graph _ mask) (sumGraph seed (b:=b) (by omega))
    (show n≤r+b+2*m by omega) h

theorem exact30Sum (n : Nat) : Forced n 6 11 ↔ 30≤n :=
  sharpSum 5 10 7 seed29 n (by decide) (by decide) (by decide) design29

/-- R(K₂,₆,K₂,₁₄) = 35, with a sum colouring below and a structural
    upper proof that applies to arbitrary complete-host colourings. -/
theorem exact35 (n : Nat) : Forced n 6 14 ↔ 35≤n :=
  sharpSum 5 13 8 seed34 n (by decide) (by decide) (by decide) design34

/-- The two order-29 examples have different red degree profiles. -/
theorem differentProfiles :
    degree Zarco29.graph.a (List.range 29) 28=14 ∧
    ∀ i ∈ List.range 29, degree (graph 29 seed29).a (List.range 29) i ≤ 12 := by
  constructor
  · decide +kernel
  intro i hi
  rw [←rowTotal design29 (List.mem_range.mp hi)]
  apply mono;intro j _
  change red 29 seed29 i j ≤ inc 29 seed29 i j
  unfold red;split <;> omega

/-- The square E=225 is handled inside the general theorem. -/
theorem formerlySquare : Forced 306 18 179 :=
  square_plus_one 17 178 55 306 (by decide) (by decide) (by decide) (by decide)

/-- A family with fixed r and arbitrarily large ratio m/r. -/
theorem fixedFive (k : Nat) :
    Forced (5+(5*k*k+14*k+10)+2*(5*k+7)+1) 6 (5*k*k+14*k+11) := by
  have h : 5*(5*k*k+14*k+10)=(5*k+7)^2+1 := by rw [Nat.pow_two];grind
  exact square_plus_one 5 _ _ _ (by decide) (by omega) h (Nat.le_refl _)

end BiRamsey.Ordinary

#print axioms BiRamsey.Ordinary.sharpSum
#print axioms BiRamsey.Ordinary.exact30Sum
#print axioms BiRamsey.Ordinary.exact35
#print axioms BiRamsey.Ordinary.differentProfiles
#print axioms BiRamsey.Ordinary.formerlySquare
#print axioms BiRamsey.Ordinary.fixedFive
