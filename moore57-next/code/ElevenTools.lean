import DoubleCount
open Finset LocalCount K4 Km SimpleGraph
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g] {n : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma at_nine (D : Finset V) (b : V → ℕ) (h : ∀ x ∈ D, b x ≤ 9) :
    (∑ x ∈ D, b x) ≤ 8*D.card + (D.filter (fun x => b x=9)).card := by
  rw [card_filter,show 8*D.card=∑ _x ∈ D, (8:ℕ) by simp [mul_comm],←sum_add_distrib]
  exact sum_le_sum (fun x hx => by have := h x hx;split <;> omega)

omit [Fintype V] [DecidableEq V] in
lemma charged (D : Finset V) (a b : V → ℕ)
    (h : ∀ x ∈ D, 49 ≤ a x) (h' : ∀ x ∈ D, b x=9 → 50 ≤ a x) :
    2352*D.card + 98*(D.filter (fun x => b x=9)).card ≤ ∑ x ∈ D, fare (a x) := by
  rw [card_filter,show 2352*D.card=∑ _x ∈ D, (2352:ℕ) by simp [mul_comm],
      mul_sum,←sum_add_distrib]
  refine sum_le_sum (fun x hx => ?_)
  by_cases e : b x=9
  · rw [ite_eq_left e]
    exact fare_le (h' x hx e)
  · rw [ite_eq_right e]
    exact fare_le (h x hx)

lemma few_low (H : C4Free g) {U T R : Finset V} (sub : R ⊆ U)
    (dis : Disjoint U T) (ind : ∀ x ∈ R, ∀ y ∈ R, ¬g x y)
    (cnt : 443 ≤ R.card) (hu : U.card ≤ 2770) (ht : T.card ≤ 473)
    (m : 48*R.card ≤ (∑ x ∈ R, degIn g U x)+1)
    (k : 7*R.card+433 ≤ ∑ x ∈ R, degIn g T x) : False := by
  have link : ∀ x ∈ R, degIn g U x = degIn g (U \ R) x := by
    intro x hx
    have b : nb g x ∩ U = nb g x ∩ (U \ R) := by
      ext y
      simp only [mem_inter,mem_sdiff,mem_nb]
      exact ⟨fun e => ⟨e.1,e.2,fun hy => ind x hx y hy e.1⟩,fun e => ⟨e.1,e.2.1⟩⟩
    unfold degIn
    rw [b]
  rw [sum_congr rfl link,turn H R (U \ R)] at m
  rw [turn H R T] at k
  refine sparseness cnt hu ht (card_le_card sub) ?_
  intro i j
  have b := splitCost H (U \ R) T R (dis.mono_left sdiff_subset)
  have t := line (U \ R) (degIn g R) i
  have u := line T (degIn g R) j
  have l := (Nat.mul_le_mul_left (2*i) (show 48*R.card-1 ≤ ∑ v ∈ U \ R, degIn g R v by omega)).trans t
  have r := (Nat.mul_le_mul_left (2*j) k).trans u
  rw [card_sdiff_of_subset sub] at l
  omega

lemma saturated (H : C4Free g) (A : Wide g (9+2) n)
    (S : Finset V) (cs : S.card=9) (hx : n ≤ 2674) (large : n+96 ≤ (cov g S)ᶜ.card)
    (x : V) (h : x ∈ (cov g S)ᶜ) (hs : 47 ≤ degIn g (cov g S)ᶜ x)
    (b : degIn g (cov g S \ S) x=9) :
    50 ≤ degIn g (cov g S)ᶜ x ∧
       (n+97 ≤ (cov g S)ᶜ.card → 54 ≤ degIn g (cov g S)ᶜ x) := by
  have y := star H A S cs h
  dsimp only at y
  rw [degree_split H S h,b] at y
  generalize (cov g S)ᶜ.card = L at large y ⊢
  generalize degIn g (cov g S)ᶜ x = z at hs y ⊢
  constructor
  · by_contra! bad
    have p : z*z + 47*49 ≤ (47+49)*z := by nlinarith only [hs,show z ≤ 49 from Nat.le_of_lt_succ bad]
    have t := Nat.mul_le_mul_left (z+8) large
    nlinarith only [p,t,y,hx,hs]
  · intro far
    by_contra! bad
    have p : z*z + 47*53 ≤ (47+53)*z := by nlinarith only [hs,show z ≤ 53 from Nat.le_of_lt_succ bad]
    have t := Nat.mul_le_mul_left (z+8) far
    nlinarith only [p,t,y,hx,hs]

lemma pair_layers (H : C4Free g) (A : Wide g (9+2) n) (S : Finset V) (cs : S.card=9)
    (k : ℕ) (large : n+2*k ≤ (cov g S)ᶜ.card) :
    let U := (cov g S)ᶜ
    let T := cov g S \ S
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 2*k ≤ degIn g U x + degIn g U y + 1) ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2*(k+1) ≤ degIn g U x + degIn g U y + 1) := by
  intro U T
  constructor
  · intro x hx y hy ne
    have z := add_pair H A S cs
      (show x ∉ S from fun h => mem_compl.mp hx (subset_cov _ h))
      (show y ∉ S from fun h => mem_compl.mp hy (subset_cov _ h)) ne
    dsimp only at z
    rw [ite_eq_left hx,ite_eq_left hy] at z
    unfold U;omega
  · intro x hx y hy ne
    have z := add_pair H A S cs (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 ne
    dsimp only at z
    rw [ite_eq_right (notMem_compl.mpr (mem_sdiff.mp hx).1),
        ite_eq_right (notMem_compl.mpr (mem_sdiff.mp hy).1)] at z
    unfold U;omega

end OddStep
