import RamseyC4K3_Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The counting step of the lower bound

`P` is a finite set of points with a symmetric relation `o` ("orthogonal") such that

* there are `q² + q + 1` points,
* every point is orthogonal to exactly `q + 1` points,
* two different points have at most one common orthogonal point,
* `s₁, s₂, s₃` are three points with the following property: if `a, b, c` are further points and each
  of `a, b, c, s₁, s₂, s₃` is orthogonal to one of `a, b, c`, then `a, b, c` have a common orthogonal
  point.

Deleting `s₁, s₂, s₃` and joining different orthogonal points gives a graph on at least `q² + q - 2`
vertices without `C₄` and without `K_{3,(q-1)²}` in the complement.
-/

open Finset

theorem not_arrows_of_polarity {P : Type*} [Fintype P] (q : ℕ) (hq : 1 ≤ q) (o : P → P → Prop)
    (hsymm : ∀ x y, o x y → o y x)
    (hP : Fintype.card P = q ^ 2 + q + 1)
    (hline : ∀ x, Nat.card {y : P // o x y} = q + 1)
    (hmeet : ∀ a b c d, o a c → o b c → o a d → o b d → a = b ∨ c = d)
    (s₁ s₂ s₃ : P)
    (hS : ∀ a b c : P, (a ≠ s₁ ∧ a ≠ s₂ ∧ a ≠ s₃) → (b ≠ s₁ ∧ b ≠ s₂ ∧ b ≠ s₃) →
      (c ≠ s₁ ∧ c ≠ s₂ ∧ c ≠ s₃) →
      (o a a ∨ o b a ∨ o c a) → (o a b ∨ o b b ∨ o c b) → (o a c ∨ o b c ∨ o c c) →
      (o a s₁ ∨ o b s₁ ∨ o c s₁) → (o a s₂ ∨ o b s₂ ∨ o c s₂) →
      (o a s₃ ∨ o b s₃ ∨ o c s₃) → ∃ z, o a z ∧ o b z ∧ o c z) :
    ¬ Arrows (q ^ 2 + q - 2) ((q - 1) ^ 2) := by
  classical
  intro h
  let V := {x : P // x ≠ s₁ ∧ x ≠ s₂ ∧ x ≠ s₃}
  have hV : q ^ 2 + q - 2 ≤ Fintype.card V := by
    have h1 : Fintype.card V = (({s₁, s₂, s₃} : Finset P)ᶜ).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp
    have h2 := card_compl ({s₁, s₂, s₃} : Finset P)
    have h3 : ({s₁, s₂, s₃} : Finset P).card ≤ 3 := card_le_three
    omega
  rcases h.transfer (V := V) hV (fun x y => x ≠ y ∧ o x.1 y.1)
      (fun x y hxy => ⟨hxy.1.symm, hsymm _ _ hxy.2⟩) (fun x hx => hx.1 rfl) with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩ |
    ⟨a, b, c, hab, hac, hbc, S, hS1, hS2⟩
  · -- a 4-cycle `a b c d` would give two points with two common orthogonal points
    rcases hmeet a.1 c.1 b.1 d.1 h1.2 (hsymm _ _ h2.2) (hsymm _ _ h4.2) h3.2 with h | h
    · exact hac (Subtype.ext h)
    · exact hbd (Subtype.ext h)
  · let L : P → Finset P := fun x => univ.filter (fun y => o x y)
    have hL : ∀ x, (L x).card = q + 1 := by
      intro x
      rw [← hline x, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hLL : ∀ x y, x ≠ y → (L x ∩ L y).card ≤ 1 := by
      intro x y hxy
      rw [Finset.card_le_one]
      intro u hu v hv
      simp only [L, mem_inter, mem_filter, mem_univ, true_and] at hu hv
      exact (hmeet x y u v hu.1 hu.2 hv.1 hv.2).resolve_left hxy
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hac' : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
    have hbc' : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
    let U : Finset P := (L a.1 ∪ L b.1) ∪ L c.1
    have memU : ∀ z, z ∈ U ↔ (o a.1 z ∨ o b.1 z ∨ o c.1 z) := by
      intro z
      simp only [U, L, mem_union, mem_filter, mem_univ, true_and, or_assoc]
    let S' : Finset P := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS'U : ∀ x ∈ S', x ∉ U := by
      intro x hx hxU
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS2 w hw
      rcases (memU _).mp hxU with h | h | h
      · exact h4 ⟨h1.symm, h⟩
      · exact h5 ⟨h2.symm, h⟩
      · exact h6 ⟨h3.symm, h⟩
    have e1 := card_union_add_card_inter (L a.1) (L b.1)
    have e2 := card_union_add_card_inter (L a.1 ∪ L b.1) (L c.1)
    have f1 := hLL _ _ hab'
    have f2 := hLL _ _ hac'
    have f3 := hLL _ _ hbc'
    have g1 := hL a.1
    have g2 := hL b.1
    have g3 := hL c.1
    have hUdef : U.card = ((L a.1 ∪ L b.1) ∪ L c.1).card := rfl
    -- a set `X` with at least `3q + 1` points and disjoint from `S`
    obtain ⟨X, hX, hXd⟩ : ∃ X : Finset P, 3 * q + 1 ≤ X.card ∧ Disjoint S' X := by
      by_cases hcon : ∃ z, z ∉ U ∧ z ∉ S'
      · -- one of the points outside `S` lies outside `U`
        obtain ⟨z, hzU, hzS⟩ := hcon
        refine ⟨insert z U, ?_, ?_⟩
        · have e3 : ((L a.1 ∪ L b.1) ∩ L c.1).card ≤
              (L a.1 ∩ L c.1).card + (L b.1 ∩ L c.1).card := by
            rw [union_inter_distrib_right]
            exact card_union_le _ _
          rw [card_insert_of_notMem hzU]
          omega
        · rw [disjoint_left]
          intro x hx hx'
          rcases mem_insert.mp hx' with rfl | hxU
          · exact hzS hx
          · exact hS'U x hx hxU
      · -- otherwise all of `a, b, c, s₁, s₂, s₃` lie in `U`, and `a, b, c` have a common point
        have key : ∀ z, (∀ w ∈ S, w.1 ≠ z) → (o a.1 z ∨ o b.1 z ∨ o c.1 z) := by
          intro z hz
          by_contra hzU
          refine hcon ⟨z, fun h => hzU ((memU z).mp h), fun hmem => ?_⟩
          obtain ⟨w, hw, hwz⟩ := mem_map.mp hmem
          exact hz w hw hwz
        obtain ⟨z, hz1, hz2, hz3⟩ := hS a.1 b.1 c.1 a.2 b.2 c.2
          (key _ fun w hw e => (hS2 w hw).1 (Subtype.ext e))
          (key _ fun w hw e => (hS2 w hw).2.1 (Subtype.ext e))
          (key _ fun w hw e => (hS2 w hw).2.2.1 (Subtype.ext e))
          (key _ fun w _ e => w.2.1 e) (key _ fun w _ e => w.2.2.1 e)
          (key _ fun w _ e => w.2.2.2 e)
        refine ⟨U, ?_, disjoint_left.mpr hS'U⟩
        have e3 := card_union_add_card_inter (L a.1 ∩ L c.1) (L b.1 ∩ L c.1)
        have e4 : 0 < ((L a.1 ∩ L c.1) ∩ (L b.1 ∩ L c.1)).card := by
          refine card_pos.mpr ⟨z, ?_⟩
          simp only [L, mem_inter, mem_filter, mem_univ, true_and]
          exact ⟨⟨hz1, hz3⟩, hz2, hz3⟩
        rw [← union_inter_distrib_right] at e3
        omega
    have hle := card_le_univ (S' ∪ X)
    rw [card_union_of_disjoint hXd, card_map, hS1, hP] at hle
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_two, Nat.pow_two] at hle
    have k : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    omega
