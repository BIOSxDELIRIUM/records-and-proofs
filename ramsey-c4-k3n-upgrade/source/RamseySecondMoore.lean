import RamseyNearComplete
import RamseyExcessBounds

/-! The second Moore threshold for C₄ versus K_{3,n}. This file uses the quantifier
definition of the Ramsey number. The Mathlib presentation is in RamseySecondGraph. -/

open LocalCount Finset

namespace NearMoore

/-- Every original edge is retained, and at most one unordered pair is added. -/
def OneAway {V : Type*} (g : V → V → Prop) (M : SimpleGraph V) : Prop :=
  (∀ x y, g x y → M.Adj x y) ∧
    ∀ x y z w, M.Adj x y → ¬g x y → M.Adj z w → ¬g z w →
      (x = z ∧ y = w) ∨ (x = w ∧ y = z)

def Good {V : Type*} (g : V → V → Prop) (n : ℕ) : Prop :=
  (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    g a b ∧ g b c ∧ g c d ∧ g d a) ∧
  (¬ ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset V, S.card = n ∧
    ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ g a x ∧ ¬ g b x ∧ ¬ g c x)

theorem hyp_of_good {k : ℕ} (hk : 5 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    {g : V → V → Prop} [DecidableRel g] (ho : Fintype.card V = k*k+1)
    (hs : ∀ x y, g x y → g y x) (hi : ∀ x, ¬g x x)
    (h : Good g (k*k-3*k+4)) : Hyp g k := by
  refine ⟨c4Free_of_noC4 hs hi h.1,?_,hk,ho⟩
  intro a b c hab hac hbc
  have := bigU_of_noK3 h.2 hab hac hbc
  have : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
  omega

theorem Hyp.oneAway {k : ℕ} {g : Fin (k^2+1) → Fin (k^2+1) → Prop} [DecidableRel g]
    (H : Hyp g k) : ∃ M : SimpleGraph (Fin (k^2+1)), IsMoore k M ∧ OneAway g M := by
  obtain ⟨M,hM,h⟩ := H.complete (Equiv.refl _)
  change ∀ x y, M.Adj x y ↔ joinLow g k x y at h
  refine ⟨M,hM,fun x y e => (h x y).mpr (Or.inl e),?_⟩
  intro x y z w e he f hf
  obtain ⟨hn,hx,hy⟩ := ((h x y).mp e).resolve_left he
  obtain ⟨hn',hz,hw⟩ := ((h z w).mp f).resolve_left hf
  have h₁ := mem_low.mpr hz
  have h₂ := mem_low.mpr hw
  rw [H.low_two hx hy hn,mem_insert,mem_singleton] at h₁ h₂
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact (hn' (h₁.trans h₂.symm)).elim
  · exact Or.inl ⟨h₁.symm,h₂.symm⟩
  · exact Or.inr ⟨h₂.symm,h₁.symm⟩
  · exact (hn' (h₁.trans h₂.symm)).elim

/-- Any K(3,n) in the complement after deleting one edge leaves a K(3,n−1)
in the original complement. -/
lemma shrink {V : Type*} {g : V → V → Prop} {M : SimpleGraph V} (e : OneAway g M)
    {n : ℕ} {a b c : V} {S : Finset V} (hs : S.card = n+1)
    (h : ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬g a x ∧ ¬g b x ∧ ¬g c x) :
    ∃ T : Finset V, T.card = n ∧ ∀ x ∈ T, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧
      ¬ M.Adj a x ∧ ¬ M.Adj b x ∧ ¬ M.Adj c x := by
  classical
  let bad := fun x => M.Adj a x ∨ M.Adj b x ∨ M.Adj c x
  have uniq : ∀ x ∈ S, ∀ y ∈ S, bad x → bad y → x = y := by
    have pick : ∀ x ∈ S, bad x → ∃ u, M.Adj u x ∧ ¬g u x ∧ ∀ y ∈ S, y ≠ u := by
      intro x hx hb
      rcases hb with ha|hb|hc
      · exact ⟨a,ha,(h x hx).2.2.2.1,fun y hy => (h y hy).1⟩
      · exact ⟨b,hb,(h x hx).2.2.2.2.1,fun y hy => (h y hy).2.1⟩
      · exact ⟨c,hc,(h x hx).2.2.2.2.2,fun y hy => (h y hy).2.2.1⟩
    intro x hx y hy bx by'
    obtain ⟨u,eu,nu,ou⟩ := pick x hx bx
    obtain ⟨v,ev,nv,_⟩ := pick y hy by'
    rcases e.2 u x v y eu nu ev nv with he|he
    · exact he.2
    · exact (ou y hy he.1.symm).elim
  obtain ⟨z,hz,hbad⟩ : ∃ z ∈ S, ∀ x ∈ S, bad x → x = z := by
    by_cases he : ∃ z ∈ S, bad z
    · obtain ⟨z,hz,hb⟩ := he
      exact ⟨z,hz,fun x hx b => uniq x hx z hz b hb⟩
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨z,hz,fun x hx b => (he ⟨x,hx,b⟩).elim⟩
  refine ⟨S.erase z,by rw [card_erase_of_mem hz,hs,Nat.add_sub_cancel],?_⟩
  intro x hx
  rw [mem_erase] at hx
  obtain ⟨h₁,h₂,h₃,-⟩ := h x hx.2
  have nbx : ¬bad x := fun hb => hx.1 (hbad x hx.2 hb)
  exact ⟨h₁,h₂,h₃,fun h => nbx (Or.inl h),fun h => nbx (Or.inr (Or.inl h)),
    fun h => nbx (Or.inr (Or.inr h))⟩

theorem good_of_completion {k : ℕ} (hk : 5 ≤ k) {g : Fin (k^2+1) → Fin (k^2+1) → Prop}
    {M : SimpleGraph (Fin (k^2+1))} (hm : IsMoore k M) (e : OneAway g M) :
    Good g (k*k-3*k+4) := by
  constructor
  · rintro ⟨a,b,c,d,-,hac,-,-,hbd,-,h₁,h₂,h₃,h₄⟩
    exact hm.2.2 a b c d hac hbd (e.1 _ _ h₁) (e.1 _ _ h₂) (e.1 _ _ h₃) (e.1 _ _ h₄)
  · rintro ⟨a,b,c,hab,hac,hbc,S,hS,h⟩
    obtain ⟨T,hT,ht⟩ := shrink (n:=k*k-3*k+3) e hS h
    have hreg : IsRegularGirth5 (k-1+1) M := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hm
    have le : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
    exact noK3_of_regular (n:=k*k-3*k+3) hreg (by rw [sq]; omega) ⟨a,b,c,hab,hac,hbc,T,hT,ht⟩

theorem classify (k : ℕ) (hk : 5 ≤ k) (g : Fin (k^2+1) → Fin (k^2+1) → Prop)
    (hs : ∀ x y, g x y → g y x) (hi : ∀ x, ¬g x x) :
    Good g (k*k-3*k+4) ↔
      ∃ M : SimpleGraph (Fin (k^2+1)), IsMoore k M ∧ OneAway g M := by
  classical
  constructor
  · intro h
    exact (hyp_of_good hk (by rw [Fintype.card_fin,sq]) hs hi h).oneAway
  · rintro ⟨M,hM,he⟩
    exact good_of_completion hk hM he

theorem of_not_arrows (k : ℕ) (hk : 5 ≤ k)
    (h : ¬ Arrows (k*k+1) (k*k-3*k+4)) : MooreExists k := by
  rw [show k*k+1 = k^2+1 by rw [sq]] at h
  simp only [Arrows, not_forall, not_or] at h
  obtain ⟨g,hs,hi,h₁,h₂⟩ := h
  obtain ⟨M,hM,-⟩ := (classify k hk g hs hi).mp ⟨h₁,h₂⟩
  exact ⟨M,hM⟩

theorem second (k : ℕ) (hk : 5 ≤ k) :
    (ramseyC4K3 (k*k-3*k+4) = k*k+2 ↔ MooreExists k) ∧
    (¬ MooreExists k → ramseyC4K3 (k*k-3*k+4) ≤ k*k+1) :=
  second_moore_transfer k (by omega) (of_not_arrows k hk)

theorem second_57 : (ramseyC4K3 3082 = 3251 ↔ MooreExists 57) ∧
    (¬ MooreExists 57 → ramseyC4K3 3082 ≤ 3250) :=
  second 57 (by decide)

#print axioms classify
#print axioms second
#print axioms second_57

end NearMoore
