import RamseyC4K3_Local
import RamseyC4K3_MooreDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! An integer cut certificate. No enumeration of a hypothetical graph is used. -/
open Finset LocalCount
namespace CutCertificate
variable {V : Type*} [Fintype V] [DecidableEq V] (g : V → V → Prop) [DecidableRel g]

def entry (x y : V) : ℕ := if g x y then 1 else 0

/-- The number of neighbours of v in S. -/
def row (S : Finset V) (v : V) : ℕ := ∑ x ∈ S, entry g x v

def crossing (S : Finset V) : ℕ := ∑ v ∈ Sᶜ, row g S v

def common (x y : V) : ℕ := ∑ v : V, entry g x v * entry g y v

omit [Fintype V] in
lemma inner_even (H : C4Free g) (S : Finset V) : (∑ v ∈ S, row g S v) % 2 = 0 := by
  let P := (S ×ˢ S).filter (fun p => g p.2 p.1)
  have e : P.card = ∑ v ∈ S, row g S v := by
    unfold P row entry
    rw [← Finset.sum_product (f:=fun p : V × V => if g p.2 p.1 then (1:ℕ) else 0)]
    simp
  rw [← e]
  refine even_card_of_invol Prod.swap P ?_ ?_ (fun p _ => Prod.swap_swap p)
  · rintro ⟨x,y⟩ h
    simp [P] at h ⊢
    exact ⟨⟨h.1.2,h.1.1⟩,H.symm _ _ h.2⟩
  · rintro ⟨x,y⟩ h e
    simp [P] at h
    have hy : y = x := congrArg Prod.fst e
    exact H.ne_of_adj h.2 hy

lemma total {k : ℕ} (reg : ∀ x, (nb g x).card = k) (S : Finset V) :
    (∑ v ∈ S, row g S v) + crossing g S = S.card * k := by
  rw [crossing,Finset.sum_add_sum_compl]
  unfold row
  rw [sum_comm]
  have e : ∀ x : V, ∑ v : V, entry g x v = k := by
    intro x
    simpa [entry,nb] using reg x
  simp [e]

omit [DecidableEq V] in
lemma second (S : Finset V) :
    ∑ v : V, row g S v * row g S v = ∑ x ∈ S, ∑ y ∈ S, common g x y := by
  simp only [row,common,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  simp only [Nat.mul_comm (entry g x _)]

lemma common_bound {k : ℕ} (H : C4Free g)
    (tri : ∀ x y v, g x y → g y v → ¬g v x) (reg : ∀ x, (nb g x).card = k+1)
    (x y : V) :
    common g x y + entry g x y ≤ 1 + (if x=y then k else 0) := by
  have hc : common g x y = (nb g x ∩ nb g y).card := by
    have he : nb g x ∩ nb g y = univ.filter (fun v => g x v ∧ g y v) := by ext; simp
    rw [common,he]
    calc
      _ = ∑ v : V, if g x v ∧ g y v then 1 else 0 := by
        apply sum_congr rfl
        intro v _
        by_cases e : g x v <;> by_cases f : g y v <;> simp [entry,e,f]
      _ = _ := by simp
  rw [hc,entry]
  by_cases same : x=y
  · subst y
    simp [reg,H.irr,Nat.add_comm]
  rw [ite_eq_right same]
  by_cases edge : g x y
  · have emp : nb g x ∩ nb g y = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      simp at hv
      exact tri x y v edge hv.2 (H.symm _ _ hv.1)
    simp [emp,edge]
  rw [ite_eq_right edge,Nat.add_zero,Nat.add_zero,card_le_one]
  intro a ha b hb
  simp at ha hb
  exact H.common_uniq same ha.1 ha.2 hb.1 hb.2

theorem moments {k : ℕ} (H : C4Free g)
    (tri : ∀ x y v, g x y → g y v → ¬g v x) (reg : ∀ x, (nb g x).card = k+1)
    (S : Finset V) :
    (∑ v : V, row g S v * row g S v) + (∑ v ∈ S, row g S v) ≤
      S.card * (S.card + k) := by
  rw [second]
  unfold row
  rw [sum_comm (s:=S) (t:=S) (f:=fun v x => entry g x v),← sum_add_distrib]
  calc
    _ ≤ ∑ _x ∈ S, (S.card + k) := by
      apply sum_le_sum
      intro x hx
      rw [← sum_add_distrib]
      have key := Finset.sum_le_sum (s:=S) (fun y _ => common_bound g H tri reg x y)
      simpa [sum_add_distrib,hx] using key
    _ = _ := by simp

omit [Fintype V] [DecidableEq V] in
lemma tangent (f : V → ℕ) (S : Finset V) (a : ℕ) :
    (2*a+1) * (∑ x ∈ S, f x) ≤ (∑ x ∈ S, f x*f x) + S.card * (a*(a+1)) := by
  have eq : S.card * (a*(a+1)) = ∑ _x ∈ S, a*(a+1) := by simp
  rw [mul_sum,eq,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rcases le_or_gt (f x) a with e|e
  · nlinarith
  · have : a+1 ≤ f x := e
    nlinarith

theorem bound (H : C4Free g)
    (tri : ∀ x y v, g x y → g y v → ¬g v x) (reg : ∀ x, (nb g x).card = 57)
    (S : Finset V) (order : Fintype.card V = 3250) (side : S.card = 1610) :
    crossing g S ≤ 52772 := by
  have other : Sᶜ.card = 1640 := by rw [card_compl,order,side]
  have h₁ := total g reg S
  have h₂ := moments g (k:=56) H tri reg S
  have h₃ := tangent (row g S) S 24
  have h₄ := tangent (row g S) Sᶜ 32
  have h₅ := inner_even g H S
  rw [← Finset.sum_add_sum_compl S] at h₂
  unfold crossing at h₁ ⊢
  rw [side] at h₁ h₂ h₃
  rw [other] at h₄
  omega

theorem cut57 (G : SimpleGraph (Fin (57^2+1))) [DecidableRel G.Adj]
    (moore : IsMoore 57 G) (S : Finset (Fin (57^2+1))) (side : S.card = 1610) :
    crossing G.Adj S ≤ 52772 := by
  apply bound G.Adj ⟨fun _ _ e => e.symm,fun _ => G.irrefl,moore.2.2⟩ moore.2.1 _ S
    (by rw [Fintype.card_fin]; decide) side
  intro x
  have he : (↑(nb G.Adj x) : Set _) = G.neighborSet x := by ext; simp
  rw [← Set.ncard_coe_finset,he]
  exact moore.1 x

/-- Every crossing edge of g is either kept by h or deleted. -/
theorem accounting (h : V → V → Prop) [DecidableRel h] (S : Finset V) :
    crossing g S ≤ crossing h S + crossing (fun x y => g x y ∧ ¬h x y) S := by
  unfold crossing row
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases e : g x v <;> by_cases f : h x v <;> simp [entry,e,f]

/-- Only the supplied cut size in the input g is needed.  The conclusion counts
removed crossing edges, so it is also a lower bound for all removed edges. -/
theorem deletion57 (seed : Fin (57^2+1) → Fin (57^2+1) → Prop) [DecidableRel seed]
    (G : SimpleGraph (Fin (57^2+1))) [DecidableRel G.Adj] (moore : IsMoore 57 G)
    (S : Finset (Fin (57^2+1))) (side : S.card = 1610) :
    crossing seed S ≤ 52772 + crossing (fun x y => seed x y ∧ ¬G.Adj x y) S :=
  (accounting seed G.Adj S).trans (Nat.add_le_add_right (cut57 G moore S side) _)

theorem loss64440 (seed : Fin (57^2+1) → Fin (57^2+1) → Prop) [DecidableRel seed]
    (G : SimpleGraph (Fin (57^2+1))) [DecidableRel G.Adj] (moore : IsMoore 57 G)
    (S : Finset (Fin (57^2+1))) (side : S.card = 1610) (h : crossing seed S = 64440) :
    11668 ≤ crossing (fun x y => seed x y ∧ ¬G.Adj x y) S := by
  have := deletion57 seed G moore S side
  omega

#print axioms CutCertificate.cut57
#print axioms CutCertificate.deletion57
#print axioms CutCertificate.loss64440

end CutCertificate
