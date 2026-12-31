import RamseyNearTriangles
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Counting short walks in a simple graph. All sums are over the natural numbers.
These lemmas use neither a degree parity hypothesis nor a Ramsey hypothesis. -/
namespace MooreRepair
open Finset LocalCount NearMoore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of walks of length zero, one or two, with specified endpoints. -/
def walks (g : V → V → Prop) [DecidableRel g] (x y : V) : ℕ :=
  (nb g x ∩ nb g y).card + (if g x y then 1 else 0) + (if x = y then 1 else 0)

/-- Vertices below the target degree. -/
def short (g : V → V → Prop) [DecidableRel g] (k : ℕ) : Finset V :=
  univ.filter (fun x => deg g x < k)

structure Partial (g : V → V → Prop) [DecidableRel g] (k : ℕ) : Prop extends C4Free g where
  tri : ∀ {x y z}, g x y → g y z → g z x → False
  bound : ∀ x, deg g x ≤ k
  size : Fintype.card V = k*k+1

/-- A neighbour of v which already has full degree and whose other neighbours
also have full degree. The actual search can check this condition directly. -/
def Anchor (g : V → V → Prop) [DecidableRel g] (k : ℕ) (v w : V) : Prop :=
  g v w ∧ deg g w = k ∧ ∀ u, g w u → u ≠ v → deg g u = k

variable {g : V → V → Prop} [DecidableRel g] {k : ℕ}

omit [DecidableEq V] in
lemma mem_short {v : V} : v ∈ short g k ↔ deg g v < k := by simp [short]

lemma walk_symm (s : ∀ {x y}, g x y → g y x) (x y : V) :
    walks g x y = walks g y x := by
  have eq : g x y ↔ g y x := ⟨s,s⟩
  simp only [walks,eq,inter_comm (nb g x) (nb g y),eq_comm (a:=x) (b:=y)]

lemma shared (x : V) (S : Finset V) :
    (nb g x ∩ S).card = ∑ z ∈ S, if g x z then (1:ℕ) else 0 := by
  have e : S.filter (g x) = nb g x ∩ S := by ext z; simp [and_comm]
  simp only [sum_boole, Nat.cast_id, e]

/-- Counting walks one step longer, first from one end and then the other. -/
lemma turn (s : ∀ {x y}, g x y → g y x) (x y : V) :
    ∑ z ∈ nb g x, walks g y z = ∑ z ∈ nb g y, walks g x z := by
  have step : ∀ a b, ∑ z ∈ nb g a, walks g b z =
      (∑ z ∈ nb g a, ∑ t ∈ nb g b, if g z t then 1 else 0)
        + (nb g b ∩ nb g a).card + (if g a b then 1 else 0) := by
    intro a b
    simp only [walks,sum_add_distrib]
    rw [← shared (g:=g) b (nb g a), sum_ite_eq]
    simp only [mem_nb]
    congr 2
    apply sum_congr rfl
    intro z _
    rw [inter_comm,shared]
  rw [step,step,inter_comm (nb g y) (nb g x)]
  have e : g x y ↔ g y x := ⟨s,s⟩
  rw [if_congr e rfl rfl]
  congr 2
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro t _
  exact if_congr (show g t z ↔ g z t from ⟨s,s⟩) rfl rfl

lemma one_sum (g : V → V → Prop) [DecidableRel g] (x y : V) (k : ℕ) :
    (∑ z ∈ nb g x, (1 + if y = z then k else 0)) =
      deg g x + (if g x y then k else 0) := by
  simp [sum_add_distrib,sum_ite_eq,deg]

namespace Partial
variable (H : Partial g k)
include H

omit [DecidableEq V] in
lemma flip {x y : V} (h : g x y) : g y x := H.symm _ _ h

lemma ideal (x y : V) : walks g x y + (if y ∈ far g x then 1 else 0) =
    1 + (if x = y then deg g x else 0) := by
  by_cases eq : x = y
  · subst y
    simp [walks,deg,H.irr,mem_far,add_comm]
  have bound : (nb g x ∩ nb g y).card ≤ 1 := by
    rw [card_le_one]
    intro z hz t ht
    simp only [mem_inter,mem_nb] at hz ht
    exact H.common_uniq eq hz.1 hz.2 ht.1 ht.2
  by_cases e : g x y
  · have empty : nb g x ∩ nb g y = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      simp only [mem_inter,mem_nb] at hz
      exact H.tri e hz.2 (H.flip hz.1)
    simp [walks,eq,empty,e,mem_far]
  by_cases hf : y ∈ far g x
  · have empty : nb g x ∩ nb g y = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      simp only [mem_inter,mem_nb] at hz
      exact (mem_far.mp hf).2.2 z hz.1 (H.flip hz.2)
    simp [walks,eq,e,hf,empty]
  · obtain ⟨z,hz,hzy⟩ := NearMoore.Hyp.near hf (Ne.symm eq) e
    have pos := card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_nb.mpr hz,mem_nb.mpr (H.flip hzy)⟩⟩
    have one : (nb g x ∩ nb g y).card = 1 := by omega
    simp [walks,eq,e,hf,one]

lemma neighbourhood_sum (x y : V) :
    (∑ z ∈ nb g x, walks g y z) + (nb g x ∩ far g y).card =
      deg g x + (if g x y then deg g y else 0) := by
  rw [← one_sum g x y]
  have e : (nb g x ∩ far g y).card =
      ∑ z ∈ nb g x, if z ∈ far g y then (1:ℕ) else 0 := by
    have h : (nb g x).filter (· ∈ far g y) = nb g x ∩ far g y := by ext; simp
    simp only [sum_boole, Nat.cast_id,h]
  rw [e,← sum_add_distrib]
  exact sum_congr rfl (fun z _ => H.ideal y z)

lemma balance {x y : V} (hx : deg g x = k) (hy : deg g y = k) :
    (nb g x ∩ far g y).card = (nb g y ∩ far g x).card := by
  have h₁ := H.neighbourhood_sum x y
  have h₂ := H.neighbourhood_sum y x
  rw [turn H.flip,hx,hy,if_congr (show g x y ↔ g y x from ⟨H.flip,H.flip⟩) rfl rfl] at h₁
  rw [hx,hy] at h₂
  exact Nat.add_left_cancel (h₁.trans h₂.symm)

lemma row_count (v : V) :
    (∑ u ∈ nb g v, deg g u) + (far g v).card = k*k := by
  have h : ((nb g v).biUnion (Rof g v)).card + (far g v).card + deg g v = k * k := by
    have := card_sdiff_add_card_eq_card (C4Free.B_sub (adj:=g) v (nb g v))
    have := H.card_RR v
    have := H.size
    unfold far deg
    omega
  have e : (∑ u ∈ nb g v, deg g u) = ∑ u ∈ nb g v, ((Rof g v u).card + 1) := by
    apply sum_congr rfl
    intro u hu
    rw [mem_nb] at hu
    have hz : Mof g v u = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨huz,hvz⟩ := mem_Mof.mp hz
      exact H.tri hu huz (H.flip hvz)
    have t := H.deg_eq hu
    rw [hz,card_empty] at t
    unfold deg
    omega
  rw [card_biUnion (H.Rdisj v _ (Finset.Subset.refl _))] at h
  rw [e,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  unfold deg at h
  omega

lemma anchor_count {v w : V} (hw : Anchor g k v w) :
    (far g w).card + deg g v = k := by
  have hv := mem_nb.mpr (H.flip hw.1)
  have s := H.row_count w
  have e : (∑ u ∈ (nb g w).erase v, deg g u) = ((nb g w).erase v).card*k := by
    rw [sum_congr rfl (g:=fun _ => k) (fun u hu =>
      hw.2.2 u (mem_nb.mp (mem_erase.mp hu).2) (mem_erase.mp hu).1),sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [← add_sum_erase _ _ hv,e] at s
  have h : ((nb g w).erase v).card+1=k := (card_erase_add_one hv).trans hw.2.1
  have e' : ((nb g w).erase v).card*k+k=k*k := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,h]
  omega

lemma anchor_of_size (v : V) (h : ((short g k).erase v).card < deg g v) :
    ∃ w, Anchor g k v w := by
  by_contra! hm
  have tot : ∀ w ∈ nb g v, ∃ z ∈ (short g k).erase v, w = z ∨ g w z := by
    intro w hw
    have e := mem_nb.mp hw
    by_cases he : deg g w = k
    · have hn : ¬∀ z, g w z → z ≠ v → deg g z = k := fun h => hm w ⟨e,he,h⟩
      push Not at hn
      obtain ⟨z,hz,hzv,hl⟩ := hn
      exact ⟨z,mem_erase.mpr ⟨hzv,mem_short.mpr (lt_of_le_of_ne (H.bound z) hl)⟩,Or.inr hz⟩
    · exact ⟨w,mem_erase.mpr ⟨(H.ne_of_adj e).symm,mem_short.mpr
        (lt_of_le_of_ne (H.bound w) he)⟩,Or.inl rfl⟩
  apply h.not_ge
  apply NearMoore.fit (fun w z => w=z ∨ g w z) tot
  intro x hx y hy z hz ex ey
  have hn := (mem_erase.mp hz).1
  rw [mem_nb] at hx hy
  rcases ex with rfl|ex <;> rcases ey with h'|h'
  · exact h'.symm
  · exact (H.tri hy h' (H.flip hx)).elim
  · subst y
    exact (H.tri hx ex (H.flip hy)).elim
  · exact H.common_uniq hn (H.flip ex) hx (H.flip h') hy

lemma anchors (hd : (∑ v : V, (k - deg g v)) < k) (v : V) :
    ∃ w, Anchor g k v w := by
  apply H.anchor_of_size
  have small : (short g k).erase v ⊆ (univ : Finset V).erase v := erase_subset_erase _ (subset_univ _)
  have c : ((short g k).erase v).card ≤ ∑ x ∈ (univ : Finset V).erase v, (k-deg g x) := by
    calc
      _ = ∑ _x ∈ (short g k).erase v, (1:ℕ) := by simp
      _ ≤ ∑ x ∈ (short g k).erase v, (k-deg g x) := by
        apply sum_le_sum
        intro x hx
        have := mem_short.mp (mem_erase.mp hx).2
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg small (fun _ _ _ => Nat.zero_le _)
  rw [← add_sum_erase _ _ (mem_univ v)] at hd
  omega

end Partial
end MooreRepair
