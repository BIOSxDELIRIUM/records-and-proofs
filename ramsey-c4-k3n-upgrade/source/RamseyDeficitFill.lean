import RamseyDeficitBase

/-! The neighbourhood of an anchor determines all missing edges at its parent.
The completion is defined all at once, without backtracking. -/
namespace MooreRepair
open Finset LocalCount NearMoore

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Frame (g : V → V → Prop) [DecidableRel g] (k : ℕ) (w : V → V) : Prop
    extends Partial g k where
  witness : ∀ x, Anchor g k x (w x)

def fill (g : V → V → Prop) [DecidableRel g] (w : V → V) (x y : V) :=
  g x y ∨ y ∈ far g (w x)

instance fillDecidable (g : V → V → Prop) [DecidableRel g] (w : V → V) :
    DecidableRel (fill g w) :=
  fun x y => inferInstanceAs (Decidable (g x y ∨ y ∈ far g (w x)))

namespace Frame
variable {g : V → V → Prop} [DecidableRel g] {k : ℕ} {w : V → V} (H : Frame g k w)
include H

omit [DecidableEq V] in
lemma sees (x : V) : g (w x) x := H.flip (H.witness x).1
omit [DecidableEq V] in
lemma full (x : V) : deg g (w x) = k := (H.witness x).2.1

lemma far_symm {a b : V} (e : a ∈ far g b) : b ∈ far g a := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_far.mp e
  exact mem_far.mpr ⟨h₁.symm,fun h => h₂ (H.flip h),fun x hx h => h₃ x (H.flip h) (H.flip hx)⟩

lemma no_missing {x : V} (hx : deg g x = k) : far g (w x) = ∅ := by
  have := H.anchor_count (H.witness x)
  exact card_eq_zero.mp (by omega)

/-- Two vertices of full degree are never far apart. -/
lemma far_short {u v : V} (hu : deg g u = k) (f : v ∈ far g u) :
    deg g v < k := by
  have hm := H.balance (H.full v) hu
  have hv := H.bound v
  by_contra! h
  rw [H.no_missing (by omega : deg g v = k),inter_empty,card_empty] at hm
  have t := card_pos.mpr ⟨v,mem_inter.mpr ⟨mem_nb.mpr (H.sees v),f⟩⟩
  omega

lemma read_anchor {u : V} (hu : deg g u = k) (x : V) :
    (nb g (w x) ∩ far g u).card = if x ∈ far g u then 1 else 0 := by
  have eq : nb g (w x) ∩ far g u = ({x} : Finset V) ∩ far g u := by
    ext z
    rw [mem_inter,mem_nb,mem_inter,mem_singleton]
    constructor
    · rintro ⟨e,hz⟩
      refine ⟨?_,hz⟩
      by_contra hn
      exact (H.far_short hu hz).ne ((H.witness x).2.2 z e hn)
    · rintro ⟨rfl,h⟩
      exact ⟨H.sees _,h⟩
  rw [eq]
  by_cases h : x ∈ far g u <;> simp [h]

lemma new_symm (x y : V) : y ∈ far g (w x) ↔ x ∈ far g (w y) := by
  have e := H.balance (H.full y) (H.full x)
  rw [H.read_anchor (H.full x) y, H.read_anchor (H.full y) x] at e
  by_cases hy : y ∈ far g (w x) <;> by_cases hx : x ∈ far g (w y) <;> simp [hy,hx] at e ⊢

lemma symmetric {x y : V} (e : fill g w x y) : fill g w y x :=
  e.imp H.flip (H.new_symm x y).mp

lemma irreflexive (x : V) : ¬fill g w x x := by
  rintro (h|h)
  · exact H.irr _ h
  · exact (mem_far.mp h).2.1 (H.sees x)

lemma union_disjoint (x : V) : Disjoint (nb g x) (far g (w x)) := by
  rw [Finset.disjoint_left]
  exact fun z hz f => (mem_far.mp f).2.2 x (H.sees x) (mem_nb.mp hz)

omit H in
lemma filled_nb (x : V) : nb (fill g w) x = nb g x ∪ far g (w x) := by
  ext y
  simp [fill]

lemma regular (x : V) : deg (fill g w) x = k := by
  unfold deg
  rw [filled_nb,card_union_of_disjoint (H.union_disjoint x),Nat.add_comm]
  exact H.anchor_count (H.witness x)

lemma same_nb {x : V} (hx : deg g x = k) : nb (fill g w) x = nb g x := by
  rw [filled_nb,H.no_missing hx,union_empty]

lemma same_edge {x : V} (hx : deg g x = k) (y : V) : fill g w x y ↔ g x y := by
  simpa only [mem_nb] using (show y ∈ nb (fill g w) x ↔ y ∈ nb g x by rw [H.same_nb hx])

/-- A row which was already full now counts one short walk to every other vertex. -/
lemma full_walks {x : V} (hx : deg g x = k) (y : V) :
    walks (fill g w) x y = 1 + (if x = y then k else 0) := by
  have b := H.balance hx (H.full y)
  rw [H.read_anchor hx] at b
  have du : Disjoint (nb g x ∩ nb g y) (nb g x ∩ far g (w y)) :=
    (H.union_disjoint y).mono inter_subset_right inter_subset_right
  have e := H.ideal x y
  unfold walks at e ⊢
  rw [H.same_nb hx,filled_nb,inter_union_distrib_left,card_union_of_disjoint du,
    if_congr (H.same_edge hx y) rfl rfl,b]
  rw [hx] at e
  omega

/-- Propagate a full row through a single anchor edge.
All terms but one have already been determined. -/
lemma all_walks (x y : V) : walks (fill g w) x y = 1 + (if x = y then k else 0) := by
  have e := turn (g:=fill g w) (fun h => H.symmetric h) (w x) y
  have f : (∑ z ∈ nb (fill g w) y, walks (fill g w) (w x) z) =
      ∑ z ∈ nb (fill g w) (w x), (1 + if y = z then k else 0) := by
    rw [sum_congr rfl (g:=fun z => 1 + if w x = z then k else 0)
      (fun z _ => H.full_walks (H.full x) z), one_sum,one_sum,H.regular,H.regular]
    exact congrArg (fun n : ℕ => k+n)
      (if_congr (show fill g w y (w x) ↔ fill g w (w x) y from ⟨H.symmetric,H.symmetric⟩) rfl rfl)
  rw [f] at e
  have hx : x ∈ nb (fill g w) (w x) := mem_nb.mpr (Or.inl (H.sees x))
  rw [← add_sum_erase _ _ hx,← add_sum_erase _ (fun z => 1 + if y = z then k else 0) hx] at e
  have h : (∑ z ∈ (nb (fill g w) (w x)).erase x, walks (fill g w) y z) =
      ∑ z ∈ (nb (fill g w) (w x)).erase x, (1 + if y = z then k else 0) := by
    apply sum_congr rfl
    intro z hz
    rw [mem_erase, H.same_nb (H.full x),mem_nb] at hz
    have hz' := (H.witness x).2.2 z hz.2 hz.1
    rw [walk_symm (g:=fill g w) (fun h => H.symmetric h),H.full_walks hz',if_congr (eq_comm (a:=z) (b:=y)) rfl rfl]
  rw [h] at e
  rw [walk_symm (g:=fill g w) (fun h => H.symmetric h),if_congr (eq_comm (a:=x) (b:=y)) rfl rfl]
  exact Nat.add_right_cancel e

end Frame
end MooreRepair
