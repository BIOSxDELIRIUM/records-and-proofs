import RamseyNearFar
import RamseyExcessOne
import RamseyC4K3_MooreExtend

/-! Complete the low vertices by one new vertex (the impossible excess-one graph)
or by inserting at most one edge. -/

namespace NearMoore

open Finset LocalCount MooreC

/-- Relabel a finite graph on a convenient vertex type. -/
theorem regular_of_rel {W : Type*} [Fintype W] {d n : ℕ} (e : W ≃ Fin n)
    (adj : W → W → Prop) [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hreg : ∀ x, (Finset.univ.filter (adj x)).card = d)
    (htri : ∀ a b c, adj a b → adj b c → ¬ adj c a)
    (hC4 : ∀ a b c d, a ≠ c → b ≠ d → adj a b → adj b c → adj c d → ¬ adj d a) :
    RegularGirth5 d n := by
  refine ⟨{ Adj := fun x y => adj (e.symm x) (e.symm y)
            symm := ⟨fun x y => hsymm _ _⟩
            loopless := ⟨fun x => hirr _⟩ }, ?_, ?_, ?_⟩
  · intro v
    have h1 : {y | adj (e.symm v) (e.symm y)} =
          (((Finset.univ.filter (adj (e.symm v))).map e.toEmbedding : Finset _) : Set _) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨e.symm y,h,e.apply_symm_apply y⟩,by
        rintro ⟨x,hx,rfl⟩
        rwa [e.symm_apply_apply]⟩
    change Set.ncard {y | adj (e.symm v) (e.symm y)} = d
    rw [h1, Set.ncard_coe_finset, Finset.card_map, hreg]
  · exact fun a b c h1 h2 => htri _ _ _ h1 h2
  · exact fun a b c d' hac hbd h1 h2 h3 =>
      hC4 _ _ _ _ (e.symm.injective.ne hac) (e.symm.injective.ne hbd) h1 h2 h3

variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g] {k : ℕ}

/-- Fill just the missing edge, when there are two low vertices. -/
def joinLow (g : V → V → Prop) [DecidableRel g] (k : ℕ) (x y : V) :=
  g x y ∨ (x ≠ y ∧ deg g x = k-1 ∧ deg g y = k-1)

namespace Hyp
variable (H : Hyp g k)
include H

lemma extend_vertex (hcard : (low g k).card = k) : RegularGirth5 k (k*k+2) := by
  classical
  let e : Option V ≃ Fin (k*k+2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_option,H.order])
  have hk := H.k5
  refine regular_of_rel e (extAdj g (k-1)) ?_ ?_ ?_ ?_ ?_
  · rintro (_|x) (_|y) h
    · exact h
    · exact h
    · exact h
    · exact H.flip h
  · rintro (_|x) h
    · exact h
    · exact H.irr x h
  · rintro (_|x)
    · have h1 : univ.filter (extAdj g (k-1) none) =
          (low g k).map Function.Embedding.some := by
        ext y
        rcases y with _|y <;> simp [extAdj,deg]
      rw [h1,card_map,hcard]
    · rcases H.casesD x with h|h
      · unfold deg at h
        have h1 : univ.filter (extAdj g (k-1) (some x)) = insertNone (nb g x) := by
          ext y
          rcases y with _|y <;> simp [extAdj,h]
        rw [h1,card_insertNone,h]
        omega
      · unfold deg at h
        have h1 : univ.filter (extAdj g (k-1) (some x)) =
            (nb g x).map Function.Embedding.some := by
          ext y
          rcases y with _|y <;> simp [extAdj,h,show k ≠ k-1 by omega]
        rw [h1,card_map,h]
  · rintro (_|a) (_|b) (_|c) h1 h2 h3
    · exact h1
    · exact h1
    · exact h3
    · exact H.noAA h1 h3 h2
    · exact h2
    · exact H.noAA h2 h1 h3
    · exact H.noAA h3 h2 h1
    · exact H.noTri h1 h2 h3
  · have hP : ∀ x y z, deg g x = k-1 → deg g z = k-1 → x ≠ z → g x y → g y z →
        False := fun x y z hx hz hn h1 h2 => hn (H.oneA (H.leD y) (H.flip h1) h2 hx hz)
    rintro (_|a) (_|b) (_|c) (_|d) hac hbd h1 h2 h3 h4
    · exact h1
    · exact h1
    · exact h1
    · exact h1
    · exact hac rfl
    · exact hac rfl
    · exact h4
    · exact hP b c d h1 h4 (fun h => hbd (congrArg some h)) h2 h3
    · exact hbd rfl
    · exact h2
    · exact hbd rfl
    · exact hP c d a h2 h1 (fun h => hac (congrArg some h.symm)) h3 h4
    · exact h3
    · exact hP d a b h3 h2 (fun h => hbd (congrArg some h.symm)) h4 h1
    · exact hP a b c h4 h3 (fun h => hac (congrArg some h)) h1 h2
    · exact H.noC4 a b c d (fun h => hac (congrArg some h)) (fun h => hbd (congrArg some h))
        h1 h2 h3 h4

lemma not_many : (low g k).card ≠ k :=
  fun h => no_excess_one_of_five k H.k5 (H.extend_vertex h)

lemma dichotomy : (low g k).card = 0 ∨ (low g k).card = 2 :=
  H.small_low H.not_many

lemma low_two {a b : V} (ha : deg g a = k-1) (hb : deg g b = k-1) (hn : a ≠ b) :
    low g k = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_low.mpr ha) (singleton_subset_iff.mpr (mem_low.mpr hb))
  · rw [card_insert_of_notMem (by simp [hn]),card_singleton]
    have := H.dichotomy
    omega

lemma join_symm {x y : V} (h : joinLow g k x y) : joinLow g k y x := by
  rcases h with h|⟨n,a,b⟩
  · exact Or.inl (H.flip h)
  · exact Or.inr ⟨n.symm,b,a⟩

lemma join_ne {x y : V} (h : joinLow g k x y) : x ≠ y :=
  h.elim H.ne_of_adj (fun h => h.1)

lemma join_after {a b c : V} (ha : deg g a = k-1) (hb : deg g b = k-1) (hab : a ≠ b)
    (hbc : joinLow g k b c) (hac : a ≠ c) : g b c := by
  rcases hbc with h|⟨h,-,hc⟩
  · exact h
  have hm := mem_low.mpr hc
  rw [H.low_two ha hb hab,mem_insert,mem_singleton] at hm
  exact (hm.elim hac.symm h.symm).elim

lemma join_deg [DecidableRel (joinLow g k)] (a : V) :
    (univ.filter (joinLow g k a)).card = k := by
  have hk := H.k5
  rcases H.casesD a with h|h
  · have count : (low g k).card = 2 := by
      have := H.dichotomy
      have := card_pos.mpr ⟨a,mem_low.mpr h⟩
      omega
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((low g k).erase a).card by
      rw [card_erase_of_mem (mem_low.mpr h),count]; decide)
    rw [mem_erase,mem_low] at hb
    have eq : univ.filter (joinLow g k a) = insert b (nb g a) := by
      ext x
      simp only [mem_filter,mem_univ,true_and,joinLow,mem_insert,mem_nb]
      constructor
      · rintro (e|⟨n,-,hx⟩)
        · exact Or.inr e
        have hm := mem_low.mpr hx
        rw [H.low_two h hb.2 hb.1.symm,mem_insert,mem_singleton] at hm
        exact Or.inl (hm.resolve_left n.symm)
      · rintro (rfl|e)
        · exact Or.inr ⟨hb.1.symm,h,hb.2⟩
        · exact Or.inl e
    rw [eq,card_insert_of_notMem (by rw [mem_nb]; exact H.noAA h hb.2)]
    unfold deg at h
    omega
  · have eq : univ.filter (joinLow g k a) = nb g a := by
      ext x
      simp [joinLow,h,show k ≠ k-1 by omega]
    rw [eq]
    exact h

lemma old_triangle_edge {a b c : V} (h1 : joinLow g k a b) (h2 : joinLow g k b c)
    (h3 : joinLow g k c a) : g a b := by
  rcases h1 with e|⟨hn,ha,hb⟩
  · exact e
  have e := H.join_after ha hb hn h2 (H.join_ne h3).symm
  have f := H.join_after hb ha hn.symm (H.join_symm h3) (H.join_ne h2)
  exact (hn (H.oneA (H.leD c) (H.flip f) (H.flip e) ha hb)).elim

lemma old_square_edge {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : joinLow g k a b) (h2 : joinLow g k b c)
    (h3 : joinLow g k c d) (h4 : joinLow g k d a) : g a b := by
  rcases h1 with e|⟨hn,ha,hb⟩
  · exact e
  have e := H.join_after ha hb hn h2 hac
  have f := H.join_after hb ha hn.symm (H.join_symm h4) hbd
  have t : g c d := by
    rcases h3 with h|⟨-,h,-⟩
    · exact h
    · exact (H.noAA hb h e).elim
  exact (H.gap H.not_many hb ha hn.symm e t (H.flip f)).elim

/-- On the same vertices, the completion adds exactly the edge between the two low
vertices if they exist. Every original edge is retained. -/
theorem complete (e : V ≃ Fin (k^2+1)) :
    ∃ G : SimpleGraph (Fin (k^2+1)), IsMoore k G ∧
      ∀ x y, G.Adj (e x) (e y) ↔ joinLow g k x y := by
  classical
  apply exists_isMoore_of_rel e (joinLow g k) (fun _ _ h => H.join_symm h)
    (fun _ h => H.join_ne h rfl) H.join_deg
  · intro a b c h1 h2 h3
    exact H.noTri (H.old_triangle_edge h1 h2 h3) (H.old_triangle_edge h2 h3 h1)
      (H.old_triangle_edge h3 h1 h2)
  · intro a b c d hac hbd h1 h2 h3 h4
    exact H.noC4 a b c d hac hbd (H.old_square_edge hac hbd h1 h2 h3 h4)
      (H.old_square_edge hbd hac.symm h2 h3 h4 h1)
      (H.old_square_edge hac.symm hbd.symm h3 h4 h1 h2)
      (H.old_square_edge hbd.symm hac h4 h1 h2 h3)

end Hyp
end NearMoore
