import RamseyC4K3_MooreNoC
import RamseyC4K3_MooreDefs
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

/-!
# Theorem C, part 5: adding a vertex gives a Moore graph

Under `Hyp adj q` all degrees are `q` or `q+1`, there is no edge between two vertices of degree `q`,
and every vertex of degree `q+1` has exactly one neighbour of degree `q`.  Hence there are `q+1`
vertices of degree `q`, and joining a new vertex to them gives a Moore graph of degree `q+1`.
-/

open Finset

namespace MooreC

open LocalCount

/-- the graph extended by a new vertex `none`, adjacent to all vertices of degree `q` -/
def extAdj {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) :
    Option V → Option V → Prop
  | none, none => False
  | none, some x => (nb adj x).card = q
  | some x, none => (nb adj x).card = q
  | some x, some y => adj x y

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {q : ℕ} (H : Hyp adj q)
include H

/-- every degree is `q` or `q+1` -/
lemma deg_cases (v : V) : (nb adj v).card = q ∨ (nb adj v).card = q + 1 := by
  have h1 := H.deg_ge v
  have h2 := H.deg_le v
  have h3 : (nb adj v).card ≠ q + 2 := fun h => H.noC v h
  omega

/-- there are exactly `q+1` vertices of degree `q` -/
lemma card_A : (univ.filter (fun x => (nb adj x).card = q)).card = q + 1 := by
  have hq3 := H.q3
  have hN := H.card
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => (nb adj x).card = q)
  rw [card_univ, hN] at h1
  have h2 := card_mul_eq_card_mul (s := univ.filter (fun x => (nb adj x).card = q))
    (t := univ.filter (fun x => ¬ (nb adj x).card = q)) (m := q) (n := 1) adj ?_ ?_
  · -- `α + q α = (q+1)²`
    have h3 : (univ.filter (fun x => (nb adj x).card = q)).card * (q + 1) =
        (q + 1) * (q + 1) := by
      have h4 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
      rw [h4, ← h1, Nat.mul_add, h2]
      omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos q) h3
  · intro a ha
    rw [mem_filter] at ha
    have h3 : (univ.filter (fun x => ¬ (nb adj x).card = q)).bipartiteAbove adj a = nb adj a := by
      ext b
      rw [mem_bipartiteAbove, mem_filter, mem_nb]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨mem_univ _, fun hb => H.noAA ha.2 hb h⟩, h⟩
    rw [h3]
    exact ha.2
  · intro b hb
    rw [mem_filter] at hb
    have hbB : (nb adj b).card = q + 1 := by
      rcases H.deg_cases b with h | h
      · exact absurd h hb.2
      · exact h
    obtain ⟨z, hbz, hz⟩ := H.B_ex hbB
    rw [card_eq_one]
    refine ⟨z, ?_⟩
    ext a
    rw [mem_bipartiteBelow, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨-, ha⟩, hab⟩
      exact H.B_uniq hbB (H.symm _ _ hab) hbz (by omega) hz
    · rintro rfl
      refine ⟨⟨mem_univ _, ?_⟩, H.symm _ _ hbz⟩
      rcases H.deg_cases a with h | h
      · exact h
      · exact absurd h hz

/-- The extended graph is a Moore graph of degree `q+1`. -/
theorem moore_ext (e : Option V ≃ Fin ((q + 1) ^ 2 + 1)) :
    ∃ G : SimpleGraph (Fin ((q + 1) ^ 2 + 1)), IsMoore (q + 1) G ∧
      ∀ x y, G.Adj (e x) (e y) ↔ extAdj adj q x y := by
  classical
  have hq3 := H.q3
  refine exists_isMoore_of_rel e (extAdj adj q) ?_ ?_ ?_ ?_ ?_
  · -- symmetry
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact H.symm _ _ h
  · -- irreflexivity
    rintro (_ | x) h
    · exact h
    · exact H.irr x h
  · -- regularity
    rintro (_ | x)
    · have h1 : univ.filter (extAdj adj q none) =
          (univ.filter (fun x => (nb adj x).card = q)).map Function.Embedding.some := by
        ext y
        rcases y with _ | y
        · simp [extAdj]
        · simp [extAdj]
      rw [h1, card_map, H.card_A]
    · rcases H.deg_cases x with h | h
      · have h1 : univ.filter (extAdj adj q (some x)) = insertNone (nb adj x) := by
          ext y
          rcases y with _ | y
          · simp [extAdj, h]
          · simp [extAdj]
        rw [h1, card_insertNone, h]
      · have h1 : univ.filter (extAdj adj q (some x)) =
            (nb adj x).map Function.Embedding.some := by
          ext y
          rcases y with _ | y
          · simp [extAdj, h]
          · simp [extAdj]
        rw [h1, card_map, h]
  · -- no triangles
    have hT : ∀ x y z, adj x y → adj y z → adj z x → False := by
      intro x y z h1 h2 h3
      have h4 := H.symm _ _ h3
      have h5 := H.symm _ _ h1
      have h6 := H.symm _ _ h2
      have e1 := H.deg_of_tri h1 h4 h2
      have e2 := H.deg_of_tri h5 h2 h4
      have e3 := H.deg_of_tri h3 h6 h1
      rcases H.deg_cases x with a1 | a1
      · omega
      · rcases H.deg_cases y with a2 | a2
        · omega
        · rcases H.deg_cases z with a3 | a3
          · omega
          · exact H.noTri_B a1 a2 a3 h1 h4 h2
    rintro (_ | a) (_ | b) (_ | c) h1 h2 h3
    · exact h1
    · exact h1
    · exact h3
    · exact H.noAA h1 h3 h2
    · exact h2
    · exact H.noAA h2 h1 h3
    · exact H.noAA h3 h2 h1
    · exact hT a b c h1 h2 h3
  · -- no 4-cycles
    have hP : ∀ x y z, (nb adj x).card = q → (nb adj z).card = q → x ≠ z → adj x y → adj y z →
        False := by
      intro x y z hx hz hne h1 h2
      rcases H.deg_cases y with h | h
      · exact H.noAA hx h h1
      · exact hne (H.B_uniq h (H.symm _ _ h1) h2 (by omega) (by omega))
    rintro (_ | a) (_ | b) (_ | c) (_ | d) hac hbd h1 h2 h3 h4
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

end Hyp

end MooreC
