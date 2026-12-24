import RamseyC4K3_MooreHyp
import RamseyC4K3_Defs
import RamseyC4K3_MooreDefs
import Mathlib.Tactic.Ring

/-!
# Theorem C, part 6: a Moore graph is a good graph

In a graph of girth `≥ 5`, regular of degree `q+1`, three closed neighbourhoods cover at least
`3q+2` vertices.  Hence a Moore graph of degree `q+1` has no `K_{3,q^2-q+1}` in its complement.
-/

open Finset

namespace MooreC

open LocalCount

section Cover

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- the closed neighbourhood -/
def cl (adj : V → V → Prop) [DecidableRel adj] (x : V) : Finset V := insert x (nb adj x)

lemma mem_cl {x y : V} : y ∈ cl adj x ↔ y = x ∨ adj x y := by
  rw [cl, mem_insert, mem_nb]

lemma cl_inter_adj (hsymm : ∀ x y, adj x y → adj y x)
    (htri : ∀ a b c, adj a b → adj b c → ¬ adj c a) {a b : V} (h : adj a b) :
    cl adj a ∩ cl adj b ⊆ {a, b} := by
  intro y hy
  rw [mem_inter, mem_cl, mem_cl] at hy
  rw [mem_insert, mem_singleton]
  rcases hy with ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl h1
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd (hsymm _ _ h1) (htri a b y h h2)

lemma cl_inter_nadj (hsymm : ∀ x y, adj x y → adj y x)
    (hC4 : ∀ a b c d, a ≠ c → b ≠ d → adj a b → adj b c → adj c d → ¬ adj d a)
    {a b : V} (hne : a ≠ b) (h : ¬ adj a b) : (cl adj a ∩ cl adj b).card ≤ 1 := by
  have key : ∀ y ∈ cl adj a ∩ cl adj b, adj a y ∧ adj b y := by
    intro y hy
    rw [mem_inter, mem_cl, mem_cl] at hy
    rcases hy with ⟨h1 | h1, h2 | h2⟩
    · exact absurd (h1.symm.trans h2) hne
    · rw [h1] at h2
      exact absurd (hsymm _ _ h2) h
    · rw [h2] at h1
      exact absurd h1 h
    · exact ⟨h1, h2⟩
  rw [card_le_one]
  intro y hy y' hy'
  by_contra hyy
  exact hC4 a y b y' hne hyy (key y hy).1 (hsymm _ _ (key y hy).2) (key y' hy').2
    (hsymm _ _ (key y' hy').1)

/-- three closed neighbourhoods cover at least `3q+2` vertices -/
lemma cover {q : ℕ} (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hreg : ∀ x, (nb adj x).card = q + 1)
    (htri : ∀ a b c, adj a b → adj b c → ¬ adj c a)
    (hC4 : ∀ a b c d, a ≠ c → b ≠ d → adj a b → adj b c → adj c d → ¬ adj d a)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 * q + 2 ≤ ((cl adj a ∪ cl adj b) ∪ cl adj c).card := by
  have hcl : ∀ x, (cl adj x).card = q + 2 := by
    intro x
    have h1 : x ∉ nb adj x := by
      rw [mem_nb]
      exact hirr x
    rw [cl, card_insert_of_notMem h1, hreg]
  have ha := hcl a
  have hb := hcl b
  have hc := hcl c
  have e1 := card_union_add_card_inter (cl adj a ∪ cl adj b) (cl adj c)
  have e2 := card_union_add_card_inter (cl adj a) (cl adj b)
  rw [union_inter_distrib_right] at e1
  have e3 := card_union_le (cl adj a ∩ cl adj c) (cl adj b ∩ cl adj c)
  by_cases h1 : adj a b
  · have f1 := (card_le_card (cl_inter_adj hsymm htri h1)).trans card_le_two
    by_cases h2 : adj a c
    · have h3 : ¬ adj b c := fun h => htri a b c h1 h (hsymm _ _ h2)
      have h4 : cl adj a ∩ cl adj c ∪ cl adj b ∩ cl adj c ⊆ {a, c} := by
        apply union_subset (cl_inter_adj hsymm htri h2)
        have h5 := cl_inter_nadj hsymm hC4 hbc h3
        rw [card_le_one] at h5
        have h6 : a ∈ cl adj b ∩ cl adj c := by
          rw [mem_inter, mem_cl, mem_cl]
          exact ⟨Or.inr (hsymm _ _ h1), Or.inr (hsymm _ _ h2)⟩
        intro y hy
        rw [h5 y hy a h6]
        exact mem_insert_self _ _
      have f2 := (card_le_card h4).trans card_le_two
      omega
    · by_cases h3 : adj b c
      · have h4 : cl adj a ∩ cl adj c ∪ cl adj b ∩ cl adj c ⊆ {b, c} := by
          apply union_subset _ (cl_inter_adj hsymm htri h3)
          have h5 := cl_inter_nadj hsymm hC4 hac h2
          rw [card_le_one] at h5
          have h6 : b ∈ cl adj a ∩ cl adj c := by
            rw [mem_inter, mem_cl, mem_cl]
            exact ⟨Or.inr h1, Or.inr (hsymm _ _ h3)⟩
          intro y hy
          rw [h5 y hy b h6]
          exact mem_insert_self _ _
        have f2 := (card_le_card h4).trans card_le_two
        omega
      · have f2 := cl_inter_nadj hsymm hC4 hac h2
        have f3 := cl_inter_nadj hsymm hC4 hbc h3
        omega
  · have f1 := cl_inter_nadj hsymm hC4 hab h1
    by_cases h2 : adj a c
    · by_cases h3 : adj b c
      · have h4 : cl adj a ∩ cl adj c ∪ cl adj b ∩ cl adj c ⊆ {a, b, c} := by
          apply union_subset
          · refine (cl_inter_adj hsymm htri h2).trans ?_
            intro y hy
            simp only [mem_insert, mem_singleton] at hy ⊢
            tauto
          · refine (cl_inter_adj hsymm htri h3).trans ?_
            intro y hy
            simp only [mem_insert, mem_singleton] at hy ⊢
            tauto
        have f2 := (card_le_card h4).trans card_le_three
        omega
      · have f2 := (card_le_card (cl_inter_adj hsymm htri h2)).trans card_le_two
        have f3 := cl_inter_nadj hsymm hC4 hbc h3
        omega
    · by_cases h3 : adj b c
      · have f2 := cl_inter_nadj hsymm hC4 hac h2
        have f3 := (card_le_card (cl_inter_adj hsymm htri h3)).trans card_le_two
        omega
      · have f2 := cl_inter_nadj hsymm hC4 hac h2
        have f3 := cl_inter_nadj hsymm hC4 hbc h3
        omega

end Cover

end MooreC

open MooreC LocalCount in
/-- The complement of a Moore graph of degree `q+1` contains no `K_{3,q²-q+1}`. -/
theorem good_of_isMoore (q : ℕ) (hq : 2 ≤ q) {G : SimpleGraph (Fin ((q + 1) ^ 2 + 1))}
    (hG : IsMoore (q + 1) G) :
    ¬ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin ((q + 1) ^ 2 + 1)),
      S.card = q ^ 2 - q + 1 ∧
      ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ G.Adj a x ∧ ¬ G.Adj b x ∧ ¬ G.Adj c x := by
  classical
  obtain ⟨hreg, htri, hC4⟩ := hG
  have hsymm : ∀ x y, G.Adj x y → G.Adj y x := fun x y h => h.symm
  have hirr : ∀ x, ¬ G.Adj x x := fun x => G.irrefl
  have hreg' : ∀ x, (nb G.Adj x).card = q + 1 := by
    intro x
    have h1 : G.neighborSet x = ((nb G.Adj x : Finset _) : Set _) := by
      ext y
      rw [SimpleGraph.mem_neighborSet, mem_coe, mem_nb]
    have h2 := hreg x
    rw [h1, Set.ncard_coe_finset] at h2
    exact h2
  rintro ⟨a, b, c, hab, hac, hbc, S, hS, hS'⟩
  have h1 := cover hsymm hirr hreg' htri hC4 hab hac hbc
  have h2 : Disjoint S ((cl G.Adj a ∪ cl G.Adj b) ∪ cl G.Adj c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hS' x hx
    rw [mem_union, mem_union, mem_cl, mem_cl, mem_cl] at hx'
    rcases hx' with ((h | h) | (h | h)) | (h | h)
    · exact g1 h
    · exact g4 h
    · exact g2 h
    · exact g5 h
    · exact g3 h
    · exact g6 h
  have h3 := card_le_univ (S ∪ ((cl G.Adj a ∪ cl G.Adj b) ∪ cl G.Adj c))
  rw [card_union_of_disjoint h2, hS, Fintype.card_fin] at h3
  have h4 : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  have h5 : q ≤ q ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left q (by omega)
  omega

/-- A Moore graph of degree `q+1` gives a good graph even on `(q+1)²+1` vertices. -/
theorem not_arrows_succ_of_moore (q : ℕ) (hq : 2 ≤ q) (h : MooreExists (q + 1)) :
    ¬ Arrows ((q + 1) ^ 2 + 1) (q ^ 2 - q + 1) := by
  obtain ⟨G, hG⟩ := h
  intro hA
  rcases hA G.Adj (fun x y h => h.symm) (fun x => G.irrefl) with
    ⟨a, b, c, d, -, hac, -, -, hbd, -, h1, h2, h3, h4⟩ | hK
  · exact hG.2.2 a b c d hac hbd h1 h2 h3 h4
  · exact good_of_isMoore q hq hG hK
