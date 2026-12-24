import RamseyC4K3_KmnMain

/-!
# Theorem G: common definitions

`tri adj`: ordered triangles, `triDarts adj`: darts that lie in a triangle,
`inside adj L`: darts with both ends in `L`.  Covers of an edge and of a triangle.
-/

open Finset LocalCount K4 Km

namespace KG

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

section Defs
variable (adj)

/-- the ordered triangles -/
def tri : Finset (V × V × V) :=
  univ.filter (fun t => adj t.1 t.2.1 ∧ adj t.2.1 t.2.2 ∧ adj t.1 t.2.2)

/-- the darts that lie in a triangle -/
def triDarts : Finset (V × V) := (darts adj).filter (fun p => ∃ c, adj p.1 c ∧ adj p.2 c)

/-- the darts with both ends in `L` -/
def inside (L : Finset V) : Finset (V × V) := (darts adj).filter (fun p => p.1 ∈ L ∧ p.2 ∈ L)

end Defs

lemma mem_tri {t : V × V × V} :
    t ∈ tri adj ↔ adj t.1 t.2.1 ∧ adj t.2.1 t.2.2 ∧ adj t.1 t.2.2 := by
  simp [tri]

lemma mem_triDarts {p : V × V} :
    p ∈ triDarts adj ↔ adj p.1 p.2 ∧ ∃ c, adj p.1 c ∧ adj p.2 c := by
  simp [triDarts, mem_darts]

lemma mem_inside {L : Finset V} {p : V × V} :
    p ∈ inside adj L ↔ adj p.1 p.2 ∧ p.1 ∈ L ∧ p.2 ∈ L := by
  simp [inside, mem_darts]

/-- the number of darts is the degree sum -/
lemma card_darts : ((darts adj).card : ℝ) = ∑ v, ((nb adj v).card : ℝ) := by
  have h := sum_darts_fst (adj := adj) (fun _ => (1 : ℤ))
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  exact_mod_cast h

lemma card_union_add_le {A B S : Finset V} (h : S ⊆ A ∩ B) :
    (A ∪ B).card + S.card ≤ A.card + B.card := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_le_card h
  omega

lemma cov_pair (a b : V) : cov adj {a, b} = cl adj a ∪ cl adj b := by
  simp only [cov, biUnion_insert, singleton_biUnion]

lemma cov_triple (a b c : V) : cov adj {a, b, c} = cl adj a ∪ (cl adj b ∪ cl adj c) := by
  simp only [cov, biUnion_insert, singleton_biUnion]

lemma card_triple (H : C4Free adj) {a b c : V} (hab : adj a b) (hac : adj a c) (hbc : adj b c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [card_insert_of_notMem, card_pair (H.ne_of_adj hbc)]
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨H.ne_of_adj hab, H.ne_of_adj hac⟩

/-- the closed neighbourhoods of the ends of an edge cover at most `d(a) + d(b)` vertices -/
lemma cov_pair_le (H : C4Free adj) {a b : V} (hab : adj a b) :
    (cov adj {a, b}).card ≤ (nb adj a).card + (nb adj b).card := by
  have hS : ({a, b} : Finset V) ⊆ cl adj a ∩ cl adj b := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_inter, mem_cl, mem_cl]
    rcases hy with rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr (H.symm _ _ hab)⟩
    · exact ⟨Or.inr hab, Or.inl rfl⟩
  have h1 := card_union_add_le hS
  rw [card_pair (H.ne_of_adj hab), card_cl H, card_cl H] at h1
  rw [cov_pair]
  omega

/-- ... and at most `d(a) + d(b) - 1` if the edge lies in a triangle -/
lemma cov_pair_le_of_tri (H : C4Free adj) {a b c : V} (hab : adj a b) (hac : adj a c)
    (hbc : adj b c) : (cov adj {a, b}).card + 1 ≤ (nb adj a).card + (nb adj b).card := by
  have hS : ({a, b, c} : Finset V) ⊆ cl adj a ∩ cl adj b := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_inter, mem_cl, mem_cl]
    rcases hy with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr (H.symm _ _ hab)⟩
    · exact ⟨Or.inr hab, Or.inl rfl⟩
    · exact ⟨Or.inr hac, Or.inr hbc⟩
  have h1 := card_union_add_le hS
  rw [card_triple H hab hac hbc, card_cl H, card_cl H] at h1
  rw [cov_pair]
  omega

/-- the closed neighbourhoods of a triangle cover at most `d(a) + d(b) + d(c) - 3` vertices -/
lemma cov_tri_le (H : C4Free adj) {a b c : V} (hab : adj a b) (hac : adj a c) (hbc : adj b c) :
    (cov adj {a, b, c}).card + 3 ≤ (nb adj a).card + (nb adj b).card + (nb adj c).card := by
  have hS1 : ({a, b, c} : Finset V) ⊆ cl adj b ∩ cl adj c := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_inter, mem_cl, mem_cl]
    rcases hy with rfl | rfl | rfl
    · exact ⟨Or.inr (H.symm _ _ hab), Or.inr (H.symm _ _ hac)⟩
    · exact ⟨Or.inl rfl, Or.inr (H.symm _ _ hbc)⟩
    · exact ⟨Or.inr hbc, Or.inl rfl⟩
  have hS2 : ({a, b, c} : Finset V) ⊆ cl adj a ∩ (cl adj b ∪ cl adj c) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [mem_inter, mem_union, mem_cl, mem_cl, mem_cl]
    rcases hy with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Or.inl (Or.inr (H.symm _ _ hab))⟩
    · exact ⟨Or.inr hab, Or.inl (Or.inl rfl)⟩
    · exact ⟨Or.inr hac, Or.inr (Or.inl rfl)⟩
  have h1 := card_union_add_le hS1
  have h2 := card_union_add_le hS2
  rw [card_triple H hab hac hbc, card_cl H, card_cl H] at h1
  rw [card_triple H hab hac hbc, card_cl H] at h2
  rw [cov_triple]
  omega

/-- in a `C₄`-free graph each neighbour of `v` has at most one neighbour among the neighbours of `v` -/
lemma pairs_nb_le (H : C4Free adj) (v : V) :
    ((nb adj v ×ˢ nb adj v).filter (fun q => adj q.1 q.2)).card ≤ (nb adj v).card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product] at hq ⊢
    exact hq.1.1
  · intro q hq q' hq' h
    simp only [mem_coe, mem_filter, mem_product, mem_nb] at hq hq'
    have h1 : q.1 = q'.1 := h
    have h2 : q.2 = q'.2 := by
      refine H.common_uniq (x := q.1) (y := v) (H.ne_of_adj hq.1.1).symm hq.2 hq.1.2 ?_ hq'.1.2
      rw [h1]
      exact hq'.2
    exact Prod.ext h1 h2

/-- every dart in a triangle comes from an ordered triangle -/
lemma card_triDarts_le_tri : (triDarts adj).card ≤ (tri adj).card := by
  calc (triDarts adj).card ≤ ((tri adj).image (fun t => (t.1, t.2.1))).card := by
        refine card_le_card (fun p hp => ?_)
        rw [mem_triDarts] at hp
        obtain ⟨h1, c, h2, h3⟩ := hp
        rw [mem_image]
        exact ⟨(p.1, p.2, c), mem_tri.mpr ⟨h1, h3, h2⟩, rfl⟩
    _ ≤ (tri adj).card := card_image_le

lemma card_triDarts_le_darts : (triDarts adj).card ≤ (darts adj).card :=
  card_le_card (filter_subset _ _)

end KG
