import RamseyC4K3_MooreDegrees

/-!
# Theorem C, part 3: local structure (step 2) and the completeness of `A`-`C`

Vertices of degree `q`, `q+1`, `q+2` are called `A`-, `B`-, `C`-vertices.

* no triangle contains an `A`-vertex; a neighbour of a `C`-vertex has degree `≤ q+1`;
* every `B`-vertex has exactly one neighbour outside `B`;
* every triangle contains a `C`-vertex;
* there is no edge between two `A`-vertices, and every `C`-vertex is adjacent to every `A`-vertex.
-/

open Finset

namespace MooreC

open LocalCount

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {q : ℕ} (H : Hyp adj q)
include H

/-- a vertex of a triangle has degree `≥ q+1` -/
lemma deg_of_tri {a u w : V} (h1 : adj a u) (h2 : adj a w) (h3 : adj u w) :
    q + 1 ≤ (nb adj a).card := by
  have h4 := H.symm _ _ h1
  have h5 := H.deg_eq h4
  have h6 := H.Mof_card_eq h4 h3 h2
  have h7 := H.r_ge h4
  omega

/-- no triangle contains a vertex of degree `q` -/
lemma noTri_A {a u w : V} (ha : (nb adj a).card = q) (h1 : adj a u) (h2 : adj a w)
    (h3 : adj u w) : False := by
  have := H.deg_of_tri h1 h2 h3
  omega

/-- a neighbour of a `C`-vertex has degree `≤ q+1` -/
lemma C_nb {c u : V} (hc : (nb adj c).card = q + 2) (h : adj c u) : (nb adj u).card ≤ q + 1 := by
  have h1 := (H.degC hc).1 u h
  have h2 := H.deg_eq h
  have h3 := H.Mof_card_le h
  omega

/-- a `B`-neighbour of a `C`-vertex forms a triangle with it -/
lemma C_partner {c u : V} (hc : (nb adj c).card = q + 2) (h : adj c u)
    (hu : (nb adj u).card = q + 1) : ∃ u', adj c u' ∧ adj u u' ∧ (nb adj u').card = q + 1 := by
  have h1 := (H.degC hc).1 u h
  have h2 := H.deg_eq h
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (Mof adj c u).card by omega)
  rw [mem_Mof] at hw
  have h3 := H.C_nb hc hw.2
  have h4 := H.deg_of_tri (H.symm _ _ hw.2) (H.symm _ _ hw.1) h
  exact ⟨w, hw.2, hw.1, by omega⟩

/-- every triangle contains a `C`-vertex -/
lemma noTri_B {x y z : V} (hx : (nb adj x).card = q + 1) (hy : (nb adj y).card = q + 1)
    (hz : (nb adj z).card = q + 1) (h1 : adj x y) (h2 : adj x z) (h3 : adj y z) : False := by
  obtain ⟨⟨u₀, hu₀, h4, h5⟩, -⟩ := H.degB hx
  have h6 := H.deg_eq h1
  have h7 := H.Mof_card_eq h1 h2 h3
  have h8 := H.deg_eq h2
  have h9 := H.Mof_card_eq h2 h1 (H.symm _ _ h3)
  have hq3 := H.q3
  have hyu : y = u₀ := by
    by_contra hne
    have := h5 y h1 hne
    omega
  have hzu : z = u₀ := by
    by_contra hne
    have := h5 z h2 hne
    omega
  exact H.ne_of_adj h3 (hyu.trans hzu.symm)

/-- Around a `B`-vertex `b` with special neighbour `u₀` (`r = q-1`): a neighbour `z ≠ u₀` outside
`B` is a `C`-vertex adjacent to `u₀`, and `u₀` is a `B`-vertex. -/
lemma B_special {b u₀ z : V} (hu₀ : adj b u₀) (h4 : (Rof adj b u₀).card + 1 = q)
    (h5 : ∀ u, adj b u → u ≠ u₀ → (Rof adj b u).card = q)
    (hz : adj b z) (hz1 : (nb adj z).card ≠ q + 1) (hne : z ≠ u₀) :
    adj z u₀ ∧ (nb adj u₀).card = q + 1 := by
  have h6 := h5 z hz hne
  have h7 := H.deg_eq hz
  have h8 := H.Mof_card_le hz
  have h9 : (Mof adj b z).card = 1 := by omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (Mof adj b z).card by omega)
  rw [mem_Mof] at hw
  have hwu : w = u₀ := by
    by_contra hwne
    have h10 := h5 w hw.2 hwne
    have h11 := H.deg_eq hw.2
    have h12 := H.Mof_card_eq hw.2 hz (H.symm _ _ hw.1)
    have h13 := H.C_nb (c := z) (by omega) hw.1
    omega
  rw [hwu] at hw
  refine ⟨hw.1, ?_⟩
  have h14 := H.deg_eq hu₀
  have h15 := H.Mof_card_eq hu₀ hz (H.symm _ _ hw.1)
  omega

/-- a `B`-vertex has at most one neighbour outside `B` -/
lemma B_uniq {b z z' : V} (hb : (nb adj b).card = q + 1) (h : adj b z) (h' : adj b z')
    (hz : (nb adj z).card ≠ q + 1) (hz' : (nb adj z').card ≠ q + 1) : z = z' := by
  obtain ⟨⟨u₀, hu₀, h4, h5⟩, -⟩ := H.degB hb
  by_cases h1 : z = u₀
  · by_cases h2 : z' = u₀
    · rw [h1, h2]
    · have h3 := (H.B_special hu₀ h4 h5 h' hz' h2).2
      rw [h1] at hz
      exact absurd h3 hz
  · have h3 := H.B_special hu₀ h4 h5 h hz h1
    by_cases h2 : z' = u₀
    · rw [h2] at hz'
      exact absurd h3.2 hz'
    · have h6 := H.B_special hu₀ h4 h5 h' hz' h2
      exact H.common_uniq (H.ne_of_adj hu₀) h (H.symm _ _ h3.1) h' (H.symm _ _ h6.1)

/-- a `B`-vertex has a neighbour outside `B` -/
lemma B_ex {b : V} (hb : (nb adj b).card = q + 1) : ∃ z, adj b z ∧ (nb adj z).card ≠ q + 1 := by
  obtain ⟨⟨u₀, hu₀, h4, h5⟩, -⟩ := H.degB hb
  by_cases h1 : (nb adj u₀).card = q + 1
  · have h2 := H.deg_eq hu₀
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (Mof adj b u₀).card by omega)
    rw [mem_Mof] at hw
    refine ⟨w, hw.2, ?_⟩
    have h3 := h5 w hw.2 (Ne.symm (H.ne_of_adj hw.1))
    have h6 := H.deg_eq hw.2
    have h7 := H.Mof_card_eq hw.2 hu₀ (H.symm _ _ hw.1)
    omega
  · exact ⟨u₀, hu₀, h1⟩

/-- (G3) if `a ~ a'` are `A`-vertices, no other `A`-vertex has a common neighbour with `a` -/
lemma G3 {a a' x c : V} (ha : (nb adj a).card = q) (ha' : (nb adj a').card = q)
    (hx : (nb adj x).card = q) (h : adj a a') (hxa : x ≠ a) (hxa' : x ≠ a') (h1 : adj a c)
    (h2 : adj x c) : False := by
  have hq3 := H.q3
  have hsub : U3 adj a a' x ⊆ ((nb adj a).erase a' ∪ (nb adj a').erase a) ∪ (nb adj x).erase c := by
    intro y hy
    rw [mem_U3] at hy
    obtain ⟨hya, hya', -, hadj⟩ := hy
    simp only [mem_union, mem_erase, mem_nb]
    rcases hadj with h3 | h3 | h3
    · exact Or.inl (Or.inl ⟨hya', h3⟩)
    · exact Or.inl (Or.inr ⟨hya, h3⟩)
    · by_cases hyc : y = c
      · rw [hyc] at hya' ⊢
        exact Or.inl (Or.inl ⟨hya', h1⟩)
      · exact Or.inr ⟨hyc, h3⟩
  have e0 := card_le_card hsub
  have e1 := card_union_le ((nb adj a).erase a' ∪ (nb adj a').erase a) ((nb adj x).erase c)
  have e2 := card_union_le ((nb adj a).erase a') ((nb adj a').erase a)
  have e3 := card_erase_add_one (show a' ∈ nb adj a from mem_nb.mpr h)
  have e4 := card_erase_add_one (show a ∈ nb adj a' from mem_nb.mpr (H.symm _ _ h))
  have e5 := card_erase_add_one (show c ∈ nb adj x from mem_nb.mpr h2)
  have e6 := H.bigU a a' x (H.ne_of_adj h) (Ne.symm hxa) (Ne.symm hxa')
  omega

/-- an `A`-vertex with an `A`-neighbour has a `C`-neighbour -/
lemma A_has_C {a a' : V} (ha : (nb adj a).card = q) (ha' : (nb adj a').card = q)
    (h : adj a a') : ∃ c, adj a c ∧ (nb adj c).card = q + 2 := by
  have hq3 := H.q3
  have h3 := card_erase_add_one (show a' ∈ nb adj a from mem_nb.mpr h)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < ((nb adj a).erase a').card by omega)
  rw [mem_erase, mem_nb] at hu
  have h4 := H.pair h hu.2 (Ne.symm hu.1)
  have h5 := H.deg_eq h
  have h6 := H.deg_eq hu.2
  have h7 := H.deg_le u
  exact ⟨u, hu.2, by omega⟩

/-- there is no edge between two `A`-vertices -/
lemma noAA {a a' : V} (ha : (nb adj a).card = q) (ha' : (nb adj a').card = q) (h : adj a a') :
    False := by
  have h' := H.symm _ _ h
  obtain ⟨c, hac, hc⟩ := H.A_has_C ha ha' h
  obtain ⟨c', hac', hc'⟩ := H.A_has_C ha' ha h'
  have hne : c' ≠ c := by
    intro he
    rw [he] at hac'
    exact H.noTri_A ha h hac hac'
  have hcc' : ¬ adj c c' := by
    intro h1
    have := H.C_nb hc h1
    omega
  obtain ⟨u, hcu, huc'⟩ := H.near (by omega) hne hcc'
  have h1 := H.C_nb hc hcu
  have h2 := H.deg_ge u
  rcases (show (nb adj u).card = q ∨ (nb adj u).card = q + 1 by omega) with h3 | h3
  · by_cases hua : u = a
    · rw [hua] at huc'
      exact H.noTri_A ha h huc' hac'
    · by_cases hua' : u = a'
      · rw [hua'] at hcu
        exact H.noTri_A ha h hac (H.symm _ _ hcu)
      · exact H.G3 ha ha' h3 h hua hua' hac (H.symm _ _ hcu)
  · exact hne (H.B_uniq h3 huc' (H.symm _ _ hcu) (by omega) (by omega))

/-- every `C`-vertex is adjacent to every `A`-vertex -/
lemma CA {c a : V} (hc : (nb adj c).card = q + 2) (ha : (nb adj a).card = q) : adj c a := by
  by_contra hca
  have hne : a ≠ c := by
    intro he
    rw [he] at ha
    omega
  obtain ⟨u, hcu, hua⟩ := H.near (by omega) hne hca
  have h1 := H.C_nb hc hcu
  have h2 := H.deg_ge u
  rcases (show (nb adj u).card = q ∨ (nb adj u).card = q + 1 by omega) with h3 | h3
  · exact H.noAA h3 ha hua
  · exact hne (H.B_uniq h3 hua (H.symm _ _ hcu) (by omega) (by omega))

end Hyp

end MooreC
