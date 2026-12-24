import RamseyC4K3_K4Base

/-!
# Graphs without `C₄` on `N` vertices in which any four closed neighbourhoods cover `L` vertices

`Cov adj N L` generalizes `K4.Good4` to any number of vertices and any covering bound.  This file
contains the counting around one vertex that is shared by both parts of Theorem F.
-/

open Finset LocalCount K4

namespace K4F

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

omit [Fintype V] in
/-- if any `k` members of `D` have sum at least `S`, then for some `c` we have `S ≤ k c` and
`S + (|D| - k) c ≤ Σ_D f` -/
lemma ksum (f : V → ℕ) (D : Finset V) (k S : ℕ) (hk : k ≤ D.card)
    (h : ∀ T ⊆ D, T.card = k → S ≤ ∑ u ∈ T, f u) :
    ∃ c, S ≤ k * c ∧ S + D.card * c ≤ ∑ u ∈ D, f u + k * c := by
  obtain ⟨T, hT, hTk, c, h1, h2⟩ := exists_small f D k hk
  have e1 := h T hT hTk
  have e2 : ∑ u ∈ T, f u ≤ T.card * c := by
    have := sum_le_card_nsmul T f c h1
    rwa [smul_eq_mul] at this
  have e3 : (D \ T).card * c ≤ ∑ u ∈ D \ T, f u := by
    have := card_nsmul_le_sum (D \ T) f c h2
    rwa [smul_eq_mul] at this
  have e4 : ∑ u ∈ D \ T, f u + ∑ u ∈ T, f u = ∑ u ∈ D, f u := sum_sdiff hT
  have e5 : (D \ T).card + k = D.card := by
    have := card_sdiff_add_card_eq_card hT
    omega
  rw [hTk] at e2
  have e6 : D.card * c = (D \ T).card * c + k * c := by rw [← e5, Nat.add_mul]
  exact ⟨c, e1.trans e2, by omega⟩

omit [Fintype V] in
lemma exists_third {s : Finset V} (hs : 3 ≤ s.card) (u w : V) : ∃ t ∈ s, t ≠ u ∧ t ≠ w := by
  have h1 := pred_card_le_card_erase (s := s) (a := u)
  have h2 := pred_card_le_card_erase (s := s.erase u) (a := w)
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < ((s.erase u).erase w).card by omega)
  simp only [mem_erase] at ht
  exact ⟨t, ht.2.2, ht.2.1, ht.1⟩

omit [Fintype V] in
lemma exists_two {s : Finset V} (hs : 3 ≤ s.card) (u : V) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a ≠ u ∧ b ≠ u := by
  have h1 := pred_card_le_card_erase (s := s) (a := u)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (s.erase u).card by omega)
  rw [mem_erase] at ha hb
  exact ⟨a, ha.2, b, hb.2, hab, ha.1, hb.1⟩

/-- the closed neighbourhoods of the ends of an edge -/
lemma card_edge (H : C4Free adj) {z w : V} (hzw : adj z w) :
    (cl adj z ∪ cl adj w).card = (nb adj z).card + 1 + r adj z w := by
  have e : cl adj z ∪ cl adj w = cl adj z ∪ Rof adj z w := by
    apply Subset.antisymm (union_subset subset_union_left (cl_sub hzw))
    apply union_subset subset_union_left
    intro x hx
    exact mem_union_right _ (mem_cl.mpr (Or.inr (mem_Rof.mp hx).1))
  have hd : Disjoint (cl adj z) (Rof adj z w) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_cl] at hx
    have := mem_Rof.mp hx'
    rcases hx with rfl | hx
    · exact this.2.1 rfl
    · exact this.2.2 hx
  rw [e, card_union_of_disjoint hd, card_cl H]
  rfl

/-- no `C₄`, `N` vertices, and any four closed neighbourhoods cover at least `L` vertices -/
structure Cov (adj : V → V → Prop) [DecidableRel adj] (N L : ℕ) : Prop where
  c4 : C4Free adj
  card : Fintype.card V = N
  cov : ∀ T : Finset V, T.card = 4 → L ≤ (T.biUnion (cl adj)).card

namespace Cov

variable {N L : ℕ} (G : Cov adj N L)
include G

lemma total (v : V) :
    (far adj v).card + ∑ u ∈ nb adj v, r adj v u + (nb adj v).card + 1 = N := by
  rw [← G.card]
  exact far_card G.c4 v

lemma cov4 {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : L ≤ (cl adj a ∪ (cl adj b ∪ (cl adj c ∪ cl adj d))).card := by
  have h4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
      card_pair hcd]
  have := G.cov _ h4
  rwa [biUnion_insert, biUnion_insert, biUnion_insert, singleton_biUnion] at this

/-- a vertex and three of its neighbours -/
lemma star {v : V} {T : Finset V} (hT : T ⊆ nb adj v) (h3 : T.card = 3) :
    L ≤ (nb adj v).card + 1 + ∑ u ∈ T, r adj v u := by
  have hv : v ∉ T := fun hm => G.c4.irr v (mem_nb.mp (hT hm))
  have h1 := G.cov (insert v T) (by rw [card_insert_of_notMem hv, h3])
  have h2 : (insert v T).biUnion (cl adj) ⊆ cl adj v ∪ T.biUnion (Rof adj v) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hu with h' | hu
    · rw [h'] at hxu
      exact mem_union_left _ hxu
    · rcases mem_union.mp (cl_sub (mem_nb.mp (hT hu)) hxu) with h' | h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, h'⟩)
  have h5 := (card_le_card h2).trans (card_union_le _ _)
  have h4 : (T.biUnion (Rof adj v)).card ≤ ∑ u ∈ T, r adj v u := card_biUnion_le
  rw [card_cl G.c4] at h5
  omega

lemma star3 {v a b c : V} (ha : adj v a) (hb : adj v b) (hc : adj v c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    L ≤ (nb adj v).card + 1 + (r adj v a + (r adj v b + r adj v c)) := by
  have h := G.star (v := v) (T := {a, b, c}) (by
    intro x hx
    rw [mem_nb]
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
    (card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
  rwa [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton] at h

/-- four neighbours of a vertex -/
lemma four {v : V} {T : Finset V} (hT : T ⊆ nb adj v) (h4 : T.card = 4) :
    L ≤ 9 + ∑ u ∈ T, r adj v u := by
  have h1 := G.cov T h4
  have h2 : T.biUnion (cl adj) ⊆ insert v (T.biUnion (fun u => (cl adj u).erase v)) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    by_cases hxv : x = v
    · exact mem_insert.mpr (Or.inl hxv)
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u, hu, mem_erase.mpr ⟨hxv, hxu⟩⟩)
  have h3 : ∀ u ∈ T, ((cl adj u).erase v).card ≤ r adj v u + 2 := by
    intro u hu
    have hvu := mem_nb.mp (hT hu)
    have e1 := G.c4.deg_eq hvu
    have e2 := G.c4.Mof_card_le hvu
    have e3 := card_cl G.c4 u
    have e4 : v ∈ cl adj u := mem_cl.mpr (Or.inr (G.c4.symm _ _ hvu))
    have e5 := card_erase_add_one e4
    unfold r
    omega
  have h5 : (T.biUnion (fun u => (cl adj u).erase v)).card ≤ ∑ u ∈ T, (r adj v u + 2) :=
    card_biUnion_le.trans (sum_le_sum h3)
  rw [sum_add_distrib, sum_const, h4, smul_eq_mul] at h5
  have h6 := (card_le_card h2).trans (card_insert_le _ _)
  omega

/-- (2) summed over all neighbours, three at a time -/
lemma three (v : V) (hd : 3 ≤ (nb adj v).card) : ∃ c, L ≤ (nb adj v).card + 1 + 3 * c ∧
    L + (nb adj v).card * c ≤ (nb adj v).card + 1 + ∑ u ∈ nb adj v, r adj v u + 3 * c := by
  obtain ⟨c, h1, h2⟩ := ksum (r adj v) (nb adj v) 3 (L - ((nb adj v).card + 1)) hd
    (fun T hT h3 => by have := G.star hT h3; omega)
  exact ⟨c, by omega, by omega⟩

/-- (2) summed over all neighbours, four at a time -/
lemma fourc (v : V) (hd : 4 ≤ (nb adj v).card) : ∃ c, L ≤ 9 + 4 * c ∧
    L + (nb adj v).card * c ≤ 9 + ∑ u ∈ nb adj v, r adj v u + 4 * c := by
  obtain ⟨c, h1, h2⟩ := ksum (r adj v) (nb adj v) 4 (L - 9) hd
    (fun T hT h4 => by have := G.four hT h4; omega)
  exact ⟨c, by omega, by omega⟩

/-- **Step 2.**  If all degrees are at most `D` and `3D + 3 ≤ L`, then all degrees are at least 3. -/
lemma three_le_deg (D : ℕ) (hD : ∀ v, (nb adj v).card ≤ D) (hL : 3 * D + 3 ≤ L) (h13 : 13 ≤ L)
    (hN : 4 ≤ N) (v : V) : 3 ≤ (nb adj v).card := by
  by_contra hv
  push Not at hv
  by_cases hx : ∃ x y z, x ≠ v ∧ adj x y ∧ adj x z ∧ y ≠ z ∧ y ≠ v ∧ z ≠ v
  · obtain ⟨x, y, z, hxv, hxy, hxz, hyz, hyv, hzv⟩ := hx
    have hcov := G.cov4 (a := v) (b := x) (c := y) (d := z) (Ne.symm hxv) (Ne.symm hyv)
      (Ne.symm hzv) (G.c4.ne_of_adj hxy) (G.c4.ne_of_adj hxz) hyz
    have s1 : cl adj x ∪ (cl adj y ∪ cl adj z) ⊆ cl adj x ∪ (Rof adj x y ∪ Rof adj x z) := by
      intro t ht
      rcases mem_union.mp ht with ht | ht
      · exact mem_union_left _ ht
      rcases mem_union.mp ht with ht | ht
      · rcases mem_union.mp (cl_sub hxy ht) with h' | h'
        · exact mem_union_left _ h'
        · exact mem_union_right _ (mem_union_left _ h')
      · rcases mem_union.mp (cl_sub hxz ht) with h' | h'
        · exact mem_union_left _ h'
        · exact mem_union_right _ (mem_union_right _ h')
    have c1 := card_union_le (cl adj v) (cl adj x ∪ (cl adj y ∪ cl adj z))
    have c2 := (card_le_card s1).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have c3 := card_cl G.c4 v
    have c4 := card_cl G.c4 x
    have c5 := G.c4.r_succ_le hxy
    have c6 := G.c4.r_succ_le hxz
    have c7 := hD x
    have c8 := hD y
    have c9 := hD z
    omega
  · push Not at hx
    have hdeg : ∀ x, (nb adj x).card ≤ 2 := by
      intro x
      by_cases hxv : x = v
      · subst hxv
        omega
      by_contra hx3
      push Not at hx3
      have h1 := pred_card_le_card_erase (s := nb adj x) (a := v)
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < ((nb adj x).erase v).card by omega)
      rw [mem_erase, mem_nb] at ha hb
      exact hb.1 (hx x a b hxv ha.2 hb.2 hab ha.1)
    obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 4)
      (by rw [card_univ, G.card]; exact hN)
    have h1 := G.cov T hT
    have h2 : (T.biUnion (cl adj)).card ≤ ∑ t ∈ T, (cl adj t).card := card_biUnion_le
    have h3 : ∑ t ∈ T, (cl adj t).card ≤ T.card • 3 :=
      sum_le_card_nsmul T _ 3 (fun t _ => by rw [card_cl G.c4]; have := hdeg t; omega)
    rw [hT, smul_eq_mul] at h3
    omega

end Cov

end K4F
