import RamseyC4K3_KmnBase
import RamseyC4K3_K4Main
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The case `q = 3`: `R(C₄, K_{4,4}) = 14`

Harborth and Mengersen state this value without proof.  With it, the main theorem on `K_{4,n}` holds for all
prime powers `q ≥ 3`.  In a graph `Good4 adj 3` (14 vertices, any four closed neighbourhoods cover at least
11 vertices) all degrees are 3 or 4; every vertex at distance 2 from a vertex of degree 4 has degree 4; so
all degrees are 4 and every edge is in exactly one triangle.  But 56 ordered pairs cannot be split into
triples.
-/

open Finset LocalCount

set_option linter.unusedSectionVars false

namespace K4

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

lemma four_elems {S : Finset V} (h : S.card = 4) : ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
    b ≠ d ∧ c ≠ d ∧ S = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have h1 := card_erase_add_one ha
  obtain ⟨b, c, d, hbc, hbd, hcd, he⟩ := card_eq_three.mp (show (S.erase a).card = 3 by omega)
  have hb : b ∈ S.erase a := by rw [he]; simp
  have hc : c ∈ S.erase a := by rw [he]; simp
  have hd : d ∈ S.erase a := by rw [he]; simp
  refine ⟨a, b, c, d, (ne_of_mem_erase hb).symm, (ne_of_mem_erase hc).symm, (ne_of_mem_erase hd).symm,
    hbc, hbd, hcd, ?_⟩
  rw [← he, insert_erase ha]

/-- a vertex other than `u` has at most one neighbour in `N(u)` -/
lemma inter_R_le (H : C4Free adj) {v u w : V} (h : w ≠ u) : (nb adj w ∩ Rof adj v u).card ≤ 1 := by
  rw [card_le_one]
  intro s hs t ht
  rw [mem_inter, mem_nb, mem_Rof] at hs ht
  exact H.common_uniq h hs.1 hs.2.1 ht.1 ht.2.1

namespace Good4

variable (G : Good4 adj 3)
include G

lemma tot3 (v : V) : (far adj v).card + ∑ u ∈ nb adj v, r adj v u + (nb adj v).card = 13 := G.total v

lemma le3 (v : V) : (nb adj v).card ≤ 4 := G.deg_le le_rfl v

lemma rle3 {v u : V} (h : adj v u) : r adj v u ≤ 3 := by
  have h1 := G.c4.r_succ_le h
  have h2 := G.le3 u
  unfold r
  omega

/-- a vertex outside `N[v]` that is not at distance at least 3 from `v` is in some `R_u` -/
lemma mem_R_of {v t : V} (h1 : t ∉ cl adj v) (h2 : t ∉ far adj v) :
    ∃ u, adj v u ∧ t ∈ Rof adj v u := by
  rw [mem_cl, not_or] at h1
  by_contra hcon
  refine h2 (mem_far.mpr ⟨h1.1, h1.2, fun u hu hut => hcon ⟨u, hu, mem_Rof.mpr ⟨hut, h1.1, h1.2⟩⟩⟩)

/-- the four closed neighbourhoods of `v`, two neighbours `a, b` and a further vertex `w` -/
lemma cov3 {v a b w : V} (ha : adj v a) (hb : adj v b) (hab : a ≠ b) (hw : w ∉ cl adj v) :
    12 ≤ (nb adj v).card + 2 + (r adj v a + r adj v b) +
      (cl adj w \ (cl adj v ∪ (Rof adj v a ∪ Rof adj v b))).card := by
  have hw' := hw
  rw [mem_cl, not_or] at hw'
  have hva := G.c4.ne_of_adj ha
  have hvb := G.c4.ne_of_adj hb
  have haw : a ≠ w := by
    rintro rfl
    exact hw'.2 ha
  have hbw : b ≠ w := by
    rintro rfl
    exact hw'.2 hb
  have h1 := G.cov {v, a, b, w} (by
    rw [card_insert_of_notMem (by simp [hva, hvb, Ne.symm hw'.1]),
      card_insert_of_notMem (by simp [hab, haw]), card_pair hbw])
  have h2 : ({v, a, b, w} : Finset V).biUnion (cl adj) ⊆ (cl adj v ∪ (Rof adj v a ∪ Rof adj v b)) ∪
      (cl adj w \ (cl adj v ∪ (Rof adj v a ∪ Rof adj v b))) := by
    intro t ht
    obtain ⟨x, hx, htx⟩ := mem_biUnion.mp ht
    by_cases h : t ∈ cl adj v ∪ (Rof adj v a ∪ Rof adj v b)
    · exact mem_union_left _ h
    · refine mem_union_right _ (mem_sdiff.mpr ⟨?_, h⟩)
      simp only [mem_union, not_or] at h
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd htx h.1
      · rcases mem_union.mp (cl_sub ha htx) with g | g
        · exact absurd g h.1
        · exact absurd g h.2.1
      · rcases mem_union.mp (cl_sub hb htx) with g | g
        · exact absurd g h.1
        · exact absurd g h.2.2
      · exact htx
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := card_union_le (cl adj v) (Rof adj v a ∪ Rof adj v b)
  have h5 := card_union_le (Rof adj v a) (Rof adj v b)
  have h6 := card_cl G.c4 v
  unfold r
  omega

/-- the neighbours `u` of a vertex `v` of degree 4 have `r v u ≥ 2` -/
lemma two_le3 {v a : V} (hv : (nb adj v).card = 4) (ha : adj v a) : 2 ≤ r adj v a := by
  by_contra hlt
  push Not at hlt
  have ha' : a ∈ nb adj v := mem_nb.mpr ha
  have e1 := card_erase_add_one ha'
  obtain ⟨b, hb, hmin⟩ := exists_min_image ((nb adj v).erase a) (r adj v) (by rw [← card_pos]; omega)
  have e2 := card_erase_add_one hb
  obtain ⟨c, d, hcd, he⟩ := card_eq_two.mp (show (((nb adj v).erase a).erase b).card = 2 by omega)
  have hc : c ∈ ((nb adj v).erase a).erase b := by rw [he]; simp
  have hd : d ∈ ((nb adj v).erase a).erase b := by rw [he]; simp
  have vb := mem_nb.mp (mem_of_mem_erase hb)
  have vc := mem_nb.mp (mem_of_mem_erase (mem_of_mem_erase hc))
  have vd := mem_nb.mp (mem_of_mem_erase (mem_of_mem_erase hd))
  have ab : a ≠ b := (ne_of_mem_erase hb).symm
  have ac : a ≠ c := (ne_of_mem_erase (mem_of_mem_erase hc)).symm
  have ad : a ≠ d := (ne_of_mem_erase (mem_of_mem_erase hd)).symm
  have bc : b ≠ c := (ne_of_mem_erase hc).symm
  have bd : b ≠ d := (ne_of_mem_erase hd).symm
  have s1 := add_sum_erase (nb adj v) (r adj v) ha'
  have s2 := add_sum_erase ((nb adj v).erase a) (r adj v) hb
  rw [he, sum_pair hcd] at s2
  have ht := G.tot3 v
  have t1 := G.star3 ha vb vc ab ac bc
  have t2 := G.star3 ha vb vd ab ad bd
  have m1 := hmin c (mem_of_mem_erase hc)
  have m2 := hmin d (mem_of_mem_erase hd)
  have l1 := G.rle3 vb
  have l2 := G.rle3 vc
  have l3 := G.rle3 vd
  have hfar : (far adj v).card = 0 := by omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (Rof adj v b).card by unfold r at *; omega)
  have hw' := mem_Rof.mp hw
  have hwv : w ∉ cl adj v := by
    rw [mem_cl, not_or]
    exact ⟨hw'.2.1, hw'.2.2⟩
  have h1 := G.cov3 ha vb ab hwv
  have h2 : cl adj w \ (cl adj v ∪ (Rof adj v a ∪ Rof adj v b)) ⊆
      (nb adj w ∩ Rof adj v c) ∪ (nb adj w ∩ Rof adj v d) := by
    intro t ht
    rw [mem_sdiff, mem_union, mem_union, not_or, not_or] at ht
    obtain ⟨g1, g2, g3, g4⟩ := ht
    have hwt : adj w t := by
      rcases mem_cl.mp g1 with rfl | h
      · exact absurd hw g4
      · exact h
    obtain ⟨u, hu, htu⟩ := G.mem_R_of g2 (by rw [card_eq_zero.mp hfar]; exact notMem_empty _)
    have hu' : u = a ∨ u = b ∨ u = c ∨ u = d := by
      by_cases a1 : u = a
      · exact Or.inl a1
      by_cases a2 : u = b
      · exact Or.inr (Or.inl a2)
      have : u ∈ ((nb adj v).erase a).erase b :=
        mem_erase.mpr ⟨a2, mem_erase.mpr ⟨a1, mem_nb.mpr hu⟩⟩
      rw [he, mem_insert, mem_singleton] at this
      exact Or.inr (Or.inr this)
    rw [mem_union, mem_inter, mem_inter, mem_nb]
    rcases hu' with rfl | rfl | rfl | rfl
    · exact absurd htu g3
    · exact absurd htu g4
    · exact Or.inl ⟨hwt, htu⟩
    · exact Or.inr ⟨hwt, htu⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have wc : w ≠ c := by
    rintro rfl
    exact hw'.2.2 vc
  have wd : w ≠ d := by
    rintro rfl
    exact hw'.2.2 vd
  have h4 := inter_R_le (v := v) G.c4 wc
  have h5 := inter_R_le (v := v) G.c4 wd
  omega

/-- a vertex with a neighbour of degree 4 has degree at least 3 -/
lemma three_le_of {v u : V} (hu : (nb adj u).card = 4) (h : adj v u) : 3 ≤ (nb adj v).card := by
  have h1 := G.two_le3 hu (G.c4.symm _ _ h)
  have h2 := G.c4.r_succ_le (G.c4.symm _ _ h)
  unfold r at h1
  omega

/-- All degrees are at least 3. -/
lemma three_le (v : V) : 3 ≤ (nb adj v).card := by
  by_contra hlt
  push Not at hlt
  have hs := G.c4.symm
  have hc : ∀ x, (cl adj x).card ≤ 5 := fun x => by
    rw [card_cl G.c4]
    have := G.le3 x
    omega
  have hnb : ∀ u, adj v u → (nb adj u).card ≤ 3 := by
    intro u hu
    by_contra h
    have h1 := G.le3 u
    have := G.three_le_of (show (nb adj u).card = 4 by omega) hu
    omega
  have hV : ∀ S : Finset V, S.card ≤ 4 → ∃ x, x ∉ S := by
    intro S hS
    obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset V).card by rw [card_univ, G.card]; omega)
    exact ⟨x, hx⟩
  rcases (show (nb adj v).card = 0 ∨ (nb adj v).card = 1 ∨ (nb adj v).card = 2 by omega) with
    h0 | h1 | h2
  · -- an isolated vertex
    have hcv : (cl adj v).card = 1 := by rw [card_cl G.c4, h0]
    have iso : ∀ x, ¬ adj v x := fun x hx => by
      have := mem_nb.mpr hx
      rw [card_eq_zero.mp h0] at this
      exact notMem_empty _ this
    -- a vertex `x` with two neighbours `y, z` that cover at most 9 vertices, or all degrees at most 1
    have key : ∀ x y z, adj x y → adj x z → y ≠ z →
        (nb adj x).card + r adj x y + r adj x z ≤ 8 → False := by
      intro x y z hy hz hyz hle
      have xv : v ≠ x := by
        rintro rfl
        exact iso y hy
      have yv : v ≠ y := by
        rintro rfl
        exact iso x (hs _ _ hy)
      have zv : v ≠ z := by
        rintro rfl
        exact iso x (hs _ _ hz)
      have g1 := G.cov {v, x, y, z} (by
        rw [card_insert_of_notMem (by simp [xv, yv, zv]),
          card_insert_of_notMem (by simp [G.c4.ne_of_adj hy, G.c4.ne_of_adj hz]), card_pair hyz])
      have g2 : ({v, x, y, z} : Finset V).biUnion (cl adj) ⊆
          cl adj v ∪ (cl adj x ∪ (Rof adj x y ∪ Rof adj x z)) := by
        intro t ht
        obtain ⟨a, ha, hta⟩ := mem_biUnion.mp ht
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact mem_union_left _ hta
        · exact mem_union_right _ (mem_union_left _ hta)
        · rcases mem_union.mp (cl_sub hy hta) with h | h
          · exact mem_union_right _ (mem_union_left _ h)
          · exact mem_union_right _ (mem_union_right _ (mem_union_left _ h))
        · rcases mem_union.mp (cl_sub hz hta) with h | h
          · exact mem_union_right _ (mem_union_left _ h)
          · exact mem_union_right _ (mem_union_right _ (mem_union_right _ h))
      have g3 := (card_le_card g2).trans (card_union_le _ _)
      have g4 := card_union_le (cl adj x) (Rof adj x y ∪ Rof adj x z)
      have g5 := card_union_le (Rof adj x y) (Rof adj x z)
      have g6 := card_cl G.c4 x
      unfold r at hle
      omega
    by_cases h4 : ∃ x, (nb adj x).card = 4
    · obtain ⟨x, hx⟩ := h4
      obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, he⟩ := four_elems hx
      have va : adj x a := mem_nb.mp (by rw [he]; simp)
      have vb : adj x b := mem_nb.mp (by rw [he]; simp)
      have vc : adj x c := mem_nb.mp (by rw [he]; simp)
      have vd : adj x d := mem_nb.mp (by rw [he]; simp)
      have ht := G.tot3 x
      rw [hx, he, sum_insert (by simp [ab, ac, ad]), sum_insert (by simp [bc, bd]), sum_pair cd] at ht
      have l1 := G.two_le3 hx va
      have l2 := G.two_le3 hx vb
      have l3 := G.two_le3 hx vc
      have l4 := G.two_le3 hx vd
      by_cases k : r adj x a + r adj x b ≤ 4
      · exact key x a b va vb ab (by omega)
      · exact key x c d vc vd cd (by omega)
    · by_cases h2 : ∃ x, 2 ≤ (nb adj x).card
      · obtain ⟨x, hx⟩ := h2
        obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (show 1 < (nb adj x).card by omega)
        rw [mem_nb] at hy hz
        have d3 : ∀ t, (nb adj t).card ≤ 3 := fun t => by
          have := G.le3 t
          have : (nb adj t).card ≠ 4 := fun h => h4 ⟨t, h⟩
          omega
        have a1 := G.c4.r_succ_le hy
        have a2 := G.c4.r_succ_le hz
        have a3 := d3 x
        have a4 := d3 y
        have a5 := d3 z
        exact key x y z hy hz hyz (by unfold r; omega)
      · obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 4)
          (by rw [card_univ, G.card]; omega)
        have g1 := G.cov T hT
        have g2 := card_biUnion_le_card_mul T (cl adj) 2 (fun x _ => by
          rw [card_cl G.c4]
          have : ¬ 2 ≤ (nb adj x).card := fun h => h2 ⟨x, h⟩
          omega)
        rw [hT] at g2
        omega
  · -- one neighbour `u`
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have vu : adj v u := mem_nb.mp (by rw [hu]; simp)
    have hvu := G.c4.ne_of_adj vu
    have onlyu : ∀ t, adj v t → t = u := fun t ht => by
      have := mem_nb.mpr ht
      rwa [hu, mem_singleton] at this
    have clv : ∀ t ∈ cl adj v, t = v ∨ t = u := fun t ht => (mem_cl.mp ht).imp id (onlyu t)
    have e1 := card_erase_add_one (mem_nb.mpr (hs _ _ vu))
    rcases Nat.lt_or_ge ((nb adj u).erase v).card 2 with g | g
    · -- `u` has at most one further neighbour `a`
      obtain ⟨a, hav, hau, ha⟩ : ∃ a, a ≠ v ∧ a ≠ u ∧ ∀ t, adj u t → t = v ∨ t = a := by
        rcases ((nb adj u).erase v).eq_empty_or_nonempty with h | ⟨a, ha⟩
        · obtain ⟨a, ha⟩ := hV {v, u} (by rw [card_pair hvu]; omega)
          simp only [mem_insert, mem_singleton, not_or] at ha
          refine ⟨a, ha.1, ha.2, fun t ht => ?_⟩
          by_contra hcon
          rw [not_or] at hcon
          have : t ∈ (nb adj u).erase v := mem_erase.mpr ⟨hcon.1, mem_nb.mpr ht⟩
          rw [h] at this
          exact notMem_empty _ this
        · refine ⟨a, ne_of_mem_erase ha, (G.c4.ne_of_adj (mem_nb.mp (mem_of_mem_erase ha))).symm,
            fun t ht => ?_⟩
          by_cases htv : t = v
          · exact Or.inl htv
          · exact Or.inr (card_le_one.mp (by omega) t (mem_erase.mpr ⟨htv, mem_nb.mpr ht⟩) a ha)
      obtain ⟨b, hbv, hbu, hba, hle⟩ : ∃ b, b ≠ v ∧ b ≠ u ∧ b ≠ a ∧
          (({v, u} : Finset V) ∪ (cl adj a ∪ cl adj b)).card ≤ 10 := by
        by_cases h : ∃ b, adj a b ∧ b ≠ u ∧ b ≠ v
        · obtain ⟨b, h1, h2, h3⟩ := h
          refine ⟨b, h3, h2, (G.c4.ne_of_adj h1).symm, ?_⟩
          have a1 := card_union_le ({v, u} : Finset V) (cl adj a ∪ cl adj b)
          have a2 := card_union_add_card_inter (cl adj a) (cl adj b)
          have a3 : ({a, b} : Finset V) ⊆ cl adj a ∩ cl adj b := by
            intro t ht
            rw [mem_insert, mem_singleton] at ht
            rw [mem_inter, mem_cl, mem_cl]
            rcases ht with rfl | rfl
            · exact ⟨Or.inl rfl, Or.inr (hs _ _ h1)⟩
            · exact ⟨Or.inr h1, Or.inl rfl⟩
          have a4 := card_le_card a3
          rw [card_pair (G.c4.ne_of_adj h1)] at a4
          have a5 := hc a
          have a6 := hc b
          rw [card_pair hvu] at a1
          omega
        · obtain ⟨b, hb⟩ := hV {v, u, a} (card_le_three.trans (by omega))
          simp only [mem_insert, mem_singleton, not_or] at hb
          refine ⟨b, hb.1, hb.2.1, hb.2.2, ?_⟩
          have a1 : ({v, u} : Finset V) ∪ (cl adj a ∪ cl adj b) ⊆ {v, u, a} ∪ cl adj b := by
            intro t ht
            rw [mem_union, mem_union] at ht
            rcases ht with ht | ht | ht
            · refine mem_union_left _ ?_
              rw [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl <;> simp
            · refine mem_union_left _ ?_
              rcases mem_cl.mp ht with rfl | ht
              · simp
              · by_cases k1 : t = u
                · simp [k1]
                · by_cases k2 : t = v
                  · simp [k2]
                  · exact absurd ⟨t, ht, k1, k2⟩ h
            · exact mem_union_right _ ht
          have a2 := (card_le_card a1).trans (card_union_le _ _)
          have a3 : ({v, u, a} : Finset V).card ≤ 3 := card_le_three
          have a4 := hc b
          omega
      have g1 := G.cov {v, u, a, b} (by
        rw [card_insert_of_notMem (by simp [hvu, hav.symm, hbv.symm]),
          card_insert_of_notMem (by simp [hau.symm, hbu.symm]), card_pair hba.symm])
      have g2 : ({v, u, a, b} : Finset V).biUnion (cl adj) ⊆
          ({v, u} : Finset V) ∪ (cl adj a ∪ cl adj b) := by
        intro t ht
        obtain ⟨x, hx, htx⟩ := mem_biUnion.mp ht
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · refine mem_union_left _ ?_
          rcases clv t htx with rfl | rfl <;> simp
        · rcases mem_cl.mp htx with rfl | h
          · exact mem_union_left _ (by simp)
          · rcases ha t h with rfl | rfl
            · exact mem_union_left _ (by simp)
            · exact mem_union_right _ (mem_union_left _ (mem_cl.mpr (Or.inl rfl)))
        · exact mem_union_right _ (mem_union_left _ htx)
        · exact mem_union_right _ (mem_union_right _ htx)
      have g3 := card_le_card g2
      omega
    · obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (show 1 < ((nb adj u).erase v).card by omega)
      rw [mem_erase, mem_nb] at hy hz
      have g1 := G.cov {v, u, y, z} (by
        rw [card_insert_of_notMem (by simp [hvu, hy.1.symm, hz.1.symm]), card_insert_of_notMem
          (by simp [G.c4.ne_of_adj hy.2, G.c4.ne_of_adj hz.2]), card_pair hyz])
      have g2 : ({v, u, y, z} : Finset V).biUnion (cl adj) ⊆
          cl adj u ∪ (Rof adj u y ∪ Rof adj u z) := by
        intro t ht
        obtain ⟨a, ha, hta⟩ := mem_biUnion.mp ht
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · refine mem_union_left _ (mem_cl.mpr ?_)
          rcases clv t hta with rfl | rfl
          · exact Or.inr (hs _ _ vu)
          · exact Or.inl rfl
        · exact mem_union_left _ hta
        · rcases mem_union.mp (cl_sub hy.2 hta) with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_union_left _ h)
        · rcases mem_union.mp (cl_sub hz.2 hta) with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_union_right _ h)
      have g3 := (card_le_card g2).trans (card_union_le _ _)
      have g4 := card_union_le (Rof adj u y) (Rof adj u z)
      have g5 := card_cl G.c4 u
      have g6 := hnb u vu
      have g7 := G.rle3 hy.2
      have g8 := G.rle3 hz.2
      unfold r at g7 g8
      omega
  · -- two neighbours `a, b`
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp h2
    have va : adj v a := mem_nb.mp (by rw [he]; simp)
    have vb : adj v b := mem_nb.mp (by rw [he]; simp)
    have ra := G.c4.r_succ_le va
    have rb := G.c4.r_succ_le vb
    have da := hnb a va
    have db := hnb b vb
    rcases (Rof adj v a ∪ Rof adj v b).eq_empty_or_nonempty with h | ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := hV (cl adj v) (by rw [card_cl G.c4]; omega)
      have g1 := G.cov3 va vb hab hw
      have g2 : (cl adj w \ (cl adj v ∪ (Rof adj v a ∪ Rof adj v b))).card ≤ (cl adj w).card :=
        card_le_card sdiff_subset
      have g3 := hc w
      have g4 := card_eq_zero.mpr h
      have g5 : (Rof adj v a).card ≤ (Rof adj v a ∪ Rof adj v b).card := card_le_card subset_union_left
      have g6 : (Rof adj v b).card ≤ (Rof adj v a ∪ Rof adj v b).card := card_le_card subset_union_right
      unfold r at g1
      omega
    · obtain ⟨u, hu, hwu⟩ : ∃ u, adj v u ∧ w ∈ Rof adj v u := by
        rcases mem_union.mp hw with h | h
        · exact ⟨a, va, h⟩
        · exact ⟨b, vb, h⟩
      have hwu' := mem_Rof.mp hwu
      have hwv : w ∉ cl adj v := by
        rw [mem_cl, not_or]
        exact ⟨hwu'.2.1, hwu'.2.2⟩
      have g1 := G.cov3 va vb hab hwv
      have g2 : cl adj w \ (cl adj v ∪ (Rof adj v a ∪ Rof adj v b)) ⊆ (nb adj w).erase u := by
        intro t ht
        rw [mem_sdiff, mem_union, not_or] at ht
        rw [mem_erase, mem_nb]
        refine ⟨?_, (mem_cl.mp ht.1).resolve_left ?_⟩
        · rintro rfl
          exact ht.2.1 (mem_cl.mpr (Or.inr hu))
        · rintro rfl
          exact ht.2.2 hw
      have g3 := card_le_card g2
      have g4 := card_erase_add_one (mem_nb.mpr (hs _ _ hwu'.1))
      have g5 := G.le3 w
      unfold r at g1
      omega

/-- all degrees are 3 or 4 -/
lemma deg3 (v : V) : (nb adj v).card = 3 ∨ (nb adj v).card = 4 := by
  have h1 := G.le3 v
  have h2 := G.three_le v
  omega

/-- a vertex of degree 3 is in no triangle -/
lemma no_tri3 {w a b : V} (hw : (nb adj w).card = 3) (ha : adj w a) (hb : adj w b) (hab : adj a b) :
    False := by
  have key : ∀ a b, adj w a → adj w b → adj a b → r adj w a = 1 := by
    intro a b h1 h2 h3
    have f1 := G.c4.deg_eq h1
    have f2 := G.c4.Mof_card_eq h1 h2 h3
    rcases G.deg3 a with h | h
    · unfold r
      omega
    · have e1 := G.two_le3 h (G.c4.symm _ _ h1)
      have e2 := G.c4.deg_eq (G.c4.symm _ _ h1)
      have e3 := G.c4.Mof_card_eq (G.c4.symm _ _ h1) h3 h2
      unfold r at e1
      omega
  have k1 := key a b ha hb hab
  have k2 := key b a hb ha (G.c4.symm _ _ hab)
  have m2 : b ∈ (nb adj w).erase a := mem_erase.mpr ⟨(G.c4.ne_of_adj hab).symm, mem_nb.mpr hb⟩
  have e1 := card_erase_add_one (mem_nb.mpr ha)
  have e2 := card_erase_add_one m2
  obtain ⟨c, hc⟩ : (((nb adj w).erase a).erase b).Nonempty := by
    rw [← card_pos]
    omega
  have hcn := mem_nb.mp (mem_of_mem_erase (mem_of_mem_erase hc))
  have h1 := G.star3 ha hb hcn (G.c4.ne_of_adj hab) (ne_of_mem_erase (mem_of_mem_erase hc)).symm
    (ne_of_mem_erase hc).symm
  have h2 := G.rle3 hcn
  omega

/-- a vertex of degree 3 without neighbours of degree 3 has one vertex at distance at least 3 -/
lemma far3 {w : V} (hw : (nb adj w).card = 3) (h : ∀ u, adj w u → (nb adj u).card = 4) :
    (far adj w).card = 1 := by
  have h1 := G.tot3 w
  have h2 : ∑ u ∈ nb adj w, r adj w u = ∑ _u ∈ nb adj w, 3 := by
    refine sum_congr rfl (fun u hu => ?_)
    have hu' := mem_nb.mp hu
    have f1 := G.c4.deg_eq hu'
    have f2 : (Mof adj w u).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_Mof] at hx
      exact G.no_tri3 hw hu' hx.2 hx.1
    rw [h u hu'] at f1
    unfold r
    omega
  rw [h2, sum_const, hw, smul_eq_mul] at h1
  omega

/-- For a vertex `v` of degree 4 all numbers `r v u` are 2. -/
lemma r_two {v u : V} (hv : (nb adj v).card = 4) (hu : adj v u) : r adj v u = 2 := by
  by_contra hne
  have hu2 := G.two_le3 hv hu
  have hu3 := G.rle3 hu
  have hs := G.c4.symm
  have e1 := card_erase_add_one (mem_nb.mpr hu)
  obtain ⟨b, c, d, bc, bd, cd, he⟩ := card_eq_three.mp (show ((nb adj v).erase u).card = 3 by omega)
  have mb : b ∈ (nb adj v).erase u := by rw [he]; simp
  have mc : c ∈ (nb adj v).erase u := by rw [he]; simp
  have md : d ∈ (nb adj v).erase u := by rw [he]; simp
  have vb := mem_nb.mp (mem_of_mem_erase mb)
  have vc := mem_nb.mp (mem_of_mem_erase mc)
  have vd := mem_nb.mp (mem_of_mem_erase md)
  have s1 := add_sum_erase (nb adj v) (r adj v) (mem_nb.mpr hu)
  rw [he, sum_insert (by simp [bc, bd]), sum_pair cd] at s1
  have ht := G.tot3 v
  have l1 := G.two_le3 hv vb
  have l2 := G.two_le3 hv vc
  have l3 := G.two_le3 hv vd
  have hfar : far adj v = ∅ := card_eq_zero.mp (by omega)
  set Y := Rof adj v b ∪ (Rof adj v c ∪ Rof adj v d) with hY
  have hYc : Y.card ≤ 6 := by
    rw [hY]
    have a1 := card_union_le (Rof adj v b) (Rof adj v c ∪ Rof adj v d)
    have a2 := card_union_le (Rof adj v c) (Rof adj v d)
    unfold r at *
    omega
  -- where the neighbours of a vertex of `R_u` are
  have place : ∀ a ∈ Rof adj v u, ∀ t, adj a t → t ∉ cl adj v → t ∈ Rof adj v u ∨ t ∈ Y := by
    intro a _ t _ htv
    obtain ⟨x, hx, htx⟩ := G.mem_R_of htv (by rw [hfar]; exact notMem_empty _)
    by_cases hxu : x = u
    · exact Or.inl (by rwa [← hxu])
    · have : x ∈ (nb adj v).erase u := mem_erase.mpr ⟨hxu, mem_nb.mpr hx⟩
      rw [he] at this
      simp only [mem_insert, mem_singleton] at this
      refine Or.inr ?_
      rw [hY, mem_union, mem_union]
      rcases this with rfl | rfl | rfl
      · exact Or.inl htx
      · exact Or.inr (Or.inl htx)
      · exact Or.inr (Or.inr htx)
  have hRu : (Rof adj v u).card = 3 := by unfold r at *; omega
  -- a vertex of `R_u` without a neighbour in `R_u`
  have three : ∀ a ∈ Rof adj v u, (∀ t ∈ Rof adj v u, ¬ adj a t) → 3 ≤ (nb adj a ∩ Y).card := by
    intro a ha hno
    have ha' := mem_Rof.mp ha
    have hav : a ∉ cl adj v := by
      rw [mem_cl, not_or]
      exact ⟨ha'.2.1, ha'.2.2⟩
    have one : ∀ i j k, adj v i → adj v j → adj v k → i ≠ j → r adj v i = 2 → r adj v j = 2 →
        Y ⊆ Rof adj v k ∪ (Rof adj v i ∪ Rof adj v j) → ∃ t, adj a t ∧ t ∈ Rof adj v k := by
      intro i j k vi vj vk hij hi hj hYk
      have g1 := G.cov3 vi vj hij hav
      obtain ⟨t, ht, hta⟩ : ∃ t ∈ cl adj a \ (cl adj v ∪ (Rof adj v i ∪ Rof adj v j)), t ≠ a := by
        by_contra hcon
        push Not at hcon
        have : cl adj a \ (cl adj v ∪ (Rof adj v i ∪ Rof adj v j)) ⊆ {a} :=
          fun t ht => mem_singleton.mpr (hcon t ht)
        have := card_le_card this
        rw [card_singleton] at this
        omega
      rw [mem_sdiff, mem_union, not_or] at ht
      have hat := (mem_cl.mp ht.1).resolve_left hta
      refine ⟨t, hat, ?_⟩
      rcases place a ha t hat ht.2.1 with h | h
      · exact absurd hat (hno t h)
      · exact (mem_union.mp (hYk h)).resolve_right ht.2.2
    obtain ⟨t₁, a1, b1⟩ := one c d b vc vd vb cd (by omega) (by omega) subset_rfl
    obtain ⟨t₂, a2, b2⟩ := one b d c vb vd vc bd (by omega) (by omega) (by
      intro t ht
      rw [hY, mem_union, mem_union] at ht
      rw [mem_union, mem_union]
      tauto)
    obtain ⟨t₃, a3, b3⟩ := one b c d vb vc vd bc (by omega) (by omega) (by
      intro t ht
      rw [hY, mem_union, mem_union] at ht
      rw [mem_union, mem_union]
      tauto)
    have n12 : t₁ ≠ t₂ := by
      rintro rfl
      exact disjoint_left.mp (G.c4.Rof_disj vb vc bc) b1 b2
    have n13 : t₁ ≠ t₃ := by
      rintro rfl
      exact disjoint_left.mp (G.c4.Rof_disj vb vd bd) b1 b3
    have n23 : t₂ ≠ t₃ := by
      rintro rfl
      exact disjoint_left.mp (G.c4.Rof_disj vc vd cd) b2 b3
    have : ({t₁, t₂, t₃} : Finset V) ⊆ nb adj a ∩ Y := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rw [mem_inter, mem_nb, hY, mem_union, mem_union]
      rcases ht with rfl | rfl | rfl
      · exact ⟨a1, Or.inl b1⟩
      · exact ⟨a2, Or.inr (Or.inl b2)⟩
      · exact ⟨a3, Or.inr (Or.inr b3)⟩
    have := card_le_card this
    rwa [card_eq_three.mpr ⟨t₁, t₂, t₃, n12, n13, n23, rfl⟩] at this
  -- a vertex of `R_u` with a neighbour in `R_u`
  have two : ∀ a ∈ Rof adj v u, 2 ≤ (nb adj a ∩ Y).card := by
    intro a ha
    by_cases h : ∀ t ∈ Rof adj v u, ¬ adj a t
    · have := three a ha h
      omega
    · push Not at h
      obtain ⟨a', ha', haa⟩ := h
      have m1 := mem_Rof.mp ha
      have m2 := mem_Rof.mp ha'
      have da : (nb adj a).card = 4 := by
        rcases G.deg3 a with g | g
        · exact (G.no_tri3 g (hs _ _ m1.1) haa m2.1).elim
        · exact g
      have g1 : nb adj a ⊆ {u, a'} ∪ (nb adj a ∩ Y) := by
        intro t ht
        have hat := mem_nb.mp ht
        by_cases k : t ∈ cl adj v
        · refine mem_union_left _ ?_
          have hvt : adj v t := (mem_cl.mp k).resolve_left (by
            rintro rfl
            exact m1.2.2 (hs _ _ hat))
          rw [G.c4.common_uniq m1.2.1.symm hvt hat hu (hs _ _ m1.1)]
          simp
        · rcases place a ha t hat k with g | g
          · refine mem_union_left _ ?_
            have au : a ≠ u := by
              rintro rfl
              exact m1.2.2 hu
            rw [G.c4.common_uniq au hat (mem_Rof.mp g).1 haa m2.1]
            simp
          · exact mem_union_right _ (mem_inter.mpr ⟨ht, g⟩)
      have g2 := (card_le_card g1).trans (card_union_le _ _)
      have g3 : ({u, a'} : Finset V).card ≤ 2 := card_le_two
      omega
  -- not every vertex of `R_u` has a neighbour in `R_u`
  obtain ⟨a₀, ha₀, hno⟩ : ∃ a ∈ Rof adj v u, ∀ t ∈ Rof adj v u, ¬ adj a t := by
    by_contra hcon
    push Not at hcon
    have := even_card_of_regular adj G.c4.symm G.c4.irr (Rof adj v u) 1 (by norm_num) (by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := hcon x hx
      have xu : x ≠ u := by
        rintro rfl
        exact (mem_Rof.mp hx).2.2 hu
      rw [card_eq_one]
      refine ⟨t, ?_⟩
      ext y
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨g1, g2⟩
        exact G.c4.common_uniq xu g2 (mem_Rof.mp g1).1 hxt (mem_Rof.mp ht).1
      · rintro rfl
        exact ⟨ht, hxt⟩)
    omega
  -- count the pairs between `R_u` and `Y`
  have dc : ∑ a ∈ Rof adj v u, (nb adj a ∩ Y).card ≤ ∑ y ∈ Y, 1 := by
    calc ∑ a ∈ Rof adj v u, (nb adj a ∩ Y).card
        = ∑ a ∈ Rof adj v u, (bipartiteAbove (fun x y => adj x y) Y a).card := by
          refine sum_congr rfl (fun a _ => ?_)
          congr 1
          ext t
          rw [mem_bipartiteAbove, mem_inter, mem_nb]
          exact and_comm
      _ = ∑ y ∈ Y, (bipartiteBelow (fun x y => adj x y) (Rof adj v u) y).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ y ∈ Y, 1 := by
          refine sum_le_sum (fun y hy => ?_)
          have yu : y ≠ u := by
            rintro rfl
            rw [hY, mem_union, mem_union, mem_Rof, mem_Rof, mem_Rof] at hy
            rcases hy with h | h | h <;> exact h.2.2 hu
          refine le_trans (card_le_card (fun x hx => ?_)) (inter_R_le (v := v) G.c4 yu)
          rw [mem_bipartiteBelow] at hx
          exact mem_inter.mpr ⟨mem_nb.mpr (hs _ _ hx.2), hx.1⟩
  rw [sum_const, smul_eq_mul, mul_one] at dc
  have s2 := add_sum_erase (Rof adj v u) (fun a => (nb adj a ∩ Y).card) ha₀
  have s3 := card_nsmul_le_sum ((Rof adj v u).erase a₀) (fun a => (nb adj a ∩ Y).card) 2
    (fun a ha => two a (mem_of_mem_erase ha))
  have s4 := card_erase_add_one ha₀
  have s5 : ((Rof adj v u).erase a₀).card = 2 := by omega
  rw [s5, smul_eq_mul] at s3
  have s6 := three a₀ ha₀ hno
  omega

/-- Every vertex at distance 2 from a vertex of degree 4 has degree 4. -/
lemma dist_two {v u w : V} (hv : (nb adj v).card = 4) (hu : adj v u) (hw : w ∈ Rof adj v u) :
    (nb adj w).card = 4 := by
  rcases G.deg3 w with h | h
  · exfalso
    have hw' := mem_Rof.mp hw
    have hwv : w ∉ cl adj v := by
      rw [mem_cl, not_or]
      exact ⟨hw'.2.1, hw'.2.2⟩
    have hwu := mem_nb.mpr (G.c4.symm _ _ hw'.1)
    have e1 := card_erase_add_one hwu
    have hsub : (nb adj w).erase u ⊆ far adj v := by
      intro y hy
      have hwy := mem_nb.mp (mem_of_mem_erase hy)
      -- `y` is in none of the sets `N[v]`, `R_u`, `R_x`
      have out : ∀ x, adj v x → x ≠ u → y ∉ cl adj v ∪ (Rof adj v u ∪ Rof adj v x) := by
        intro x hx hxu hcon
        have g1 := G.cov3 hu hx hxu.symm hwv
        have g2 : cl adj w \ (cl adj v ∪ (Rof adj v u ∪ Rof adj v x)) ⊆
            ((nb adj w).erase u).erase y := by
          intro t ht
          rw [mem_sdiff] at ht
          have ht2 := ht.2
          rw [mem_union, mem_union, not_or, not_or] at ht2
          rw [mem_erase, mem_erase, mem_nb]
          refine ⟨?_, ?_, (mem_cl.mp ht.1).resolve_left ?_⟩
          · rintro rfl
            exact ht.2 hcon
          · rintro rfl
            exact ht2.1 (mem_cl.mpr (Or.inr hu))
          · rintro rfl
            exact ht2.2.1 hw
        have g3 := card_le_card g2
        have g4 := card_erase_add_one hy
        have g5 := G.r_two hv hu
        have g6 := G.r_two hv hx
        omega
      have e2 := card_erase_add_one (mem_nb.mpr hu)
      obtain ⟨x₀, hx₀⟩ : ((nb adj v).erase u).Nonempty := by
        rw [← card_pos]
        omega
      have o1 := out x₀ (mem_nb.mp (mem_of_mem_erase hx₀)) (ne_of_mem_erase hx₀)
      rw [mem_union, mem_union, not_or, not_or] at o1
      by_contra hfar
      obtain ⟨x, hx, hyx⟩ := G.mem_R_of o1.1 hfar
      by_cases hxu : x = u
      · rw [hxu] at hyx
        exact o1.2.1 hyx
      · exact out x hx hxu (mem_union_right _ (mem_union_right _ hyx))
    have g1 := card_le_card hsub
    have g2 := G.tot3 v
    have g3 : ∑ x ∈ nb adj v, r adj v x = ∑ _x ∈ nb adj v, 2 :=
      sum_congr rfl (fun x hx => G.r_two hv (mem_nb.mp hx))
    rw [g3, sum_const, hv, smul_eq_mul] at g2
    omega
  · exact h

/-- All degrees are 4. -/
lemma all_four (w : V) : (nb adj w).card = 4 := by
  rcases G.deg3 w with hw | h
  · exfalso
    have hs := G.c4.symm
    -- a path of length 2 from a vertex of degree 3 ends in a vertex of degree 3
    have back : ∀ w b x, (nb adj w).card = 3 → adj w b → adj b x → x ≠ w → (nb adj x).card = 3 := by
      intro w b x hw hb hx hxw
      rcases G.deg3 x with h | h
      · exact h
      · have : w ∈ Rof adj x b := mem_Rof.mpr
          ⟨hs _ _ hb, hxw.symm, fun h' => G.no_tri3 hw hb (hs _ _ h') hx⟩
        have := G.dist_two h (hs _ _ hx) this
        omega
    -- `w` has a neighbour `b` of degree 4
    obtain ⟨b, hb, hb4⟩ : ∃ b, adj w b ∧ (nb adj b).card = 4 := by
      by_contra hcon
      obtain ⟨a, b, c, ab, ac, bc, he⟩ := card_eq_three.mp hw
      have va : adj w a := mem_nb.mp (by rw [he]; simp)
      have vb : adj w b := mem_nb.mp (by rw [he]; simp)
      have vc : adj w c := mem_nb.mp (by rw [he]; simp)
      have d3 : ∀ x, adj w x → r adj w x ≤ 2 := by
        intro x hx
        have h1 := G.c4.r_succ_le hx
        have h2 : (nb adj x).card = 3 := (G.deg3 x).resolve_right (fun h => hcon ⟨x, hx, h⟩)
        unfold r
        omega
      have h1 := G.star3 va vb vc ab ac bc
      have := d3 a va
      have := d3 b vb
      have := d3 c vc
      omega
    -- the neighbours of a neighbour of `b` have degree 4
    have forth : ∀ a y, adj b a → adj a y → (nb adj y).card = 4 := by
      intro a y ha hy
      by_cases hyb : y = b
      · rwa [hyb]
      · have ha3 : (nb adj a).card = 3 := by
          by_cases haw : a = w
          · rwa [haw]
          · exact back w b a hw hb ha haw
        exact G.dist_two hb4 ha (mem_Rof.mpr ⟨hy, hyb, fun h' => G.no_tri3 ha3 (hs _ _ ha) hy h'⟩)
    have hfar := G.far3 hw (fun u hu => forth w u (hs _ _ hb) hu)
    have e1 := card_erase_add_one (mem_nb.mpr (hs _ _ hb))
    obtain ⟨a, ha⟩ : ((nb adj b).erase w).Nonempty := by
      rw [← card_pos]
      omega
    have haw := ne_of_mem_erase ha
    have hba := mem_nb.mp (mem_of_mem_erase ha)
    have hsub : (nb adj a).erase b ⊆ far adj w := by
      intro y hy
      have hyb := ne_of_mem_erase hy
      have hay := mem_nb.mp (mem_of_mem_erase hy)
      have hy4 := forth a y hba hay
      have hyw : y ≠ w := by
        rintro rfl
        omega
      rw [mem_far]
      refine ⟨hyw, fun hwy => hyb (G.c4.common_uniq haw.symm hwy hay hb (hs _ _ hba)),
        fun c hc hcy => ?_⟩
      have := back w c y hw hc hcy hyw
      omega
    have h1 := card_le_card hsub
    have h2 := card_erase_add_one (mem_nb.mpr (hs _ _ hba))
    have h3 := G.three_le a
    omega
  · exact h

/-- **The end.**  The 56 ordered pairs of adjacent vertices split into triples `xy, yz, zx`. -/
theorem false_of_three : False := by
  classical
  have hs := G.c4.symm
  have hz : ∀ x y, adj x y → ∃ z, adj y z ∧ adj z x := by
    intro x y hxy
    have h1 := G.c4.deg_eq hxy
    have h2 := G.r_two (G.all_four x) hxy
    rw [G.all_four y] at h1
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (Mof adj x y).card by unfold r at h2; omega)
    rw [mem_Mof] at hz
    exact ⟨z, hz.1, hs _ _ hz.2⟩
  choose! g hg using hz
  let f : Function.End {p : V × V // p ∈ Km.darts adj} := fun p =>
    ⟨(p.1.2, g p.1.1 p.1.2), Km.mem_darts.mpr (hg _ _ (Km.mem_darts.mp p.2)).1⟩
  have hf : f ^ 3 ^ 1 = 1 := by
    funext ⟨⟨x, y⟩, hp⟩
    have hxy : adj x y := Km.mem_darts.mp hp
    obtain ⟨h1, h2⟩ := hg x y hxy
    obtain ⟨h3, h4⟩ := hg _ _ h1
    have e1 : g y (g x y) = x := G.c4.common_uniq (G.c4.ne_of_adj h1) (hs _ _ h4) h3 (hs _ _ hxy) h2
    have e2 : g (g x y) x = y := by
      obtain ⟨h5, h6⟩ := hg _ _ h2
      exact G.c4.common_uniq (G.c4.ne_of_adj h2) (hs _ _ h6) h5 (hs _ _ h1) hxy
    apply Subtype.ext
    change ((g y (g x y), g (g x y) (g y (g x y))) : V × V) = (x, y)
    rw [e1, e2]
  have h1 := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf
  have h2 : Fintype.card f.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨⟨x, y⟩, hp⟩, hfix⟩ => ?_⟩
    have := congrArg (fun p => p.1.1) hfix
    exact G.c4.ne_of_adj (Km.mem_darts.mp hp) this.symm
  have h3 : ((Km.darts adj).card : ℤ) = 56 := by
    have g1 := Km.sum_darts_fst (adj := adj) (fun _ => (1 : ℤ))
    rw [sum_const, nsmul_eq_mul, mul_one] at g1
    rw [g1, sum_congr rfl (fun x _ => by rw [G.all_four x]), sum_const, card_univ, G.card]
    norm_num
  rw [h2, Fintype.card_coe] at h1
  have h4 : (Km.darts adj).card = 56 := by exact_mod_cast h3
  rw [h4] at h1
  exact absurd h1 (by decide)

end Good4

end K4

/-! ### Theorem D for all `q ≥ 3` -/

open SimpleGraph

/-- **Upper bound, all `q ≥ 3`.**  Every graph on `q² + q + 2` vertices contains a `C₄` or has a
`K_{4,q²-3q+4}` in its complement. -/
theorem forces_C4_K4_all (q : ℕ) (hq : 3 ≤ q) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin (q ^ 2 - 3 * q + 4)))
      (q ^ 2 + q + 2) := by
  classical
  rcases Nat.lt_or_ge 3 q with h | h
  · exact forces_C4_K4 q h
  obtain rfl : q = 3 := by omega
  intro G
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [contains_C4_iff] at h1
  rw [contains_Kmn_compl_iff] at h2
  have good : K4.Good4 G.Adj 3 := by
    refine ⟨⟨fun x y h => h.symm, fun x => G.irrefl, ?_⟩, by rw [Fintype.card_fin], ?_⟩
    · intro a b c d hac hbd hab hbc hcd hda
      exact h1 ⟨a, b, c, d, hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne, hab, hbc, hcd, hda⟩
    · intro T hT
      by_contra hlt
      have h3 := Finset.card_compl (T.biUnion (K4.cl G.Adj))
      rw [Fintype.card_fin] at h3
      obtain ⟨S, hS, hS'⟩ := Finset.exists_subset_card_eq
        (show 3 ^ 2 - 3 * 3 + 4 ≤ (T.biUnion (K4.cl G.Adj))ᶜ.card by omega)
      refine h2 ⟨T, S, hT, hS', fun t ht x hx => ?_⟩
      have h4 := Finset.mem_compl.mp (hS hx)
      have h5 : x ∉ K4.cl G.Adj t := fun h => h4 (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
      rw [K4.mem_cl] at h5
      push Not at h5
      exact h5
  exact good.false_of_three

/-- **Theorem D for all prime powers `q ≥ 3`.**  `R(C₄, K_{4,q²-3q+4}) = q² + q + 2`. -/
theorem graphRamsey_C4_K4_all (q : ℕ) (hq : IsPrimePow q) (h3 : 3 ≤ q) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin (q ^ 2 - 3 * q + 4))) =
      q ^ 2 + q + 2 := by
  refine graphRamsey_eq_succ (forces_C4_K4_all q h3) (not_forces_C4_Kmn q 4 _ hq ?_)
  have hqq : 3 * q ≤ q ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ h3
  have : Nat.choose 4 2 = 6 := by decide
  omega

/-- **The question of Harborth and Mengersen, completely.**  Let `p + 1` be a prime power, `p ≥ 2`, and let
`n = (p - 1)² + (p + 1)`; these are all `n ≥ 4` with `p = ⌈√n⌉`, `s = n - (p - 1)² = p + 1`.  Then equality
holds in their bound (19): `R(C₄, K_{4,n}) = n + 4p + 2`. -/
theorem harborth_mengersen_equality_all (p : ℕ) (hp : 2 ≤ p) (hq : IsPrimePow (p + 1)) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin ((p - 1) ^ 2 + (p + 1)))) =
      (p - 1) ^ 2 + (p + 1) + 4 * p + 2 := by
  have h := graphRamsey_C4_K4_all (p + 1) hq (by omega)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have e0 : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
  have e1 : (r + 1 + 1) ^ 2 = r ^ 2 + 4 * r + 4 := by ring
  have e2 : (r + 1 + 1) ^ 2 - 3 * (r + 1 + 1) + 4 = r ^ 2 + (r + 1 + 1) := by omega
  rw [e2] at h
  rw [Nat.add_sub_cancel, h]
  omega

/-- `R(C₄, K_{4,4}) = 14` (stated without proof by Harborth and Mengersen). -/
theorem graphRamsey_C4_K4_4 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 4)) = 14 :=
  graphRamsey_C4_K4_all 3 Nat.prime_three.isPrimePow (by decide)
