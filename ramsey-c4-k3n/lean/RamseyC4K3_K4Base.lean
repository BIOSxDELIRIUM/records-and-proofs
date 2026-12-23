import RamseyC4K3_Local
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphs without `C₄` on `q² + q + 2` vertices in which any four vertices cover many vertices

`cl x` is the closed neighbourhood of `x`.  `Good4 adj q` says: the graph has no `C₄`, it has
`q² + q + 2` vertices, and the closed neighbourhoods of any four vertices cover at least `4q - 1`
vertices.  Such a graph is the same as a graph that shows `R(C₄, K_{4,q²-3q+4}) > q² + q + 2`.
This file contains the counting around one vertex.
-/

open Finset LocalCount

namespace K4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- closed neighbourhood -/
def cl (adj : V → V → Prop) [DecidableRel adj] (x : V) : Finset V := insert x (nb adj x)

/-- the number of neighbours of `u` that are not `v` and not adjacent to `v` -/
def r (adj : V → V → Prop) [DecidableRel adj] (v u : V) : ℕ := (Rof adj v u).card

/-- the vertices at distance at least 3 from `v` -/
def far (adj : V → V → Prop) [DecidableRel adj] (v : V) : Finset V :=
  univ.filter (fun x => x ≠ v ∧ ¬ adj v x ∧ ∀ u, adj v u → ¬ adj u x)

variable {adj : V → V → Prop} [DecidableRel adj] {q : ℕ}

@[simp] lemma mem_cl {x y : V} : y ∈ cl adj x ↔ y = x ∨ adj x y := by simp [cl]

@[simp] lemma mem_far {v x : V} :
    x ∈ far adj v ↔ x ≠ v ∧ ¬ adj v x ∧ ∀ u, adj v u → ¬ adj u x := by simp [far]

/-! ### Sums over small subsets -/

omit [Fintype V] in
lemma exists_small (f : V → ℕ) (D : Finset V) (k : ℕ) (hk : k ≤ D.card) :
    ∃ T ⊆ D, T.card = k ∧ ∃ c, (∀ a ∈ T, f a ≤ c) ∧ ∀ b ∈ D \ T, c ≤ f b := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, card_empty, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T, hT, hTk, c, h1, h2⟩ := ih (by omega)
    have hne : (D \ T).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hT]
      omega
    obtain ⟨b, hb, hmin⟩ := exists_min_image (D \ T) f hne
    have hb' := mem_sdiff.mp hb
    refine ⟨insert b T, insert_subset hb'.1 hT, by rw [card_insert_of_notMem hb'.2, hTk], f b,
      ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · exact (h1 a ha).trans (h2 b hb)
    · intro a ha
      have ha' := mem_sdiff.mp ha
      exact hmin a (mem_sdiff.mpr ⟨ha'.1, fun h => ha'.2 (mem_insert_of_mem h)⟩)

omit [Fintype V] in
/-- if any `k` members of `D` have sum at least `S`, then `|D| S ≤ k Σ_D f` -/
lemma avg (f : V → ℕ) (D : Finset V) (k S : ℕ) (hk : k ≤ D.card)
    (h : ∀ T ⊆ D, T.card = k → S ≤ ∑ u ∈ T, f u) : D.card * S ≤ k * ∑ u ∈ D, f u := by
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
  rw [← e4, ← e5]
  have e6 : S ≤ k * c := e1.trans e2
  calc ((D \ T).card + k) * S = (D \ T).card * S + k * S := by ring
    _ ≤ (D \ T).card * (k * c) + k * ∑ u ∈ T, f u :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e6) (Nat.mul_le_mul_left _ e1)
    _ = k * ((D \ T).card * c) + k * ∑ u ∈ T, f u := by ring
    _ ≤ k * ∑ u ∈ D \ T, f u + k * ∑ u ∈ T, f u :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e3) le_rfl
    _ = _ := by ring

/-! ### Around one vertex -/

lemma cl_sub {v u : V} (hu : adj v u) : cl adj u ⊆ cl adj v ∪ Rof adj v u := by
  intro x hx
  rw [mem_cl] at hx
  rw [mem_union, mem_cl, mem_Rof]
  by_cases hxv : x = v
  · exact Or.inl (Or.inl hxv)
  by_cases hvx : adj v x
  · exact Or.inl (Or.inr hvx)
  rcases hx with rfl | hx
  · exact absurd hu hvx
  · exact Or.inr ⟨hx, hxv, hvx⟩

lemma card_cl (H : C4Free adj) (x : V) : (cl adj x).card = (nb adj x).card + 1 := by
  rw [cl, card_insert_of_notMem]
  rw [mem_nb]
  exact H.irr x

lemma far_card (H : C4Free adj) (v : V) :
    (far adj v).card + ∑ u ∈ nb adj v, r adj v u + (nb adj v).card + 1 = Fintype.card V := by
  have h1 : RR adj v = far adj v ∪ (nb adj v).biUnion (Rof adj v) := by
    ext x
    simp only [mem_RR, mem_union, mem_far, mem_biUnion, mem_nb, mem_Rof]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : ∃ u, adj v u ∧ adj u x
      · obtain ⟨u, hu, hux⟩ := h
        exact Or.inr ⟨u, hu, hux, h1, h2⟩
      · exact Or.inl ⟨h1, h2, fun u hu hux => h ⟨u, hu, hux⟩⟩
    · rintro (⟨h1, h2, -⟩ | ⟨u, -, -, h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  have h2 : Disjoint (far adj v) ((nb adj v).biUnion (Rof adj v)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_far] at hx
    obtain ⟨u, hu, hux⟩ := mem_biUnion.mp hx'
    exact hx.2.2 u (mem_nb.mp hu) (mem_Rof.mp hux).1
  have h3 := H.card_RR v
  have h4 : ((nb adj v).biUnion (Rof adj v)).card = ∑ u ∈ nb adj v, r adj v u :=
    card_biUnion (fun u hu w hw huw => H.Rdisj v _ subset_rfl u hu w hw huw)
  rw [h1, card_union_of_disjoint h2, h4] at h3
  exact h3

/-- a graph without `C₄` on `q² + q + 2` vertices in which any four closed neighbourhoods cover at
least `4q - 1` vertices -/
structure Good4 (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) : Prop where
  c4 : C4Free adj
  card : Fintype.card V = q ^ 2 + q + 2
  cov : ∀ T : Finset V, T.card = 4 → 4 * q ≤ (T.biUnion (cl adj)).card + 1

namespace Good4

variable (G : Good4 adj q)
include G

lemma total (v : V) :
    (far adj v).card + ∑ u ∈ nb adj v, r adj v u + (nb adj v).card = q ^ 2 + q + 1 := by
  have := far_card G.c4 v
  rw [G.card] at this
  omega

/-- a vertex and three of its neighbours -/
lemma star {v : V} {T : Finset V} (hT : T ⊆ nb adj v) (h3 : T.card = 3) :
    4 * q ≤ (nb adj v).card + 2 + ∑ u ∈ T, r adj v u := by
  have hv : v ∉ T := fun h => G.c4.irr v (mem_nb.mp (hT h))
  have h1 := G.cov (insert v T) (by rw [card_insert_of_notMem hv, h3])
  have h2 : (insert v T).biUnion (cl adj) ⊆ cl adj v ∪ T.biUnion (Rof adj v) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hu with h | hu
    · rw [h] at hxu
      exact mem_union_left _ hxu
    · rcases mem_union.mp (cl_sub (mem_nb.mp (hT hu)) hxu) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, h⟩)
  have h5 := (card_le_card h2).trans (card_union_le _ _)
  have h4 : (T.biUnion (Rof adj v)).card ≤ ∑ u ∈ T, r adj v u := card_biUnion_le
  rw [card_cl G.c4] at h5
  omega

lemma star3 {v a b c : V} (ha : adj v a) (hb : adj v b) (hc : adj v c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    4 * q ≤ (nb adj v).card + 2 + (r adj v a + (r adj v b + r adj v c)) := by
  have h := G.star (v := v) (T := {a, b, c}) (by
    intro x hx
    rw [mem_nb]
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
    (card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
  rwa [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton] at h

/-- four neighbours of a vertex -/
lemma four {v : V} {T : Finset V} (hT : T ⊆ nb adj v) (h4 : T.card = 4) :
    4 * q ≤ 10 + ∑ u ∈ T, r adj v u := by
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

/-- **Step 1.**  All degrees are at most `q + 1`. -/
lemma deg_le (hq : 3 ≤ q) (v : V) : (nb adj v).card ≤ q + 1 := by
  by_contra hlt
  push Not at hlt
  have ht := G.total v
  generalize hS : ∑ u ∈ nb adj v, r adj v u = S at ht
  generalize hd : (nb adj v).card = d at ht hlt
  have e0 : q ^ 2 = q * q := Nat.pow_two q
  rcases Nat.lt_or_ge d (3 * q) with h | h
  · have h1 := avg (r adj v) (nb adj v) 3 (4 * q - 2 - d) (by omega) (by
      intro T hT h3
      have := G.star hT h3
      omega)
    rw [hS, hd] at h1
    obtain ⟨j, hj⟩ : ∃ j, d = q + 2 + j := ⟨d - (q + 2), by omega⟩
    obtain ⟨i, hi⟩ : ∃ i, 4 * q - 2 - d + 3 = q + 2 + i := ⟨4 * q - 2 - d + 3 - (q + 2), by omega⟩
    have hij : i + j + 3 = 2 * q := by omega
    have e1 : d * (4 * q - 2 - d + 3) = d * (4 * q - 2 - d) + 3 * d := by ring
    rw [hi] at e1
    have e2 : d * (q + 2 + i) = (q + 2) * (q + 2) + (q + 2) * (i + j) + i * j := by
      rw [hj]; ring
    have e3 : (q + 2) * (i + j) + 3 * (q + 2) = (q + 2) * (2 * q) := by
      rw [← hij]; ring
    have e4 : (q + 2) * (q + 2) = q * q + 4 * q + 4 := by ring
    have e5 : (q + 2) * (2 * q) = 2 * (q * q) + 4 * q := by ring
    have e6 : 0 ≤ i * j := Nat.zero_le _
    omega
  · have h1 := avg (r adj v) (nb adj v) 4 (4 * q - 10) (by omega) (by
      intro T hT h3
      have := G.four hT h3
      omega)
    rw [hS, hd] at h1
    have e1 : d * (4 * q - 10 + 4) = d * (4 * q - 10) + 4 * d := by ring
    have e2 : 3 * q * (4 * q - 10 + 4) ≤ d * (4 * q - 10 + 4) := Nat.mul_le_mul_right _ h
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 3 := ⟨q - 3, by omega⟩
    have e3 : 4 * (k + 3) - 10 + 4 = 4 * k + 6 := by omega
    rw [e3] at e1 e2
    have e4 : 3 * (k + 3) * (4 * k + 6) = 12 * (k * k) + 54 * k + 54 := by ring
    have e5 : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by ring
    omega

/-- **Step 2.**  For the neighbours `u` of a vertex `v` of degree `q + 1` the number `r v u` is
`q - 1` or `q`, and `q` occurs at most once. -/
lemma top (hq : 4 ≤ q) {v : V} (hv : (nb adj v).card = q + 1) :
    (∀ u, adj v u → q - 1 ≤ r adj v u ∧ r adj v u ≤ q) ∧
    (∀ u u', adj v u → adj v u' → u ≠ u' → q ≤ r adj v u → q ≤ r adj v u' → False) := by
  have ht := G.total v
  rw [hv] at ht
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  have e0 : (p + 2) ^ 2 = p * p + 4 * p + 4 := by ring
  have low : ∀ u, adj v u → p + 1 ≤ r adj v u := by
    intro a ha
    by_contra hlt
    push Not at hlt
    have ha' : a ∈ nb adj v := mem_nb.mpr ha
    have e1 := card_erase_add_one ha'
    obtain ⟨b, hb, hmin⟩ := exists_min_image ((nb adj v).erase a) (r adj v)
      (by rw [← card_pos]; omega)
    have hbn : adj v b := mem_nb.mp (mem_of_mem_erase hb)
    have hba : b ≠ a := ne_of_mem_erase hb
    have e2 := card_erase_add_one hb
    obtain ⟨c, hc⟩ : (((nb adj v).erase a).erase b).Nonempty := by
      rw [← card_pos]; omega
    have hcb : c ≠ b := ne_of_mem_erase hc
    have hca : c ≠ a := ne_of_mem_erase (mem_of_mem_erase hc)
    have hcn : adj v c := mem_nb.mp (mem_of_mem_erase (mem_of_mem_erase hc))
    have e3 := card_erase_add_one hc
    have s1 := add_sum_erase (nb adj v) (r adj v) ha'
    have s2 := add_sum_erase ((nb adj v).erase a) (r adj v) hb
    have s3 := add_sum_erase (((nb adj v).erase a).erase b) (r adj v) hc
    have big : ∀ u ∈ (((nb adj v).erase a).erase b).erase c, p + 2 ≤ r adj v u := by
      intro u hu
      have hu := mem_of_mem_erase hu
      have hub := ne_of_mem_erase hu
      have hu' := mem_of_mem_erase hu
      have hua := ne_of_mem_erase hu'
      have hun := mem_nb.mp (mem_of_mem_erase hu')
      have h1 := G.star3 ha hbn hun hba.symm hua.symm hub.symm
      have h2 := hmin u hu'
      omega
    have h1 := G.star3 ha hbn hcn hba.symm hca.symm hcb.symm
    have e4 : ((((nb adj v).erase a).erase b).erase c).card = p := by omega
    have s4 : p * (p + 2) ≤ ∑ u ∈ (((nb adj v).erase a).erase b).erase c, r adj v u := by
      have := card_nsmul_le_sum _ (r adj v) (p + 2) big
      rwa [e4, smul_eq_mul] at this
    have e5 : p * (p + 2) = p * p + 2 * p := by ring
    omega
  refine ⟨fun u hu => ⟨by have := low u hu; omega, ?_⟩, ?_⟩
  · have hu' : u ∈ nb adj v := mem_nb.mpr hu
    have e1 := card_erase_add_one hu'
    have s1 := add_sum_erase (nb adj v) (r adj v) hu'
    have e2 : ((nb adj v).erase u).card = p + 2 := by omega
    have s2 : (p + 2) * (p + 1) ≤ ∑ x ∈ (nb adj v).erase u, r adj v x := by
      have := card_nsmul_le_sum ((nb adj v).erase u) (r adj v) (p + 1)
        (fun x hx => low x (mem_nb.mp (mem_of_mem_erase hx)))
      rwa [e2, smul_eq_mul] at this
    have e3 : (p + 2) * (p + 1) = p * p + 3 * p + 2 := by ring
    omega
  · intro u u' hu hu' huu' h1 h2
    have m1 : u ∈ nb adj v := mem_nb.mpr hu
    have m2 : u' ∈ (nb adj v).erase u := mem_erase.mpr ⟨huu'.symm, mem_nb.mpr hu'⟩
    have e1 := card_erase_add_one m1
    have e2 := card_erase_add_one m2
    have s1 := add_sum_erase (nb adj v) (r adj v) m1
    have s2 := add_sum_erase ((nb adj v).erase u) (r adj v) m2
    have e3 : (((nb adj v).erase u).erase u').card = p + 1 := by omega
    have s3 : (p + 1) * (p + 1) ≤ ∑ x ∈ ((nb adj v).erase u).erase u', r adj v x := by
      have := card_nsmul_le_sum (((nb adj v).erase u).erase u') (r adj v) (p + 1)
        (fun x hx => low x (mem_nb.mp (mem_of_mem_erase (mem_of_mem_erase hx))))
      rwa [e3, smul_eq_mul] at this
    have e4 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by ring
    omega

/-- a vertex and two of its neighbours cover at most `3q + 1` vertices -/
lemma cherry (hq : 4 ≤ q) {x y z : V} (hy : adj x y) (hz : adj x z) (hyz : y ≠ z) :
    (cl adj x ∪ (Rof adj x y ∪ Rof adj x z)).card ≤ 3 * q + 1 := by
  have h1 := card_union_le (cl adj x) (Rof adj x y ∪ Rof adj x z)
  have h2 := card_union_le (Rof adj x y) (Rof adj x z)
  have h3 := card_cl G.c4 x
  have h4 := G.deg_le (by omega) x
  have h5 := G.c4.r_succ_le hy
  have h6 := G.c4.r_succ_le hz
  have h7 := G.deg_le (by omega) y
  have h8 := G.deg_le (by omega) z
  by_cases h : (nb adj x).card = q + 1
  · have t1 := (G.top hq h).2 y z hy hz hyz
    unfold r at t1
    by_cases a1 : q ≤ (Rof adj x y).card
    · by_cases a2 : q ≤ (Rof adj x z).card
      · exact (t1 a1 a2).elim
      · omega
    · omega
  · omega

/-- **Step 3.**  All degrees are at least `q`. -/
lemma deg_ge (hq : 4 ≤ q) (v : V) : q ≤ (nb adj v).card := by
  by_contra hlt
  push Not at hlt
  have hle := G.deg_le (by omega)
  -- the neighbours of `v` have degree at most `q`
  have hnb : ∀ u, adj v u → (nb adj u).card ≤ q := by
    intro u hu
    by_contra h
    have h1 : (nb adj u).card = q + 1 := by
      have := hle u
      omega
    have h2 := ((G.top hq h1).1 v (G.c4.symm _ _ hu)).1
    have h3 := G.c4.r_succ_le (G.c4.symm _ _ hu)
    unfold r at h2
    omega
  rcases Nat.lt_or_ge (nb adj v).card 3 with h2 | h3
  · -- degree at most 2
    by_cases hbig : ∃ x y z, adj x y ∧ adj x z ∧ y ≠ z ∧ y ≠ v ∧ z ≠ v ∧ x ≠ v ∧
        (cl adj v \ cl adj x).card ≤ 1
    · obtain ⟨x, y, z, hy, hz, hyz, hyv, hzv, hxv, h1⟩ := hbig
      have hxy := G.c4.ne_of_adj hy
      have hxz := G.c4.ne_of_adj hz
      have h2 := G.cov {v, x, y, z} (by
        rw [card_insert_of_notMem (by simp [hxv.symm, hyv.symm, hzv.symm]),
          card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz])
      have h3 : ({v, x, y, z} : Finset V).biUnion (cl adj) ⊆
          (cl adj v \ cl adj x) ∪ (cl adj x ∪ (Rof adj x y ∪ Rof adj x z)) := by
        intro t ht
        rw [mem_biUnion] at ht
        obtain ⟨a, ha, hta⟩ := ht
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · by_cases h : t ∈ cl adj x
          · exact mem_union_right _ (mem_union_left _ h)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hta, h⟩)
        · exact mem_union_right _ (mem_union_left _ hta)
        · rcases mem_union.mp (cl_sub hy hta) with h | h
          · exact mem_union_right _ (mem_union_left _ h)
          · exact mem_union_right _ (mem_union_right _ (mem_union_left _ h))
        · rcases mem_union.mp (cl_sub hz hta) with h | h
          · exact mem_union_right _ (mem_union_left _ h)
          · exact mem_union_right _ (mem_union_right _ (mem_union_right _ h))
      have h4 := G.cherry hq hy hz hyz
      have h5 := (card_le_card h3).trans (card_union_le _ _)
      omega
    · rcases (nb adj v).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
      · have iso : ∀ w, ¬ adj v w := fun w hw => by
          have := mem_nb.mpr hw
          rw [h0] at this
          exact notMem_empty _ this
        have hd : ∀ x, (nb adj x).card ≤ 1 := by
          intro x
          by_contra h
          push Not at h
          obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp h
          rw [mem_nb] at hy hz
          refine hbig ⟨x, y, z, hy, hz, hyz, ?_, ?_, ?_, ?_⟩
          · rintro rfl
            exact iso x (G.c4.symm _ _ hy)
          · rintro rfl
            exact iso x (G.c4.symm _ _ hz)
          · rintro rfl
            exact iso y hy
          · have h6 : (cl adj v \ cl adj x).card ≤ (cl adj v).card := card_le_card sdiff_subset
            rw [card_cl G.c4, h0, card_empty] at h6
            omega
        obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 4)
          (by rw [card_univ, G.card]; nlinarith)
        have h1 := G.cov T hT
        have h2 := card_biUnion_le_card_mul T (cl adj) 2 (fun x _ => by
          rw [card_cl G.c4]
          have := hd x
          omega)
        rw [hT] at h2
        omega
      · have hvu : adj v u := mem_nb.mp hu
        have hne := G.c4.ne_of_adj hvu
        have e1 := card_erase_add_one hu
        have e2 := card_erase_add_one (mem_nb.mpr (G.c4.symm _ _ hvu))
        have h1 : ((nb adj u).erase v).card ≤ 1 := by
          by_contra h
          push Not at h
          obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp h
          rw [mem_erase, mem_nb] at hy hz
          refine hbig ⟨u, y, z, hy.2, hz.2, hyz, hy.1, hz.1, hne.symm, ?_⟩
          have h6 : cl adj v \ cl adj u ⊆ (nb adj v).erase u := by
            intro t ht
            rw [mem_sdiff, mem_cl, mem_cl] at ht
            push Not at ht
            rw [mem_erase, mem_nb]
            refine ⟨ht.2.1, ht.1.resolve_left ?_⟩
            rintro rfl
            exact ht.2.2 (G.c4.symm _ _ hvu)
          have h7 := card_le_card h6
          omega
        obtain ⟨T, hT, hT4⟩ := exists_superset_card_eq
          (s := ({v, u} : Finset V) ∪ ((nb adj v).erase u ∪ (nb adj u).erase v)) (n := 4)
          (by
            have a1 := card_union_le ({v, u} : Finset V) ((nb adj v).erase u ∪ (nb adj u).erase v)
            have a2 := card_union_le ((nb adj v).erase u) ((nb adj u).erase v)
            have a3 := card_pair hne
            omega)
          (by rw [G.card]; nlinarith)
        have h3 := G.cov T hT4
        have hvuT : ({v, u} : Finset V) ⊆ T := subset_union_left.trans hT
        have h4 : T.biUnion (cl adj) ⊆ {v, u} ∪ (T \ {v, u}).biUnion (cl adj) := by
          have key : ∀ t, t ∈ T → t ∈ ({v, u} : Finset V) ∪ (T \ {v, u}).biUnion (cl adj) := by
            intro t ht
            by_cases h : t ∈ ({v, u} : Finset V)
            · exact mem_union_left _ h
            · exact mem_union_right _ (mem_biUnion.mpr
                ⟨t, mem_sdiff.mpr ⟨ht, h⟩, mem_cl.mpr (Or.inl rfl)⟩)
          intro t ht
          obtain ⟨a, ha, hta⟩ := mem_biUnion.mp ht
          by_cases h : a ∈ ({v, u} : Finset V)
          · apply key
            rcases mem_cl.mp hta with rfl | hta
            · exact ha
            · rcases mem_insert.mp h with rfl | h
              · by_cases htu : t = u
                · rw [htu]
                  exact hvuT (by simp)
                · exact hT (mem_union_right _ (mem_union_left _
                    (mem_erase.mpr ⟨htu, mem_nb.mpr hta⟩)))
              · rw [mem_singleton] at h
                subst h
                by_cases htv : t = v
                · rw [htv]
                  exact hvuT (by simp)
                · exact hT (mem_union_right _ (mem_union_right _
                    (mem_erase.mpr ⟨htv, mem_nb.mpr hta⟩)))
          · exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_sdiff.mpr ⟨ha, h⟩, hta⟩)
        have h5 := (card_le_card h4).trans (card_union_le _ _)
        have h6 := card_biUnion_le_card_mul (T \ {v, u}) (cl adj) (q + 2) (fun x _ => by
          rw [card_cl G.c4]
          have := hle x
          omega)
        have h7 : (T \ {v, u}).card = 2 := by
          rw [card_sdiff_of_subset hvuT, hT4, card_pair hne]
        rw [h7] at h6
        rw [card_pair hne] at h5
        omega
  · obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq h3
    have h1 := G.star hT hT3
    have h2 : ∑ u ∈ T, r adj v u ≤ T.card • (q - 1) := sum_le_card_nsmul _ _ _ (fun u hu => by
      have a1 := G.c4.r_succ_le (mem_nb.mp (hT hu))
      have a2 := hnb u (mem_nb.mp (hT hu))
      unfold r
      omega)
    rw [hT3, smul_eq_mul] at h2
    omega

/-- all degrees are `q` or `q + 1` -/
lemma deg (hq : 4 ≤ q) (v : V) : (nb adj v).card = q ∨ (nb adj v).card = q + 1 := by
  have h1 := G.deg_le (by omega) v
  have h2 := G.deg_ge hq v
  omega

end Good4

end K4
