import RamseyC4K3_KmnBase

/-!
# Every graph without `C₄` on `q² + q + 2` vertices has a good set of `m` vertices, if `q ≥ 200 m³`

A good set with at most `m - 2` elements is enlarged by the two ends of an edge that lies in a triangle
and is in general position to the set (`Hyp.extend`).
-/

open Finset LocalCount K4

set_option linter.unusedSectionVars false

namespace Km

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {m q : ℕ}

/-- the common neighbours of a vertex `a` with the elements of `S`, if `a` is in general position -/
lemma lists (H : C4Free adj) {S : Finset V} {a : V} (h1 : a ∉ cov adj S)
    (h2 : a ∉ S.biUnion (nc adj))
    (h3 : a ∉ (S.offDiag.biUnion (fun p => nb adj p.1 ∩ nb adj p.2)).biUnion (nb adj)) :
    ∃ F : Finset V, F.card = S.card ∧ F ⊆ cov adj S ∧ ∀ p ∈ F, adj a p := by
  have h : ∀ t, ∃ p, t ∈ S → adj t p ∧ adj p a := by
    intro t
    by_cases ht : t ∈ S
    · by_contra hcon
      refine h2 (mem_biUnion.mpr ⟨t, ht, mem_nc.mpr ⟨?_, fun c hc hca => hcon ⟨c, fun _ => ⟨hc, hca⟩⟩⟩⟩)
      rintro rfl
      exact h1 (subset_cov S ht)
    · exact ⟨t, fun h => absurd h ht⟩
  choose f hf using h
  refine ⟨S.image f, card_image_of_injOn (fun t ht t' ht' htt => ?_), ?_, ?_⟩
  · have ht := mem_coe.mp ht
    have ht' := mem_coe.mp ht'
    by_contra hne
    refine h3 (mem_biUnion.mpr ⟨f t, mem_biUnion.mpr ⟨(t, t'), mem_offDiag.mpr ⟨ht, ht', hne⟩,
      mem_inter.mpr ⟨mem_nb.mpr (hf t ht).1, mem_nb.mpr ?_⟩⟩, mem_nb.mpr (hf t ht).2⟩)
    have := (hf t' ht').1
    rwa [← htt] at this
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨t, ht, mem_cl.mpr (Or.inr (hf t ht).1)⟩
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    exact H.symm _ _ (hf t ht).2

/-- the numbers in Step 5 -/
lemma num_extend {m q L : ℤ} (hm : 2 ≤ m) (hq : 200 * m ^ 3 ≤ q) (h1 : 1 ≤ q)
    (hlow : 2 * (q - 1) * (q ^ 2 + q + 2) - (2 * q + 1) * (3 * m ^ 2 * q) - 8 * q * (q + 1) * m ≤
      2 * (2 * m + 1) * L) :
    2 * ((6 * m ^ 2 * q + 2 * (m * q) + m) * (2 * q)) + m * (q + 1) * (2 * q) + 4 * m ^ 2 * q ^ 2 <
      L := by
  have m0 : 0 ≤ m := by linarith
  have q0 : 0 ≤ q := by linarith
  -- everything is compared with `X = m² q²` and `m X = m³ q²`
  have e1 : 2 * (m * q ^ 2) ≤ m ^ 2 * q ^ 2 := by
    have := mul_nonneg (mul_nonneg m0 (show 0 ≤ m - 2 by linarith)) (sq_nonneg q)
    linarith
  have e2 : m * q ≤ m * q ^ 2 := by
    have := mul_nonneg (mul_nonneg m0 q0) (show 0 ≤ q - 1 by linarith)
    linarith
  have e3 : m ^ 2 * q ≤ m ^ 2 * q ^ 2 := by
    have := mul_nonneg (mul_nonneg (sq_nonneg m) q0) (show 0 ≤ q - 1 by linarith)
    linarith
  have e4 : 2 * (m ^ 2 * q ^ 2) ≤ m ^ 3 * q ^ 2 := by
    have := mul_nonneg (mul_nonneg (sq_nonneg m) (show 0 ≤ m - 2 by linarith)) (sq_nonneg q)
    linarith
  have e5 : 200 * (m ^ 3 * q ^ 2) ≤ q ^ 3 := by
    have := mul_nonneg (show 0 ≤ q - 200 * m ^ 3 by linarith) (sq_nonneg q)
    linarith
  have e6 : 4 ≤ m ^ 2 * q ^ 2 := by
    have a1 : 2 * 1 ≤ m * q := mul_le_mul hm h1 (by norm_num) m0
    have a2 : 2 * 2 ≤ (m * q) * (m * q) := mul_le_mul (by linarith) (by linarith) (by norm_num)
      (by linarith)
    linarith
  by_contra hcon
  push Not at hcon
  have f1 : L ≤ 36 * (m ^ 2 * q ^ 2) := by linarith
  have f2 : 2 * (2 * m + 1) * L ≤ 180 * (m ^ 3 * q ^ 2) := by
    have a1 : 2 * (2 * m + 1) * L ≤ 2 * (2 * m + 1) * (36 * (m ^ 2 * q ^ 2)) :=
      mul_le_mul_of_nonneg_left f1 (by linarith)
    linarith
  linarith

/-- the consequences of `Hyp` that are used below -/
structure Facts (adj : V → V → Prop) [DecidableRel adj] (m q : ℕ) (T : Finset V) : Prop where
  hyp : Hyp adj m q
  cardT : T.card < m
  exT : ∀ x, x ∉ T → -(m : ℤ) ≤ ex adj q x
  sum_ge : -(3 * (m : ℤ) ^ 2 * q) ≤ 2 * ∑ v, ex adj q v
  sum_le : (2 * (q : ℤ) + 1) * ∑ v, ex adj q v ≤ (q : ℤ) ^ 2 + q + 2
  ncs : ∑ v, (nc adj v).card ≤ 4 * m ^ 2 * q ^ 2
  deg : ∀ v, (nb adj v).card ≤ 2 * q

/-- the vertices with at least `q` vertices without a common neighbour -/
def bad (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) : Finset V :=
  univ.filter (fun v => q ≤ (nc adj v).card)

lemma mem_bad {v : V} : v ∈ bad adj q ↔ q ≤ (nc adj v).card := by simp [bad]

namespace Facts

variable {T : Finset V} (F : Facts adj m q T)
include F

lemma q_pos : 0 < q := by
  have h1 : 2 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left F.hyp.hm 3
  have := F.hyp.hq
  omega

lemma card_bad : (bad adj q).card ≤ 4 * m ^ 2 * q := by
  have h1 := card_nsmul_le_sum (bad adj q) (fun v => (nc adj v).card) q (fun v hv => mem_bad.mp hv)
  have h2 : ∑ v ∈ bad adj q, (nc adj v).card ≤ ∑ v, (nc adj v).card :=
    sum_le_sum_of_subset (subset_univ _)
  rw [smul_eq_mul] at h1
  have h3 := F.ncs
  refine Nat.le_of_mul_le_mul_right (c := q) ?_ F.q_pos
  calc (bad adj q).card * q ≤ 4 * m ^ 2 * q ^ 2 := by omega
    _ = 4 * m ^ 2 * q * q := by ring

/-- **Step 5.**  A good set with at most `m - 2` elements can be enlarged by two elements. -/
lemma extend {S : Finset V} (hS : Gd adj q S) (hSm : S.card + 2 ≤ m)
    (hSZ : ∀ t ∈ S, (nc adj t).card < q) :
    ∃ S' : Finset V, Gd adj q S' ∧ S'.card = S.card + 2 ∧ ∀ t ∈ S', (nc adj t).card < q := by
  have H := F.hyp.c4
  have hm := F.hyp.hm
  have hq := F.hyp.hq
  have hq0 := F.q_pos
  set W := cov adj S with hW
  set C := S.offDiag.biUnion (fun p => nb adj p.1 ∩ nb adj p.2) with hC
  set L := (darts adj).filter (fun p => ex adj q p.1 + ex adj q p.2 ≤ 0) with hL
  -- sizes
  have cW : W.card ≤ m * (q + 1) := by
    have h1 : (W.card : ℤ) ≤ m * (q + 1) := by
      unfold Gd at hS
      have a1 : (S.card : ℤ) + 2 ≤ m := by exact_mod_cast hSm
      have a2 : (0 : ℤ) ≤ S.card := Int.natCast_nonneg _
      have a3 : (0 : ℤ) ≤ (S.card : ℤ) * (S.card - 1) := by
        rcases Nat.eq_zero_or_pos S.card with h | h
        · rw [h]; norm_num
        · have : (1 : ℤ) ≤ S.card := by exact_mod_cast h
          exact mul_nonneg a2 (by linarith)
      have a4 : (S.card : ℤ) * (q + 1) ≤ m * (q + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact_mod_cast h1
  have cC : C.card ≤ m ^ 2 := by
    have h1 : C.card ≤ S.offDiag.card * 1 := by
      refine card_biUnion_le_card_mul _ _ _ (fun p hp => ?_)
      rw [card_le_one]
      intro x hx y hy
      rw [mem_inter, mem_nb, mem_nb] at hx hy
      exact H.common_uniq (mem_offDiag.mp hp).2.2 hx.1 hx.2 hy.1 hy.2
    rw [offDiag_card] at h1
    have h2 : S.card * S.card ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.pow_two]
    omega
  have cN : (S.biUnion (nc adj)).card ≤ m * q :=
    (card_biUnion_le_card_mul _ _ q (fun t ht => (hSZ t ht).le)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have cCn : (C.biUnion (nb adj)).card ≤ m ^ 2 * (2 * q) :=
    (card_biUnion_le_card_mul _ _ (2 * q) (fun t _ => F.deg t)).trans (Nat.mul_le_mul_right _ cC)
  have cZ := F.card_bad
  have cB : (bad adj q ∪ (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))).card ≤
      6 * m ^ 2 * q + 2 * (m * q) + m := by
    have a1 := card_union_le (bad adj q) (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))
    have a2 := card_union_le W (S.biUnion (nc adj) ∪ C.biUnion (nb adj))
    have a3 := card_union_le (S.biUnion (nc adj)) (C.biUnion (nb adj))
    have a4 : m * (q + 1) = m * q + m := by ring
    have a5 : m ^ 2 * (2 * q) = 2 * (m ^ 2 * q) := by ring
    have a6 : 4 * m ^ 2 * q = 4 * (m ^ 2 * q) := by ring
    have a7 : 6 * m ^ 2 * q = 6 * (m ^ 2 * q) := by ring
    omega
  -- there are more usable pairs than blocked ones
  have hlow := F.hyp.low_darts F.cardT F.exT F.sum_ge F.deg
  rw [← hL] at hlow
  have hcount : 2 * ((bad adj q ∪ (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))).card * (2 * q)) +
      W.card * (2 * q) + ∑ v, (nc adj v).card < L.card := by
    have h1 : 2 * ((bad adj q ∪ (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))).card * (2 * q)) +
        W.card * (2 * q) + ∑ v, (nc adj v).card ≤
        2 * ((6 * m ^ 2 * q + 2 * (m * q) + m) * (2 * q)) + m * (q + 1) * (2 * q) +
          4 * m ^ 2 * q ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cB))
        (Nat.mul_le_mul_right _ cW)) F.ncs
    refine lt_of_le_of_lt h1 ?_
    have h2 := num_extend (m := (m : ℤ)) (q := (q : ℤ)) (L := (L.card : ℤ)) (by exact_mod_cast hm)
      (by exact_mod_cast hq) (by exact_mod_cast hq0) hlow
    exact_mod_cast h2
  obtain ⟨x, y, z, hxyL, hxB, hyB, hzW, hxy, hxz, hyz⟩ := exists_dart H F.deg L (filter_subset _ _)
    (bad adj q ∪ (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))) W hcount
  simp only [mem_union, not_or] at hxB hyB
  obtain ⟨x1, x2, x3, x4⟩ := hxB
  obtain ⟨y1, y2, y3, y4⟩ := hyB
  obtain ⟨Fx, fx1, fx2, fx3⟩ := lists H x2 x3 x4
  obtain ⟨Fy, fy1, fy2, fy3⟩ := lists H y2 y3 y4
  have hne := H.ne_of_adj hxy
  have hxS : x ∉ insert y S := by
    rw [mem_insert, not_or]
    exact ⟨hne, fun h => x2 (subset_cov S h)⟩
  have hyS : y ∉ S := fun h => y2 (subset_cov S h)
  have hcard : (insert x (insert y S)).card = S.card + 2 := by
    rw [card_insert_of_notMem hxS, card_insert_of_notMem hyS]
  refine ⟨insert x (insert y S), ?_, hcard, ?_⟩
  · -- the new set is good
    have hdisj : Disjoint Fx Fy := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have := H.common_uniq hne (fx3 p hp) (fy3 p hp') hxz hyz
      rw [this] at hp
      exact hzW (fx2 hp)
    have h1 : (Fx ∪ Fy).card ≤ ((cl adj x ∪ cl adj y) ∩ W).card := by
      refine card_le_card (union_subset (fun p hp => ?_) (fun p hp => ?_))
      · exact mem_inter.mpr ⟨mem_union_left _ (mem_cl.mpr (Or.inr (fx3 p hp))), fx2 hp⟩
      · exact mem_inter.mpr ⟨mem_union_right _ (mem_cl.mpr (Or.inr (fy3 p hp))), fy2 hp⟩
    rw [card_union_of_disjoint hdisj, fx1, fy1] at h1
    have h2 := card_sdiff_add_card_inter (cl adj x ∪ cl adj y) W
    have h3 := Good4.tri_pair H hxy hxz hyz
    have h4 := (mem_filter.mp hxyL).2
    unfold ex at h4
    have h5 : cov adj (insert x (insert y S)) = (cl adj x ∪ cl adj y) ∪ W := by
      rw [cov_insert, cov_insert, union_assoc]
    have h6 := card_sdiff_add_card (cl adj x ∪ cl adj y) W
    unfold Gd at hS ⊢
    rw [h5, ← h6, hcard]
    rw [← hW] at hS
    have h7 : (((cl adj x ∪ cl adj y) \ W).card : ℤ) + 2 * S.card ≤ 2 * q + 1 := by
      simp only at h4
      omega
    push_cast
    linarith
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · by_contra h
      exact x1 (mem_bad.mpr (by omega))
    rcases mem_insert.mp ht with rfl | ht
    · by_contra h
      exact y1 (mem_bad.mpr (by omega))
    · exact hSZ t ht

/-- a good set with one or three elements, for odd `m` -/
lemma start_odd (h3 : 3 ≤ m) : ∃ S : Finset V, Gd adj q S ∧ (S.card = 1 ∨ S.card = 3) ∧
    ∀ t ∈ S, (nc adj t).card < q := by
  classical
  have H := F.hyp.c4
  have hq := F.hyp.hq
  have hq0 := F.q_pos
  by_cases h : ∃ v, (nc adj v).card < q ∧ ex adj q v ≤ -1
  · obtain ⟨v, h1, h2⟩ := h
    refine ⟨{v}, ?_, Or.inl (card_singleton v), fun t ht => by rwa [mem_singleton.mp ht]⟩
    unfold Gd cov
    unfold ex at h2
    rw [singleton_biUnion, card_cl H, card_singleton]
    push_cast
    linarith
  · have hge : ∀ v, (nc adj v).card < q → 0 ≤ ex adj q v := by
      intro v hv
      by_contra hcon
      exact h ⟨v, hv, by omega⟩
    -- the vertices of positive excess
    set P := univ.filter (fun v => 1 ≤ ex adj q v) with hP
    have hpt : ∀ v ∈ (univ : Finset V), (if v ∈ P then (1 : ℤ) else 0) -
        m * (if v ∈ bad adj q then 1 else 0) - (q + 1) * (if v ∈ T then 1 else 0) ≤ ex adj q v := by
      intro v _
      have a1 : (0 : ℤ) ≤ m * (if v ∈ bad adj q then 1 else 0) := by split_ifs <;> positivity
      have a2 : (0 : ℤ) ≤ (q + 1) * (if v ∈ T then 1 else 0) := by split_ifs <;> positivity
      by_cases b1 : v ∈ P
      · rw [ite_eq_left b1]
        have := (mem_filter.mp b1).2
        linarith
      · rw [ite_eq_right b1]
        by_cases b2 : v ∈ bad adj q
        · rw [ite_eq_left b2]
          by_cases b3 : v ∈ T
          · rw [ite_eq_left b3]
            unfold ex
            have : (0 : ℤ) ≤ m := Int.natCast_nonneg m
            have := Int.natCast_nonneg (nb adj v).card
            linarith
          · rw [ite_eq_right b3]
            have := F.exT v b3
            linarith
        · have := hge v (by
            by_contra hcon
            exact b2 (mem_bad.mpr (by omega)))
          rw [ite_eq_right b2]
          linarith
    have h1 := sum_le_sum hpt
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole, sum_boole,
      filter_mem_eq_inter, filter_mem_eq_inter, filter_mem_eq_inter, univ_inter, univ_inter,
      univ_inter] at h1
    have hZ := F.card_bad
    have m3 : (3 : ℤ) ≤ m := by exact_mod_cast h3
    have q2 : (200 : ℤ) * m ^ 3 ≤ q := by exact_mod_cast hq
    have q1 : (1 : ℤ) ≤ q := by exact_mod_cast hq0
    have hZ' : ((bad adj q).card : ℤ) ≤ 4 * (m : ℤ) ^ 2 * q := by exact_mod_cast hZ
    have hsum : ∑ v, ex adj q v ≤ q := by
      by_contra hcon
      push Not at hcon
      have := F.sum_le
      have e1 : (2 * (q : ℤ) + 1) * (q + 1) ≤ (2 * q + 1) * ∑ v, ex adj q v :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have hPc : (P.card : ℤ) ≤ 5 * (m : ℤ) ^ 3 * q := by
      have e1 : (m : ℤ) * (bad adj q).card ≤ m * (4 * (m : ℤ) ^ 2 * q) :=
        mul_le_mul_of_nonneg_left hZ' (by linarith)
      have e2 : ((q : ℤ) + 1) * T.card ≤ (q + 1) * m :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast F.cardT.le) (by linarith)
      have e3 : (9 : ℤ) * m ≤ m ^ 3 := by nlinarith [mul_nonneg (show (0:ℤ) ≤ m by linarith) (show (0:ℤ) ≤ m - 3 by linarith)]
      have e4 : (9 : ℤ) * m * q ≤ m ^ 3 * q := mul_le_mul_of_nonneg_right e3 (by linarith)
      have e5 : (3 : ℤ) * q ≤ m * q := mul_le_mul_of_nonneg_right m3 (by linarith)
      have e6 : (m : ℤ) * 1 ≤ m * q := mul_le_mul_of_nonneg_left q1 (by linarith)
      linarith
    -- a triangle without vertices of positive excess and without bad vertices
    have hB : (P ∪ bad adj q).card ≤ 5 * m ^ 3 * q + 4 * m ^ 2 * q := by
      have e1 := card_union_le P (bad adj q)
      have e2 : P.card ≤ 5 * m ^ 3 * q := by exact_mod_cast hPc
      omega
    have hD : 2 * ((P ∪ bad adj q).card * (2 * q)) + (P ∪ bad adj q).card * (2 * q) +
        ∑ v, (nc adj v).card < (darts adj).card := by
      have e1 : 2 * ((P ∪ bad adj q).card * (2 * q)) + (P ∪ bad adj q).card * (2 * q) +
          ∑ v, (nc adj v).card ≤ 2 * ((5 * m ^ 3 * q + 4 * m ^ 2 * q) * (2 * q)) +
            (5 * m ^ 3 * q + 4 * m ^ 2 * q) * (2 * q) + 4 * m ^ 2 * q ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB))
          (Nat.mul_le_mul_right _ hB)) F.ncs
      refine lt_of_le_of_lt e1 ?_
      have e2 : ((2 * ((5 * m ^ 3 * q + 4 * m ^ 2 * q) * (2 * q)) +
          (5 * m ^ 3 * q + 4 * m ^ 2 * q) * (2 * q) + 4 * m ^ 2 * q ^ 2 : ℕ) : ℤ) <
          ((darts adj).card : ℤ) := by
        have g1 := sum_darts_fst (adj := adj) (fun _ => (1 : ℤ))
        rw [sum_const, nsmul_eq_mul, mul_one] at g1
        have g2 : ∑ x, ((nb adj x).card : ℤ) * 1 =
            ∑ v, ex adj q v + ((q : ℤ) ^ 2 + q + 2) * (q + 1) := by
          simp_rw [mul_one, deg_eq_ex (q := q)]
          rw [sum_add_distrib, sum_const, card_univ, F.hyp.card, nsmul_eq_mul]
          push_cast
          ring
        rw [g1, g2]
        have g3 := F.sum_ge
        have b2 : (200 : ℤ) * m ^ 3 * q ^ 2 ≤ q * q ^ 2 :=
          mul_le_mul_of_nonneg_right q2 (by positivity)
        have b3 : (3 : ℤ) * m ^ 2 ≤ m ^ 3 := by nlinarith [sq_nonneg (m : ℤ)]
        have b4 : (3 : ℤ) * m ^ 2 * q ^ 2 ≤ m ^ 3 * q ^ 2 :=
          mul_le_mul_of_nonneg_right b3 (by positivity)
        have b5 : (m : ℤ) ^ 2 * q ≤ m ^ 2 * q ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have b6 : (0 : ℤ) ≤ (m : ℤ) ^ 3 * q ^ 2 := by positivity
        push_cast
        linarith [b2, b4, b5, b6, g3, sq_nonneg (q : ℤ)]
      exact_mod_cast e2
    obtain ⟨x, y, z, -, hx, hy, hz, hxy, hxz, hyz⟩ := exists_dart H F.deg (darts adj) subset_rfl
      (P ∪ bad adj q) (P ∪ bad adj q) hD
    have key : ∀ v, v ∉ P ∪ bad adj q → (nc adj v).card < q ∧ (nb adj v).card = q + 1 := by
      intro v hv
      rw [mem_union, not_or] at hv
      have a1 : (nc adj v).card < q := by
        by_contra hcon
        exact hv.2 (mem_bad.mpr (by omega))
      have a2 := hge v a1
      have a3 : ¬ 1 ≤ ex adj q v := fun hcon => hv.1 (mem_filter.mpr ⟨mem_univ _, hcon⟩)
      unfold ex at a2 a3
      exact ⟨a1, by omega⟩
    obtain ⟨nx, dx⟩ := key x hx
    obtain ⟨ny, dy⟩ := key y hy
    obtain ⟨nz, dz⟩ := key z hz
    have hc3 : ({x, y, z} : Finset V).card = 3 :=
      card_eq_three.mpr ⟨x, y, z, H.ne_of_adj hxy, H.ne_of_adj hxz, H.ne_of_adj hyz, rfl⟩
    refine ⟨{x, y, z}, ?_, Or.inr hc3, ?_⟩
    · have a1 := Good4.tri_pair H hxy hxz hyz
      have a2 : cov adj ({x, y, z} : Finset V) = cl adj z ∪ (cl adj x ∪ cl adj y) := by
        unfold cov
        rw [biUnion_insert, biUnion_insert, singleton_biUnion, ← union_assoc, union_comm]
      have a3 := card_sdiff_add_card (cl adj z) (cl adj x ∪ cl adj y)
      have a4 := card_sdiff_add_card_inter (cl adj z) (cl adj x ∪ cl adj y)
      have a5 : ({x, y, z} : Finset V) ⊆ cl adj z ∩ (cl adj x ∪ cl adj y) := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rw [mem_inter, mem_union, mem_cl, mem_cl, mem_cl]
        rcases ht with rfl | rfl | rfl
        · exact ⟨Or.inr (H.symm _ _ hxz), Or.inl (Or.inl rfl)⟩
        · exact ⟨Or.inr (H.symm _ _ hyz), Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inl rfl, Or.inl (Or.inr hxz)⟩
      have a6 := card_le_card a5
      rw [hc3] at a6
      have a7 := card_cl H z
      unfold Gd
      rw [a2, ← a3, hc3]
      push_cast
      omega
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption

/-- enlarging a good set by `2 j` elements -/
lemma extend_many {S : Finset V} (hS : Gd adj q S) (hSZ : ∀ t ∈ S, (nc adj t).card < q) (j : ℕ)
    (hj : S.card + 2 * j ≤ m) : ∃ S' : Finset V, Gd adj q S' ∧ S'.card = S.card + 2 * j ∧
      ∀ t ∈ S', (nc adj t).card < q := by
  induction j with
  | zero => exact ⟨S, hS, rfl, hSZ⟩
  | succ j ih =>
    obtain ⟨S₁, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨S₂, g1, g2, g3⟩ := F.extend h1 (by omega) h3
    exact ⟨S₂, g1, by omega, g3⟩

/-- **Step 6.** -/
theorem false : False := by
  have hm := F.hyp.hm
  rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
  · have h0 : Gd adj q (∅ : Finset V) := by simp [Gd, cov]
    obtain ⟨S, h1, h2, -⟩ := F.extend_many h0 (fun t ht => absurd ht (notMem_empty t)) j
      (by rw [card_empty]; omega)
    exact F.hyp.no S (by rw [h2, card_empty]; omega) h1
  · obtain ⟨S₀, s1, s2, s3⟩ := F.start_odd (by omega)
    rcases s2 with s2 | s2
    · obtain ⟨S, h1, h2, -⟩ := F.extend_many s1 s3 j (by omega)
      exact F.hyp.no S (by omega) h1
    · obtain ⟨S, h1, h2, -⟩ := F.extend_many s1 s3 (j - 1) (by omega)
      exact F.hyp.no S (by omega) h1

end Facts

/-- there is no graph with the property `Hyp` -/
theorem Hyp.false (H : Hyp adj m q) : False := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := H.facts
  exact Facts.false (T := T) ⟨H, h1, h2, h3, h4, h5, h6⟩

end Km
