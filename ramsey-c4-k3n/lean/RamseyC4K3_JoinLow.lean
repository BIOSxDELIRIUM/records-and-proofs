import RamseyC4K3_JoinBasic

/-!
# Theorem H, part 2: Step 2 (low vertices) and the counting facts

A graph with `HypI` has at most `20 m² q` vertices of negative excess (Step 2): otherwise `m` of them,
chosen one after the other in general position, form a good independent set.  Hence the sum of all
excesses is at least `-25 m³ q`, few pairs have no common neighbour, and many adjacent pairs have a
nonpositive sum of excesses.
-/

open Finset LocalCount K4 Km

set_option linter.unusedSectionVars false

namespace Kh

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {m q : ℕ}

/-- the common neighbours of pairs of elements of `S` -/
def cn (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) : Finset V :=
  S.offDiag.biUnion (fun p => nb adj p.1 ∩ nb adj p.2)

lemma card_cn (H : C4Free adj) (S : Finset V) : (cn adj S).card ≤ S.card * S.card := by
  have h1 : (cn adj S).card ≤ S.offDiag.card * 1 := by
    refine card_biUnion_le_card_mul _ _ _ (fun p hp => ?_)
    rw [card_le_one]
    intro x hx y hy
    rw [mem_inter, mem_nb, mem_nb] at hx hy
    exact H.common_uniq (mem_offDiag.mp hp).2.2 hx.1 hx.2 hy.1 hy.2
  rw [offDiag_card] at h1
  have h2 := Nat.sub_le (S.card * S.card) S.card
  omega

/-- **Adding a vertex in general position** keeps a set good. -/
lemma add_one (H : C4Free adj) {S : Finset V} {x : V} (hS : Gd adj q S) (h1 : x ∉ cov adj S)
    (h2 : x ∉ S.biUnion (nc adj)) (h3 : x ∉ (cn adj S).biUnion (nb adj))
    (hx : (nb adj x).card ≤ q) : Gd adj q (insert x S) := by
  obtain ⟨Fx, f1, f2, f3⟩ := lists H h1 h2 h3
  have hxS : x ∉ S := fun h => h1 (subset_cov S h)
  have e1 : Fx ⊆ cl adj x ∩ cov adj S := fun p hp =>
    mem_inter.mpr ⟨mem_cl.mpr (Or.inr (f3 p hp)), f2 hp⟩
  have e2 := card_le_card e1
  have e3 := card_union_add_card_inter (cl adj x) (cov adj S)
  have e4 := card_cl H x
  rw [f1] at e2
  have g1 : ((cl adj x ∪ cov adj S).card : ℤ) + (cl adj x ∩ cov adj S).card =
      (cl adj x).card + (cov adj S).card := by exact_mod_cast e3
  have g2 : (S.card : ℤ) ≤ (cl adj x ∩ cov adj S).card := by exact_mod_cast e2
  have g3 : ((cl adj x).card : ℤ) ≤ q + 1 := by
    have : (cl adj x).card ≤ q + 1 := by omega
    exact_mod_cast this
  unfold Gd at hS ⊢
  rw [cov_insert, card_insert_of_notMem hxS]
  push_cast
  linarith

/-- the numbers in the choice of Step 2 -/
lemma num_grow {m q k c1 c2 c3 : ℤ} (hm : 2 ≤ m) (hq : 1 ≤ q) (hk0 : 0 ≤ k) (hk : k + 1 ≤ m)
    (h1 : c1 ≤ k * (q + 1)) (h2 : c2 ≤ k * (10 * m * q)) (h3 : c3 ≤ k * k * (2 * q)) :
    c1 + c2 + c3 < 13 * m ^ 2 * q := by
  have m0 : 0 ≤ m := by linarith
  have q0 : 0 ≤ q := by linarith
  have a1 : k * (q + 1) ≤ (m - 1) * (q + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have a2 : k * (10 * m * q) ≤ (m - 1) * (10 * m * q) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg (by norm_num) m0) q0)
  have a3 : k * k * (2 * q) ≤ (m - 1) * (m - 1) * (2 * q) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hk0 (by linarith))
      (by linarith)
  have a4 : 0 ≤ m ^ 2 * q := mul_nonneg (sq_nonneg m) q0
  have a5 : 0 ≤ (m - 1) * q := mul_nonneg (by linarith) q0
  have a6 : 0 ≤ m * (q - 1) := mul_nonneg m0 (by linarith)
  have a7 : 0 ≤ m * q := mul_nonneg m0 q0
  linarith

/-- **Step 2, the choice.**  A set `A` of more than `13 m² q` vertices of degree at most `q`, each with
fewer than `10 m q` vertices without a common neighbour, contains `k ≤ m` independent vertices that form
a good set. -/
lemma grow (H : C4Free adj) (hm : 2 ≤ m) (hq : 1 ≤ q) (A : Finset V)
    (hA : ∀ v ∈ A, (nb adj v).card ≤ q ∧ (nc adj v).card < 10 * m * q)
    (hdeg : ∀ v, (nb adj v).card ≤ 2 * q) (hAc : 13 * m ^ 2 * q < A.card) :
    ∀ k, k ≤ m → ∃ S ⊆ A, S.card = k ∧ (∀ x ∈ S, ∀ y ∈ S, ¬ adj x y) ∧ Gd adj q S := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, card_empty, fun x hx => absurd hx (notMem_empty x), by simp [Gd, cov]⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, hSA, hSc, hSi, hSg⟩ := ih (by omega)
    have c1 : (cov adj S).card ≤ S.card * (q + 1) :=
      card_biUnion_le_card_mul S (cl adj) (q + 1) (fun t ht => by
        rw [card_cl H]
        have := (hA t (hSA ht)).1
        omega)
    have c2 : (S.biUnion (nc adj)).card ≤ S.card * (10 * m * q) :=
      card_biUnion_le_card_mul _ _ _ (fun t ht => (hA t (hSA ht)).2.le)
    have c3 := card_cn H S
    have c4 : ((cn adj S).biUnion (nb adj)).card ≤ (cn adj S).card * (2 * q) :=
      card_biUnion_le_card_mul _ _ _ (fun t _ => hdeg t)
    have c5 : (cn adj S).card * (2 * q) ≤ S.card * S.card * (2 * q) := Nat.mul_le_mul_right _ c3
    have c6 := card_union_le (cov adj S) (S.biUnion (nc adj) ∪ (cn adj S).biUnion (nb adj))
    have c7 := card_union_le (S.biUnion (nc adj)) ((cn adj S).biUnion (nb adj))
    have hlt : (cov adj S ∪ (S.biUnion (nc adj) ∪ (cn adj S).biUnion (nb adj))).card < A.card := by
      have n1 := num_grow (m := (m : ℤ)) (q := (q : ℤ)) (k := (S.card : ℤ))
        (c1 := ((cov adj S).card : ℤ)) (c2 := ((S.biUnion (nc adj)).card : ℤ))
        (c3 := (((cn adj S).biUnion (nb adj)).card : ℤ)) (by exact_mod_cast hm)
        (by exact_mod_cast hq) (Int.natCast_nonneg _) (by rw [hSc]; exact_mod_cast hk)
        (by exact_mod_cast c1) (by exact_mod_cast c2) (by exact_mod_cast c4.trans c5)
      have n2 : (cov adj S).card + (S.biUnion (nc adj)).card + ((cn adj S).biUnion (nb adj)).card <
          13 * m ^ 2 * q := by exact_mod_cast n1
      omega
    obtain ⟨x, hxA, hxB⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_union, not_or] at hxB
    obtain ⟨h1, h2, h3⟩ := hxB
    have hxS : x ∉ S := fun h => h1 (subset_cov S h)
    refine ⟨insert x S, insert_subset hxA hSA, by rw [card_insert_of_notMem hxS, hSc], ?_,
      add_one H hSg h1 h2 h3 (hA x hxA).1⟩
    have hn : ∀ t ∈ S, ¬ adj x t := fun t ht h =>
      h1 (mem_biUnion.mpr ⟨t, ht, mem_cl.mpr (Or.inr (H.symm _ _ h))⟩)
    intro u hu w hw huw
    rw [mem_insert] at hu hw
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · exact H.irr _ huw
    · exact hn w hw huw
    · exact hn u hu (H.symm _ _ huw)
    · exact hSi u hu w hw huw

/-- the vertices of negative excess -/
def Lw (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) : Finset V :=
  univ.filter (fun v => ex adj q v ≤ -1)

lemma mem_Lw {v : V} : v ∈ Lw adj q ↔ ex adj q v ≤ -1 := by simp [Lw]

/-- the vertices with at least `10 m q` vertices without a common neighbour -/
def Z1 (adj : V → V → Prop) [DecidableRel adj] (m q : ℕ) : Finset V :=
  univ.filter (fun v => 10 * m * q ≤ (nc adj v).card)

lemma mem_Z1 {v : V} : v ∈ Z1 adj m q ↔ 10 * m * q ≤ (nc adj v).card := by simp [Z1]

/-- the vertices of positive excess -/
def Pex (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) : Finset V :=
  univ.filter (fun v => 1 ≤ ex adj q v)

lemma mem_Pex {v : V} : v ∈ Pex adj q ↔ 1 ≤ ex adj q v := by simp [Pex]

/-- a lower bound for the excess -/
lemma low_lower (v : V) : 0 ≤ ex adj q v + (m : ℤ) * (if v ∈ Lw adj q then 1 else 0) +
    ((q : ℤ) + 1) * (if v ∈ V0 adj m q then 1 else 0) := by
  have a0 : (0 : ℤ) ≤ (m : ℤ) * (if v ∈ Lw adj q then 1 else 0) := by split_ifs <;> positivity
  by_cases h0 : v ∈ V0 adj m q
  · rw [if_pos h0]
    have : -((q : ℤ) + 1) ≤ ex adj q v := by
      unfold ex
      have := Int.natCast_nonneg (nb adj v).card
      linarith
    linarith
  · rw [if_neg h0]
    have h0' : -(m : ℤ) < ex adj q v := by
      by_contra hc
      push Not at hc
      exact h0 (mem_V0.mpr hc)
    by_cases h1 : v ∈ Lw adj q
    · rw [if_pos h1]
      linarith
    · rw [if_neg h1]
      have : -1 < ex adj q v := by
        by_contra hc
        push Not at hc
        exact h1 (mem_Lw.mpr hc)
      linarith

lemma sum_ex_ge :
    -((m : ℤ) * (Lw adj q).card + ((q : ℤ) + 1) * (V0 adj m q).card) ≤ ∑ v, ex adj q v := by
  have h : 0 ≤ ∑ v, (ex adj q v + (m : ℤ) * (if v ∈ Lw adj q then 1 else 0) +
      ((q : ℤ) + 1) * (if v ∈ V0 adj m q then 1 else 0)) := sum_nonneg (fun v _ => low_lower v)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole,
    filter_mem_eq_inter, filter_mem_eq_inter, univ_inter, univ_inter] at h
  linarith

/-- the numbers in Step 2 -/
lemma num_low {m q ℓ w z v0 P Q E : ℤ} (hm : 2 ≤ m) (hq : 1000 * m ^ 4 ≤ q)
    (h1 : ℓ ≤ w + z) (h2 : w ≤ 13 * m ^ 2 * q) (h3 : 10 * m * q * z ≤ P)
    (h4 : Q + P = q ^ 2 + q + 2 - (2 * q + 1) * E) (h5 : 0 ≤ Q)
    (h6 : 0 ≤ E + m * ℓ + (q + 1) * v0) (h7 : v0 ≤ 4 * m ^ 2) : ℓ ≤ 20 * m ^ 2 * q := by
  obtain ⟨p1, p2, p3⟩ := mpow hm
  have m0 : 0 ≤ m := by linarith
  have q16 : 16000 ≤ q := by linarith
  have q0 : 0 ≤ q := by linarith
  have k0 : 0 ≤ 10 * m * q := mul_nonneg (mul_nonneg (by norm_num) m0) q0
  have a1 := mul_le_mul_of_nonneg_left h1 k0
  have a2 := mul_le_mul_of_nonneg_left h2 k0
  have a3 := mul_le_mul_of_nonneg_left (show -E ≤ m * ℓ + (q + 1) * v0 by linarith)
    (show (0 : ℤ) ≤ 2 * q + 1 by linarith)
  have a4 := mul_le_mul_of_nonneg_left h7
    (show (0 : ℤ) ≤ (2 * q + 1) * (q + 1) from mul_nonneg (by linarith) (by linarith))
  have b1 := mul_le_mul_of_nonneg_right p2 (sq_nonneg q)
  have b2 := mul_le_mul_of_nonneg_left q16 (mul_nonneg (pow_nonneg m0 3) q0)
  have b3 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ m ^ 3 by linarith) (sq_nonneg q)
  have b5 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by linarith) q0
  have c1 := mul_le_mul_of_nonneg_right (show m ^ 2 ≤ m ^ 3 by linarith) q0
  have c2 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by linarith) (pow_nonneg m0 3)
  by_contra hc
  push Not at hc
  have a5 := mul_le_mul_of_nonneg_right hc.le
    (show (0 : ℤ) ≤ 8 * m * q - m from by nlinarith)
  linarith

namespace HypI

variable (H : HypI adj m q)
include H

lemma q_big : (16000 : ℤ) ≤ q := by
  obtain ⟨m2, q4⟩ := H.num
  obtain ⟨p1, p2, p3⟩ := mpow m2
  linarith

lemma q_pos : 0 < q := by
  have := H.q_big
  have : (0 : ℤ) < q := by linarith
  exact_mod_cast this

/-- Step 2: few low vertices outside `Z1` -/
lemma card_LZ : (Lw adj q \ Z1 adj m q).card ≤ 13 * m ^ 2 * q := by
  by_contra hcon
  push Not at hcon
  have hq1 : 1 ≤ q := H.q_pos
  have hA : ∀ v ∈ Lw adj q \ Z1 adj m q, (nb adj v).card ≤ q ∧ (nc adj v).card < 10 * m * q := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    refine ⟨?_, ?_⟩
    · have h3 := mem_Lw.mp h1
      unfold ex at h3
      have : ((nb adj v).card : ℤ) ≤ q := by linarith
      exact_mod_cast this
    · by_contra hc
      push Not at hc
      exact h2 (mem_Z1.mpr hc)
  obtain ⟨S, -, hSc, hSi, hSg⟩ :=
    grow H.c4 H.hm hq1 (Lw adj q \ Z1 adj m q) hA H.deg hcon m le_rfl
  exact H.no S hSc hSi hSg

/-- **Step 2.**  At most `20 m² q` vertices of negative excess. -/
lemma card_Lw : (Lw adj q).card ≤ 20 * m ^ 2 * q := by
  obtain ⟨m2, q4⟩ := H.num
  have c1 : (Lw adj q).card ≤ (Lw adj q \ Z1 adj m q).card + (Z1 adj m q).card := by
    have a1 := card_sdiff_add_card_inter (Lw adj q) (Z1 adj m q)
    have a2 := card_le_card (inter_subset_right (s₁ := Lw adj q) (s₂ := Z1 adj m q))
    omega
  have c2 := H.card_LZ
  have c3 : (Z1 adj m q).card * (10 * m * q) ≤ ∑ v, (nc adj v).card := by
    have h1 := card_nsmul_le_sum (Z1 adj m q) (fun v => (nc adj v).card) (10 * m * q)
      (fun v hv => mem_Z1.mp hv)
    rw [smul_eq_mul] at h1
    exact h1.trans (sum_le_sum_of_subset (subset_univ _))
  have c4 := key_sum H.c4 H.card
  have c5 := sum_ex_ge (adj := adj) (m := m) (q := q)
  have c6 := H.card_V0
  have hsq : 0 ≤ ∑ v, ex adj q v ^ 2 := sum_nonneg (fun v _ => sq_nonneg _)
  generalize hP : (∑ v, (nc adj v).card) = P at c3 c4
  have d1 : ((Lw adj q).card : ℤ) ≤ (Lw adj q \ Z1 adj m q).card + (Z1 adj m q).card := by
    exact_mod_cast c1
  have d2 : ((Lw adj q \ Z1 adj m q).card : ℤ) ≤ 13 * m ^ 2 * q := by exact_mod_cast c2
  have d3 : 10 * (m : ℤ) * q * (Z1 adj m q).card ≤ P := by
    have : (((Z1 adj m q).card * (10 * m * q) : ℕ) : ℤ) ≤ (P : ℤ) := by exact_mod_cast c3
    push_cast at this
    linarith
  have d7 : ((V0 adj m q).card : ℤ) ≤ 4 * m ^ 2 := by
    have : (V0 adj m q).card ≤ 4 * m ^ 2 := c6.le
    exact_mod_cast this
  have e := num_low m2 q4 d1 d2 d3 c4 hsq (by linarith) d7
  exact_mod_cast e

lemma card_V0' : ((V0 adj m q).card : ℤ) ≤ 4 * m ^ 2 := by
  have : (V0 adj m q).card ≤ 4 * m ^ 2 := H.card_V0.le
  exact_mod_cast this

/-- the sum of all excesses is at least `-25 m³ q` -/
lemma sum_ge : -(25 * (m : ℤ) ^ 3 * q) ≤ ∑ v, ex adj q v := by
  obtain ⟨m2, q4⟩ := H.num
  obtain ⟨p1, p2, p3⟩ := mpow m2
  have c5 := sum_ex_ge (adj := adj) (m := m) (q := q)
  have d1 : ((Lw adj q).card : ℤ) ≤ 20 * m ^ 2 * q := by exact_mod_cast H.card_Lw
  have d7 := H.card_V0'
  have m0 : (0 : ℤ) ≤ m := by linarith
  have q1 : (1 : ℤ) ≤ q := by linarith [H.q_big]
  have a1 := mul_le_mul_of_nonneg_left d1 m0
  have a2 := mul_le_mul_of_nonneg_left d7 (show (0 : ℤ) ≤ q + 1 by linarith)
  have b1 := mul_le_mul_of_nonneg_right p2 (show (0 : ℤ) ≤ q by linarith)
  have b2 := mul_le_mul_of_nonneg_left q1 (show (0 : ℤ) ≤ m ^ 3 by linarith)
  linarith

/-- the sum of all excesses is at most `q` -/
lemma sum_le : ∑ v, ex adj q v ≤ q := by
  have hk := key_sum H.c4 H.card
  have hsq : 0 ≤ ∑ v, ex adj q v ^ 2 := sum_nonneg (fun v _ => sq_nonneg _)
  have hP := Int.natCast_nonneg (∑ v, (nc adj v).card)
  have q1 : (1 : ℤ) ≤ q := by linarith [H.q_big]
  by_contra hcon
  push Not at hcon
  have e1 : (2 * (q : ℤ) + 1) * (q + 1) ≤ (2 * q + 1) * ∑ v, ex adj q v :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [sq_nonneg (q : ℤ)]

/-- few pairs without a common neighbour -/
lemma ncs : ∑ v, (nc adj v).card ≤ 60 * (m ^ 3 * q ^ 2) := by
  obtain ⟨m2, q4⟩ := H.num
  obtain ⟨p1, p2, p3⟩ := mpow m2
  have hk := key_sum H.c4 H.card
  have hsq : 0 ≤ ∑ v, ex adj q v ^ 2 := sum_nonneg (fun v _ => sq_nonneg _)
  have hE := H.sum_ge
  have q16 := H.q_big
  have q0 : (0 : ℤ) ≤ q := by linarith
  have m0 : (0 : ℤ) ≤ m := by linarith
  have a1 := mul_le_mul_of_nonneg_left hE (show (0 : ℤ) ≤ 2 * q + 1 by linarith)
  have b1 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ m ^ 3 by linarith) (sq_nonneg (q : ℤ))
  have b2 := mul_le_mul_of_nonneg_left q16 (mul_nonneg (pow_nonneg m0 3) q0)
  have b3 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by linarith) q0
  have h1 : ((∑ v, (nc adj v).card : ℕ) : ℤ) ≤ 60 * ((m : ℤ) ^ 3 * q ^ 2) := by linarith
  exact_mod_cast h1

/-- few vertices with many vertices without a common neighbour -/
lemma card_bad : (bad adj q).card ≤ 60 * (m ^ 3 * q) := by
  have h1 := card_nsmul_le_sum (bad adj q) (fun v => (nc adj v).card) q (fun v hv => mem_bad.mp hv)
  have h2 : ∑ v ∈ bad adj q, (nc adj v).card ≤ ∑ v, (nc adj v).card :=
    sum_le_sum_of_subset (subset_univ _)
  rw [smul_eq_mul] at h1
  have h3 := H.ncs
  refine Nat.le_of_mul_le_mul_right (c := q) ?_ H.q_pos
  calc (bad adj q).card * q ≤ 60 * (m ^ 3 * q ^ 2) := by omega
    _ = 60 * (m ^ 3 * q) * q := by ring

/-- few vertices of positive excess -/
lemma card_Pex : (Pex adj q).card ≤ 26 * (m ^ 3 * q) := by
  obtain ⟨m2, q4⟩ := H.num
  obtain ⟨p1, p2, p3⟩ := mpow m2
  have hpt : ∀ v ∈ (univ : Finset V), (if v ∈ Pex adj q then (1 : ℤ) else 0) ≤
      ex adj q v + (m : ℤ) * (if v ∈ Lw adj q then 1 else 0) +
        ((q : ℤ) + 1) * (if v ∈ V0 adj m q then 1 else 0) := by
    intro v _
    have h0 := low_lower (adj := adj) (m := m) (q := q) v
    by_cases h : v ∈ Pex adj q
    · rw [if_pos h]
      have h1 : 1 ≤ ex adj q v := mem_Pex.mp h
      have h2 : v ∉ Lw adj q := fun h' => by
        have := mem_Lw.mp h'
        linarith
      have h3 : v ∉ V0 adj m q := fun h' => by
        have := mem_V0.mp h'
        linarith
      rw [if_neg h2, if_neg h3]
      linarith
    · rw [if_neg h]
      exact h0
  have h1 := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole, sum_boole,
    filter_mem_eq_inter, filter_mem_eq_inter, filter_mem_eq_inter, univ_inter, univ_inter,
    univ_inter] at h1
  have hs := H.sum_le
  have d1 : ((Lw adj q).card : ℤ) ≤ 20 * m ^ 2 * q := by exact_mod_cast H.card_Lw
  have d7 := H.card_V0'
  have m0 : (0 : ℤ) ≤ m := by linarith
  have q1 : (1 : ℤ) ≤ q := by linarith [H.q_big]
  have a1 := mul_le_mul_of_nonneg_left d1 m0
  have a2 := mul_le_mul_of_nonneg_left d7 (show (0 : ℤ) ≤ q + 1 by linarith)
  have b1 := mul_le_mul_of_nonneg_right p2 (show (0 : ℤ) ≤ q by linarith)
  have b2 := mul_le_mul_of_nonneg_left q1 (show (0 : ℤ) ≤ m ^ 3 by linarith)
  have b3 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ m ^ 3 by linarith) (show (0 : ℤ) ≤ q by linarith)
  have h2 : ((Pex adj q).card : ℤ) ≤ 26 * ((m : ℤ) ^ 3 * q) := by linarith
  exact_mod_cast h2

/-- **Step 3.**  Many ordered pairs of adjacent vertices have a nonpositive sum of excesses. -/
lemma low_darts :
    ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q + 2) + (2 * q + 1) * ∑ v, ex adj q v -
      4 * q * (q + 1) * (V0 adj m q).card ≤ (2 * (m : ℤ) + 1) *
        ((darts adj).filter (fun p => ex adj q p.1 + ex adj q p.2 ≤ 0)).card := by
  set T := V0 adj m q with hT
  have hdeg := H.deg
  have low : ∀ v, -(m : ℤ) - (q + 1) * (if v ∈ T then 1 else 0) ≤ ex adj q v := by
    intro v
    by_cases h : v ∈ T
    · rw [if_pos h]
      unfold ex
      have := Int.natCast_nonneg (nb adj v).card
      have : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      linarith
    · rw [if_neg h]
      have h' : -(m : ℤ) < ex adj q v := by
        by_contra hc
        push Not at hc
        exact h (mem_V0.mpr hc)
      linarith
  have hpt : ∀ p ∈ darts adj, (1 : ℤ) - (2 * m + 1) *
      (if ex adj q p.1 + ex adj q p.2 ≤ 0 then 1 else 0) - (q + 1) * (if p.1 ∈ T then 1 else 0) -
        (q + 1) * (if p.2 ∈ T then 1 else 0) ≤ ex adj q p.1 + ex adj q p.2 := by
    intro p _
    have h1 := low p.1
    have h2 := low p.2
    have a1 : (0 : ℤ) ≤ (q + 1) * (if p.1 ∈ T then 1 else 0) := by split_ifs <;> positivity
    have a2 : (0 : ℤ) ≤ (q + 1) * (if p.2 ∈ T then 1 else 0) := by split_ifs <;> positivity
    by_cases h : ex adj q p.1 + ex adj q p.2 ≤ 0
    · rw [if_pos h]
      linarith
    · rw [if_neg h]
      push Not at h
      linarith
  have h1 := sum_le_sum hpt
  have dT : ∑ x, ((nb adj x).card : ℤ) * (if x ∈ T then 1 else 0) ≤ 2 * q * T.card := by
    have e1 : ∑ x, ((nb adj x).card : ℤ) * (if x ∈ T then 1 else 0) =
        ∑ x ∈ T, ((nb adj x).card : ℤ) := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    have e2 := sum_le_card_nsmul T (fun x => ((nb adj x).card : ℤ)) (2 * q)
      (fun x _ => by exact_mod_cast hdeg x)
    rw [e1]
    rw [nsmul_eq_mul] at e2
    linarith
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_boole, sum_add_distrib, sum_darts_fst (fun _ => (1 : ℤ)),
    sum_darts_fst (fun x => if x ∈ T then (1 : ℤ) else 0),
    sum_darts_snd H.c4 (fun x => if x ∈ T then (1 : ℤ) else 0), sum_darts_fst,
    sum_darts_snd H.c4] at h1
  have e1 : ∑ x, ((nb adj x).card : ℤ) * 1 =
      ∑ v, ex adj q v + ((q : ℤ) ^ 2 + q + 2) * (q + 1) := by
    simp_rw [mul_one, deg_eq_ex (q := q)]
    rw [sum_add_distrib, sum_const, card_univ, H.card, nsmul_eq_mul]
    push_cast
    ring
  have e2 : ∑ x, ((nb adj x).card : ℤ) * ex adj q x =
      ∑ v, ex adj q v ^ 2 + (q + 1) * ∑ v, ex adj q v := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    rw [deg_eq_ex (q := q) x]
    ring
  have hk := key_sum H.c4 H.card
  rw [e1, e2] at h1
  have hP := Int.natCast_nonneg (∑ v, (nc adj v).card)
  have q0 : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have hdT := mul_le_mul_of_nonneg_left dT (show (0 : ℤ) ≤ q + 1 by linarith)
  generalize ∑ v, ex adj q v ^ 2 = Q at *
  generalize ∑ v, ex adj q v = E at *
  linarith [h1, hk, hP, hdT]

end HypI

/-- the numbers in Step 4 -/
lemma num_ext {m q L E v0 : ℤ} (hm : 2 ≤ m) (hq : 1000 * m ^ 4 ≤ q)
    (hlow : (q - 1) * (q ^ 2 + q + 2) + (2 * q + 1) * E - 4 * q * (q + 1) * v0 ≤ (2 * m + 1) * L)
    (hE : -(25 * m ^ 3 * q) ≤ E) (hv : v0 ≤ 4 * m ^ 2) :
    2 * ((60 * (m ^ 3 * q) + 2 * (m ^ 2 * q) + 2 * (m * q) + m) * (2 * q)) + m * (q + 1) * (2 * q) +
      60 * (m ^ 3 * q ^ 2) < L := by
  obtain ⟨p1, p2, p3⟩ := mpow hm
  have m0 : 0 ≤ m := by linarith
  have q16 : 16000 ≤ q := by linarith
  have q0 : 0 ≤ q := by linarith
  have a1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * q + 1 by linarith)
  have a2 := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 4 * q * (q + 1) from mul_nonneg (mul_nonneg (by norm_num) q0) (by linarith))
  have t1 := mul_le_mul_of_nonneg_right hq (sq_nonneg q)
  have t2 := mul_le_mul_of_nonneg_right p3 (sq_nonneg q)
  have t3 := mul_le_mul_of_nonneg_right p2 (sq_nonneg q)
  have t4 := mul_le_mul_of_nonneg_right p1 (sq_nonneg q)
  have t5 := mul_le_mul_of_nonneg_left q16 (mul_nonneg (pow_nonneg m0 3) q0)
  have t6 := mul_le_mul_of_nonneg_right (show m ^ 2 ≤ m ^ 3 by linarith) q0
  have t7 := mul_le_mul_of_nonneg_right (show m ≤ m ^ 2 by linarith) q0
  have t8 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ m by linarith) q0
  have t9 := mul_le_mul_of_nonneg_right q16 (sq_nonneg q)
  have t10 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by linarith) q0
  have t11 := mul_le_mul_of_nonneg_right hm (sq_nonneg q)
  by_contra hc
  push Not at hc
  have a3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * m + 1 by linarith)
  linarith

/-- the numbers for the triangle in Step 5 -/
lemma num_tri {m q D E : ℤ} (hm : 2 ≤ m) (hq : 1000 * m ^ 4 ≤ q)
    (hD : D = E + (q ^ 2 + q + 2) * (q + 1)) (hE : -(25 * m ^ 3 * q) ≤ E) :
    2 * (86 * (m ^ 3 * q) * (2 * q)) + 86 * (m ^ 3 * q) * (2 * q) + 60 * (m ^ 3 * q ^ 2) < D := by
  obtain ⟨p1, p2, p3⟩ := mpow hm
  have m0 : 0 ≤ m := by linarith
  have q16 : 16000 ≤ q := by linarith
  have q0 : 0 ≤ q := by linarith
  have t1 := mul_le_mul_of_nonneg_right hq (sq_nonneg q)
  have t2 := mul_le_mul_of_nonneg_right p3 (sq_nonneg q)
  have t5 := mul_le_mul_of_nonneg_left q16 (mul_nonneg (pow_nonneg m0 3) q0)
  have t9 := mul_le_mul_of_nonneg_right q16 (sq_nonneg q)
  have t10 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by linarith) q0
  have x3 : 0 ≤ m ^ 3 * q ^ 2 := mul_nonneg (pow_nonneg m0 3) (sq_nonneg q)
  subst hD
  linarith

end Kh
