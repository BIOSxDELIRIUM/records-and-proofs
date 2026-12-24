import RamseyC4K3_ConstBasic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Theorem G, Steps 1 and 4: the degree sum

`(Σ d)² ≤ N (N (N - 1) + T₂)`, where `T₂` is the number of darts in triangles (G4),
and `Σ d < N (√N + 1/2)` (G1).
-/

open Finset LocalCount K4 Km

namespace KG

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- a dart that is in no triangle joins two vertices without a common neighbour -/
lemma darts_le_nc_add (H : C4Free adj) :
    (darts adj).card ≤ ∑ v, (nc adj v).card + (triDarts adj).card := by
  have h1 := card_filter_add_card_filter_not (s := darts adj)
    (fun p => ∃ c, adj p.1 c ∧ adj p.2 c)
  have h2 : ((darts adj).filter (fun p => ¬ ∃ c, adj p.1 c ∧ adj p.2 c)).card ≤
      ∑ v, (nc adj v).card := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => (⟨p.1, p.2⟩ : (_ : V) × V)) ?_ ?_
    · intro p hp
      simp only [mem_coe, mem_filter, mem_darts, not_exists, not_and] at hp
      simp only [mem_coe, mem_sigma, mem_univ, true_and, mem_nc]
      exact ⟨(H.ne_of_adj hp.1).symm, fun c h1 h2 => hp.2 c h1 (H.symm _ _ h2)⟩
    · intro p _ q _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
  have h3 : triDarts adj = (darts adj).filter (fun p => ∃ c, adj p.1 c ∧ adj p.2 c) := rfl
  rw [← h3] at h1
  omega

/-- `Σ d² ≤ N (N - 1) + T₂` -/
lemma sum_sq_deg (H : C4Free adj) :
    ∑ v, ((nb adj v).card : ℝ) ^ 2 ≤
      (Fintype.card V : ℝ) * (Fintype.card V - 1) + (triDarts adj).card := by
  have h3 : ∑ v, (∑ u ∈ nb adj v, (((nb adj u).card : ℤ) - 1) + (nc adj v).card + 1) =
      ∑ _v : V, (Fintype.card V : ℤ) := sum_congr rfl (fun v _ => sum_deg_nb H v)
  have h2 := sum_nb_comm H (fun u => ((nb adj u).card : ℤ) - 1)
  rw [sum_add_distrib, sum_add_distrib, h2] at h3
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h3
  have h4 := darts_le_nc_add H
  have h5 : ((darts adj).card : ℤ) = ∑ v, ((nb adj v).card : ℤ) := by
    have h := sum_darts_fst (adj := adj) (fun _ => (1 : ℤ))
    simpa only [mul_one, sum_const, nsmul_eq_mul] using h
  have h6 : ∑ v, ((nb adj v).card : ℤ) ^ 2 =
      ∑ v, ((nb adj v).card : ℤ) * (((nb adj v).card : ℤ) - 1) + ∑ v, ((nb adj v).card : ℤ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => by ring)
  have h7 : ((darts adj).card : ℤ) ≤ ∑ v, ((nc adj v).card : ℤ) + (triDarts adj).card := by
    exact_mod_cast h4
  have h8 : ∑ v, ((nb adj v).card : ℤ) ^ 2 ≤
      (Fintype.card V : ℤ) * (Fintype.card V - 1) + (triDarts adj).card := by
    nlinarith
  exact_mod_cast h8

/-- **(G4)** `(Σ d)² ≤ N (N (N - 1) + T₂)` -/
theorem sq_sum_deg_le (H : C4Free adj) :
    (∑ v, ((nb adj v).card : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V - 1) + (triDarts adj).card) := by
  have h : (∑ v : V, ((nb adj v).card : ℝ)) ^ 2 ≤
      (univ : Finset V).card * ∑ v : V, ((nb adj v).card : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [card_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_sq_deg H) (Nat.cast_nonneg _))

/-- the number of darts in triangles is at most the degree sum -/
lemma card_triDarts_le_sum (adj : V → V → Prop) [DecidableRel adj] :
    ((triDarts adj).card : ℝ) ≤ ∑ v, ((nb adj v).card : ℝ) := by
  rw [← card_darts]
  exact_mod_cast card_triDarts_le_darts

/-- **(G1)** `Σ d < N (√N + 1/2)` -/
theorem sum_deg_lt (H : C4Free adj) (hN : 1 ≤ Fintype.card V) :
    ∑ v, ((nb adj v).card : ℝ) < Fintype.card V * (√(Fintype.card V) + 1 / 2) := by
  have hx : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have hx0 : 0 ≤ √(Fintype.card V : ℝ) := Real.sqrt_nonneg _
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set x := √N
  set s := ∑ v, ((nb adj v).card : ℝ)
  have h1 := sq_sum_deg_le H
  have h2 := card_triDarts_le_sum adj
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  have h3 : N * (triDarts adj).card ≤ N * s := mul_le_mul_of_nonneg_left h2 (by linarith)
  by_contra hcon
  push_neg at hcon
  have key : (N * (x + 1 / 2)) ^ 2 - N * (x + 1 / 2) * N = N ^ 3 - N ^ 2 / 4 := by
    have e : (N * (x + 1 / 2)) ^ 2 - N * (x + 1 / 2) * N = N ^ 2 * (x ^ 2 - 1 / 4) := by ring
    rw [e, hx]
    ring
  have h4 : 0 ≤ s + N * (x + 1 / 2) - N := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hcon) h4]

end KG
