import Mathlib

/-!
# The lower bound for rooks on a triangular board

The main theorem is `Rooks.board_bound` at the end (Theorem 2 of the note).

`S₁ S₂ S₃ ⊆ [0,N]`, each contains `0`, and no `u + v + w = N` with `u ∈ S₁, v ∈ S₂, w ∈ S₃`.
`F S t = |S ∩ [0,t]|`.

* `prefixP` : `2 F₁(t) + |S₂| + |S₃| ≤ t + N + 3`            (Lemma 4 of the note)
* `star`    : `F₁(x) + F₂(x) + 2 F₃(N-x) + |S₁| + |S₂| ≤ 2N + 4`   (inequality (*))
* `reflected` : `M(x) + M(N-x) + |S₁|+|S₂|+|S₃| ≤ 3N + 6`     (Lemma 5 of the note)
-/

open Finset
open scoped Pointwise

namespace Rooks

/-- no solution of `u + v + w = N` -/
def SumFree (N : ℕ) (S₁ S₂ S₃ : Finset ℕ) : Prop :=
  ∀ u ∈ S₁, ∀ v ∈ S₂, ∀ w ∈ S₃, u + v + w ≠ N

/-- `F S t = |S ∩ [0,t]|` -/
def F (S : Finset ℕ) (t : ℕ) : ℕ := (S.filter (· ≤ t)).card

lemma sumFree_perm₁₂ {N : ℕ} {S₁ S₂ S₃ : Finset ℕ} (h : SumFree N S₁ S₂ S₃) :
    SumFree N S₂ S₁ S₃ := by
  intro u hu v hv w hw
  have := h v hv u hu w hw
  omega

lemma sumFree_perm₂₃ {N : ℕ} {S₁ S₂ S₃ : Finset ℕ} (h : SumFree N S₁ S₂ S₃) :
    SumFree N S₁ S₃ S₂ := by
  intro u hu v hv w hw
  have := h u hu w hw v hv
  omega

lemma sumFree_perm₁₃ {N : ℕ} {S₁ S₂ S₃ : Finset ℕ} (h : SumFree N S₁ S₂ S₃) :
    SumFree N S₃ S₂ S₁ := by
  intro u hu v hv w hw
  have := h w hw v hv u hu
  omega

/-- card of `S ∩ [0,t]` is at most card of `S ∩ [0,t']` for `t ≤ t'` -/
lemma F_mono (S : Finset ℕ) {t t' : ℕ} (h : t ≤ t') : F S t ≤ F S t' := by
  unfold F
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, le_trans hx.2 h⟩

/-- Lemma P (prefix lemma), integer form. -/
theorem prefixP {N : ℕ} {S₁ S₂ S₃ : Finset ℕ}
    (h₁ : S₁ ⊆ range (N + 1)) (h₂ : S₂ ⊆ range (N + 1)) (h₃ : S₃ ⊆ range (N + 1))
    (z₁ : 0 ∈ S₁) (z₂ : 0 ∈ S₂) (z₃ : 0 ∈ S₃) (hsf : SumFree N S₁ S₂ S₃)
    {t : ℕ} (ht : t ≤ N) :
    2 * F S₁ t + S₂.card + S₃.card ≤ t + N + 3 := by
  classical
  set A := S₁.filter (· ≤ t) with hA
  set B := S₂.filter (· ≤ N - t) with hB
  have hAne : A.Nonempty := ⟨0, by simp [hA, z₁]⟩
  have hBne : B.Nonempty := ⟨0, by simp [hB, z₂]⟩
  -- Cauchy–Davenport in ℕ
  have hCD : A.card + B.card - 1 ≤ (A + B).card :=
    cauchy_davenport_add_of_linearOrder_isCancelAdd hAne hBne
  -- A + B avoids N - S₃ inside [0,N]
  have hsub : A + B ⊆ (range (N + 1)) \ (S₃.image (fun w => N - w)) := by
    intro x hx
    rw [Finset.mem_add] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    simp only [hA, hB, mem_filter] at ha hb
    rw [mem_sdiff, mem_range, mem_image]
    refine ⟨by omega, ?_⟩
    rintro ⟨w, hw, hwe⟩
    have hwN : w < N + 1 := mem_range.mp (h₃ hw)
    exact hsf a ha.1 b hb.1 w hw (by omega)
  have himg : (S₃.image (fun w => N - w)).card = S₃.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have ha' : a < N + 1 := mem_range.mp (h₃ ha)
    have hb' : b < N + 1 := mem_range.mp (h₃ hb)
    simp only at hab
    omega
  have himgsub : S₃.image (fun w => N - w) ⊆ range (N + 1) := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [mem_range]; omega
  have hcomp : ((range (N + 1)) \ (S₃.image (fun w => N - w))).card = N + 1 - S₃.card := by
    rw [card_sdiff_of_subset himgsub, card_range, himg]
  have hAB : (A + B).card ≤ N + 1 - S₃.card := by
    rw [← hcomp]; exact card_le_card hsub
  have hS₃ : S₃.card ≤ N + 1 := by
    have := card_le_card h₃; rwa [card_range] at this
  -- pair fact: S₂ ∩ (N-t, N] and N - (S₁ ∩ [0, t-1]) are disjoint in (N-t, N]
  set P := S₂.filter (fun v => N - t < v) with hP
  set Q := (S₁.filter (· < t)).image (fun u => N - u) with hQ
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro v hvP hvQ
    simp only [hP, mem_filter] at hvP
    simp only [hQ, mem_image, mem_filter] at hvQ
    obtain ⟨u, ⟨hu, hut⟩, rfl⟩ := hvQ
    exact hsf u hu (N - u) hvP.1 0 z₃ (by omega)
  have hPQsub : P ∪ Q ⊆ Ioc (N - t) N := by
    intro v hv
    rw [mem_union] at hv
    rw [mem_Ioc]
    rcases hv with hv | hv
    · simp only [hP, mem_filter] at hv
      have : v < N + 1 := mem_range.mp (h₂ hv.1)
      omega
    · simp only [hQ, mem_image, mem_filter] at hv
      obtain ⟨u, ⟨_, hut⟩, rfl⟩ := hv
      omega
  have hPQcard : P.card + Q.card ≤ t := by
    rw [← card_union_of_disjoint hPQ]
    have := card_le_card hPQsub
    rw [Nat.card_Ioc] at this
    omega
  have hQcard : Q.card = (S₁.filter (· < t)).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    have ha' : a < N + 1 := mem_range.mp (h₁ ha.1)
    have hb' : b < N + 1 := mem_range.mp (h₁ hb.1)
    simp only at hab
    omega
  have hPcard : P.card + B.card = S₂.card := by
    have : S₂.filter (fun v => N - t < v) = S₂.filter (fun v => ¬ (v ≤ N - t)) := by
      ext v; simp only [mem_filter, not_le]
    rw [hP, hB, this, add_comm]
    exact card_filter_add_card_filter_not _
  -- A ⊆ (S₁ ∩ [0,t-1]) ∪ {t}
  have hAlt : A.card ≤ (S₁.filter (· < t)).card + 1 := by
    have : A ⊆ (S₁.filter (· < t)) ∪ {t} := by
      intro x hx
      simp only [hA, mem_filter] at hx
      rw [mem_union, mem_filter, mem_singleton]
      rcases Nat.lt_or_ge x t with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr (by omega)
    calc A.card ≤ ((S₁.filter (· < t)) ∪ {t}).card := card_le_card this
      _ ≤ (S₁.filter (· < t)).card + ({t} : Finset ℕ).card := card_union_le _ _
      _ = (S₁.filter (· < t)).card + 1 := by rw [card_singleton]
  have hFA : F S₁ t = A.card := rfl
  rw [hFA]
  omega

/-- inequality (*): `F₁(x) + F₂(x) + 2 F₃(N-x) + |S₁| + |S₂| ≤ 2N + 4`. -/
theorem star {N : ℕ} {S₁ S₂ S₃ : Finset ℕ}
    (h₁ : S₁ ⊆ range (N + 1)) (h₂ : S₂ ⊆ range (N + 1)) (h₃ : S₃ ⊆ range (N + 1))
    (z₁ : 0 ∈ S₁) (z₂ : 0 ∈ S₂) (z₃ : 0 ∈ S₃) (hsf : SumFree N S₁ S₂ S₃)
    {x : ℕ} (hx : x ≤ N) :
    F S₁ x + F S₂ x + 2 * F S₃ (N - x) + S₁.card + S₂.card ≤ 2 * N + 4 := by
  classical
  set T := S₃.filter (· ≤ N - x) with hT
  have hTne : T.Nonempty := ⟨0, by simp [hT, z₃]⟩
  set t := T.max' hTne with htdef
  have htT : t ∈ T := max'_mem T hTne
  have htS : t ∈ S₃ := (mem_filter.mp htT).1
  have hty : t ≤ N - x := (mem_filter.mp htT).2
  -- (i) F₁(N-t) + F₂(N-t) ≤ N - t + 1
  have hi : F S₁ (N - t) + F S₂ (N - t) ≤ N - t + 1 := by
    set A := S₁.filter (· ≤ N - t)
    set B' := (S₂.filter (· ≤ N - t)).image (fun v => N - t - v)
    have hdisj : Disjoint A B' := by
      rw [Finset.disjoint_left]
      intro u huA huB
      simp only [A, mem_filter] at huA
      simp only [B', mem_image, mem_filter] at huB
      obtain ⟨v, ⟨hv, hvle⟩, hvu⟩ := huB
      have htN : t < N + 1 := mem_range.mp (h₃ htS)
      exact hsf u huA.1 v hv t htS (by omega)
    have hsub : A ∪ B' ⊆ range (N - t + 1) := by
      intro u hu
      rw [mem_union] at hu
      rw [mem_range]
      rcases hu with hu | hu
      · simp only [A, mem_filter] at hu; omega
      · simp only [B', mem_image, mem_filter] at hu
        obtain ⟨v, _, rfl⟩ := hu; omega
    have hB'card : B'.card = F S₂ (N - t) := by
      unfold F
      apply card_image_of_injOn
      intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      omega
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_range, hB'card] at this
    exact this
  -- (ii) monotonicity
  have hxt : x ≤ N - t := by omega
  have hii₁ : F S₁ x ≤ F S₁ (N - t) := F_mono S₁ hxt
  have hii₂ : F S₂ x ≤ F S₂ (N - t) := F_mono S₂ hxt
  -- (iii) F₃(N-x) = F₃(t)
  have hiii : F S₃ (N - x) = F S₃ t := by
    unfold F
    congr 1
    ext w
    simp only [mem_filter]
    constructor
    · rintro ⟨hw, hwle⟩
      refine ⟨hw, ?_⟩
      have : w ∈ T := by simp [hT, hw, hwle]
      exact le_max' T w this
    · rintro ⟨hw, hwle⟩
      exact ⟨hw, le_trans hwle hty⟩
  -- (iv) Lemma P for S₃ (roles (S₃, S₁, S₂))
  have hsf' : SumFree N S₃ S₁ S₂ := by
    intro u hu v hv w hw
    have := hsf v hv w hw u hu
    omega
  have htN : t ≤ N := by have := mem_range.mp (h₃ htS); omega
  have hiv := prefixP h₃ h₁ h₂ z₃ z₁ z₂ hsf' htN
  rw [hiii]
  omega

/-- Lemma R (reflected prefix lemma), integer form:
`M(x) + M(N-x) + |S₁| + |S₂| + |S₃| ≤ 3N + 6`, where `M = F₁ + F₂ + F₃`. -/
theorem reflected {N : ℕ} {S₁ S₂ S₃ : Finset ℕ}
    (h₁ : S₁ ⊆ range (N + 1)) (h₂ : S₂ ⊆ range (N + 1)) (h₃ : S₃ ⊆ range (N + 1))
    (z₁ : 0 ∈ S₁) (z₂ : 0 ∈ S₂) (z₃ : 0 ∈ S₃) (hsf : SumFree N S₁ S₂ S₃)
    {x : ℕ} (hx : x ≤ N) :
    (F S₁ x + F S₂ x + F S₃ x) + (F S₁ (N - x) + F S₂ (N - x) + F S₃ (N - x))
      + (S₁.card + S₂.card + S₃.card) ≤ 3 * N + 6 := by
  -- special coordinate 3
  have e3 := star h₁ h₂ h₃ z₁ z₂ z₃ hsf hx
  -- special coordinate 1: triple (S₂, S₃, S₁)
  have hsf1 : SumFree N S₂ S₃ S₁ := by
    intro u hu v hv w hw
    have := hsf w hw u hu v hv
    omega
  have e1 := star h₂ h₃ h₁ z₂ z₃ z₁ hsf1 hx
  -- special coordinate 2: triple (S₁, S₃, S₂)
  have hsf2 : SumFree N S₁ S₃ S₂ := sumFree_perm₂₃ hsf
  have e2 := star h₁ h₃ h₂ z₁ z₃ z₂ hsf2 hx
  omega

/-- `∑_{p ∈ S} p + ∑_{t ≤ N} F S t = (N+1) |S|` for `S ⊆ [0,N]`. -/
lemma sum_plus_sumF {N : ℕ} {S : Finset ℕ} (h : S ⊆ range (N + 1)) :
    ∑ p ∈ S, p + ∑ t ∈ range (N + 1), F S t = (N + 1) * S.card := by
  classical
  have key : ∑ t ∈ range (N + 1), F S t = ∑ p ∈ S, (N + 1 - p) := by
    unfold F
    calc ∑ t ∈ range (N + 1), (S.filter (· ≤ t)).card
        = ∑ t ∈ range (N + 1), ∑ p ∈ S, (if p ≤ t then 1 else 0) := by
          apply sum_congr rfl; intro t _
          rw [card_filter]
      _ = ∑ p ∈ S, ∑ t ∈ range (N + 1), (if p ≤ t then 1 else 0) := sum_comm
      _ = ∑ p ∈ S, (N + 1 - p) := by
          apply sum_congr rfl; intro p hp
          have hpN : p < N + 1 := mem_range.mp (h hp)
          rw [← card_filter]
          have : (range (N + 1)).filter (fun t => p ≤ t) = Ico p (N + 1) := by
            ext t; simp only [mem_filter, mem_range, mem_Ico]; omega
          rw [this, Nat.card_Ico]
  rw [key, ← sum_add_distrib]
  rw [card_eq_sum_ones, mul_sum]
  apply sum_congr rfl; intro p hp
  have hpN : p < N + 1 := mem_range.mp (h hp)
  omega

/-- Corollary S, integer form: `3(N+1) s ≤ 2 σ + 3 (N+1)(N+2)`,
i.e. `σ ≥ (3/4)(N²-1) - (3/2)(N+1) δ` with `δ = 3(N+1)/2 - s`. -/
theorem corS {N : ℕ} {S₁ S₂ S₃ : Finset ℕ}
    (h₁ : S₁ ⊆ range (N + 1)) (h₂ : S₂ ⊆ range (N + 1)) (h₃ : S₃ ⊆ range (N + 1))
    (z₁ : 0 ∈ S₁) (z₂ : 0 ∈ S₂) (z₃ : 0 ∈ S₃) (hsf : SumFree N S₁ S₂ S₃) :
    3 * (N + 1) * (S₁.card + S₂.card + S₃.card)
      ≤ 2 * (∑ p ∈ S₁, p + ∑ p ∈ S₂, p + ∑ p ∈ S₃, p) + 3 * (N + 1) * (N + 2) := by
  classical
  set M : ℕ → ℕ := fun x => F S₁ x + F S₂ x + F S₃ x with hM
  have hR : ∀ x ∈ range (N + 1), M x + M (N - x) + (S₁.card + S₂.card + S₃.card) ≤ 3 * N + 6 := by
    intro x hx
    have hxN : x ≤ N := by have := mem_range.mp hx; omega
    exact reflected h₁ h₂ h₃ z₁ z₂ z₃ hsf hxN
  have hsumR := sum_le_sum hR
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_const,
    card_range, smul_eq_mul] at hsumR
  have hrefl : ∑ x ∈ range (N + 1), M (N - x) = ∑ x ∈ range (N + 1), M x := by
    have := sum_range_reflect M (N + 1)
    simpa using this
  rw [hrefl] at hsumR
  have hMsum : ∑ x ∈ range (N + 1), M x
      = ∑ t ∈ range (N + 1), F S₁ t + ∑ t ∈ range (N + 1), F S₂ t + ∑ t ∈ range (N + 1), F S₃ t := by
    simp only [hM, sum_add_distrib]
  have e1 := sum_plus_sumF h₁
  have e2 := sum_plus_sumF h₂
  have e3 := sum_plus_sumF h₃
  rw [hMsum] at hsumR
  nlinarith [e1, e2, e3, hsumR]

/-! ## Structure-level bound with the rational constant 7/16 -/

/-- pair fact: `|S₁| + |S₂| ≤ N + 1` -/
lemma pair_card {N : ℕ} {S₁ S₂ S₃ : Finset ℕ}
    (h₁ : S₁ ⊆ range (N + 1)) (h₂ : S₂ ⊆ range (N + 1)) (z₃ : 0 ∈ S₃)
    (hsf : SumFree N S₁ S₂ S₃) : S₁.card + S₂.card ≤ N + 1 := by
  classical
  have hdisj : Disjoint S₁ (S₂.image (fun v => N - v)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [mem_image] at hu'
    obtain ⟨v, hv, rfl⟩ := hu'
    have hvN : v < N + 1 := mem_range.mp (h₂ hv)
    exact hsf (N - v) hu v hv 0 z₃ (by omega)
  have himg : (S₂.image (fun v => N - v)).card = S₂.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have ha' : a < N + 1 := mem_range.mp (h₂ ha)
    have hb' : b < N + 1 := mem_range.mp (h₂ hb)
    simp only at hab
    omega
  have hsub : S₁ ∪ S₂.image (fun v => N - v) ⊆ range (N + 1) := by
    intro x hx
    rw [mem_union] at hx
    rcases hx with hx | hx
    · exact h₁ hx
    · rw [mem_image] at hx
      obtain ⟨v, _, rfl⟩ := hx
      rw [mem_range]; omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, himg, card_range] at this
  exact this

/-- weight of the small values at gamma = 2/(7N) -/
noncomputable def smallW (N a : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 a, min ((1 : ℝ) / 2) (3 / 7 + 2 * (i : ℝ) / (7 * N))

/-- weight of the used middle values at gamma = 2/(7N) -/
noncomputable def midW (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ u ∈ range (N + 1) \ S, ((3 : ℝ) / 7 - 2 * (u : ℝ) / (7 * N))

lemma neg_part_sum (y : ℝ) (hy : 0 ≤ y) (a : ℕ) :
    -(y ^ 2) / 2 ≤ ∑ i ∈ Icc 1 a, min (0 : ℝ) ((i : ℝ) - y) ∧
      ((a : ℝ) ≤ y → ∑ i ∈ Icc 1 a, min (0 : ℝ) ((i : ℝ) - y) = (a : ℝ) * (a + 1) / 2 - a * y) := by
  induction a with
  | zero =>
    simp only [Nat.cast_zero]
    refine ⟨?_, fun _ => ?_⟩
    · have : Icc (1 : ℕ) 0 = ∅ := by decide
      rw [this, sum_empty]; nlinarith
    · have : Icc (1 : ℕ) 0 = ∅ := by decide
      rw [this, sum_empty]; ring
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsplit : ∑ i ∈ Icc 1 (k + 1), min (0 : ℝ) ((i : ℝ) - y)
        = ∑ i ∈ Icc 1 k, min (0 : ℝ) ((i : ℝ) - y) + min (0 : ℝ) (((k + 1 : ℕ) : ℝ) - y) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hsplit]
    push_cast
    by_cases hk : (k : ℝ) + 1 ≤ y
    · have hk' : (k : ℝ) ≤ y := by linarith
      rw [ih2 hk', min_eq_right (by linarith)]
      refine ⟨by nlinarith [sq_nonneg ((k : ℝ) + 1 - y)], fun _ => by ring⟩
    · have hpos : 0 ≤ (k : ℝ) + 1 - y := by linarith
      rw [min_eq_left hpos, add_zero]
      exact ⟨ih1, fun h => absurd h hk⟩

lemma smallW_ge (N a : ℕ) (hN : 1 ≤ N) :
    (17 : ℝ) / 35 * a - (N : ℝ) / 175 ≤ smallW N a := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ i ∈ Icc 1 a, (17 : ℝ) / 35 + 2 / (7 * N) * min 0 ((i : ℝ) - N / 5)
      ≤ min ((1 : ℝ) / 2) (3 / 7 + 2 * (i : ℝ) / (7 * N)) := by
    intro i _
    have h7N : (0 : ℝ) < 7 * N := by linarith
    rcases le_total ((i : ℝ) - N / 5) 0 with h | h
    · rw [min_eq_right h]
      apply le_min
      · have : 2 / (7 * N) * ((i : ℝ) - N / 5) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        linarith
      · have e : (17 : ℝ) / 35 + 2 / (7 * N) * ((i : ℝ) - N / 5) = 3 / 7 + 2 * (i : ℝ) / (7 * N) := by
          field_simp; ring
        linarith
    · rw [min_eq_left h, mul_zero, add_zero]
      apply le_min
      · norm_num
      · have : (2 : ℝ) * (N / 5) / (7 * N) = 2 / 35 := by field_simp; ring
        have hi : (2 : ℝ) * (N / 5) / (7 * N) ≤ 2 * (i : ℝ) / (7 * N) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt h7N); linarith
        linarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, Nat.card_Icc, ← mul_sum] at hsum
  have hneg := (neg_part_sum ((N : ℝ) / 5) (by positivity) a).1
  have hmul : 2 / (7 * (N : ℝ)) * (-(((N : ℝ) / 5) ^ 2) / 2) = -((N : ℝ) / 175) := by
    field_simp; ring
  have hc : 2 / (7 * (N : ℝ)) * (-(((N : ℝ) / 5) ^ 2) / 2)
      ≤ 2 / (7 * (N : ℝ)) * ∑ i ∈ Icc 1 a, min (0 : ℝ) ((i : ℝ) - N / 5) :=
    mul_le_mul_of_nonneg_left hneg (by positivity)
  unfold smallW
  simp only [Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  linarith

lemma midW_eq (N : ℕ) (hN : 1 ≤ N) {S : Finset ℕ} (h : S ⊆ range (N + 1)) :
    midW N S = 2 / 7 * ((N : ℝ) + 1) - 3 / 7 * (S.card : ℝ) + 2 / (7 * N) * ((∑ p ∈ S, p : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold midW
  have hsd := sum_sdiff (f := fun u : ℕ => ((3 : ℝ) / 7 - 2 * (u : ℝ) / (7 * N))) h
  have hrange : ∑ u ∈ range (N + 1), ((3 : ℝ) / 7 - 2 * (u : ℝ) / (7 * N)) = 2 / 7 * ((N : ℝ) + 1) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, ← mul_sum]
    have hid : (∑ u ∈ range (N + 1), (u : ℝ)) * 2 = ((N : ℝ) + 1) * N := by
      have := Finset.sum_range_id_mul_two (N + 1)
      have h2 : ((∑ u ∈ range (N + 1), u : ℕ) : ℝ) * 2 = ((N + 1 : ℕ) : ℝ) * ((N + 1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h2
      simpa using h2
    field_simp
    push_cast
    linarith [hid]
  have hS : ∑ u ∈ S, ((3 : ℝ) / 7 - 2 * (u : ℝ) / (7 * N))
      = 3 / 7 * (S.card : ℝ) - 2 / (7 * N) * ((∑ p ∈ S, p : ℕ) : ℝ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum]
    push_cast
    field_simp
  linarith [hsd, hrange, hS]

/-- Structure-level Theorem A with the rational constant 7/16 (the human proof gives (10+√10)/30). -/
theorem structure_bound {N : ℕ} (hN : 1 ≤ N) {S₁ S₂ S₃ : Finset ℕ}
    (h₁ : S₁ ⊆ range (N + 1)) (h₂ : S₂ ⊆ range (N + 1)) (h₃ : S₃ ⊆ range (N + 1))
    (z₁ : 0 ∈ S₁) (z₂ : 0 ∈ S₂) (z₃ : 0 ∈ S₃) (hsf : SumFree N S₁ S₂ S₃) (a₁ a₂ a₃ : ℕ) :
    (7 : ℝ) / 16 * ((N : ℝ) + a₁ + a₂ + a₃) - 3 / 7 ≤
      max (smallW N a₁ + smallW N a₂ + smallW N a₃ + midW N S₁ + midW N S₂ + midW N S₃)
          (((a₁ : ℝ) + a₂ + a₃) / 3 + ((N : ℝ) + 1 - S₁.card) / 3 + ((N : ℝ) + 1 - S₂.card) / 3
            + ((N : ℝ) + 1 - S₃.card) / 3) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- Corollary S in ℝ
  have hS := corS h₁ h₂ h₃ z₁ z₂ z₃ hsf
  have hSR : (3 : ℝ) * ((N : ℝ) + 1) * ((S₁.card : ℝ) + S₂.card + S₃.card)
      ≤ 2 * (((∑ p ∈ S₁, p : ℕ) : ℝ) + ((∑ p ∈ S₂, p : ℕ) : ℝ) + ((∑ p ∈ S₃, p : ℕ) : ℝ))
        + 3 * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by exact_mod_cast hS
  -- s >= 3
  have hc₁ : (1 : ℝ) ≤ S₁.card := by exact_mod_cast card_pos.mpr ⟨0, z₁⟩
  have hc₂ : (1 : ℝ) ≤ S₂.card := by exact_mod_cast card_pos.mpr ⟨0, z₂⟩
  have hc₃ : (1 : ℝ) ≤ S₃.card := by exact_mod_cast card_pos.mpr ⟨0, z₃⟩
  -- pair facts: 2 s <= 3 (N+1)
  have p12 := pair_card h₁ h₂ z₃ hsf
  have p13 := pair_card h₁ h₃ z₂ (sumFree_perm₂₃ hsf)
  have p23 := pair_card h₂ h₃ z₁ (by
    intro u hu v hv w hw
    have := hsf w hw u hu v hv
    omega)
  have hp : (2 : ℝ) * ((S₁.card : ℝ) + S₂.card + S₃.card) ≤ 3 * ((N : ℝ) + 1) := by
    have : 2 * (S₁.card + S₂.card + S₃.card) ≤ 3 * (N + 1) := by omega
    exact_mod_cast this
  -- middle part >= 3N/7 - 3/7
  rw [midW_eq N hN h₁, midW_eq N hN h₂, midW_eq N hN h₃]
  set σ : ℝ := ((∑ p ∈ S₁, p : ℕ) : ℝ) + ((∑ p ∈ S₂, p : ℕ) : ℝ) + ((∑ p ∈ S₃, p : ℕ) : ℝ) with hσ
  set s : ℝ := (S₁.card : ℝ) + S₂.card + S₃.card with hs
  have hmid : 3 * (N : ℝ) / 7 - 3 / 7 ≤ 6 / 7 * ((N : ℝ) + 1) - 3 / 7 * s + 2 / (7 * N) * σ := by
    have key : 2 / (7 * (N : ℝ)) * σ ≥ (3 * ((N : ℝ) + 1) * s - 3 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) / (7 * N) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      have : 2 / (7 * (N : ℝ)) * σ * (7 * N) = 2 * σ := by field_simp
      rw [this]; linarith [hSR]
    have hs3 : 3 ≤ s := by rw [hs]; linarith
    have : (3 * ((N : ℝ) + 1) * s - 3 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) / (7 * N)
        = 3 * ((N : ℝ) + 1) * (s - N - 2) / (7 * N) := by ring
    rw [this] at key
    have h2 : 3 * (N : ℝ) / 7 - 3 / 7 - (6 / 7 * ((N : ℝ) + 1) - 3 / 7 * s)
        ≤ 3 * ((N : ℝ) + 1) * (s - N - 2) / (7 * N) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hA1 := smallW_ge N a₁ hN
  have hA2 := smallW_ge N a₂ hN
  have hA3 := smallW_ge N a₃ hN
  set x : ℝ := (a₁ : ℝ) + a₂ + a₃ with hx
  rcases le_total x (3 * (N : ℝ) / 5) with hxs | hxs
  · apply le_max_of_le_right
    have : (((a₁ : ℝ) + a₂ + a₃) / 3 + ((N : ℝ) + 1 - S₁.card) / 3 + ((N : ℝ) + 1 - S₂.card) / 3
            + ((N : ℝ) + 1 - S₃.card) / 3) = x / 3 + (3 * ((N : ℝ) + 1) - s) / 3 := by
      rw [hx, hs]; ring
    rw [this]
    nlinarith
  · apply le_max_of_le_left
    have hxx : (7 : ℝ) / 16 * ((N : ℝ) + a₁ + a₂ + a₃) = 7 / 16 * ((N : ℝ) + x) := by rw [hx]; ring
    rw [hxx]
    nlinarith

/-! ## The exact constant (10 + √10)/30 -/

lemma smallW_ge' (N a : ℕ) (hN : 1 ≤ N) (a₀ : ℝ) (h0 : 0 ≤ a₀) (h4 : 4 * a₀ ≤ N) :
    (3 / 7 + 2 * a₀ / (7 * N)) * a - a₀ ^ 2 / (7 * N) ≤ smallW N a := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h7N : (0 : ℝ) < 7 * N := by linarith
  have hterm : ∀ i ∈ Icc 1 a, (3 / 7 + 2 * a₀ / (7 * N)) + 2 / (7 * N) * min 0 ((i : ℝ) - a₀)
      ≤ min ((1 : ℝ) / 2) (3 / 7 + 2 * (i : ℝ) / (7 * N)) := by
    intro i _
    rcases le_total ((i : ℝ) - a₀) 0 with h | h
    · rw [min_eq_right h]
      have e : (3 / 7 + 2 * a₀ / (7 * N)) + 2 / (7 * N) * ((i : ℝ) - a₀) = 3 / 7 + 2 * (i : ℝ) / (7 * N) := by
        field_simp; ring
      rw [e]
      apply le_min _ le_rfl
      have : 2 * (i : ℝ) / (7 * N) ≤ 1 / 14 := by
        rw [div_le_iff₀ h7N]; nlinarith
      linarith
    · rw [min_eq_left h, mul_zero, add_zero]
      apply le_min
      · have : 2 * a₀ / (7 * N) ≤ 1 / 14 := by
          rw [div_le_iff₀ h7N]; nlinarith
        linarith
      · have : 2 * a₀ / (7 * N) ≤ 2 * (i : ℝ) / (7 * N) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt h7N); linarith
        linarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, Nat.card_Icc, ← mul_sum] at hsum
  have hneg := (neg_part_sum a₀ h0 a).1
  have hmul : 2 / (7 * (N : ℝ)) * (-(a₀ ^ 2) / 2) = -(a₀ ^ 2 / (7 * N)) := by
    field_simp
  have hc : 2 / (7 * (N : ℝ)) * (-(a₀ ^ 2) / 2)
      ≤ 2 / (7 * (N : ℝ)) * ∑ i ∈ Icc 1 a, min (0 : ℝ) ((i : ℝ) - a₀) :=
    mul_le_mul_of_nonneg_left hneg (by positivity)
  unfold smallW
  simp only [Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  nlinarith [hsum, hc, hmul]


lemma fin1 (N x r : ℝ) (hr2 : r ^ 2 = 10) (hxs : x ≤ (r - 2) / 2 * N) (hr3 : 3 < r) :
    (10 + r) / 30 * (N + x) - 3 / 7 ≤ x / 3 + (N + 1) / 2 := by
  have hslope : 0 ≤ (10 + r) / 30 - 1 / 3 := by linarith
  have e2 : x * ((10 + r) / 30 - 1 / 3) ≤ ((r - 2) / 2 * N) * ((10 + r) / 30 - 1 / 3) :=
    mul_le_mul_of_nonneg_right hxs hslope
  have iden : x / 3 + (N + 1) / 2 - ((10 + r) / 30 * (N + x) - 3 / 7)
      = ((r - 2) / 2 * N) * ((10 + r) / 30 - 1 / 3) - x * ((10 + r) / 30 - 1 / 3) + 1 / 2 + 3 / 7 := by
    linear_combination (-N / 60) * hr2
  linarith

lemma fin2 (N x r W Mid : ℝ) (hr2 : r ^ 2 = 10) (hxs : (r - 2) / 2 * N ≤ x) (hr3 : 3 < r)
    (hW : (3 / 7 + (r - 2) / 21) * x - 3 * ((r - 2) ^ 2 / 252 * N) ≤ W)
    (hMid : 3 * N / 7 - 3 / 7 ≤ Mid) :
    (10 + r) / 30 * (N + x) - 3 / 7 ≤ W + Mid := by
  have hsl : 0 ≤ 3 / 7 + (r - 2) / 21 - (10 + r) / 30 := by linarith
  have e2 : ((r - 2) / 2 * N) * (3 / 7 + (r - 2) / 21 - (10 + r) / 30)
      ≤ x * (3 / 7 + (r - 2) / 21 - (10 + r) / 30) := mul_le_mul_of_nonneg_right hxs hsl
  have iden : (3 * N / 7 - 3 / 7) + ((3 / 7 + (r - 2) / 21) * x - 3 * ((r - 2) ^ 2 / 252 * N))
      - ((10 + r) / 30 * (N + x) - 3 / 7)
      = x * (3 / 7 + (r - 2) / 21 - (10 + r) / 30) - ((r - 2) / 2 * N) * (3 / 7 + (r - 2) / 21 - (10 + r) / 30) := by
    linear_combination (-N / 210) * hr2
  linarith

/-- Structure-level Theorem A with the exact constant c = (10 + √10)/30. -/
theorem structure_bound_exact {N : ℕ} (hN : 1 ≤ N) {S₁ S₂ S₃ : Finset ℕ}
    (h₁ : S₁ ⊆ range (N + 1)) (h₂ : S₂ ⊆ range (N + 1)) (h₃ : S₃ ⊆ range (N + 1))
    (z₁ : 0 ∈ S₁) (z₂ : 0 ∈ S₂) (z₃ : 0 ∈ S₃) (hsf : SumFree N S₁ S₂ S₃) (a₁ a₂ a₃ : ℕ) :
    (10 + Real.sqrt 10) / 30 * ((N : ℝ) + a₁ + a₂ + a₃) - 3 / 7 ≤
      max (smallW N a₁ + smallW N a₂ + smallW N a₃ + midW N S₁ + midW N S₂ + midW N S₃)
          (((a₁ : ℝ) + a₂ + a₃) / 3 + ((N : ℝ) + 1 - S₁.card) / 3 + ((N : ℝ) + 1 - S₂.card) / 3
            + ((N : ℝ) + 1 - S₃.card) / 3) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set r : ℝ := Real.sqrt 10 with hr
  have hr2 : r ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg 10
  have hr3 : 3 < r := by nlinarith
  have hr35 : r < 7 / 2 := by nlinarith
  have hS := corS h₁ h₂ h₃ z₁ z₂ z₃ hsf
  have hSR : (3 : ℝ) * ((N : ℝ) + 1) * ((S₁.card : ℝ) + S₂.card + S₃.card)
      ≤ 2 * (((∑ p ∈ S₁, p : ℕ) : ℝ) + ((∑ p ∈ S₂, p : ℕ) : ℝ) + ((∑ p ∈ S₃, p : ℕ) : ℝ))
        + 3 * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by exact_mod_cast hS
  have hc₁ : (1 : ℝ) ≤ S₁.card := by exact_mod_cast card_pos.mpr ⟨0, z₁⟩
  have hc₂ : (1 : ℝ) ≤ S₂.card := by exact_mod_cast card_pos.mpr ⟨0, z₂⟩
  have hc₃ : (1 : ℝ) ≤ S₃.card := by exact_mod_cast card_pos.mpr ⟨0, z₃⟩
  have p12 := pair_card h₁ h₂ z₃ hsf
  have p13 := pair_card h₁ h₃ z₂ (sumFree_perm₂₃ hsf)
  have p23 := pair_card h₂ h₃ z₁ (by
    intro u hu v hv w hw
    have := hsf w hw u hu v hv
    omega)
  have hp : (2 : ℝ) * ((S₁.card : ℝ) + S₂.card + S₃.card) ≤ 3 * ((N : ℝ) + 1) := by
    have : 2 * (S₁.card + S₂.card + S₃.card) ≤ 3 * (N + 1) := by omega
    exact_mod_cast this
  rw [midW_eq N hN h₁, midW_eq N hN h₂, midW_eq N hN h₃]
  set σ : ℝ := ((∑ p ∈ S₁, p : ℕ) : ℝ) + ((∑ p ∈ S₂, p : ℕ) : ℝ) + ((∑ p ∈ S₃, p : ℕ) : ℝ) with hσ
  set s : ℝ := (S₁.card : ℝ) + S₂.card + S₃.card with hs
  have hmid : 3 * (N : ℝ) / 7 - 3 / 7 ≤ 6 / 7 * ((N : ℝ) + 1) - 3 / 7 * s + 2 / (7 * N) * σ := by
    have key : 2 / (7 * (N : ℝ)) * σ ≥ (3 * ((N : ℝ) + 1) * s - 3 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) / (7 * N) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      have : 2 / (7 * (N : ℝ)) * σ * (7 * N) = 2 * σ := by field_simp
      rw [this]; linarith [hSR]
    have hs3 : 3 ≤ s := by rw [hs]; linarith
    have : (3 * ((N : ℝ) + 1) * s - 3 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) / (7 * N)
        = 3 * ((N : ℝ) + 1) * (s - N - 2) / (7 * N) := by ring
    rw [this] at key
    have h2 : 3 * (N : ℝ) / 7 - 3 / 7 - (6 / 7 * ((N : ℝ) + 1) - 3 / 7 * s)
        ≤ 3 * ((N : ℝ) + 1) * (s - N - 2) / (7 * N) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  -- tangent point a₀ = α* N, α* = (r - 2)/6
  set a₀ : ℝ := (r - 2) / 6 * N with ha₀
  have h0 : 0 ≤ a₀ := by rw [ha₀]; apply mul_nonneg _ hNpos.le; linarith
  have h4 : 4 * a₀ ≤ N := by rw [ha₀]; nlinarith
  have hA1 := smallW_ge' N a₁ hN a₀ h0 h4
  have hA2 := smallW_ge' N a₂ hN a₀ h0 h4
  have hA3 := smallW_ge' N a₃ hN a₀ h0 h4
  have hm : 3 / 7 + 2 * a₀ / (7 * N) = 3 / 7 + (r - 2) / 21 := by
    rw [ha₀]; field_simp; ring
  have hq : a₀ ^ 2 / (7 * N) = (r - 2) ^ 2 / 252 * N := by
    rw [ha₀]; field_simp; ring
  rw [hm, hq] at hA1 hA2 hA3
  have hW : (3 / 7 + (r - 2) / 21) * ((a₁ : ℝ) + a₂ + a₃) - 3 * ((r - 2) ^ 2 / 252 * N)
      ≤ smallW N a₁ + smallW N a₂ + smallW N a₃ := by linarith
  have hMidsum : 2 / 7 * ((N : ℝ) + 1) - 3 / 7 * (S₁.card : ℝ) + 2 / (7 * N) * ((∑ p ∈ S₁, p : ℕ) : ℝ)
      + (2 / 7 * ((N : ℝ) + 1) - 3 / 7 * (S₂.card : ℝ) + 2 / (7 * N) * ((∑ p ∈ S₂, p : ℕ) : ℝ))
      + (2 / 7 * ((N : ℝ) + 1) - 3 / 7 * (S₃.card : ℝ) + 2 / (7 * N) * ((∑ p ∈ S₃, p : ℕ) : ℝ))
      = 6 / 7 * ((N : ℝ) + 1) - 3 / 7 * s + 2 / (7 * N) * σ := by
    rw [hs, hσ]; ring
  have hxx : (10 + r) / 30 * ((N : ℝ) + a₁ + a₂ + a₃) = (10 + r) / 30 * ((N : ℝ) + ((a₁ : ℝ) + a₂ + a₃)) := by ring
  rw [hxx]
  rcases le_total ((a₁ : ℝ) + a₂ + a₃) ((r - 2) / 2 * N) with hxs | hxs
  · apply le_max_of_le_right
    have h1 := fin1 (N : ℝ) ((a₁ : ℝ) + a₂ + a₃) r hr2 hxs hr3
    have : (((a₁ : ℝ) + a₂ + a₃) / 3 + ((N : ℝ) + 1 - S₁.card) / 3 + ((N : ℝ) + 1 - S₂.card) / 3
            + ((N : ℝ) + 1 - S₃.card) / 3) = ((a₁ : ℝ) + a₂ + a₃) / 3 + (3 * ((N : ℝ) + 1) - s) / 3 := by
      rw [hs]; ring
    rw [this]
    linarith
  · apply le_max_of_le_left
    have h2 := fin2 (N : ℝ) ((a₁ : ℝ) + a₂ + a₃) r (smallW N a₁ + smallW N a₂ + smallW N a₃)
      (6 / 7 * ((N : ℝ) + 1) - 3 / 7 * s + 2 / (7 * N) * σ) hr2 hxs hr3 hW hmid
    linarith


/-! ## The board

Cells of the board of size `n` are triples `(x,y,z)` of natural numbers with `x+y+z = n`.
A set `D` of cells holds the board if every cell agrees with some cell of `D` in at least one
coordinate, in the same position. -/

/-- `p` is a cell of the board of size `n` -/
def IsCell (n : ℕ) (p : ℕ × ℕ × ℕ) : Prop := p.1 + p.2.1 + p.2.2 = n

/-- `D` is a set of cells that holds the board of size `n` -/
def Holds (n : ℕ) (D : Finset (ℕ × ℕ × ℕ)) : Prop :=
  (∀ r ∈ D, IsCell n r) ∧
    ∀ p : ℕ × ℕ × ℕ, IsCell n p → ∃ r ∈ D, r.1 = p.1 ∨ r.2.1 = p.2.1 ∨ r.2.2 = p.2.2

/-- double counting: if every cell of `D` has weight at most `1`, the used values weigh at most `|D|` -/
lemma count_le (D : Finset (ℕ × ℕ × ℕ)) (w₁ w₂ w₃ : ℕ → ℝ)
    (p₁ : ∀ x, 0 ≤ w₁ x) (p₂ : ∀ x, 0 ≤ w₂ x) (p₃ : ∀ x, 0 ≤ w₃ x)
    (hcell : ∀ r ∈ D, w₁ r.1 + w₂ r.2.1 + w₃ r.2.2 ≤ 1) :
    ∑ x ∈ D.image (fun r => r.1), w₁ x + ∑ y ∈ D.image (fun r => r.2.1), w₂ y
      + ∑ z ∈ D.image (fun r => r.2.2), w₃ z ≤ D.card := by
  classical
  have e₁ : ∑ x ∈ D.image (fun r => r.1), w₁ x ≤ ∑ r ∈ D, w₁ r.1 :=
    Finset.sum_image_le_of_nonneg (fun u _ => p₁ u)
  have e₂ : ∑ y ∈ D.image (fun r => r.2.1), w₂ y ≤ ∑ r ∈ D, w₂ r.2.1 :=
    Finset.sum_image_le_of_nonneg (fun u _ => p₂ u)
  have e₃ : ∑ z ∈ D.image (fun r => r.2.2), w₃ z ≤ ∑ r ∈ D, w₃ r.2.2 :=
    Finset.sum_image_le_of_nonneg (fun u _ => p₃ u)
  have e₄ : ∑ r ∈ D, (w₁ r.1 + w₂ r.2.1 + w₃ r.2.2) ≤ ∑ r ∈ D, (1 : ℝ) := sum_le_sum hcell
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at e₄
  linarith

/-- the least natural number outside a finite set -/
lemma exists_least_not_mem (X : Finset ℕ) : ∃ a, a ∉ X ∧ ∀ x < a, x ∈ X := by
  classical
  have hex : ∃ x, x ∉ X := ⟨X.sup id + 1, fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun x hx => ?_⟩
  by_contra h
  exact Nat.find_min hex hx h

/-- the used values of a coordinate contain the small values and the used middle values -/
lemma sum_X_ge (X S : Finset ℕ) (o N : ℕ) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hsmall : ∀ x < o, x ∈ X) (hS : ∀ u, u < N + 1 → u ∉ S → o + u ∈ X) :
    ∑ x ∈ range o, f x + ∑ u ∈ range (N + 1) \ S, f (o + u) ≤ ∑ x ∈ X, f x := by
  classical
  have himg : ∑ x ∈ (range (N + 1) \ S).image (fun u => o + u), f x
      = ∑ u ∈ range (N + 1) \ S, f (o + u) :=
    sum_image (fun a _ b _ h => Nat.add_left_cancel h)
  have hdisj : Disjoint (range o) ((range (N + 1) \ S).image (fun u => o + u)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_range] at hx
    rw [mem_image] at hx'
    obtain ⟨u, _, rfl⟩ := hx'
    omega
  have hsub : range o ∪ (range (N + 1) \ S).image (fun u => o + u) ⊆ X := by
    intro x hx
    rw [mem_union] at hx
    rcases hx with hx | hx
    · exact hsmall x (mem_range.mp hx)
    · rw [mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [mem_sdiff, mem_range] at hu
      exact hS u hu.1 hu.2
  rw [← himg, ← sum_union hdisj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x)

/-- Lemma-1 weights at gamma = 2/(7N) for the coordinate with offset `o` -/
noncomputable def Wt (N o x : ℕ) : ℝ :=
  if x < o then min ((1 : ℝ) / 2) (3 / 7 + 2 * ((o - x : ℕ) : ℝ) / (7 * N))
  else if x ≤ o + N then 3 / 7 - 2 * ((x - o : ℕ) : ℝ) / (7 * N) else 0

lemma Wt_nonneg (N o x : ℕ) (hN : 1 ≤ N) : 0 ≤ Wt N o x := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Wt
  split_ifs with h1 h2
  · apply le_min (by norm_num)
    positivity
  · have hxo : ((x - o : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : x - o ≤ N)
    have : 2 * ((x - o : ℕ) : ℝ) / (7 * N) ≤ 2 / 7 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · exact le_rfl

lemma Wt_le_half (N o x : ℕ) : Wt N o x ≤ 1 / 2 := by
  unfold Wt
  split_ifs with h1 h2
  · exact min_le_left _ _
  · have : 0 ≤ 2 * ((x - o : ℕ) : ℝ) / (7 * N) := by positivity
    linarith
  · norm_num

lemma Wt_le_L (N o x : ℕ) (hx : x ≤ o + N) :
    Wt N o x ≤ 3 / 7 - 2 * ((x : ℝ) - o) / (7 * N) := by
  unfold Wt
  split_ifs with h1 h2
  · have hc : ((o - x : ℕ) : ℝ) = (o : ℝ) - x := by rw [Nat.cast_sub (by omega)]
    rw [hc]
    have e : 3 / 7 + 2 * ((o : ℝ) - x) / (7 * N) = 3 / 7 - 2 * ((x : ℝ) - o) / (7 * N) := by ring
    rw [← e]
    exact min_le_right _ _
  · have hc : ((x - o : ℕ) : ℝ) = (x : ℝ) - o := by rw [Nat.cast_sub (by omega)]
    exact le_of_eq (by rw [hc])

lemma Wt_large (N o x : ℕ) (hx : ¬ x ≤ o + N) : Wt N o x = 0 := by
  unfold Wt
  rw [if_neg (by omega), if_neg hx]

/-- admissibility of the Lemma-1 weights at gamma = 2/(7N): every cell weighs at most 1 -/
lemma Wt_cell (N a b c x y z : ℕ) (hN : 1 ≤ N) (hsum : x + y + z = a + b + c + N) :
    Wt N a x + Wt N b y + Wt N c z ≤ 1 := by
  have h1 := Wt_le_half N a x
  have h2 := Wt_le_half N b y
  have h3 := Wt_le_half N c z
  by_cases hx : x ≤ a + N
  · by_cases hy : y ≤ b + N
    · by_cases hz : z ≤ c + N
      · have l1 := Wt_le_L N a x hx
        have l2 := Wt_le_L N b y hy
        have l3 := Wt_le_L N c z hz
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        have hs : (x : ℝ) + y + z = a + b + c + N := by exact_mod_cast hsum
        have e : 2 * ((x : ℝ) - a) / (7 * N) + 2 * ((y : ℝ) - b) / (7 * N)
            + 2 * ((z : ℝ) - c) / (7 * N) = 2 / 7 := by
          rw [← add_div, ← add_div, div_eq_iff (by positivity)]
          linarith
        linarith
      · have := Wt_large N c z hz
        linarith
    · have := Wt_large N b y hy
      linarith
  · have := Wt_large N a x hx
    linarith

lemma sum_Wt_small (N o : ℕ) : ∑ x ∈ range o, Wt N o x = smallW N o := by
  unfold smallW
  apply Finset.sum_nbij' (fun x => o - x) (fun i => o - i)
  · intro x hx
    simp only [Finset.mem_range, Finset.mem_Icc, Finset.coe_range, Finset.coe_Icc, Set.mem_Iio,
      Set.mem_Icc] at hx ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc, Finset.coe_range, Finset.coe_Icc, Set.mem_Iio,
      Set.mem_Icc] at hi ⊢
    omega
  · intro x hx
    simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio] at hx
    omega
  · intro i hi
    simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at hi
    omega
  · intro x hx
    simp only [Finset.mem_range] at hx
    unfold Wt
    rw [if_pos hx]

lemma sum_Wt_mid (N o : ℕ) (S : Finset ℕ) :
    ∑ u ∈ range (N + 1) \ S, Wt N o (o + u) = midW N S := by
  unfold midW
  apply sum_congr rfl
  intro u hu
  rw [mem_sdiff, mem_range] at hu
  unfold Wt
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

/-- Lemma-1 weights at gamma = 0 -/
noncomputable def Vt (N o x : ℕ) : ℝ := if x ≤ o + N then 1 / 3 else 0

lemma Vt_nonneg (N o x : ℕ) : 0 ≤ Vt N o x := by
  unfold Vt; split_ifs <;> norm_num

lemma Vt_le (N o x : ℕ) : Vt N o x ≤ 1 / 3 := by
  unfold Vt; split_ifs <;> norm_num

lemma sum_Vt_small (N o : ℕ) : ∑ x ∈ range o, Vt N o x = (o : ℝ) / 3 := by
  have : ∀ x ∈ range o, Vt N o x = (1 : ℝ) / 3 := by
    intro x hx
    rw [mem_range] at hx
    unfold Vt
    rw [if_pos (by omega)]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  ring

lemma sum_Vt_mid (N o : ℕ) (S : Finset ℕ) (hS : S ⊆ range (N + 1)) :
    ∑ u ∈ range (N + 1) \ S, Vt N o (o + u) = ((N : ℝ) + 1 - S.card) / 3 := by
  have : ∀ u ∈ range (N + 1) \ S, Vt N o (o + u) = (1 : ℝ) / 3 := by
    intro u hu
    rw [mem_sdiff, mem_range] at hu
    unfold Vt
    rw [if_pos (by omega)]
  rw [sum_congr rfl this, sum_const, card_sdiff_of_subset hS, card_range, nsmul_eq_mul]
  have hc : S.card ≤ N + 1 := by simpa using card_le_card hS
  rw [Nat.cast_sub hc]
  push_cast
  ring

/-- weights 1/2 on the values below `o` -/
noncomputable def Ht (o x : ℕ) : ℝ := if x < o then 1 / 2 else 0

lemma Ht_nonneg (o x : ℕ) : 0 ≤ Ht o x := by
  unfold Ht; split_ifs <;> norm_num

lemma Ht_cell (a b c x y z : ℕ) (hsum : x + y + z = a + b + c) :
    Ht a x + Ht b y + Ht c z ≤ 1 := by
  unfold Ht
  split_ifs with h1 h2 h3 <;> first | (exfalso; omega) | norm_num

lemma sum_Ht (X : Finset ℕ) (o : ℕ) (hsmall : ∀ x < o, x ∈ X) :
    (o : ℝ) / 2 ≤ ∑ x ∈ X, Ht o x := by
  have hsub : range o ⊆ X := fun x hx => hsmall x (mem_range.mp hx)
  have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Ht_nonneg o x)
  have h2 : ∑ x ∈ range o, Ht o x = (o : ℝ) / 2 := by
    have : ∀ x ∈ range o, Ht o x = (1 : ℝ) / 2 := by
      intro x hx
      rw [mem_range] at hx
      unfold Ht
      rw [if_pos hx]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    ring
  linarith

/-- **Theorem 2 of the note.** Every set of cells holding the board of size `n`
has at least `(10 + √10)/30 · n - 3/7` cells. -/
theorem board_bound {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : Holds n D) :
    (10 + Real.sqrt 10) / 30 * n - 3 / 7 ≤ D.card := by
  classical
  set X := D.image (fun r => r.1) with hX
  set Y := D.image (fun r => r.2.1) with hY
  set Z := D.image (fun r => r.2.2) with hZ
  obtain ⟨a, haX, haS⟩ := exists_least_not_mem X
  obtain ⟨b, hbY, hbS⟩ := exists_least_not_mem Y
  obtain ⟨c, hcZ, hcS⟩ := exists_least_not_mem Z
  have hcell : ∀ r ∈ D, r.1 + r.2.1 + r.2.2 = n := hD.1
  have hr10 : Real.sqrt 10 ≤ 5 := by
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h25]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hsmall : n ≤ a + b + c
  · -- N ≤ 0: weights 1/2 on n small values
    set a' := min a n with ha'def
    set b' := min b (n - a') with hb'def
    set c' := n - a' - b' with hc'def
    have ha' : a' ≤ a := min_le_left _ _
    have hb' : b' ≤ b := min_le_left _ _
    have ha'n : a' ≤ n := min_le_right _ _
    have hb'n : b' ≤ n - a' := min_le_right _ _
    have hc' : c' ≤ c := by
      rcases le_total a n with h | h
      · have : a' = a := min_eq_left h
        rcases le_total b (n - a') with h' | h'
        · have : b' = b := min_eq_left h'
          omega
        · have : b' = n - a' := min_eq_right h'
          omega
      · have : a' = n := min_eq_right h
        omega
    have hsum' : a' + b' + c' = n := by omega
    have key := count_le D (Ht a') (Ht b') (Ht c') (Ht_nonneg a') (Ht_nonneg b') (Ht_nonneg c')
      (fun r hr => Ht_cell a' b' c' r.1 r.2.1 r.2.2 (by rw [hcell r hr, hsum']))
    have s1 := sum_Ht X a' (fun x hx => haS x (by omega))
    have s2 := sum_Ht Y b' (fun x hx => hbS x (by omega))
    have s3 := sum_Ht Z c' (fun x hx => hcS x (by omega))
    have hsumR : (a' : ℝ) + b' + c' = n := by exact_mod_cast hsum'
    have hhalf : (n : ℝ) / 2 ≤ D.card := by linarith
    have hcn : (10 + Real.sqrt 10) / 30 * (n : ℝ) ≤ (n : ℝ) / 2 := by
      have : (10 + Real.sqrt 10) / 30 ≤ 1 / 2 := by linarith
      nlinarith
    linarith
  · -- N ≥ 1
    push_neg at hsmall
    set N := n - (a + b + c) with hNdef
    have hN1 : 1 ≤ N := by omega
    have hn : n = a + b + c + N := by omega
    set S₁ := (range (N + 1)).filter (fun u => a + u ∉ X) with hS₁
    set S₂ := (range (N + 1)).filter (fun u => b + u ∉ Y) with hS₂
    set S₃ := (range (N + 1)).filter (fun u => c + u ∉ Z) with hS₃
    have h₁ : S₁ ⊆ range (N + 1) := filter_subset _ _
    have h₂ : S₂ ⊆ range (N + 1) := filter_subset _ _
    have h₃ : S₃ ⊆ range (N + 1) := filter_subset _ _
    have z₁ : 0 ∈ S₁ := by rw [hS₁, mem_filter]; exact ⟨by simp, by simpa using haX⟩
    have z₂ : 0 ∈ S₂ := by rw [hS₂, mem_filter]; exact ⟨by simp, by simpa using hbY⟩
    have z₃ : 0 ∈ S₃ := by rw [hS₃, mem_filter]; exact ⟨by simp, by simpa using hcZ⟩
    have hsf : SumFree N S₁ S₂ S₃ := by
      intro u hu v hv w hw huvw
      rw [hS₁, mem_filter] at hu
      rw [hS₂, mem_filter] at hv
      rw [hS₃, mem_filter] at hw
      obtain ⟨r, hrD, hr⟩ := hD.2 (a + u, b + v, c + w) (by unfold IsCell; simp only; omega)
      rcases hr with h | h | h
      · exact hu.2 (by rw [hX, mem_image]; exact ⟨r, hrD, h⟩)
      · exact hv.2 (by rw [hY, mem_image]; exact ⟨r, hrD, h⟩)
      · exact hw.2 (by rw [hZ, mem_image]; exact ⟨r, hrD, h⟩)
    have hstruct := structure_bound_exact hN1 h₁ h₂ h₃ z₁ z₂ z₃ hsf a b c
    have mid₁ : ∀ u, u < N + 1 → u ∉ S₁ → a + u ∈ X := by
      intro u hu hnot
      rw [hS₁, mem_filter] at hnot
      by_contra hc
      exact hnot ⟨mem_range.mpr hu, hc⟩
    have mid₂ : ∀ u, u < N + 1 → u ∉ S₂ → b + u ∈ Y := by
      intro u hu hnot
      rw [hS₂, mem_filter] at hnot
      by_contra hc
      exact hnot ⟨mem_range.mpr hu, hc⟩
    have mid₃ : ∀ u, u < N + 1 → u ∉ S₃ → c + u ∈ Z := by
      intro u hu hnot
      rw [hS₃, mem_filter] at hnot
      by_contra hc
      exact hnot ⟨mem_range.mpr hu, hc⟩
    -- gamma = 2/(7N)
    have kA := count_le D (Wt N a) (Wt N b) (Wt N c)
      (fun x => Wt_nonneg N a x hN1) (fun x => Wt_nonneg N b x hN1) (fun x => Wt_nonneg N c x hN1)
      (fun r hr => Wt_cell N a b c r.1 r.2.1 r.2.2 hN1 (by rw [hcell r hr]; exact hn))
    have sA₁ := sum_X_ge X S₁ a N (Wt N a) (fun x => Wt_nonneg N a x hN1) haS mid₁
    have sA₂ := sum_X_ge Y S₂ b N (Wt N b) (fun x => Wt_nonneg N b x hN1) hbS mid₂
    have sA₃ := sum_X_ge Z S₃ c N (Wt N c) (fun x => Wt_nonneg N c x hN1) hcS mid₃
    rw [sum_Wt_small, sum_Wt_mid] at sA₁ sA₂ sA₃
    have hWA : smallW N a + smallW N b + smallW N c + midW N S₁ + midW N S₂ + midW N S₃
        ≤ D.card := by linarith
    -- gamma = 0
    have kB := count_le D (Vt N a) (Vt N b) (Vt N c)
      (Vt_nonneg N a) (Vt_nonneg N b) (Vt_nonneg N c)
      (fun r hr => by
        have := Vt_le N a r.1; have := Vt_le N b r.2.1; have := Vt_le N c r.2.2; linarith)
    have sB₁ := sum_X_ge X S₁ a N (Vt N a) (Vt_nonneg N a) haS mid₁
    have sB₂ := sum_X_ge Y S₂ b N (Vt N b) (Vt_nonneg N b) hbS mid₂
    have sB₃ := sum_X_ge Z S₃ c N (Vt N c) (Vt_nonneg N c) hcS mid₃
    rw [sum_Vt_small, sum_Vt_mid N a S₁ h₁] at sB₁
    rw [sum_Vt_small, sum_Vt_mid N b S₂ h₂] at sB₂
    rw [sum_Vt_small, sum_Vt_mid N c S₃ h₃] at sB₃
    have hWB : ((a : ℝ) + b + c) / 3 + ((N : ℝ) + 1 - S₁.card) / 3 + ((N : ℝ) + 1 - S₂.card) / 3
        + ((N : ℝ) + 1 - S₃.card) / 3 ≤ D.card := by linarith
    have hnR : (n : ℝ) = N + a + b + c := by rw [hn]; push_cast; ring
    rw [hnR]
    exact le_trans hstruct (max_le hWA hWB)

end Rooks

#print axioms Rooks.prefixP
#print axioms Rooks.star
#print axioms Rooks.reflected
#print axioms Rooks.corS
#print axioms Rooks.structure_bound_exact
#print axioms Rooks.board_bound
