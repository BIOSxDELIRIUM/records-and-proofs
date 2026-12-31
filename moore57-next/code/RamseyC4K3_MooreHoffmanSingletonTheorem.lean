import RamseyC4K3_MooreDefs
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Hoffman–Singleton theorem

A Moore graph of diameter 2 and degree `d` can exist only for `d ∈ {1, 2, 3, 7, 57}`
(`d = 0` is the one-vertex graph).

Let `A` be the adjacency matrix over `ℝ`, `J` the all-ones matrix and `n = d²+1`.  Then
`A² + A - (d-1) = J` and `AJ = JA = dJ`.  With `k = √(4d-3)` the matrix
`P = (A + (1+k)/2 - ((d + (1+k)/2)/n) J) / k` is idempotent, so its trace is a natural number `m`,
which gives `k (2m - d²) = d² - 2d`.  Squaring gives an equation between integers, from which
`d = 2` or `4d - 3 = u²` with `u ∣ 15`.
-/

open Finset

namespace HoffmanSingleton

/-- the trace of an idempotent real matrix is a natural number -/
lemma trace_idem {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) (hP : P * P = P) :
    ∃ m : ℕ, P.trace = m := by
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    change (Matrix.toLin' P).comp (Matrix.toLin' P) = Matrix.toLin' P
    rw [← Matrix.toLin'_mul, hP]
  refine ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)), ?_⟩
  rw [← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ h1).trace

/-- the arithmetic part -/
lemma arith {d t : ℤ} (hd : 1 ≤ d) (h : (4 * d - 3) * t ^ 2 = (d ^ 2 - 2 * d) ^ 2) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  by_cases ht : t = 0
  · have h1 : (d * (d - 2)) ^ 2 = 0 := by
      rw [ht] at h
      linear_combination -h
    have h2 : d * (d - 2) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · omega
    · omega
  · have h0 : t ^ 2 ∣ (d ^ 2 - 2 * d) ^ 2 := ⟨4 * d - 3, by rw [← h]; ring⟩
    obtain ⟨u, hu⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp h0
    have h2 : 4 * d - 3 = u ^ 2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 ht)
      rw [h, hu]
      ring
    have h4 : u ∣ 15 := ⟨u ^ 3 - 2 * u - 16 * t, by
      linear_combination (-16) * hu + (4 * d - 5 + u ^ 2) * h2⟩
    have h5 : u.natAbs ∈ Nat.divisors 15 :=
      Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h4, by norm_num⟩
    have h6 : Nat.divisors 15 = {1, 3, 5, 15} := by decide
    rw [h6] at h5
    simp only [mem_insert, mem_singleton] at h5
    rw [← Int.natAbs_sq u] at h2
    rcases h5 with h5 | h5 | h5 | h5
    · rw [h5] at h2
      norm_num at h2
      omega
    · rw [h5] at h2
      norm_num at h2
      omega
    · rw [h5] at h2
      norm_num at h2
      omega
    · rw [h5] at h2
      norm_num at h2
      omega

/-- the linear algebra part -/
lemma core {V : Type*} [Fintype V] [DecidableEq V] {A J : Matrix V V ℝ} {d k : ℝ} (hk : 0 < k)
    (hk2 : k ^ 2 = 4 * d - 3) (hV : (Fintype.card V : ℝ) = d ^ 2 + 1)
    (hAJ : A * J = d • J) (hJA : J * A = d • J) (hJJ : J * J = (d ^ 2 + 1) • J)
    (hsq : A * A = J - A + (d - 1) • (1 : Matrix V V ℝ))
    (htA : A.trace = 0) (htJ : J.trace = d ^ 2 + 1) :
    ∃ m : ℕ, k * (2 * m - d ^ 2) = d ^ 2 - 2 * d := by
  have hn : (0 : ℝ) < d ^ 2 + 1 := by positivity
  have hnk : (d ^ 2 + 1) * k ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : ∃ B : Matrix V V ℝ, B = (d ^ 2 + 1) • A +
      ((d ^ 2 + 1) * (1 + k) / 2) • (1 : Matrix V V ℝ) - (d + (1 + k) / 2) • J := ⟨_, rfl⟩
  have hBB : B * B = ((d ^ 2 + 1) * k) • B := by
    rw [hB]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAJ, hJA, hJJ, hsq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-((d ^ 2 + 1) ^ 2 / 4) * (1 : Matrix V V ℝ) i j +
      ((d ^ 2 + 1) / 4) * J i j) * hk2
  have hP : (((d ^ 2 + 1) * k)⁻¹ • B) * (((d ^ 2 + 1) * k)⁻¹ • B) = ((d ^ 2 + 1) * k)⁻¹ • B := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hBB, inv_smul_smul₀ hnk]
  obtain ⟨m, hm⟩ := trace_idem _ hP
  have h1 : B.trace =
      (d ^ 2 + 1) * ((d ^ 2 + 1) * (1 + k) / 2 - (d + (1 + k) / 2)) := by
    rw [hB, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, htA, htJ, Matrix.trace_one, hV]
    simp only [smul_eq_mul]
    ring
  rw [Matrix.trace_smul, h1, smul_eq_mul] at hm
  have h2 : k * m = (d ^ 2 + 1) * (1 + k) / 2 - (d + (1 + k) / 2) := by
    rw [← hm]
    field_simp
  exact ⟨m, by linear_combination 2 * h2⟩

end HoffmanSingleton

open HoffmanSingleton in
/-- **Hoffman–Singleton (1960).** A Moore graph of diameter 2 has degree 2, 3, 7 or 57
(the trivial degrees 0 and 1 are allowed by the definition of `MooreExists`). -/
theorem MooreExists.degree {d : ℕ} (h : MooreExists d) :
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  classical
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · exact Or.inl h0
  right
  obtain ⟨G, hreg, htri, hC4⟩ := h
  have hdeg : ∀ v, (univ.filter (fun w => G.Adj v w)).card = d := by
    intro v
    have h1 : G.neighborSet v = ((univ.filter (fun w => G.Adj v w) : Finset _) : Set _) := by
      ext y
      rw [SimpleGraph.mem_neighborSet, mem_coe, mem_filter]
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    have h2 := hreg v
    rw [h1, Set.ncard_coe_finset] at h2
    exact h2
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (d ^ 2 + 1)) (Fin (d ^ 2 + 1)) ℝ,
      ∀ i j, A i j = if G.Adj i j then 1 else 0 :=
    ⟨fun i j => if G.Adj i j then 1 else 0, fun _ _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin (d ^ 2 + 1)) (Fin (d ^ 2 + 1)) ℝ, ∀ i j, J i j = 1 :=
    ⟨fun _ _ => 1, fun _ _ => rfl⟩
  have hAJ : A * J = (d : ℝ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hA, hJ, mul_one, sum_boole]
    rw [hdeg i]
  have hJA : J * A = (d : ℝ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hA, hJ, mul_one, one_mul,
      G.adj_comm _ j, sum_boole]
    rw [hdeg j]
  have hJJ : J * J = ((d : ℝ) ^ 2 + 1) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hJ, mul_one, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- entries of `A²` count common neighbours
  have hcn : ∀ i j, (A * A) i j = ((univ.filter (fun k => G.Adj i k ∧ G.Adj k j)).card : ℝ) := by
    intro i j
    rw [Matrix.mul_apply, ← sum_boole]
    refine sum_congr rfl fun k _ => ?_
    rw [hA, hA]
    by_cases h1 : G.Adj i k <;> by_cases h2 : G.Adj k j <;> simp [h1, h2]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (d ^ 2 + 1)) (Fin (d ^ 2 + 1)) ℝ,
      M = A * A + A - ((d : ℝ) - 1) • 1 := ⟨_, rfl⟩
  have hle : ∀ i j, M i j ≤ 1 := by
    intro i j
    rw [hM, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hcn, hA, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have h1 : (univ.filter (fun k => G.Adj i k ∧ G.Adj k i)) =
          univ.filter (fun k => G.Adj i k) := by
        ext k
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
      rw [h1, hdeg i, Matrix.one_apply_eq, ite_eq_right G.irrefl]
      linarith
    · rw [Matrix.one_apply_ne hij, mul_zero, sub_zero]
      by_cases hadj : G.Adj i j
      · have h1 : (univ.filter (fun k => G.Adj i k ∧ G.Adj k j)) = ∅ := by
          rw [filter_eq_empty_iff]
          rintro k - ⟨h1, h2⟩
          exact htri i k j h1 h2 hadj.symm
        rw [h1, ite_eq_left hadj, card_empty]
        norm_num
      · have h1 : (univ.filter (fun k => G.Adj i k ∧ G.Adj k j)).card ≤ 1 := by
          rw [card_le_one]
          intro k hk k' hk'
          rw [mem_filter] at hk hk'
          by_contra hne
          exact hC4 i k j k' hij hne hk.2.1 hk.2.2 hk'.2.2.symm hk'.2.1.symm
        rw [ite_eq_right hadj, add_zero]
        exact_mod_cast h1
  have hsum : ∀ i, ∑ j, M i j = ∑ _j : Fin (d ^ 2 + 1), (1 : ℝ) := by
    intro i
    have h1 : M * J = ((d : ℝ) ^ 2 + 1) • J := by
      rw [hM, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hAJ, Matrix.mul_smul, hAJ,
        Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul, ← sub_smul]
      congr 1
      ring
    have h2 := congrFun (congrFun h1 i) i
    rw [Matrix.mul_apply] at h2
    simp only [hJ, mul_one, Matrix.smul_apply, smul_eq_mul] at h2
    rw [h2]
    simp
  have hsq : A * A = J - A + ((d : ℝ) - 1) • 1 := by
    ext i j
    have h1 := (sum_eq_sum_iff_of_le (fun j _ => hle i j)).mp (hsum i) j (mem_univ j)
    rw [hM, Matrix.sub_apply, Matrix.add_apply] at h1
    rw [Matrix.add_apply, Matrix.sub_apply, hJ]
    linarith
  have htA : A.trace = 0 := by
    rw [Matrix.trace]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, hA, ite_eq_right G.irrefl]
  have htJ : J.trace = (d : ℝ) ^ 2 + 1 := by
    rw [Matrix.trace]
    simp [Matrix.diag_apply, hJ]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 4 * d - 3 := by linarith
  obtain ⟨m, hm⟩ := core (Real.sqrt_pos.mpr hpos) (Real.sq_sqrt hpos.le) (by simp)
    hAJ hJA hJJ hsq htA htJ
  have h1 : (4 * (d : ℤ) - 3) * (2 * (m : ℤ) - (d : ℤ) ^ 2) ^ 2 = ((d : ℤ) ^ 2 - 2 * d) ^ 2 := by
    have h2 : (4 * (d : ℝ) - 3) * (2 * (m : ℝ) - (d : ℝ) ^ 2) ^ 2 =
        ((d : ℝ) ^ 2 - 2 * d) ^ 2 := by
      rw [← hm, mul_pow, Real.sq_sqrt hpos.le]
    exact_mod_cast h2
  have h3 := arith (by exact_mod_cast hd) h1
  omega
