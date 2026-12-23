import OrthoplexPackings.Bound
import OrthoplexPackings.Packed
import OrthoplexPackings.Table
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two packings with exact coordinates

17 planes in `ℝ ^ 5` and 44 planes in `ℝ ^ 8` on the orthoplex bound. The entries of the projections are numbers
`(a + b √3) / d` with integers `a`, `b`, `d`. The kernel multiplies the matrices exactly.
-/

namespace Orthoplex

open Matrix Finset

/-- The projection number `i` is `(A i + √3 B i) / d`. -/
structure Exact (N n m : ℕ) where
  /-- the common denominator -/
  d : ℕ
  /-- the rational parts -/
  A : ℕ → ℕ → ℕ → ℤ
  /-- the coefficients of `√3` -/
  B : ℕ → ℕ → ℕ → ℤ

namespace Exact

variable {N n m : ℕ} (E : Exact N n m)

/-- The rational part of `d ^ 2` times an entry of a product. -/
def prodA (i j a c : ℕ) : ℤ := sumTo m fun k => E.A i a k * E.A j k c + 3 * (E.B i a k * E.B j k c)

/-- The coefficient of `√3` in `d ^ 2` times an entry of a product. -/
def prodB (i j a c : ℕ) : ℤ := sumTo m fun k => E.A i a k * E.B j k c + E.B i a k * E.A j k c

/-- What the kernel checks. -/
structure Checks : Prop where
  d_pos : 0 < E.d
  m_pos : 0 < m
  symmA : ∀ i < N, ∀ a < m, ∀ c < a, E.A i a c = E.A i c a
  symmB : ∀ i < N, ∀ a < m, ∀ c < a, E.B i a c = E.B i c a
  sqA : ∀ i < N, ∀ a < m, ∀ c < m, E.prodA i i a c = E.d * E.A i a c
  sqB : ∀ i < N, ∀ a < m, ∀ c < m, E.prodB i i a c = E.d * E.B i a c
  trA : ∀ i < N, sumTo m (fun a => E.A i a a) = n * E.d
  trB : ∀ i < N, sumTo m (fun a => E.B i a a) = 0
  pairA : ∀ i < N, ∀ j < i, m * sumTo m (fun a => E.prodA i j a a) ≤ n ^ 2 * E.d ^ 2
  pairB : ∀ i < N, ∀ j < i, sumTo m (fun a => E.prodB i j a a) = 0

/-- The projection. -/
noncomputable def P (i : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun a c => (E.A i a c + √3 * E.B i a c) / E.d

theorem mul_apply' (i j : ℕ) (a c : Fin m) :
    (E.P i * E.P j) a c = ((E.prodA i j a c : ℤ) + √3 * (E.prodB i j a c : ℤ)) / (E.d : ℝ) ^ 2 := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [Matrix.mul_apply, prodA, prodB, ← sum_fin_eq_sumTo, ← sum_fin_eq_sumTo]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [P, P, div_mul_div_comm, ← pow_two]
  congr 1
  linear_combination (E.B i a k * E.B j k c : ℝ) * h3

theorem trace_mul (i j : ℕ) : (E.P i * E.P j).trace =
    ((sumTo m (fun a => E.prodA i j a a) : ℤ) + √3 * (sumTo m (fun a => E.prodB i j a a) : ℤ)) / (E.d : ℝ) ^ 2 := by
  rw [trace, ← sum_fin_eq_sumTo, ← sum_fin_eq_sumTo]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => E.mul_apply' i j a a

variable {E}

theorem Checks.isProj (h : E.Checks) {i : ℕ} (hi : i < N) : IsProj n (E.P i) := by
  have hd : (E.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.d_pos.ne'
  have sym : ∀ (F : ℕ → ℕ → ℕ → ℤ), (∀ i < N, ∀ a < m, ∀ c < a, F i a c = F i c a) → ∀ a c : Fin m, F i c a = F i a c := by
    intro F hF a c
    rcases lt_trichotomy (a : ℕ) c with h' | h' | h'
    · exact hF i hi c c.isLt a h'
    · rw [Fin.ext h']
    · exact (hF i hi a a.isLt c h').symm
  refine ⟨?_, ?_, ?_⟩
  · ext a c
    rw [transpose_apply, P, P, sym E.A h.symmA a c, sym E.B h.symmB a c]
  · ext a c
    rw [mul_apply', h.sqA i hi a a.isLt c c.isLt, h.sqB i hi a a.isLt c c.isLt, P]
    push_cast
    field_simp
  · have : (E.P i).trace = ((sumTo m (fun a => E.A i a a) : ℤ) + √3 * (sumTo m (fun a => E.B i a a) : ℤ)) / (E.d : ℝ) := by
      rw [trace, ← sum_fin_eq_sumTo, ← sum_fin_eq_sumTo]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      rfl
    rw [this, h.trA i hi, h.trB i hi]
    push_cast
    field_simp
    ring

theorem Checks.trace_le (h : E.Checks) {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    (E.P i * E.P j).trace ≤ (n : ℝ) ^ 2 / m := by
  wlog hji : j < i generalizing i j
  · rw [trace_mul_comm]
    exact this hj hi hij.symm (by omega)
  have hd : (0 : ℝ) < E.d := Nat.cast_pos.mpr h.d_pos
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr h.m_pos
  have h1 : ((m * sumTo m (fun a => E.prodA i j a a) : ℤ) : ℝ) ≤ ((n ^ 2 * E.d ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast h.pairA i hi j hji
  rw [trace_mul, h.pairB i hi j hji, div_le_div_iff₀ (by positivity) hm]
  push_cast at h1 ⊢
  linarith

theorem Checks.packing (h : E.Checks) : ∃ P : Fin N → Matrix (Fin m) (Fin m) ℝ, (∀ i, IsProj n (P i)) ∧
    ∀ i j, i ≠ j → (P i * P j).trace ≤ (n : ℝ) ^ 2 / m :=
  ⟨fun i => E.P i, fun i => h.isProj i.isLt, fun i j hij => h.trace_le i.isLt j.isLt fun e => hij (Fin.ext e)⟩

end Exact

/-- The table of all entries of a file, each raised by `shift`. -/
def flatTable (shift : ℕ) (s : String) : Lean.RArray ℕ := table ((lines s).flatten.map fun x : ℤ => (x + (shift : ℤ)).toNat)

/-! ### 17 planes in `ℝ ^ 5` -/

noncomputable def r5A : Lean.RArray ℕ := eval% flatTable 100 (include_str "Exact/R5A.txt")
noncomputable def r5B : Lean.RArray ℕ := eval% flatTable 100 (include_str "Exact/R5B.txt")

noncomputable def exact5 : Exact 17 2 5 where
  d := 100
  A i a c := (r5A.get (25 * i + (5 * a + c)) : ℤ) - 100
  B i a c := (r5B.get (25 * i + (5 * a + c)) : ℤ) - 100

theorem exact5_checks : exact5.Checks := by
  constructor <;> decide +kernel

/-- There are 17 subspaces of dimension 2 in `ℝ ^ 5` with all squared chordal distances at least `6 / 5`. -/
theorem packing_5_2_17 : ∃ P : Fin 17 → Matrix (Fin 5) (Fin 5) ℝ, (∀ i, IsProj 2 (P i)) ∧
    ∀ i j, i ≠ j → 6 / 5 ≤ chordalSq 2 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := exact5_checks.packing
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 16 or more subspaces of dimension 2 in `ℝ ^ 5` two have squared chordal distance at most `6 / 5`. -/
theorem optimal_5_2 {N : ℕ} (hN : 16 ≤ N) (P : Fin N → Matrix (Fin 5) (Fin 5) ℝ) (hP : ∀ i, IsProj 2 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 2 (P i) (P j) ≤ 6 / 5 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

/-! ### 44 planes in `ℝ ^ 8` -/

noncomputable def r8A : Lean.RArray ℕ := eval% flatTable 100 (include_str "Exact/R8A.txt")
noncomputable def r8B : Lean.RArray ℕ := eval% flatTable 100 (include_str "Exact/R8B.txt")

noncomputable def exact8 : Exact 44 2 8 where
  d := 8
  A i a c := (r8A.get (64 * i + (8 * a + c)) : ℤ) - 100
  B i a c := (r8B.get (64 * i + (8 * a + c)) : ℤ) - 100

theorem exact8_checks : exact8.Checks := by
  constructor <;> decide +kernel

/-- There are 44 subspaces of dimension 2 in `ℝ ^ 8` with all squared chordal distances at least `3 / 2`. -/
theorem packing_8_2_44 : ∃ P : Fin 44 → Matrix (Fin 8) (Fin 8) ℝ, (∀ i, IsProj 2 (P i)) ∧
    ∀ i j, i ≠ j → 3 / 2 ≤ chordalSq 2 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := exact8_checks.packing
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 37 or more subspaces of dimension 2 in `ℝ ^ 8` two have squared chordal distance at most `3 / 2`. -/
theorem optimal_8_2 {N : ℕ} (hN : 37 ≤ N) (P : Fin N → Matrix (Fin 8) (Fin 8) ℝ) (hP : ∀ i, IsProj 2 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 2 (P i) (P j) ≤ 3 / 2 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

end Orthoplex
