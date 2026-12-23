import OrthoplexPackings.Newton
import OrthoplexPackings.Linearize
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Real

/-! # A valid certificate gives an exact solution of its equations

The unknown is `y : Fin k → ℝ`, one number for each equation. Subspace `i` is spanned by the rows of `A i + step y i`,
where `A i = X i / D` is the approximate centre and `step y = Jᵀ (S y)`. Since `J Jᵀ S` is nearly the
identity, the map from `y` to the errors of the equations is nearly the identity as well, and the contraction mapping
theorem gives a zero. -/

namespace Orthoplex

open Matrix

variable {N n m k : ℕ}

/-- A sum of `n` terms, each at most `c` in absolute value. -/
theorem abs_sum_le {n : ℕ} {f : Fin n → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ n * c :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans (by simp))

/-- `tr (P Q)` for `P` close to `Aᵀ A` and `Q` close to `Bᵀ B`. -/
theorem trace_near (hn : n ≤ 8) (hm : m ≤ 16) {A B : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ a c, |A a c| ≤ 1)
    (hB : ∀ a c, |B a c| ≤ 1) {P Q : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hP : ∀ c d, |(P - Aᵀ * A) c d| ≤ ε) (hQ : ∀ c d, |(Q - Bᵀ * B) c d| ≤ ε) :
    |(P * Q).trace - ∑ a, ∑ b, ((A * Bᵀ) a b) ^ 2| ≤ 2 ^ 13 * ε := by
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ 16 := by exact_mod_cast hm
  have gram_le : ∀ {C : Matrix (Fin n) (Fin m) ℝ}, (∀ a c, |C a c| ≤ 1) → ∀ c d, |(Cᵀ * C) c d| ≤ 8 := by
    intro C hC c d
    refine (abs_sum_le (c := 1) fun a => ?_).trans (by linarith)
    rw [abs_mul]
    exact (mul_le_mul (hC a c) (hC a d) (abs_nonneg _) zero_le_one).trans (mul_one _).le
  have e1 : ∑ a, ∑ b, ((A * Bᵀ) a b) ^ 2 = (Aᵀ * A * (Bᵀ * B)).trace := by
    have : (Aᵀ * A * (Bᵀ * B)).trace = (A * Bᵀ * (A * Bᵀ)ᵀ).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [this]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := A * Bᵀ), Matrix.transpose_apply (A * Bᵀ), pow_two]
  have e2 : (P * Q).trace - (Aᵀ * A * (Bᵀ * B)).trace
      = ∑ c, ∑ d, ((P - Aᵀ * A) c d * Q d c + (Aᵀ * A) c d * (Q - Bᵀ * B) d c) := by
    rw [← Matrix.trace_sub]
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply (M := P),
      Matrix.mul_apply (M := Aᵀ * A), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [e1, e2]
  have hQ9 : ∀ c d, |Q c d| ≤ 9 := fun c d => by
    have := abs_add_le ((Q - Bᵀ * B) c d) ((Bᵀ * B) c d)
    have h2 := hQ c d
    have h3 := gram_le hB c d
    simp only [Matrix.sub_apply, sub_add_cancel] at this h2
    linarith
  have key : ∀ c d, |(P - Aᵀ * A) c d * Q d c + (Aᵀ * A) c d * (Q - Bᵀ * B) d c| ≤ 17 * ε := fun c d => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul (hP c d) (hQ9 d c) (abs_nonneg _) h0
    have h3 := mul_le_mul (gram_le hA c d) (hQ d c) (abs_nonneg _) (by norm_num)
    linarith
  refine (abs_sum_le fun c => abs_sum_le fun d => key c d).trans ?_
  have h4 : (m : ℝ) * (m * (17 * ε)) ≤ 16 * (16 * (17 * ε)) := by gcongr
  linarith

namespace Cert

variable (C : Cert N n m k)

/-- The approximate centre. -/
noncomputable def A (i : Fin N) : Matrix (Fin n) (Fin m) ℝ := fun a c => (C.X i a c : ℝ) / C.D

/-- The displacement `Jᵀ (S y)` of the centre, with the rounded Jacobian `J = G / 2 ^ b`. -/
noncomputable def step (y : Fin k → ℝ) (i : Fin N) : Matrix (Fin n) (Fin m) ℝ :=
  fun a c => ∑ e, (∑ l, (C.S e l : ℝ) / 2 ^ C.s * y l) * ((C.G e i a c : ℝ) / 2 ^ C.b)

theorem step_sub (y y' : Fin k → ℝ) (i : Fin N) : C.step y i - C.step y' i = C.step (y - y') i := by
  ext a c
  simp only [step, Matrix.sub_apply, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem step_zero (i : Fin N) : C.step 0 i = 0 := by
  ext a c
  simp [step]

/-- `J (Jᵀ (S w)) = (K S) w`. -/
theorem jac_step (w : Fin k → ℝ) (e : Fin k) :
    ∑ a, ∑ c, (C.gl e a c : ℝ) / 2 ^ C.b * C.step w (C.fst e) a c
      + ∑ a, ∑ c, (C.gr e a c : ℝ) / 2 ^ C.b * C.step w (C.snd e) a c
      = ∑ l, ((C.K * C.S) e l : ℝ) / 2 ^ (2 * C.b + C.s) * w l := by
  have h1 : ∑ a, ∑ c, (C.gl e a c : ℝ) / 2 ^ C.b * C.step w (C.fst e) a c
      + ∑ a, ∑ c, (C.gr e a c : ℝ) / 2 ^ C.b * C.step w (C.snd e) a c
      = ∑ i, ∑ a, ∑ c, (C.G e i a c : ℝ) / 2 ^ C.b * C.step w i a c := by
    have : ∀ i, ∑ a, ∑ c, (C.G e i a c : ℝ) / 2 ^ C.b * C.step w i a c
        = (if C.fst e = i then ∑ a, ∑ c, (C.gl e a c : ℝ) / 2 ^ C.b * C.step w i a c else 0)
          + (if C.snd e = i then ∑ a, ∑ c, (C.gr e a c : ℝ) / 2 ^ C.b * C.step w i a c else 0) := by
      intro i
      by_cases h : C.fst e = i <;> by_cases h' : C.snd e = i <;>
        simp [G, h, h', add_div, add_mul, Finset.sum_add_distrib]
    simp [this, Finset.sum_add_distrib]
  have h2 : ∀ z : Fin k → ℝ,
      ∑ i, ∑ a, ∑ c, (C.G e i a c : ℝ) / 2 ^ C.b * (∑ e', z e' * ((C.G e' i a c : ℝ) / 2 ^ C.b))
      = ∑ e', (C.K e e' : ℝ) / 2 ^ (2 * C.b) * z e' := by
    intro z
    simp only [K, Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [mul_comm 2 C.b, pow_mul]
    ring
  refine h1.trans ((h2 fun e' => ∑ l, (C.S e' l : ℝ) / 2 ^ C.s * w l).trans ?_)
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [pow_add]
  field_simp

variable {C}

theorem A_le (hC : C.Valid) (i : Fin N) (a : Fin n) (c : Fin m) : |C.A i a c| ≤ 1 := by
  have hD : (0 : ℝ) < C.D := by exact_mod_cast hC.D_pos
  rw [A, abs_div, abs_of_pos hD, div_le_one hD]
  exact_mod_cast hC.entry i a c

theorem A_gram (hC : C.Valid) (i : Fin N) (a b : Fin n) :
    |(C.A i * (C.A i)ᵀ - 1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 2⁻¹ ^ 200 := by
  have hD : (0 : ℝ) < C.D := by exact_mod_cast hC.D_pos
  have h : |((C.X i * (C.X i)ᵀ - ((C.D : ℤ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ)) a b : ℝ)| * 2 ^ 200
      ≤ (C.D : ℝ) ^ 2 := by
    exact_mod_cast hC.gram i a b
  have e : (C.A i * (C.A i)ᵀ - 1 : Matrix (Fin n) (Fin n) ℝ) a b
      = ((C.X i * (C.X i)ᵀ - ((C.D : ℤ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ)) a b : ℝ) / (C.D : ℝ) ^ 2 := by
    simp only [A, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
    push_cast
    rw [sub_div, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun c _ => by field_simp
    · split_ifs <;> simp [hD.ne']
  rw [e, abs_div, abs_of_pos (pow_pos hD 2), div_le_iff₀ (pow_pos hD 2), inv_pow, inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  exact h

/-- `tr4 / D ^ 4` is the trace for the centre. -/
theorem tr4_eq (i j : Fin N) :
    ∑ a, ∑ b, ((C.A i * (C.A j)ᵀ) a b) ^ 2 = (C.tr4 i j : ℝ) / (C.D : ℝ) ^ 4 := by
  simp only [tr4, Int.cast_sum, Int.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : (C.A i * (C.A j)ᵀ) a b = ((C.X i * (C.X j)ᵀ) a b : ℝ) / (C.D : ℝ) ^ 2 := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this]
  ring

theorem grad_eq (hC : C.Valid) (i j : Fin N) (a : Fin n) (c : Fin m) :
    grad (C.A i) (C.A j) a c = (C.grad5 i j a c : ℝ) / (C.D : ℝ) ^ 5 := by
  have hD : (C.D : ℝ) ≠ 0 := by exact_mod_cast hC.D_pos.ne'
  have hA : ∀ i, C.A i = (C.D : ℝ)⁻¹ • (C.X i).map (Int.cast : ℤ → ℝ) := fun i => by
    ext a c; simp [A, div_eq_inv_mul]
  have h5 : (C.grad5 i j a c : ℝ) = ((2 : ℝ) • ((C.X i).map (Int.cast : ℤ → ℝ) *
      ((C.X j).map (Int.cast : ℤ → ℝ))ᵀ * (C.X j).map (Int.cast : ℤ → ℝ) *
      (((C.D : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)
        - ((C.X i).map (Int.cast : ℤ → ℝ))ᵀ * (C.X i).map (Int.cast : ℤ → ℝ)))) a c := by
    simp only [grad5, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul]
    push_cast
    rfl
  rw [h5, eq_div_iff (pow_ne_zero 5 hD), grad, hA i, hA j]
  generalize (C.X i).map (Int.cast : ℤ → ℝ) = U
  generalize (C.X j).map (Int.cast : ℤ → ℝ) = V
  have h6 : (1 : Matrix (Fin m) (Fin m) ℝ) - ((C.D : ℝ)⁻¹ • U)ᵀ * ((C.D : ℝ)⁻¹ • U)
      = ((C.D : ℝ) ^ 2)⁻¹ • (((C.D : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) - Uᵀ * U) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hD), one_smul, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pow_two, mul_inv]
  rw [h6]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  field_simp

theorem step_le (hC : C.Valid) (y : Fin k → ℝ) (i : Fin N) (a : Fin n) (c : Fin m) :
    |C.step y i a c| ≤ k * k * C.smax / 2 ^ C.s * ‖y‖ := by
  have hG : ∀ e, |(C.G e i a c : ℝ) / 2 ^ C.b| ≤ 1 := fun e => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ C.b), div_le_one (by positivity)]
    have : |C.G e i a c| ≤ 2 ^ C.b := by
      by_cases h : C.fst e = i
      · have h' : C.snd e ≠ i := fun h' => hC.ne e (h.trans h'.symm)
        simpa [G, h, h'] using hC.gl_le e a c
      · by_cases h' : C.snd e = i
        · simpa [G, h, h'] using hC.gr_le e a c
        · simp [G, h, h']
    exact_mod_cast this
  have hz : ∀ e, |∑ l, (C.S e l : ℝ) / 2 ^ C.s * y l| ≤ k * (C.smax / 2 ^ C.s * ‖y‖) := fun e => by
    refine abs_sum_le fun l => ?_
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ C.s)]
    have h1 : |(C.S e l : ℝ)| ≤ C.smax := by exact_mod_cast hC.S_le e l
    have h2 : |y l| ≤ ‖y‖ := norm_le_pi_norm y l
    gcongr
  have := abs_sum_le (f := fun e => (∑ l, (C.S e l : ℝ) / 2 ^ C.s * y l) * ((C.G e i a c : ℝ) / 2 ^ C.b))
    (c := k * (C.smax / 2 ^ C.s * ‖y‖)) fun e => by
      rw [abs_mul]
      exact (mul_le_mul (hz e) (hG e) (abs_nonneg _) (by positivity)).trans (mul_one _).le
  refine this.trans (le_of_eq ?_)
  ring

theorem step_le' (hC : C.Valid) (y : Fin k → ℝ) (i : Fin N) (a : Fin n) (c : Fin m) :
    |C.step y i a c| ≤ 2 ^ 27 * ‖y‖ := by
  refine (step_le hC y i a c).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_le_iff₀ (by positivity), ← pow_add]
  exact_mod_cast hC.small_step

/-- Replacing the derivative at the centre by the rounded Jacobian costs little. -/
theorem round_le (hC : C.Valid) (w : Fin k → ℝ) {g : Matrix (Fin n) (Fin m) ℤ} {i j : Fin N}
    (hg : ∀ a c, |g a c * (C.D : ℤ) ^ 5 - 2 ^ C.b * C.grad5 i j a c| ≤ (C.D : ℤ) ^ 5) :
    |∑ a, ∑ c, grad (C.A i) (C.A j) a c * C.step w i a c - ∑ a, ∑ c, (g a c : ℝ) / 2 ^ C.b * C.step w i a c|
      ≤ ‖w‖ / 16 := by
  have hD : (0 : ℝ) < (C.D : ℝ) ^ 5 := pow_pos (by exact_mod_cast hC.D_pos) 5
  have hb : (0 : ℝ) < 2 ^ C.b := by positivity
  have h1 : ∀ a c, |grad (C.A i) (C.A j) a c - (g a c : ℝ) / 2 ^ C.b| ≤ 1 / 2 ^ C.b := fun a c => by
    have h : |(g a c : ℝ) * (C.D : ℝ) ^ 5 - 2 ^ C.b * C.grad5 i j a c| ≤ (C.D : ℝ) ^ 5 := by exact_mod_cast hg a c
    rw [grad_eq hC, abs_sub_comm, div_sub_div _ _ hb.ne' hD.ne', abs_div, abs_of_pos (mul_pos hb hD),
      div_le_div_iff₀ (mul_pos hb hD) hb]
    nlinarith
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  refine (abs_sum_le (c := m * (1 / 2 ^ C.b * (k * k * C.smax / 2 ^ C.s * ‖w‖)))
    fun a => abs_sum_le fun c => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (h1 a c) (step_le hC w i a c) (abs_nonneg _) (by positivity)
  · have h : (16 : ℝ) * n * m * k * k * C.smax ≤ 2 ^ (C.b + C.s) := by exact_mod_cast hC.small_round
    have e : (n : ℝ) * (m * (1 / 2 ^ C.b * (k * k * C.smax / 2 ^ C.s * ‖w‖)))
        = (16 * n * m * k * k * C.smax / 2 ^ (C.b + C.s)) * (‖w‖ / 16) := by
      rw [pow_add]; field_simp
    rw [e]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 h)

/-- `K S` is nearly the identity. -/
theorem inv_le (hC : C.Valid) (w : Fin k → ℝ) (e : Fin k) :
    |∑ l, ((C.K * C.S) e l : ℝ) / 2 ^ (2 * C.b + C.s) * w l - w e| ≤ ‖w‖ / 4 := by
  have hp : (0 : ℝ) < 2 ^ (2 * C.b + C.s) := by positivity
  have e1 : ∑ l, ((C.K * C.S) e l : ℝ) / 2 ^ (2 * C.b + C.s) * w l - w e
      = ∑ l, (((C.K * C.S) e l : ℝ) - if e = l then 2 ^ (2 * C.b + C.s) else 0) / 2 ^ (2 * C.b + C.s) * w l := by
    have : w e = ∑ l, (if e = l then (2 : ℝ) ^ (2 * C.b + C.s) else 0) / 2 ^ (2 * C.b + C.s) * w l := by
      simp [ite_div, ite_mul, hp.ne']
    conv_lhs => rw [this]
    simp only [← Finset.sum_sub_distrib, ← sub_mul, ← sub_div]
  rw [e1]
  refine (abs_sum_le (c := C.rmax / 2 ^ (2 * C.b + C.s) * ‖w‖) fun l => ?_).trans ?_
  · have h : |((C.K * C.S) e l : ℝ) - if e = l then 2 ^ (2 * C.b + C.s) else 0| ≤ C.rmax := by
      exact_mod_cast hC.inv e l
    have h2 : |w l| ≤ ‖w‖ := norm_le_pi_norm w l
    rw [abs_mul, abs_div, abs_of_pos hp]
    gcongr
  · have h : (4 : ℝ) * k * C.rmax ≤ 2 ^ (2 * C.b + C.s) := by exact_mod_cast hC.small_inv
    have e2 : (k : ℝ) * (C.rmax / 2 ^ (2 * C.b + C.s) * ‖w‖)
        = (4 * k * C.rmax / 2 ^ (2 * C.b + C.s)) * (‖w‖ / 4) := by ring
    rw [e2]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hp).2 h)

/-- The traces at a point near the centre are nearly those of the centre. -/
theorem trace_step (hC : C.Valid) {y : Fin k → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2⁻¹ ^ 60)
    (hy : ∀ i a c, |C.step y i a c| ≤ r) (i j : Fin N) :
    |(proj (C.A i + C.step y i) * proj (C.A j + C.step y j)).trace - (C.tr4 i j : ℝ) / (C.D : ℝ) ^ 4|
      ≤ 2 ^ 13 * (2 ^ 40 * (2⁻¹ ^ 200 + r)) := by
  have near := fun i => proj_near hC.n_le hC.m_le (A_le hC i) (by positivity) hr0 (by norm_num) hr (A_gram hC i) (hy i)
  rw [← tr4_eq]
  refine trace_near hC.n_le hC.m_le (A_le hC i) (A_le hC j) (by positivity) ?_ (near i) (near j)
  norm_num at hr ⊢
  linarith

end Cert

open Cert in
theorem exists_exact {N n m k : ℕ} (C : Cert N n m k) (hC : C.Valid) :
    ∃ P : Fin N → Matrix (Fin m) (Fin m) ℝ, (∀ i, IsProj n (P i)) ∧
      (∀ e, (P (C.fst e) * P (C.snd e)).trace = (n : ℝ) ^ 2 / m) ∧
      ∀ i j, |(P i * P j).trace - (C.tr4 i j : ℝ) / (C.D : ℝ) ^ 4| ≤ 2⁻¹ ^ 20 := by
  have hstep : ∀ y : Fin k → ℝ, ‖y‖ ≤ 2⁻¹ ^ 120 → ∀ i a c, |C.step y i a c| ≤ 2⁻¹ ^ 93 := fun y hy i a c => by
    refine (step_le' hC y i a c).trans ?_
    calc (2 : ℝ) ^ 27 * ‖y‖ ≤ 2 ^ 27 * 2⁻¹ ^ 120 := by gcongr
      _ = 2⁻¹ ^ 93 := by norm_num
  -- the errors of the equations
  let Φ : (Fin k → ℝ) → Fin k → ℝ := fun y e =>
    (proj (C.A (C.fst e) + C.step y (C.fst e)) * proj (C.A (C.snd e) + C.step y (C.snd e))).trace - (n : ℝ) ^ 2 / m
  obtain ⟨y, hy, hy0⟩ : ∃ y, ‖y‖ ≤ (2⁻¹ : ℝ) ^ 120 ∧ Φ y = 0 := by
    refine exists_zero Φ (q := 1 / 2) (by positivity) (by norm_num) (by norm_num) (fun y y' hy hy' => ?_) ?_
    · -- `Φ y - Φ y'` is `y - y'` up to the errors of linearization, of rounding and of the approximate inverse
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => ?_
      have h1 := trace_linearization hC.n_le hC.m_le (A_le hC (C.fst e)) (A_le hC (C.snd e)) (by positivity)
        (by positivity) (by positivity) (by norm_num) (by norm_num) (A_gram hC (C.fst e)) (A_gram hC (C.snd e))
        (hstep y hy (C.fst e)) (hstep y' hy' (C.fst e)) (hstep y hy (C.snd e)) (hstep y' hy' (C.snd e))
        (d := 2 ^ 27 * ‖y - y'‖) (by rw [step_sub]; exact step_le' hC _ _) (by rw [step_sub]; exact step_le' hC _ _)
      rw [step_sub, step_sub] at h1
      have h2 := round_le hC (y - y') (hC.gradl e)
      have h3 := round_le hC (y - y') (hC.gradr e)
      have h4 := inv_le hC (y - y') e
      rw [← jac_step] at h4
      have h5 : (2 : ℝ) ^ 40 * (2⁻¹ ^ 200 + 2⁻¹ ^ 93) * (2 ^ 27 * ‖y - y'‖) ≤ ‖y - y'‖ / 8 := by
        rw [← mul_assoc, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
      rw [Real.norm_eq_abs]
      simp only [Φ, Pi.sub_apply] at h4 ⊢
      rw [abs_le] at *
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, norm_nonneg (y - y')]
    · -- `Φ 0` is tiny because the centre nearly solves the equations
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => ?_
      have h1 := trace_step hC (y := 0) le_rfl (by positivity) (fun i a c => by simp [step_zero]) (C.fst e) (C.snd e)
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast hC.m_pos
      have hD : (0 : ℝ) < (C.D : ℝ) ^ 4 := pow_pos (by exact_mod_cast hC.D_pos) 4
      have h2 : |(m : ℝ) * C.tr4 (C.fst e) (C.snd e) - (n : ℝ) ^ 2 * (C.D : ℝ) ^ 4| * 2 ^ 200 ≤ (C.D : ℝ) ^ 4 := by
        exact_mod_cast hC.resid e
      have h3 : |(C.tr4 (C.fst e) (C.snd e) : ℝ) / (C.D : ℝ) ^ 4 - (n : ℝ) ^ 2 / m| ≤ 2⁻¹ ^ 200 := by
        rw [div_sub_div _ _ hD.ne' (by positivity), abs_div, abs_of_pos (by positivity : (0 : ℝ) < (C.D : ℝ) ^ 4 * m),
          div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc _ ≤ (C.D : ℝ) ^ 4 := by convert h2 using 3; ring
          _ ≤ _ := le_mul_of_one_le_right hD.le hm
      rw [Real.norm_eq_abs]
      refine (abs_sub_le _ _ _).trans ((add_le_add h1 h3).trans ?_)
      norm_num
  refine ⟨fun i => proj (C.A i + C.step y i), fun i => ?_, fun e => sub_eq_zero.1 (congrFun hy0 e), fun i j => ?_⟩
  · exact proj_isProj hC.n_le hC.m_le (A_le hC i) (by norm_num) (by norm_num) (A_gram hC i) (hstep y hy i)
  · refine (trace_step hC (by positivity) (by norm_num) (hstep y hy) i j).trans ?_
    norm_num

end Orthoplex
