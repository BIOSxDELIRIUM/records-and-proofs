import Mathlib.LinearAlgebra.Matrix.Gershgorin
import OrthoplexPackings.Defs

/-! # Projections near a frame with nearly orthonormal rows, and the first-order behaviour of `tr (P Q)`

All constants are deliberately crude: the certificates leave a factor of more than `2 ^ 30` to spare.

The bookkeeping is done by one predicate, `Ap t a b s M N`: the entries of `N` are at most `a * s`, and `M` differs from
`N` by at most `b * t * s`. Here `t` is the small parameter `μ + r`, and `s` is `1`, or `d` for terms linear in the
increment. Approximations can be added, transposed and multiplied. -/

namespace Orthoplex

open Matrix

variable {n m : ℕ}

/-- `M` is close to `N`: `|N| ≤ a s` and `|M - N| ≤ b t s` in every entry. -/
structure Ap {p q : ℕ} (t a b s : ℝ) (M N : Matrix (Fin p) (Fin q) ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  s0 : 0 ≤ s
  le : ∀ i j, |N i j| ≤ a * s
  near : ∀ i j, |M i j - N i j| ≤ b * t * s

/-- Entries of a product. -/
theorem abs_mul_apply_le {p q l : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} {N : Matrix (Fin q) (Fin l) ℝ} {x y Q : ℝ}
    (hq : (q : ℝ) ≤ Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : ∀ i j, |M i j| ≤ x) (hN : ∀ i j, |N i j| ≤ y) (i : Fin p)
    (j : Fin l) : |(M * N) i j| ≤ Q * (x * y) := by
  rw [Matrix.mul_apply]
  calc |∑ k, M i k * N k j| ≤ ∑ k, |M i k * N k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin q, x * y := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hM i k) (hN k j) (abs_nonneg _) hx
    _ = q * (x * y) := by simp
    _ ≤ Q * (x * y) := mul_le_mul_of_nonneg_right hq (mul_nonneg hx hy)

namespace Ap

variable {p q l : ℕ} {t a b s a' b' s' : ℝ}

theorem transpose {M N : Matrix (Fin p) (Fin q) ℝ} (h : Ap t a b s M N) : Ap t a b s Mᵀ Nᵀ :=
  ⟨h.a0, h.b0, h.s0, fun i j => h.le j i, fun i j => h.near j i⟩

theorem add {M N M' N' : Matrix (Fin p) (Fin q) ℝ} (h : Ap t a b s M N) (h' : Ap t a' b' s M' N') :
    Ap t (a + a') (b + b') s (M + M') (N + N') := by
  refine ⟨add_nonneg h.a0 h'.a0, add_nonneg h.b0 h'.b0, h.s0, fun i j => ?_, fun i j => ?_⟩
  · have := abs_add_le (N i j) (N' i j)
    rw [Matrix.add_apply]; linarith [h.le i j, h'.le i j]
  · have := abs_add_le (M i j - N i j) (M' i j - N' i j)
    rw [Matrix.add_apply, Matrix.add_apply, add_sub_add_comm]; linarith [h.near i j, h'.near i j]

theorem neg {M N : Matrix (Fin p) (Fin q) ℝ} (h : Ap t a b s M N) : Ap t a b s (-M) (-N) := by
  refine ⟨h.a0, h.b0, h.s0, fun i j => ?_, fun i j => ?_⟩
  · rw [Matrix.neg_apply, abs_neg]; exact h.le i j
  · rw [Matrix.neg_apply, Matrix.neg_apply, ← neg_sub', abs_neg]; exact h.near i j

/-- `M M' - N N' = (M - N) (M' - N') + (M - N) N' + N (M' - N')`. -/
theorem mul {M N : Matrix (Fin p) (Fin q) ℝ} {M' N' : Matrix (Fin q) (Fin l) ℝ} (h : Ap t a b s M N)
    (h' : Ap t a' b' s' M' N') (ht0 : 0 ≤ t) (ht : t ≤ 2⁻¹ ^ 50) {Q a'' b'' : ℝ} (hq : (q : ℝ) ≤ Q)
    (ha : Q * (a * a') ≤ a'') (hb : Q * (b * b' * 2⁻¹ ^ 50 + b * a' + a * b') ≤ b'') :
    Ap t a'' b'' (s * s') (M * M') (N * N') := by
  obtain ⟨a0, b0, s0, le, near⟩ := h
  obtain ⟨a0', b0', s0', le', near'⟩ := h'
  have hQ : 0 ≤ Q := (Nat.cast_nonneg q).trans hq
  have hs := mul_nonneg s0 s0'
  refine ⟨le_trans (by positivity) ha, le_trans (by positivity) hb, hs, fun i j => ?_, fun i j => ?_⟩
  · refine (abs_mul_apply_le hq (by positivity) (by positivity) le le' i j).trans ?_
    calc Q * (a * s * (a' * s')) = Q * (a * a') * (s * s') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha hs
  · have e₀ : M * M' - N * N' = (M - N) * (M' - N') + (M - N) * N' + N * (M' - N') := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    have e : (M * M') i j - (N * N') i j
        = ((M - N) * (M' - N')) i j + ((M - N) * N') i j + (N * (M' - N')) i j := by
      rw [← Matrix.sub_apply, e₀, Matrix.add_apply, Matrix.add_apply]
    have h1 := abs_mul_apply_le (M := M - N) (N := M' - N') hq (by positivity) (by positivity) near near' i j
    have h2 := abs_mul_apply_le (M := M - N) (N := N') hq (by positivity) (by positivity) near le' i j
    have h3 := abs_mul_apply_le (M := N) (N := M' - N') hq (by positivity) (by positivity) le near' i j
    have h4 := abs_add_three (((M - N) * (M' - N')) i j) (((M - N) * N') i j) ((N * (M' - N')) i j)
    have h5 : Q * (b * t * s * (b' * t * s')) ≤ Q * (b * b' * 2⁻¹ ^ 50) * t * (s * s') := by
      calc _ = Q * (b * b') * t * (s * s') * t := by ring
        _ ≤ Q * (b * b') * t * (s * s') * 2⁻¹ ^ 50 := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_right hb (mul_nonneg ht0 hs)
    rw [e]
    calc _ ≤ _ := h4
      _ ≤ _ := add_le_add_three h1 h2 h3
      _ ≤ Q * (b * b' * 2⁻¹ ^ 50 + b * a' + a * b') * (t * (s * s')) := by linarith
      _ ≤ _ := h6.trans_eq (by ring)

theorem mono {M N : Matrix (Fin p) (Fin q) ℝ} (h : Ap t a b s M N) (ht0 : 0 ≤ t) (ha : a ≤ a') (hb : b ≤ b') :
    Ap t a' b' s M N :=
  ⟨h.a0.trans ha, h.b0.trans hb, h.s0, fun i j => (h.le i j).trans (mul_le_mul_of_nonneg_right ha h.s0), fun i j =>
    (h.near i j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb ht0) h.s0)⟩

/-- The trace of a square matrix of size at most `16`. -/
theorem trace_near {M N : Matrix (Fin m) (Fin m) ℝ} (h : Ap t a b s M N) (ht0 : 0 ≤ t) (hm : m ≤ 16) :
    |M.trace - N.trace| ≤ 16 * (b * t * s) := by
  have h0 : 0 ≤ b * t * s := mul_nonneg (mul_nonneg h.b0 ht0) h.s0
  rw [trace, trace, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, |M i i - N i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, b * t * s := Finset.sum_le_sum fun i _ => h.near i i
    _ = m * (b * t * s) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0

/-- A matrix close to `1` is invertible, and its inverse is close to `1`. -/
theorem inv (hn : n ≤ 8) {M : Matrix (Fin n) (Fin n) ℝ} (h : Ap t 1 34 1 M 1) (ht0 : 0 ≤ t) (ht : t ≤ 2⁻¹ ^ 50) :
    M.det ≠ 0 ∧ Ap t 1 300 1 M⁻¹ 1 := by
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have ht' : t ≤ 1 / 10000 := ht.trans (by norm_num)
  have hdet : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    have h1 : ∑ j ∈ Finset.univ.erase k, ‖M k j‖ ≤ 8 * (34 * t) := by
      calc _ ≤ ∑ _j ∈ Finset.univ.erase k, 34 * t := Finset.sum_le_sum fun j hj => by
            simpa [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm] using h.near k j
        _ ≤ ∑ _j : Fin n, 34 * t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
        _ = n * (34 * t) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hn' (by positivity)
    have h2 := h.near k k
    rw [Matrix.one_apply_eq, abs_le] at h2
    rw [Real.norm_eq_abs (M k k)]
    linarith [le_abs_self (M k k)]
  refine ⟨hdet, h.a0, by norm_num, h.s0, h.le, fun i j => ?_⟩
  -- `M⁻¹ - 1 = (1 - M) M⁻¹`, applied at the largest entry of `M⁻¹`
  have e : M⁻¹ - 1 = (1 - M) * M⁻¹ := by rw [Matrix.sub_mul, mul_nonsing_inv _ hdet.isUnit, Matrix.one_mul]
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨⟨i₀, j₀⟩, hK⟩ := Finite.exists_max fun x : Fin n × Fin n => |M⁻¹ x.1 x.2|
  set K := |M⁻¹ i₀ j₀| with hKdef
  have hK0 : 0 ≤ K := abs_nonneg _
  have key : ∀ i j, |M⁻¹ i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 8 * (34 * t * K) := fun i j => by
    rw [← Matrix.sub_apply, e]
    refine abs_mul_apply_le hn' (by positivity) hK0 (fun i j => ?_) (fun i j => hK (i, j)) i j
    rw [Matrix.sub_apply, abs_sub_comm]; simpa using h.near i j
  have h1 := key i₀ j₀
  have h2 := h.le i₀ j₀
  have h3 := abs_sub_abs_le_abs_sub (M⁻¹ i₀ j₀) ((1 : Matrix (Fin n) (Fin n) ℝ) i₀ j₀)
  have h4 : t * K ≤ 1 / 10000 * K := mul_le_mul_of_nonneg_right ht' hK0
  have h5 : K ≤ 300 / 272 := by linarith
  have h6 : t * K ≤ t * (300 / 272) := mul_le_mul_of_nonneg_left h5 ht0
  linarith [key i j]

end Ap

/-! ### One frame -/

section frame

variable {A u : Matrix (Fin n) (Fin m) ℝ} {μ r t : ℝ}

/-- The hypotheses on `A` and `u`, in the language of `Ap`. -/
theorem ap_frame (hA : ∀ a c, |A a c| ≤ 1) (hrt : r ≤ t) (hu : ∀ a c, |u a c| ≤ r) : Ap t 1 1 1 (A + u) A :=
  ⟨by norm_num, by norm_num, by norm_num, by simpa using hA, fun a c => by simpa using (hu a c).trans hrt⟩

/-- The Gram matrix `Y Yᵀ` is close to `1`. -/
theorem ap_gram (hm : m ≤ 16) (hA : ∀ a c, |A a c| ≤ 1) (hrt : r ≤ t) (hμt : μ ≤ t) (ht0 : 0 ≤ t) (ht : t ≤ 2⁻¹ ^ 50)
    (hAA : ∀ a b, |(A * Aᵀ - 1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ μ) (hu : ∀ a c, |u a c| ≤ r) :
    Ap t 1 34 1 ((A + u) * (A + u)ᵀ) 1 := by
  have h := ap_frame hA hrt hu
  have h1 := h.mul h.transpose ht0 ht (Q := 16) (a'' := 16) (b'' := 33) (by exact_mod_cast hm)
    (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, fun a b => ?_, fun a b => ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · have h2 := h1.near a b
    have h3 := hAA a b
    have h4 := abs_sub_le (((A + u) * (A + u)ᵀ) a b) ((A * Aᵀ) a b) ((1 : Matrix (Fin n) (Fin n) ℝ) a b)
    rw [Matrix.sub_apply] at h3
    linarith

theorem isProj_of_det {Y : Matrix (Fin n) (Fin m) ℝ} (h : (Y * Yᵀ).det ≠ 0) : IsProj n (proj Y) := by
  have hu := h.isUnit
  refine ⟨?_, ?_, ?_⟩
  · simp only [proj, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
  · calc proj Y * proj Y = Yᵀ * ((Y * Yᵀ)⁻¹ * (Y * Yᵀ)) * (Y * Yᵀ)⁻¹ * Y := by simp only [proj, Matrix.mul_assoc]
      _ = proj Y := by rw [nonsing_inv_mul _ hu, Matrix.mul_one, proj]
  · rw [proj, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hu, trace_one, Fintype.card_fin]

/-- `Yᵀ (Y Yᵀ)⁻¹` is close to `Aᵀ`. -/
theorem ap_half (hn : n ≤ 8) {Y A : Matrix (Fin n) (Fin m) ℝ} (hY : Ap t 1 1 1 Y A) (hW : Ap t 1 34 1 (Y * Yᵀ) 1)
    (ht0 : 0 ≤ t) (ht : t ≤ 2⁻¹ ^ 50) : Ap t 1 2409 1 (Yᵀ * (Y * Yᵀ)⁻¹) Aᵀ := by
  have h := hY.transpose.mul (hW.inv hn ht0 ht).2 ht0 ht (Q := 8) (a'' := 8) (b'' := 2409) (by exact_mod_cast hn)
    (by norm_num) (by norm_num)
  rw [Matrix.mul_one, _root_.one_mul] at h
  exact ⟨by norm_num, h.b0, h.s0, hY.transpose.le, h.near⟩

theorem ap_proj (hn : n ≤ 8) {Y A : Matrix (Fin n) (Fin m) ℝ} (hY : Ap t 1 1 1 Y A) (hW : Ap t 1 34 1 (Y * Yᵀ) 1)
    (ht0 : 0 ≤ t) (ht : t ≤ 2⁻¹ ^ 50) : Ap t 8 19281 1 (proj Y) (Aᵀ * A) := by
  have h := (ap_half hn hY hW ht0 ht).mul hY ht0 ht (Q := 8) (a'' := 8) (b'' := 19281) (by exact_mod_cast hn)
    (by norm_num) (by norm_num)
  rwa [_root_.one_mul] at h

end frame

theorem proj_isProj (hn : n ≤ 8) (hm : m ≤ 16) {A u : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ a c, |A a c| ≤ 1) {μ r : ℝ}
    (hμ : μ ≤ 2⁻¹ ^ 60) (hr : r ≤ 2⁻¹ ^ 60)
    (hAA : ∀ a b, |(A * Aᵀ - 1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ μ) (hu : ∀ a c, |u a c| ≤ r) :
    IsProj n (proj (A + u)) :=
  isProj_of_det ((ap_gram (t := 2⁻¹ ^ 60) hm hA hr hμ (by norm_num) (by norm_num) hAA hu).inv hn (by norm_num)
    (by norm_num)).1

theorem proj_near (hn : n ≤ 8) (hm : m ≤ 16) {A u : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ a c, |A a c| ≤ 1) {μ r : ℝ}
    (hμ0 : 0 ≤ μ) (hr0 : 0 ≤ r) (hμ : μ ≤ 2⁻¹ ^ 60) (hr : r ≤ 2⁻¹ ^ 60)
    (hAA : ∀ a b, |(A * Aᵀ - 1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ μ)
    (hu : ∀ a c, |u a c| ≤ r) : ∀ c d, |(proj (A + u) - Aᵀ * A) c d| ≤ 2 ^ 40 * (μ + r) := fun c d => by
  have ht0 : 0 ≤ μ + r := add_nonneg hμ0 hr0
  have ht : μ + r ≤ 2⁻¹ ^ 50 := (add_le_add hμ hr).trans (by norm_num)
  have h := (ap_proj hn (ap_frame hA (by linarith) hu) (ap_gram hm hA (by linarith) (by linarith) ht0 ht hAA hu)
    ht0 ht).near c d
  rw [Matrix.sub_apply]
  linarith

/-! ### Two frames -/

/-- The derivative of `proj` at a matrix `A` with orthonormal rows, in the direction `δ`. -/
def dproj (A δ : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  δᵀ * A + -(Aᵀ * (δ * Aᵀ + A * δᵀ) * A) + Aᵀ * δ

/-- `P - P' = δᵀ W Y - Y'ᵀ W' (δ Yᵀ + Y' δᵀ) W Y + Y'ᵀ W' δ` with `W = (Y Yᵀ)⁻¹`, `W' = (Y' Y'ᵀ)⁻¹`, `δ = Y - Y'`. -/
theorem proj_sub_proj {Y Y' : Matrix (Fin n) (Fin m) ℝ} (h : (Y * Yᵀ).det ≠ 0) (h' : (Y' * Y'ᵀ).det ≠ 0) :
    proj Y - proj Y' = (Y - Y')ᵀ * (Yᵀ * (Y * Yᵀ)⁻¹)ᵀ
      + -((Y'ᵀ * (Y' * Y'ᵀ)⁻¹) * ((Y - Y') * Yᵀ + Y' * (Y - Y')ᵀ) * (Yᵀ * (Y * Yᵀ)⁻¹)ᵀ)
      + (Y'ᵀ * (Y' * Y'ᵀ)⁻¹) * (Y - Y') := by
  have e : (Yᵀ * (Y * Yᵀ)⁻¹)ᵀ = (Y * Yᵀ)⁻¹ * Y := by
    simp only [transpose_mul, transpose_transpose, transpose_nonsing_inv]
  have e1 : (Y - Y') * Yᵀ + Y' * (Y - Y')ᵀ = Y * Yᵀ - Y' * Y'ᵀ := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have e2 : (Y'ᵀ * (Y' * Y'ᵀ)⁻¹) * (Y * Yᵀ - Y' * Y'ᵀ) * ((Y * Yᵀ)⁻¹ * Y)
      = (Y'ᵀ * (Y' * Y'ᵀ)⁻¹) * ((Y * Yᵀ) * (Y * Yᵀ)⁻¹) * Y - Y'ᵀ * ((Y' * Y'ᵀ)⁻¹ * (Y' * Y'ᵀ)) * ((Y * Yᵀ)⁻¹ * Y) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
  rw [e, e1, e2, mul_nonsing_inv _ h.isUnit, nonsing_inv_mul _ h'.isUnit, proj, proj, transpose_sub]
  simp only [Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- The difference of two nearby projections is `dproj A` to first order. -/
theorem ap_dproj (hn : n ≤ 8) (hm : m ≤ 16) {Y Y' A : Matrix (Fin n) (Fin m) ℝ} {t d : ℝ} (hY : Ap t 1 1 1 Y A)
    (hW : Ap t 1 34 1 (Y * Yᵀ) 1) (hY' : Ap t 1 1 1 Y' A) (hW' : Ap t 1 34 1 (Y' * Y'ᵀ) 1) (ht0 : 0 ≤ t)
    (ht : t ≤ 2⁻¹ ^ 50) (hd0 : 0 ≤ d) (hd : ∀ a c, |(Y - Y') a c| ≤ d) :
    Ap t 2064 10000000 d (proj Y - proj Y') (dproj A (Y - Y')) := by
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ 16 := by exact_mod_cast hm
  have hδ : Ap t 1 0 d (Y - Y') (Y - Y') := ⟨by norm_num, le_rfl, hd0, by simpa using hd, by simp⟩
  have hF := (ap_half hn hY hW ht0 ht).transpose
  have hF' := ap_half hn hY' hW' ht0 ht
  rw [transpose_transpose] at hF
  have h1 := hδ.transpose.mul hF ht0 ht (Q := 8) (a'' := 8) (b'' := 19272) hn' (by norm_num) (by norm_num)
  have h2 := hF'.mul hδ ht0 ht (Q := 8) (a'' := 8) (b'' := 19272) hn' (by norm_num) (by norm_num)
  have h3 := hδ.mul hY.transpose ht0 ht (Q := 16) (a'' := 16) (b'' := 16) hm' (by norm_num) (by norm_num)
  have h4 := hY'.mul hδ.transpose ht0 ht (Q := 16) (a'' := 16) (b'' := 16) hm' (by norm_num) (by norm_num)
  rw [_root_.mul_one] at h1 h3
  rw [_root_.one_mul] at h2 h4
  have h5 := hF'.mul (h3.add h4) ht0 ht (Q := 8) (a'' := 256) (b'' := 616961) hn' (by norm_num) (by norm_num)
  have h6 := h5.mul hF ht0 ht (Q := 8) (a'' := 2048) (b'' := 9900000) hn' (by norm_num) (by norm_num)
  rw [_root_.one_mul, _root_.mul_one] at h6
  have h7 := (h1.add h6.neg).add h2
  rw [proj_sub_proj (hW.inv hn ht0 ht).1 (hW'.inv hn ht0 ht).1]
  exact h7.mono ht0 (by norm_num) (by norm_num)

/-- `tr (dproj A δ * Bᵀ B)` is the pairing of `grad A B` with `δ`. -/
theorem trace_dproj (A B δ : Matrix (Fin n) (Fin m) ℝ) :
    (dproj A δ * (Bᵀ * B)).trace = ∑ a, ∑ c, grad A B a c * δ a c := by
  have e : ∑ a, ∑ c, grad A B a c * δ a c = (grad A B * δᵀ).trace := by simp [trace, Matrix.mul_apply]
  -- the four terms of the left side are equal in pairs, by `tr M = tr Mᵀ` and cyclicity
  have h1 : (δᵀ * A * (Bᵀ * B)).trace = (A * (Bᵀ * B) * δᵀ).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm]
  have h2 : (Aᵀ * δ * (Bᵀ * B)).trace = (A * (Bᵀ * B) * δᵀ).trace := by
    rw [← h1, ← trace_transpose, trace_mul_comm (δᵀ * A)]
    simp only [transpose_mul, transpose_transpose]
  have h3 : (Aᵀ * (A * δᵀ) * A * (Bᵀ * B)).trace = (A * (Bᵀ * B) * (Aᵀ * A * δᵀ)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc Aᵀ]
  have h4 : (Aᵀ * (δ * Aᵀ) * A * (Bᵀ * B)).trace = (A * (Bᵀ * B) * (Aᵀ * A * δᵀ)).trace := by
    rw [← h3, ← trace_transpose, trace_mul_comm (Aᵀ * (A * δᵀ) * A)]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have h5 : (grad A B * δᵀ).trace
      = 2 * ((A * (Bᵀ * B) * δᵀ).trace - (A * (Bᵀ * B) * (Aᵀ * A * δᵀ)).trace) := by
    rw [grad, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub]
    simp only [Matrix.mul_assoc]
  rw [e, h5, dproj, Matrix.add_mul, Matrix.add_mul, Matrix.neg_mul, trace_add, trace_add, trace_neg, h1, h2,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, h3, h4]
  ring

theorem trace_linearization (hn : n ≤ 8) (hm : m ≤ 16) {A B : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ a c, |A a c| ≤ 1)
    (hB : ∀ a c, |B a c| ≤ 1) {μ r d : ℝ} (hμ0 : 0 ≤ μ) (hr0 : 0 ≤ r) (hd0 : 0 ≤ d)
    (hμ : μ ≤ 2⁻¹ ^ 60) (hr : r ≤ 2⁻¹ ^ 60)
    (hAA : ∀ a b, |(A * Aᵀ - 1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ μ)
    (hBB : ∀ a b, |(B * Bᵀ - 1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ μ)
    {u u' v v' : Matrix (Fin n) (Fin m) ℝ}
    (hu : ∀ a c, |u a c| ≤ r) (hu' : ∀ a c, |u' a c| ≤ r) (hv : ∀ a c, |v a c| ≤ r) (hv' : ∀ a c, |v' a c| ≤ r)
    (hdu : ∀ a c, |(u - u') a c| ≤ d) (hdv : ∀ a c, |(v - v') a c| ≤ d) :
    |(proj (A + u) * proj (B + v)).trace - (proj (A + u') * proj (B + v')).trace
      - ∑ a, ∑ c, grad A B a c * (u - u') a c - ∑ a, ∑ c, grad B A a c * (v - v') a c| ≤ 2 ^ 40 * (μ + r) * d := by
  have ht0 : 0 ≤ μ + r := add_nonneg hμ0 hr0
  have ht : μ + r ≤ 2⁻¹ ^ 50 := (add_le_add hμ hr).trans (by norm_num)
  have hrt : r ≤ μ + r := by linarith
  have hμt : μ ≤ μ + r := by linarith
  have hm' : (m : ℝ) ≤ 16 := by exact_mod_cast hm
  have a := ap_frame hA hrt hu
  have a' := ap_frame hA hrt hu'
  have b := ap_frame hB hrt hv
  have b' := ap_frame hB hrt hv'
  have ga := ap_gram hm hA hrt hμt ht0 ht hAA hu
  have ga' := ap_gram hm hA hrt hμt ht0 ht hAA hu'
  have gb := ap_gram hm hB hrt hμt ht0 ht hBB hv
  have gb' := ap_gram hm hB hrt hμt ht0 ht hBB hv'
  have da := ap_dproj hn hm a ga a' ga' ht0 ht hd0 (by simpa using hdu)
  have db := ap_dproj hn hm b gb b' gb' ht0 ht hd0 (by simpa using hdv)
  have h1 := (da.mul (ap_proj hn b gb ht0 ht) ht0 ht (Q := 16) (a'' := 264192) (b'' := 1920000000) hm' (by norm_num)
    (by norm_num)).trace_near ht0 hm
  have h2 := (db.mul (ap_proj hn a' ga' ht0 ht) ht0 ht (Q := 16) (a'' := 264192) (b'' := 1920000000) hm' (by norm_num)
    (by norm_num)).trace_near ht0 hm
  rw [trace_dproj, add_sub_add_left_eq_sub] at h1 h2
  -- `tr (P Q) - tr (P' Q') = tr ((P - P') Q) + tr ((Q - Q') P')`
  have e : (proj (A + u) * proj (B + v)).trace - (proj (A + u') * proj (B + v')).trace
      = ((proj (A + u) - proj (A + u')) * proj (B + v)).trace
        + ((proj (B + v) - proj (B + v')) * proj (A + u')).trace := by
    rw [Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, trace_mul_comm (proj (B + v)),
      trace_mul_comm (proj (B + v'))]
    ring
  have h3 : 0 ≤ (μ + r) * d := mul_nonneg ht0 hd0
  rw [e, abs_le]
  rw [abs_le] at h1 h2
  constructor <;> linarith

end Orthoplex
