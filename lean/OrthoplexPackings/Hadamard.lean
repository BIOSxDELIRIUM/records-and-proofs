import OrthoplexPackings.Half

/-!
# A Hadamard matrix of order `m` gives `(m - 1) (m + 2)` subspaces of dimension `m / 2`

Theorem 1 of the paper *Every Hadamard matrix gives an optimal Grassmannian packing*.

Let `m = 4 u` with `u = w + 1`. The coordinates are `Pl w × Fin 2`: `2 u` planes, numbered by
`Option (ZMod (2 w + 1))`, where `none` plays the role of `∞`. For `r : ZMod (2 w + 1)` the perfect matching
`sig w r` pairs `r` with `∞` and `y` with `2 r - y`; these matchings have no pair in common (`sig_ne_sig`).
`psi w r` numbers the `u` pairs of `sig w r` and says which plane of a pair comes first.

The symmetric orthogonal matrices of trace `0` are
* `dgH`: the diagonal matrices given by the rows of the normalized Hadamard matrix, except the first;
* `rotM`, `refM` for `r ≠ 0`: the block at a pair of `sig w r` is a rotation, or a reflection, by the angle
  `2 π j k / u + b π / 2`, where `j` is the number of the pair;
* `v0`, `v1`, `v2` for `r = 0`: on the four coordinates of each pair, `cos t • P + sin t • Q` for the three
  anticommuting pairs `(P, Q)` of signed perfect matchings of four points.

The results: `offdiag_basis` (the zero-diagonal part, for every `m` divisible by `4`), `basis_hadamard`
(with the diagonal matrices of a Hadamard matrix they span the symmetric matrices and are linearly independent),
`packing_hadamard` (the `(m - 1) (m + 2)` subspaces), `packing_12` (`154` subspaces of dimension `6` in `ℝ ^ 12`)
and `four_dvd_of_hadamard` (a Hadamard matrix of order `m ≥ 3` has `4 ∣ m`).
-/

namespace Orthoplex

open Matrix Finset

set_option linter.unusedSectionVars false

/-! ### Block matrices along a map of the planes -/

section MB
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The matrix with block `B p` at the place `(p, σ p)`; all other blocks vanish. -/
def mb (σ : P → P) (B : P → Matrix (Fin 2) (Fin 2) ℝ) : Matrix (P × Fin 2) (P × Fin 2) ℝ :=
  fun x y => if y.1 = σ x.1 then B x.1 x.2 y.2 else 0

theorem mb_mul (σ τ : P → P) (B C : P → Matrix (Fin 2) (Fin 2) ℝ) :
    mb σ B * mb τ C = mb (fun p => τ (σ p)) (fun p => B p * C (σ p)) := by
  ext ⟨p, a⟩ ⟨q, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (σ p)]
  · by_cases e : q = τ (σ p)
    · simp [mb, e, Matrix.mul_apply]
    · simp [mb, e]
  · intro r _ hr
    simp [mb, hr]
  · simp

theorem mb_add (σ : P → P) (B C : P → Matrix (Fin 2) (Fin 2) ℝ) :
    mb σ B + mb σ C = mb σ (fun p => B p + C p) := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp only [Matrix.add_apply, mb]
  split_ifs <;> simp

theorem mb_congr {σ τ : P → P} {B C : P → Matrix (Fin 2) (Fin 2) ℝ} (h1 : ∀ p, σ p = τ p)
    (h2 : ∀ p, B p = C p) : mb σ B = mb τ C := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp [mb, h1, h2]

theorem mb_one : mb (fun p : P => p) (fun _ => 1) = 1 := by
  ext ⟨p, a⟩ ⟨q, b⟩
  by_cases e : q = p
  · subst e
    simp [mb, Matrix.one_apply]
  · have : (p, a) ≠ (q, b) := fun h => e (congrArg Prod.fst h).symm
    simp [mb, e, Matrix.one_apply_ne this]

theorem mb_zero (σ : P → P) : mb σ (fun _ => 0) = 0 := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp [mb]

theorem mb_transpose {σ : P → P} (hσ : ∀ p, σ (σ p) = p) {B : P → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ p, B (σ p) = (B p)ᵀ) : (mb σ B)ᵀ = mb σ B := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp only [transpose_apply, mb]
  by_cases e : q = σ p
  · subst e
    simp [hσ, h]
  · have e' : ¬ p = σ q := fun e' => e (by rw [e', hσ])
    simp [e, e']

theorem trace_mb (σ : P → P) (B : P → Matrix (Fin 2) (Fin 2) ℝ) :
    (mb σ B).trace = ∑ p, if σ p = p then (B p).trace else 0 := by
  rw [trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases e : σ p = p
  · simp [mb, e, trace]
  · have e' : ¬ p = σ p := fun h => e h.symm
    simp [mb, e, e']

theorem mb_diag {σ : P → P} (hfix : ∀ p, σ p ≠ p) (B : P → Matrix (Fin 2) (Fin 2) ℝ) (x : P × Fin 2) :
    mb σ B x x = 0 := by
  have : ¬ x.1 = σ x.1 := fun h => hfix x.1 h.symm
  simp [mb, this]

theorem mb_id_diag (C : P → Matrix (Fin 2) (Fin 2) ℝ) (x : P × Fin 2) :
    mb (fun p => p) C x x = C x.1 x.2 x.2 := by
  simp [mb]

/-- A matrix with block diagonal part `C` and blocks `B` along `σ`. -/
def mbm (σ : P → P) (C B : P → Matrix (Fin 2) (Fin 2) ℝ) : Matrix (P × Fin 2) (P × Fin 2) ℝ :=
  mb (fun p => p) C + mb σ B

theorem mbm_sq {σ : P → P} (hσ : ∀ p, σ (σ p) = p) {C B : P → Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : ∀ p, C p * C p + B p * B (σ p) = 1) (h2 : ∀ p, C p * B p + B p * C (σ p) = 0) :
    mbm σ C B * mbm σ C B = 1 := by
  have e1 : mb (fun p => p) C * mb (fun p => p) C = mb (fun p => p) (fun p => C p * C p) := by
    rw [mb_mul]
  have e2 : mb (fun p => p) C * mb σ B = mb σ (fun p => C p * B p) := by
    rw [mb_mul]
  have e3 : mb σ B * mb (fun p => p) C = mb σ (fun p => B p * C (σ p)) := by
    rw [mb_mul]
  have e4 : mb σ B * mb σ B = mb (fun p => p) (fun p => B p * B (σ p)) := by
    rw [mb_mul]
    exact mb_congr hσ fun _ => rfl
  have e5 : mb (fun p => p) (fun p => C p * C p) + mb (fun p => p) (fun p => B p * B (σ p)) = 1 := by
    rw [mb_add, ← mb_one]
    exact mb_congr (fun _ => rfl) h1
  have e6 : mb σ (fun p => C p * B p) + mb σ (fun p => B p * C (σ p)) = 0 := by
    rw [mb_add, ← mb_zero σ]
    exact mb_congr (fun _ => rfl) h2
  calc mbm σ C B * mbm σ C B
      = (mb (fun p => p) (fun p => C p * C p) + mb (fun p => p) (fun p => B p * B (σ p))) +
        (mb σ (fun p => C p * B p) + mb σ (fun p => B p * C (σ p))) := by
        rw [mbm, add_mul, mul_add, mul_add, e1, e2, e3, e4]
        abel
    _ = 1 := by rw [e5, e6, add_zero]

theorem mbm_transpose {σ : P → P} (hσ : ∀ p, σ (σ p) = p) {C B : P → Matrix (Fin 2) (Fin 2) ℝ}
    (hC : ∀ p, (C p)ᵀ = C p) (hB : ∀ p, B (σ p) = (B p)ᵀ) : (mbm σ C B)ᵀ = mbm σ C B := by
  rw [mbm, transpose_add, mb_transpose (fun _ => rfl) (fun p => (hC p).symm), mb_transpose hσ hB]

theorem mbm_diag {σ : P → P} (hfix : ∀ p, σ p ≠ p) {C : P → Matrix (Fin 2) (Fin 2) ℝ}
    (hC : ∀ p a, C p a a = 0) (B : P → Matrix (Fin 2) (Fin 2) ℝ) (x : P × Fin 2) : mbm σ C B x x = 0 := by
  rw [mbm, Matrix.add_apply, mb_id_diag, mb_diag hfix, hC, add_zero]

theorem trace_of_diag {n : Type*} [Fintype n] {M : Matrix n n ℝ} (h : ∀ x, M x x = 0) : M.trace = 0 :=
  Finset.sum_eq_zero fun x _ => h x

theorem trace_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (h : ∀ x, M x x = 0)
    (d : n → ℝ) : (diagonal d * M).trace = 0 := by
  simp [trace, diagonal_mul, h]

theorem trace_mbm_mul {σ τ : P → P} (hσ : ∀ p, σ p ≠ p) (hτ : ∀ p, τ p ≠ p)
    (C B C' B' : P → Matrix (Fin 2) (Fin 2) ℝ) :
    (mbm σ C B * mbm τ C' B').trace =
      ∑ p, (C p * C' p).trace + ∑ p, if τ (σ p) = p then (B p * B' (σ p)).trace else 0 := by
  have l1 : (mb (fun p => p) C * mb (fun p => p) C').trace = ∑ p, (C p * C' p).trace := by
    rw [mb_mul, trace_mb]
    simp
  have l2 : (mb (fun p => p) C * mb τ B').trace = 0 := by
    rw [mb_mul, trace_mb]
    exact Finset.sum_eq_zero fun p _ => by simp [hτ p]
  have l3 : (mb σ B * mb (fun p => p) C').trace = 0 := by
    rw [mb_mul, trace_mb]
    exact Finset.sum_eq_zero fun p _ => by simp [hσ p]
  have l4 : (mb σ B * mb τ B').trace = ∑ p, if τ (σ p) = p then (B p * B' (σ p)).trace else 0 := by
    rw [mb_mul, trace_mb]
  rw [mbm, mbm, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, l1, l2, l3, l4, add_zero, zero_add]

end MB

/-! ### Blocks -/

theorem rotB_mul_refB (a b c d : ℝ) : rotB a b * refB c d = refB (a * c - b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refB, rotB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem rotB_add (a b c d : ℝ) : rotB a b + rotB c d = rotB (a + c) (b + d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotB] <;> ring

theorem rotB_zero : rotB 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotB]

theorem refB_zero_diag (c : ℝ) (a : Fin 2) : refB 0 c a a = 0 := by
  fin_cases a <;> simp [refB]

theorem rotB_eq_one {a b : ℝ} (ha : a = 1) (hb : b = 0) : rotB a b = 1 := by
  rw [ha, hb, rotB_one]

theorem rotB_eq_zero {a b : ℝ} (ha : a = 0) (hb : b = 0) : rotB a b = 0 := by
  rw [ha, hb, rotB_zero]

/-! ### The angles -/

section Fourier

/-- The angle `2 π j k / u + b π / 2`. -/
noncomputable def ph (u k : ℕ) (b : Bool) (j : ℕ) : ℝ :=
  2 * Real.pi * j * k / u + (if b then Real.pi / 2 else 0)

theorem sum_ph {u : ℕ} [NeZero u] {k k' : Fin u} {b b' : Bool} (h : (k, b) ≠ (k', b')) :
    ∑ j : Fin u, (Real.cos (ph u k b j) * Real.cos (ph u k' b' j) +
      Real.sin (ph u k b j) * Real.sin (ph u k' b' j)) = 0 := by
  simp_rw [← Real.cos_sub]
  by_cases hk : k = k'
  · subst hk
    have hb : b ≠ b' := fun e => h (by rw [e])
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ph u k b j - ph u k b' j = (if b then Real.pi / 2 else 0) - (if b' then Real.pi / 2 else 0) := by
      simp only [ph]
      ring
    rw [this]
    cases b <;> cases b' <;> simp_all [Real.cos_neg]
  · have hu : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
    set d : ℝ := 2 * Real.pi * ((k : ℕ) - (k' : ℕ)) / u with hd
    set a : ℝ := (if b then Real.pi / 2 else 0) - (if b' then Real.pi / 2 else 0) with ha
    have e : ∀ j : Fin u, ph u k b j - ph u k' b' j = a + ((j : ℕ) : ℝ) * d := by
      intro j
      simp only [ph, ha, hd]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun j _ => by rw [e j],
      Fin.sum_univ_eq_sum_range (fun p : ℕ => Real.cos (a + (p : ℝ) * d)) u]
    have key := sum_cos_progression a d u
    have hper : a + u * d - d / 2 = (a - d / 2) + (((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) : ℤ) * (2 * Real.pi) := by
      rw [hd]
      push_cast
      field_simp
      ring
    rw [hper, Real.sin_add_int_mul_two_pi, sub_self] at key
    have hsin : Real.sin (d / 2) ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
      have hpi := Real.pi_ne_zero
      have h1 : (n : ℝ) * u = (k : ℕ) - (k' : ℕ) := by
        rw [hd] at hn
        field_simp at hn
        linarith
      have h2 : n * (u : ℤ) = ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) := by exact_mod_cast h1
      have h3 : ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd (m := (u : ℤ)) ⟨n, by rw [← h2]; ring⟩
        have := k.isLt
        have := k'.isLt
        rw [abs_lt]
        constructor <;> omega
      exact hk (Fin.ext (by omega))
    rcases mul_eq_zero.mp key with h1 | h1
    · exact absurd ((mul_eq_zero.mp h1).resolve_left two_ne_zero) hsin
    · exact h1

end Fourier

/-! ### The 1-factorization of the planes -/

section Matching
variable (w : ℕ)

instance instNeZeroOdd : NeZero (2 * w + 1) := ⟨by omega⟩

/-- The `2 w + 2` planes; `none` is the plane `∞`. -/
abbrev Pl := Option (ZMod (2 * w + 1))

/-- The perfect matching numbered `r`: `∞ ↔ r` and `y ↔ 2 r - y`. -/
def sig (r : ZMod (2 * w + 1)) : Pl w → Pl w
  | none => some r
  | some y => if y = r then none else some (2 * r - y)

theorem zmod_two_mul_cancel {a b : ZMod (2 * w + 1)} (h : 2 * a = 2 * b) : a = b := by
  have h2 : ((w + 1 : ℕ) : ZMod (2 * w + 1)) * 2 = 1 := by
    have h0 := ZMod.natCast_self (2 * w + 1)
    push_cast at h0 ⊢
    linear_combination h0
  calc a = ((w + 1 : ℕ) : ZMod (2 * w + 1)) * 2 * a := by rw [h2, one_mul]
    _ = ((w + 1 : ℕ) : ZMod (2 * w + 1)) * (2 * a) := by ring
    _ = ((w + 1 : ℕ) : ZMod (2 * w + 1)) * (2 * b) := by rw [h]
    _ = ((w + 1 : ℕ) : ZMod (2 * w + 1)) * 2 * b := by ring
    _ = b := by rw [h2, one_mul]

theorem sig_sig (r : ZMod (2 * w + 1)) (x : Pl w) : sig w r (sig w r x) = x := by
  rcases x with _ | y
  · simp [sig]
  · by_cases h : y = r
    · subst h
      simp [sig]
    · have h' : ¬ 2 * r - y = r := fun e => h (by linear_combination -e)
      simp [sig, h, h']

theorem sig_ne (r : ZMod (2 * w + 1)) (x : Pl w) : sig w r x ≠ x := by
  rcases x with _ | y
  · simp [sig]
  · by_cases h : y = r
    · simp [sig, h]
    · simp only [sig, h, if_false, ne_eq, Option.some.injEq]
      intro e
      exact h (zmod_two_mul_cancel w (by linear_combination -e))

theorem sig_ne_sig {r r' : ZMod (2 * w + 1)} (hr : r ≠ r') (x : Pl w) : sig w r x ≠ sig w r' x := by
  rcases x with _ | y
  · simpa [sig] using hr
  · by_cases h : y = r
    · subst h
      have : ¬ y = r' := hr
      simp [sig, this]
    · by_cases h' : y = r'
      · subst h'
        simp [sig, h]
      · simp only [sig, h, h', if_false, ne_eq, Option.some.injEq]
        intro e
        exact hr (zmod_two_mul_cancel w (by linear_combination e))

theorem sig_sig_ne {r r' : ZMod (2 * w + 1)} (hr : r ≠ r') (x : Pl w) : sig w r' (sig w r x) ≠ x := by
  intro e
  apply sig_ne_sig w hr x
  calc sig w r x = sig w r' (sig w r' (sig w r x)) := (sig_sig w r' _).symm
    _ = sig w r' x := by rw [e]

theorem val_neg_sub (x : ZMod (2 * w + 1)) (hx : x ≠ 0) : (-x).val = 2 * w + 1 - x.val := by
  rw [ZMod.neg_val, if_neg hx]

theorem psi_aux (r y : ZMod (2 * w + 1)) (h : ¬ (y - r).val ≤ w) : (r - y).val < w + 1 := by
  have hne : y - r ≠ 0 := by
    intro e
    rw [e, ZMod.val_zero] at h
    omega
  have : r - y = -(y - r) := by ring
  rw [this, val_neg_sub w _ hne]
  have := ZMod.val_lt (y - r)
  omega

/-- The number of the pair of the matching `r` that contains a plane, and whether the plane comes first. -/
def psi (r : ZMod (2 * w + 1)) : Pl w → Fin (w + 1) × Bool
  | none => (0, false)
  | some y => if h : (y - r).val ≤ w then (⟨(y - r).val, by omega⟩, true)
      else (⟨(r - y).val, psi_aux w r y h⟩, false)

theorem psi_sig (r : ZMod (2 * w + 1)) (x : Pl w) :
    psi w r (sig w r x) = ((psi w r x).1, !(psi w r x).2) := by
  rcases x with _ | y
  · simp [sig, psi]
  · by_cases h : y = r
    · subst h
      simp [sig, psi]
    · have hne : y - r ≠ 0 := sub_ne_zero.mpr h
      have e1 : 2 * r - y - r = r - y := by ring
      have e2 : r - (2 * r - y) = y - r := by ring
      have hv : (r - y).val + (y - r).val = 2 * w + 1 := by
        have : r - y = -(y - r) := by ring
        rw [this, val_neg_sub w _ hne]
        have := ZMod.val_lt (y - r)
        omega
      by_cases hy : (y - r).val ≤ w
      · have hy' : ¬ (2 * r - y - r).val ≤ w := by rw [e1]; omega
        simp only [sig, h, if_false, psi, hy, hy', dif_pos, dif_neg, not_false_eq_true, Bool.not_true]
        simp only [e2]
      · have hy' : (2 * r - y - r).val ≤ w := by rw [e1]; omega
        simp only [sig, h, if_false, psi, hy, hy', dif_pos, dif_neg, not_false_eq_true, Bool.not_false]
        simp only [e1]

theorem psi_injective (r : ZMod (2 * w + 1)) : Function.Injective (psi w r) := by
  have key : ∀ y : ZMod (2 * w + 1), psi w r (some y) ≠ psi w r none := by
    intro y e
    by_cases hy : (y - r).val ≤ w
    · simp [psi, hy] at e
    · simp only [psi, hy, dite_false, Prod.mk.injEq, and_true] at e
      have h0 : (r - y).val = 0 := by simpa using congrArg Fin.val e
      rw [ZMod.val_eq_zero, sub_eq_zero] at h0
      subst h0
      simp at hy
  intro x x' hxx'
  rcases x with _ | y <;> rcases x' with _ | y'
  · rfl
  · exact absurd hxx'.symm (key y')
  · exact absurd hxx' (key y)
  · congr 1
    by_cases hy : (y - r).val ≤ w <;> by_cases hy' : (y' - r).val ≤ w
    · simp only [psi, hy, hy', dite_true, Prod.mk.injEq, and_true, Fin.mk.injEq] at hxx'
      have := ZMod.val_injective _ hxx'
      linear_combination this
    · simp [psi, hy, hy'] at hxx'
    · simp [psi, hy, hy'] at hxx'
    · simp only [psi, hy, hy', dite_false, Prod.mk.injEq, and_true, Fin.mk.injEq] at hxx'
      have := ZMod.val_injective _ hxx'
      linear_combination -this

theorem psi_bijective (r : ZMod (2 * w + 1)) : Function.Bijective (psi w r) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨psi_injective w r, ?_⟩
  simp [Fintype.card_option, ZMod.card]
  ring

theorem sum_psi (r : ZMod (2 * w + 1)) (f : Fin (w + 1) × Bool → ℝ) :
    ∑ x : Pl w, f (psi w r x) = ∑ j : Fin (w + 1), (f (j, true) + f (j, false)) := by
  have := (Equiv.ofBijective _ (psi_bijective w r)).sum_comp f
  simp only [Equiv.ofBijective_apply] at this
  rw [this, Fintype.sum_prod_type]
  simp [Fintype.sum_bool]

end Matching

/-! ### The matrices -/

section Family
variable (w : ℕ)

/-- `cos` of the angle of pair `j` in the family `(k, b)`. -/
noncomputable def cs (k : Fin (w + 1)) (b : Bool) (j : Fin (w + 1)) : ℝ := Real.cos (ph (w + 1) k b j)

/-- `sin` of the angle of pair `j` in the family `(k, b)`. -/
noncomputable def sn (k : Fin (w + 1)) (b : Bool) (j : Fin (w + 1)) : ℝ := Real.sin (ph (w + 1) k b j)

theorem cs_sq (k : Fin (w + 1)) (b : Bool) (j : Fin (w + 1)) : cs w k b j * cs w k b j + sn w k b j * sn w k b j = 1 := by
  have := Real.cos_sq_add_sin_sq (ph (w + 1) k b j)
  simp only [cs, sn]
  nlinarith [this]

theorem sum_cs {k k' : Fin (w + 1)} {b b' : Bool} (h : (k, b) ≠ (k', b')) :
    ∑ j, (cs w k b j * cs w k' b' j + sn w k b j * sn w k' b' j) = 0 :=
  sum_ph h

/-- Rotation block of the pair with number `q.1`, for its first (`q.2`) or second plane. -/
noncomputable def rotQ (k : Fin (w + 1)) (b : Bool) (q : Fin (w + 1) × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if q.2 then rotB (cs w k b q.1) (sn w k b q.1) else rotB (cs w k b q.1) (-sn w k b q.1)

/-- Reflection block. -/
noncomputable def refQ (k : Fin (w + 1)) (b : Bool) (q : Fin (w + 1) × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  refB (cs w k b q.1) (sn w k b q.1)

/-- Rotations along the matching `r`. -/
noncomputable def rotM (r : ZMod (2 * w + 1)) (k : Fin (w + 1)) (b : Bool) : Matrix (Pl w × Fin 2) (Pl w × Fin 2) ℝ :=
  mbm (sig w r) (fun _ => 0) (fun p => rotQ w k b (psi w r p))

/-- Reflections along the matching `r`. -/
noncomputable def refM (r : ZMod (2 * w + 1)) (k : Fin (w + 1)) (b : Bool) : Matrix (Pl w × Fin 2) (Pl w × Fin 2) ℝ :=
  mbm (sig w r) (fun _ => 0) (fun p => refQ w k b (psi w r p))

/-- Inside the blocks of four of the matching `0`: `cos t • P₀ + sin t • Q₁`. -/
noncomputable def v0 (k : Fin (w + 1)) (b : Bool) : Matrix (Pl w × Fin 2) (Pl w × Fin 2) ℝ :=
  mbm (sig w 0) (fun p => refB 0 (cs w k b (psi w 0 p).1)) (fun p => refB (sn w k b (psi w 0 p).1) 0)

/-- `cos t • P₁ + sin t • Q₂`. -/
noncomputable def v1 (k : Fin (w + 1)) (b : Bool) : Matrix (Pl w × Fin 2) (Pl w × Fin 2) ℝ :=
  mbm (sig w 0) (fun _ => 0) (fun p => rotQ w k b ((psi w 0 p).1, !(psi w 0 p).2))

/-- The sign of the first and second plane of a pair. -/
def sgnB (o : Bool) : ℝ := if o then 1 else -1

/-- `cos t • P₂ + sin t • Q₀`. -/
noncomputable def v2 (k : Fin (w + 1)) (b : Bool) : Matrix (Pl w × Fin 2) (Pl w × Fin 2) ℝ :=
  mbm (sig w 0) (fun p => refB 0 (sgnB (psi w 0 p).2 * sn w k b (psi w 0 p).1))
    (fun p => refB 0 (cs w k b (psi w 0 p).1))

theorem rotQ_swap (k : Fin (w + 1)) (b : Bool) (q : Fin (w + 1) × Bool) :
    rotQ w k b (q.1, !q.2) = (rotQ w k b q)ᵀ := by
  rcases q with ⟨j, o⟩
  cases o <;> simp [rotQ, rotB_transpose]

theorem rotQ_mul_swap (k : Fin (w + 1)) (b : Bool) (q : Fin (w + 1) × Bool) :
    rotQ w k b q * rotQ w k b (q.1, !q.2) = 1 := by
  have h := cs_sq w k b q.1
  rcases q with ⟨j, o⟩
  simp only at h
  cases o
  · simp only [rotQ, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, rotB_mul_rotB]
    exact rotB_eq_one (by linear_combination h) (by ring)
  · simp only [rotQ, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, rotB_mul_rotB]
    exact rotB_eq_one (by linear_combination h) (by ring)

theorem refQ_mul (k : Fin (w + 1)) (b : Bool) (q : Fin (w + 1) × Bool) : refQ w k b q * refQ w k b q = 1 := by
  have h := cs_sq w k b q.1
  rw [refQ, refB_mul_refB]
  exact rotB_eq_one (by linear_combination h) (by ring)

theorem refQ_swap (k : Fin (w + 1)) (b : Bool) (q : Fin (w + 1) × Bool) : refQ w k b (q.1, !q.2) = refQ w k b q :=
  rfl

theorem trace_rotQ (k k' : Fin (w + 1)) (b b' : Bool) (q : Fin (w + 1) × Bool) :
    (rotQ w k b q * rotQ w k' b' (q.1, !q.2)).trace =
      2 * (cs w k b q.1 * cs w k' b' q.1 + sn w k b q.1 * sn w k' b' q.1) := by
  rcases q with ⟨j, o⟩
  cases o <;> simp [rotQ, rotB_mul_rotB, rotB_trace] <;> ring

theorem trace_refQ (k k' : Fin (w + 1)) (b b' : Bool) (q q' : Fin (w + 1) × Bool) (hq : q.1 = q'.1) :
    (refQ w k b q * refQ w k' b' q').trace =
      2 * (cs w k b q.1 * cs w k' b' q.1 + sn w k b q.1 * sn w k' b' q.1) := by
  rw [refQ, refQ, refB_mul_refB, rotB_trace, ← hq]

theorem trace_rotQ_refB (k : Fin (w + 1)) (b : Bool) (q : Fin (w + 1) × Bool) (c d : ℝ) :
    (rotQ w k b q * refB c d).trace = 0 := by
  rcases q with ⟨j, o⟩
  cases o <;> simp [rotQ, rotB_mul_refB, refB_trace]

theorem trace_refB_rotQ (k : Fin (w + 1)) (b : Bool) (q : Fin (w + 1) × Bool) (c d : ℝ) :
    (refB c d * rotQ w k b q).trace = 0 := by
  rcases q with ⟨j, o⟩
  cases o <;> simp [rotQ, refB_mul_rotB, refB_trace]

end Family

/-! ### The members and their properties -/

section Members
variable (w : ℕ)

theorem trace_mbm_sig (r r' : ZMod (2 * w + 1)) (C B C' B' : Pl w → Matrix (Fin 2) (Fin 2) ℝ) :
    (mbm (sig w r) C B * mbm (sig w r') C' B').trace =
      ∑ p, (C p * C' p).trace + if r = r' then ∑ p, (B p * B' (sig w r p)).trace else 0 := by
  rw [trace_mbm_mul (sig_ne w r) (sig_ne w r')]
  congr 1
  split_ifs with h
  · subst h
    exact Finset.sum_congr rfl fun p _ => by rw [if_pos (sig_sig w r p)]
  · exact Finset.sum_eq_zero fun p _ => by rw [if_neg (sig_sig_ne w h p)]

/-- The conditions on the blocks that make `mbm (sig w r) C B` a symmetric involution with zero diagonal. -/
structure Good (r : ZMod (2 * w + 1)) (C B : Pl w → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  symmC : ∀ p, (C p)ᵀ = C p
  symmB : ∀ p, B (sig w r p) = (B p)ᵀ
  sq1 : ∀ p, C p * C p + B p * B (sig w r p) = 1
  sq2 : ∀ p, C p * B p + B p * C (sig w r p) = 0
  diagC : ∀ p a, C p a a = 0

theorem Good.transpose {r : ZMod (2 * w + 1)} {C B : Pl w → Matrix (Fin 2) (Fin 2) ℝ} (h : Good w r C B) :
    (mbm (sig w r) C B)ᵀ = mbm (sig w r) C B :=
  mbm_transpose (sig_sig w r) h.symmC h.symmB

theorem Good.sq {r : ZMod (2 * w + 1)} {C B : Pl w → Matrix (Fin 2) (Fin 2) ℝ} (h : Good w r C B) :
    mbm (sig w r) C B * mbm (sig w r) C B = 1 :=
  mbm_sq (sig_sig w r) h.sq1 h.sq2

theorem Good.diag {r : ZMod (2 * w + 1)} {C B : Pl w → Matrix (Fin 2) (Fin 2) ℝ} (h : Good w r C B)
    (x : Pl w × Fin 2) : mbm (sig w r) C B x x = 0 :=
  mbm_diag (sig_ne w r) h.diagC B x

/-- A sum over the planes of a Fourier product vanishes. -/
theorem sum_fourier (r : ZMod (2 * w + 1)) {k k' : Fin (w + 1)} {b b' : Bool} (h : (k, b) ≠ (k', b'))
    (F : Pl w → ℝ) (hF : ∀ p, F p = 2 * (cs w k b (psi w r p).1 * cs w k' b' (psi w r p).1 +
      sn w k b (psi w r p).1 * sn w k' b' (psi w r p).1)) : ∑ p, F p = 0 := by
  rw [Finset.sum_congr rfl fun p _ => hF p]
  have := sum_psi w r (fun q => 2 * (cs w k b q.1 * cs w k' b' q.1 + sn w k b q.1 * sn w k' b' q.1))
  simp only at this
  rw [this]
  calc ∑ j : Fin (w + 1), (2 * (cs w k b j * cs w k' b' j + sn w k b j * sn w k' b' j) +
        2 * (cs w k b j * cs w k' b' j + sn w k b j * sn w k' b' j))
      = 4 * ∑ j, (cs w k b j * cs w k' b' j + sn w k b j * sn w k' b' j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [sum_cs w h, mul_zero]

/-- A sum over the planes whose terms have opposite signs on the two planes of a pair vanishes. -/
theorem sum_cancel (r : ZMod (2 * w + 1)) (G : Fin (w + 1) → ℝ) (F : Pl w → ℝ)
    (hF : ∀ p, F p = sgnB (psi w r p).2 * G (psi w r p).1) : ∑ p, F p = 0 := by
  rw [Finset.sum_congr rfl fun p _ => hF p]
  have := sum_psi w r (fun q => sgnB q.2 * G q.1)
  simp only at this
  rw [this]
  exact Finset.sum_eq_zero fun j _ => by simp [sgnB]

/-- The `Fin (2 w)` numbers the matchings `r = 1, …, 2 w`. -/
def rOf (i : Fin (2 * w)) : ZMod (2 * w + 1) := ((i : ℕ) + 1 : ℕ)

theorem rOf_val (i : Fin (2 * w)) : (rOf w i).val = (i : ℕ) + 1 := by
  rw [rOf, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem rOf_ne_zero (i : Fin (2 * w)) : rOf w i ≠ 0 := by
  intro h
  have := rOf_val w i
  rw [h, ZMod.val_zero] at this
  omega

theorem rOf_injective : Function.Injective (rOf w) := by
  intro i i' h
  have := congrArg ZMod.val h
  rw [rOf_val, rOf_val] at this
  exact Fin.ext (by omega)

/-- The index set of the members with zero diagonal. -/
abbrev Idx := (Fin (2 * w) × Fin (w + 1) × Bool × Bool) ⊕ (Option Bool × Fin (w + 1) × Bool)

/-- The matching of a member. -/
def memR : Idx w → ZMod (2 * w + 1)
  | Sum.inl (i, _) => rOf w i
  | Sum.inr _ => 0

/-- The block diagonal part of a member. -/
noncomputable def memC : Idx w → Pl w → Matrix (Fin 2) (Fin 2) ℝ
  | Sum.inl _ => fun _ => 0
  | Sum.inr (none, _, _) => fun _ => 0
  | Sum.inr (some false, k, b) => fun p => refB 0 (cs w k b (psi w 0 p).1)
  | Sum.inr (some true, k, b) => fun p => refB 0 (sgnB (psi w 0 p).2 * sn w k b (psi w 0 p).1)

/-- The blocks of a member along its matching. -/
noncomputable def memB : Idx w → Pl w → Matrix (Fin 2) (Fin 2) ℝ
  | Sum.inl (i, k, b, true) => fun p => rotQ w k b (psi w (rOf w i) p)
  | Sum.inl (i, k, b, false) => fun p => refQ w k b (psi w (rOf w i) p)
  | Sum.inr (none, k, b) => fun p => rotQ w k b (psi w 0 p)
  | Sum.inr (some false, k, b) => fun p => refB (sn w k b (psi w 0 p).1) 0
  | Sum.inr (some true, k, b) => fun p => refB 0 (cs w k b (psi w 0 p).1)

/-- The members with zero diagonal. -/
noncomputable def offM (x : Idx w) : Matrix (Pl w × Fin 2) (Pl w × Fin 2) ℝ :=
  mbm (sig w (memR w x)) (memC w x) (memB w x)

theorem good_rot (r : ZMod (2 * w + 1)) (k : Fin (w + 1)) (b : Bool) :
    Good w r (fun _ => 0) (fun p => rotQ w k b (psi w r p)) where
  symmC p := transpose_zero
  symmB p := by rw [psi_sig, rotQ_swap]
  sq1 p := by rw [psi_sig, rotQ_mul_swap, zero_mul, zero_add]
  sq2 p := by simp
  diagC p a := rfl

theorem good_ref (r : ZMod (2 * w + 1)) (k : Fin (w + 1)) (b : Bool) :
    Good w r (fun _ => 0) (fun p => refQ w k b (psi w r p)) where
  symmC p := transpose_zero
  symmB p := by rw [psi_sig, refQ_swap, refQ, refB_transpose]
  sq1 p := by rw [psi_sig, refQ_swap, refQ_mul, zero_mul, zero_add]
  sq2 p := by simp
  diagC p a := rfl

theorem good_v0 (k : Fin (w + 1)) (b : Bool) :
    Good w 0 (fun p => refB 0 (cs w k b (psi w 0 p).1)) (fun p => refB (sn w k b (psi w 0 p).1) 0) where
  symmC p := refB_transpose _ _
  symmB p := by rw [psi_sig, refB_transpose]
  sq1 p := by
    have h := cs_sq w k b (psi w 0 p).1
    rw [psi_sig, refB_mul_refB, refB_mul_refB, rotB_add]
    exact rotB_eq_one (by linear_combination h) (by ring)
  sq2 p := by
    rw [psi_sig, refB_mul_refB, refB_mul_refB, rotB_add]
    exact rotB_eq_zero (by ring) (by ring)
  diagC p a := refB_zero_diag _ a

theorem good_v2 (k : Fin (w + 1)) (b : Bool) :
    Good w 0 (fun p => refB 0 (sgnB (psi w 0 p).2 * sn w k b (psi w 0 p).1))
      (fun p => refB 0 (cs w k b (psi w 0 p).1)) where
  symmC p := refB_transpose _ _
  symmB p := by rw [psi_sig, refB_transpose]
  sq1 p := by
    have h := cs_sq w k b (psi w 0 p).1
    have hs : sgnB (psi w 0 p).2 * sgnB (psi w 0 p).2 = 1 := by cases (psi w 0 p).2 <;> simp [sgnB]
    rw [psi_sig, refB_mul_refB, refB_mul_refB, rotB_add]
    refine rotB_eq_one ?_ (by ring)
    linear_combination h + (sn w k b (psi w 0 p).1) ^ 2 * hs
  sq2 p := by
    have hs : sgnB (!(psi w 0 p).2) = -sgnB (psi w 0 p).2 := by cases (psi w 0 p).2 <;> simp [sgnB]
    rw [psi_sig, refB_mul_refB, refB_mul_refB, rotB_add]
    simp only [hs]
    exact rotB_eq_zero (by ring) (by ring)
  diagC p a := refB_zero_diag _ a

theorem good_offM : ∀ x : Idx w, Good w (memR w x) (memC w x) (memB w x)
  | Sum.inl (i, k, b, true) => good_rot w (rOf w i) k b
  | Sum.inl (i, k, b, false) => good_ref w (rOf w i) k b
  | Sum.inr (none, k, b) => good_rot w 0 k b
  | Sum.inr (some false, k, b) => good_v0 w k b
  | Sum.inr (some true, k, b) => good_v2 w k b

theorem offM_diag (x : Idx w) (y : Pl w × Fin 2) : offM w x y y = 0 := (good_offM w x).diag w y

theorem offM_transpose (x : Idx w) : (offM w x)ᵀ = offM w x := (good_offM w x).transpose w

theorem offM_sq (x : Idx w) : offM w x * offM w x = 1 := (good_offM w x).sq w

theorem offM_orth : ∀ x y : Idx w, x ≠ y → (offM w x * offM w y).trace = 0 := by
  rintro (⟨i, k, b, d⟩ | ⟨t, k, b⟩) (⟨i', k', b', d'⟩ | ⟨t', k', b'⟩) hne
  · -- two rotations or reflections along matchings `r ≠ 0`
    have hC : ∀ (d d' : Bool), ∑ p, (memC w (Sum.inl (i, k, b, d)) p * memC w (Sum.inl (i', k', b', d')) p).trace = 0 :=
      fun _ _ => by simp [memC]
    rw [offM, offM, trace_mbm_sig, hC, zero_add]
    split_ifs with hr
    · have hi : i = i' := rOf_injective w (by simpa [memR] using hr)
      subst hi
      cases d <;> cases d'
      · have hkb : (k, b) ≠ (k', b') := fun e => hne (by simp_all)
        refine sum_fourier w (rOf w i) hkb _ fun p => ?_
        simp only [memB, memR]
        rw [trace_refQ w k k' b b' _ _ (by rw [psi_sig])]
      · exact Finset.sum_eq_zero fun p _ => by simp only [memB, memR]; exact trace_refB_rotQ w _ _ _ _ _
      · exact Finset.sum_eq_zero fun p _ => by simp only [memB, memR, refQ]; exact trace_rotQ_refB w _ _ _ _ _
      · have hkb : (k, b) ≠ (k', b') := fun e => hne (by simp_all)
        refine sum_fourier w (rOf w i) hkb _ fun p => ?_
        simp only [memB, memR]
        rw [psi_sig, trace_rotQ]
    · rfl
  · -- a matching `r ≠ 0` and the matching `0`
    have hr : memR w (Sum.inl (i, k, b, d)) ≠ memR w (Sum.inr (t', k', b')) := by simp [memR, rOf_ne_zero]
    rw [offM, offM, trace_mbm_sig, if_neg hr, add_zero]
    exact Finset.sum_eq_zero fun p _ => by simp [memC]
  · have hr : memR w (Sum.inr (t, k, b)) ≠ memR w (Sum.inl (i', k', b', d')) := by
      simp [memR, (rOf_ne_zero w i').symm]
    rw [offM, offM, trace_mbm_sig, if_neg hr, add_zero]
    exact Finset.sum_eq_zero fun p _ => by simp [memC]
  · -- two members along the matching `0`
    rw [offM, offM, trace_mbm_sig, if_pos (by rfl), ← Finset.sum_add_distrib]
    rcases t with _ | _ | _ <;> rcases t' with _ | _ | _
    · have hkb : (k, b) ≠ (k', b') := fun e => hne (by simp_all)
      refine sum_fourier w 0 hkb _ fun p => ?_
      simp only [memC, memB, memR, zero_mul, trace_zero, zero_add]
      rw [psi_sig, trace_rotQ]
    · exact Finset.sum_eq_zero fun p _ => by
        simp only [memC, memB, memR, zero_mul, trace_zero, zero_add]
        exact trace_rotQ_refB w _ _ _ _ _
    · exact Finset.sum_eq_zero fun p _ => by
        simp only [memC, memB, memR, zero_mul, trace_zero, zero_add]
        exact trace_rotQ_refB w _ _ _ _ _
    · exact Finset.sum_eq_zero fun p _ => by
        simp only [memC, memB, memR, mul_zero, trace_zero, zero_add]
        exact trace_refB_rotQ w _ _ _ _ _
    · have hkb : (k, b) ≠ (k', b') := fun e => hne (by simp_all)
      refine sum_fourier w 0 hkb _ fun p => ?_
      simp only [memC, memB, memR]
      rw [psi_sig, refB_mul_refB, refB_mul_refB, rotB_trace, rotB_trace]
      dsimp only
      ring
    · refine sum_cancel w 0 (fun j => 2 * cs w k b j * sn w k' b' j) _ fun p => ?_
      simp only [memC, memB, memR]
      rw [psi_sig, refB_mul_refB, refB_mul_refB, rotB_trace, rotB_trace]
      dsimp only
      ring
    · exact Finset.sum_eq_zero fun p _ => by
        simp only [memC, memB, memR, mul_zero, trace_zero, zero_add]
        exact trace_refB_rotQ w _ _ _ _ _
    · refine sum_cancel w 0 (fun j => 2 * sn w k b j * cs w k' b' j) _ fun p => ?_
      simp only [memC, memB, memR]
      rw [psi_sig, refB_mul_refB, refB_mul_refB, rotB_trace, rotB_trace]
      dsimp only
      ring
    · have hkb : (k, b) ≠ (k', b') := fun e => hne (by simp_all)
      have hs : ∀ p, sgnB (psi w 0 p).2 * sgnB (psi w 0 p).2 = 1 := fun p => by
        cases (psi w 0 p).2 <;> simp [sgnB]
      refine sum_fourier w 0 hkb _ fun p => ?_
      simp only [memC, memB, memR]
      rw [psi_sig, refB_mul_refB, refB_mul_refB, rotB_trace, rotB_trace]
      dsimp only
      linear_combination 2 * sn w k b (psi w 0 p).1 * sn w k' b' (psi w 0 p).1 * hs p

end Members

/-! ### The theorems -/

section Theorems

theorem card_coords (w : ℕ) : Fintype.card (Pl w × Fin 2) = 4 * w + 4 := by
  simp [Fintype.card_option, ZMod.card]
  ring

theorem card_idx (w : ℕ) : Fintype.card (Idx w) = (4 * w + 4) * (4 * w + 4 - 1) / 2 := by
  simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option]
  rw [show 4 * w + 4 - 1 = 4 * w + 3 by omega]
  rw [show (4 * w + 4) * (4 * w + 3) = 2 * (8 * w * w + 14 * w + 6) by ring, Nat.mul_div_cancel_left _ two_pos]
  ring

/-- The traceless members: the diagonal matrices given by the rows `1, …, m - 1` of `H`, and the members with
zero diagonal. -/
noncomputable def famH (w : ℕ) (H : Matrix (Fin (4 * w + 4)) (Fin (4 * w + 4)) ℝ) (e : Pl w × Fin 2 ≃ Fin (4 * w + 4)) :
    Fin (4 * w + 3) ⊕ Idx w → Matrix (Pl w × Fin 2) (Pl w × Fin 2) ℝ
  | Sum.inl i => diagonal fun x => H i.succ (e x)
  | Sum.inr x => offM w x

theorem famH_isOrthoInvol (w : ℕ) (H : Matrix (Fin (4 * w + 4)) (Fin (4 * w + 4)) ℝ)
    (e : Pl w × Fin 2 ≃ Fin (4 * w + 4)) (h1 : ∀ i p, H i p * H i p = 1)
    (h2 : ∀ i j, i ≠ j → ∑ p, H i p * H j p = 0) (h0 : ∀ p, H 0 p = 1) : IsOrthoInvol (famH w H e) where
  symm := by
    rintro (i | x)
    · simp [famH]
    · exact offM_transpose w x
  sq := by
    rintro (i | x)
    · simp [famH, diagonal_mul_diagonal, h1]
    · exact offM_sq w x
  tr := by
    rintro (i | x)
    · simp only [famH, trace_diagonal]
      rw [e.sum_comp (fun p => H i.succ p)]
      have := h2 i.succ 0 (Fin.succ_ne_zero i)
      simpa [h0] using this
    · exact trace_of_diag (offM_diag w x)
  orth := by
    rintro (i | x) (j | y) hij
    · have hne : i.succ ≠ j.succ := fun h => hij (by rw [Fin.succ_injective _ h])
      simp only [famH, diagonal_mul_diagonal, trace_diagonal]
      rw [e.sum_comp (fun p => H i.succ p * H j.succ p)]
      exact h2 _ _ hne
    · exact trace_diagonal_mul (offM_diag w y) _
    · rw [trace_mul_comm]
      exact trace_diagonal_mul (offM_diag w x) _
    · exact offM_orth w x y fun h => hij (by rw [h])

/-- A Hadamard matrix of order `m ≥ 3` has `4 ∣ m`: for three rows `a, b, c` every term of
`∑ p, (H a p + H b p) * (H a p + H c p) = m` is `0` or `4`. -/
theorem four_dvd_of_hadamard {m : ℕ} (hm : 3 ≤ m) (H : Matrix (Fin m) (Fin m) ℝ)
    (h1 : ∀ i p, H i p * H i p = 1) (h2 : ∀ i j, i ≠ j → ∑ p, H i p * H j p = 0) : 4 ∣ m := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hsum : ∑ p, (H a p + H b p) * (H a p + H c p) = m := by
    have e : ∀ p, (H a p + H b p) * (H a p + H c p) =
        H a p * H a p + H a p * H c p + H b p * H a p + H b p * H c p := fun p => by ring
    simp only [e, Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [h2 a c hac, h2 b a hab.symm, h2 b c hbc]
    ring
  have hterm : ∀ p, (H a p + H b p) * (H a p + H c p) = if H b p = H a p ∧ H c p = H a p then 4 else 0 := by
    intro p
    rcases mul_self_eq_one_iff.mp (h1 a p) with ha | ha <;>
    rcases mul_self_eq_one_iff.mp (h1 b p) with hb | hb <;>
    rcases mul_self_eq_one_iff.mp (h1 c p) with hc | hc <;>
    simp [ha, hb, hc] <;> norm_num
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul] at hsum
  refine ⟨(Finset.univ.filter fun p => H b p = H a p ∧ H c p = H a p).card, ?_⟩
  have : (m : ℝ) = 4 * ((Finset.univ.filter fun p => H b p = H a p ∧ H c p = H a p).card : ℝ) := by
    linarith
  exact_mod_cast this

/-- `packing_of_isOrthoInvol` with the size of the matrices given as `m = 2 v`. -/
theorem packing_of_isOrthoInvol' {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] {S : ι → Matrix n n ℝ}
    (hS : IsOrthoInvol S) {m v c : ℕ} (hn : Fintype.card n = m) (hv : m = 2 * v) (hι : Fintype.card ι * 2 = c) :
    ∃ P : Fin c → Matrix (Fin m) (Fin m) ℝ, (∀ i, IsProj v (P i)) ∧
      ∀ i j, i ≠ j → (v : ℝ) / 2 ≤ chordalSq v (P i) (P j) := by
  subst hv
  exact packing_of_isOrthoInvol hS hn hι

/-- **Theorem 1 (packing).** A Hadamard matrix of order `m ≥ 4` gives `(m - 1) (m + 2)` subspaces of dimension
`m / 2` of `ℝ ^ m` whose pairwise squared chordal distances are all at least `m / 4`. -/
theorem packing_hadamard (m : ℕ) (hm4 : 4 ≤ m) (H : Matrix (Fin m) (Fin m) ℝ)
    (h1 : ∀ i p, H i p * H i p = 1) (h2 : ∀ i j, i ≠ j → ∑ p, H i p * H j p = 0) :
    ∃ P : Fin ((m - 1) * (m + 2)) → Matrix (Fin m) (Fin m) ℝ,
      (∀ i, IsProj (m / 2) (P i)) ∧ ∀ i j, i ≠ j → (m : ℝ) / 4 ≤ chordalSq (m / 2) (P i) (P j) := by
  have hm := four_dvd_of_hadamard (by omega) H h1 h2
  obtain ⟨w, rfl⟩ : ∃ w, m = 4 * w + 4 := by
    obtain ⟨c, rfl⟩ := hm
    exact ⟨c - 1, by omega⟩
  -- normalize: make the first row consist of ones
  let G : Matrix (Fin (4 * w + 4)) (Fin (4 * w + 4)) ℝ := fun i p => H i p * H 0 p
  have g1 : ∀ i p, G i p * G i p = 1 := fun i p => by
    simp only [G]
    linear_combination H 0 p * H 0 p * h1 i p + h1 0 p
  have g2 : ∀ i j, i ≠ j → ∑ p, G i p * G j p = 0 := fun i j hij => by
    rw [← h2 i j hij]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [G]
    linear_combination H i p * H j p * h1 0 p
  have g0 : ∀ p, G 0 p = 1 := fun p => h1 0 p
  let e := Fintype.equivFinOfCardEq (card_coords w)
  have hι : Fintype.card (Fin (4 * w + 3) ⊕ Idx w) * 2 = (4 * w + 4 - 1) * (4 * w + 4 + 2) := by
    simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_option]
    rw [show 4 * w + 4 - 1 = 4 * w + 3 by omega]
    ring
  obtain ⟨P, hP, hd⟩ := packing_of_isOrthoInvol' (famH_isOrthoInvol w G e g1 g2 g0) (card_coords w)
    (v := 2 * w + 2) (by ring) hι
  rw [show (4 * w + 4) / 2 = 2 * w + 2 by omega]
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := hd i j hij
  push_cast at this ⊢
  linarith

/-- **Proposition (zero-diagonal part).** For every `m` divisible by `4` there are `m (m - 1) / 2` symmetric orthogonal
matrices with zero diagonal that are pairwise orthogonal for the trace form. -/
theorem offdiag_basis (m : ℕ) (hm : 4 ∣ m) (hm0 : 0 < m) :
    ∃ Z : Fin (m * (m - 1) / 2) → Matrix (Fin m) (Fin m) ℝ,
      (∀ i, (Z i)ᵀ = Z i ∧ Z i * Z i = 1 ∧ ∀ p, Z i p p = 0) ∧ ∀ i j, i ≠ j → (Z i * Z j).trace = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, m = 4 * w + 4 := by
    obtain ⟨c, rfl⟩ := hm
    exact ⟨c - 1, by omega⟩
  let e := (Fintype.equivFinOfCardEq (card_coords w)).symm
  let f := (Fintype.equivFinOfCardEq (card_idx w)).symm
  refine ⟨fun i => (offM w (f i)).submatrix e e, fun i => ⟨?_, ?_, fun p => ?_⟩, fun i j hij => ?_⟩
  · rw [transpose_submatrix, offM_transpose]
  · rw [submatrix_mul_equiv, offM_sq, submatrix_one_equiv]
  · exact offM_diag w (f i) (e p)
  · have htr : ∀ M : Matrix (Pl w × Fin 2) (Pl w × Fin 2) ℝ, (M.submatrix e e).trace = M.trace := by
      intro M
      simp only [trace, diag_apply, submatrix_apply]
      exact Equiv.sum_comp e fun x => M x x
    rw [submatrix_mul_equiv, htr]
    exact offM_orth w (f i) (f j) fun h => hij (f.injective h)

/-- Matrices that are pairwise orthogonal for the trace form, each with `tr (A A) ≠ 0`, are linearly independent. -/
theorem linearIndependent_of_trace {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (F : ι → Matrix n n ℝ)
    (h0 : ∀ i, (F i * F i).trace ≠ 0) (h : ∀ i j, i ≠ j → (F i * F j).trace = 0) : LinearIndependent ℝ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun M => (M * F i).trace) hg
  simp only [Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul, smul_eq_mul, zero_mul, trace_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [h j i hj, mul_zero]) (by simp)] at this
  exact (mul_eq_zero.mp this).resolve_right (h0 i)

/-- **Theorem 1 (basis).** Let `H` be a Hadamard matrix of order `m ≥ 4` whose first row consists of ones. The
`m` diagonal matrices whose diagonals are the rows of `H` (the first one is `1`), together with `m (m - 1) / 2` symmetric
orthogonal matrices with zero diagonal, are pairwise orthogonal for the trace form, linearly independent, and span the
symmetric matrices: an orthogonal basis of the symmetric `m × m` matrices that consists of symmetric orthogonal
matrices. -/
theorem basis_hadamard (m : ℕ) (hm4 : 4 ≤ m) (H : Matrix (Fin m) (Fin m) ℝ)
    (h1 : ∀ i p, H i p * H i p = 1) (h2 : ∀ i j, i ≠ j → ∑ p, H i p * H j p = 0)
    (h0 : ∀ p, H ⟨0, by omega⟩ p = 1) :
    ∃ Z : Fin (m * (m - 1) / 2) → Matrix (Fin m) (Fin m) ℝ,
      (∀ i, (Z i)ᵀ = Z i ∧ Z i * Z i = 1 ∧ ∀ p, Z i p p = 0) ∧
      (∀ a b, a ≠ b → (Sum.elim (fun i => diagonal (H i)) Z a * Sum.elim (fun i => diagonal (H i)) Z b).trace = 0) ∧
      LinearIndependent ℝ (Sum.elim (fun i => diagonal (H i)) Z) ∧
      ∀ X : Matrix (Fin m) (Fin m) ℝ, Xᵀ = X →
        X ∈ Submodule.span ℝ (Set.range (Sum.elim (fun i => diagonal (H i)) Z)) := by
  have hm := four_dvd_of_hadamard (by omega) H h1 h2
  have hm0 : 0 < m := by omega
  obtain ⟨Z, hZ, hZo⟩ := offdiag_basis m hm hm0
  set F := Sum.elim (fun i => diagonal (H i)) Z with hF
  have horth : ∀ a b, a ≠ b → (F a * F b).trace = 0 := by
    rintro (i | i) (j | j) hij
    · have hne : i ≠ j := fun h => hij (by rw [h])
      simp only [hF, Sum.elim_inl, diagonal_mul_diagonal, trace_diagonal]
      exact h2 i j hne
    · exact trace_diagonal_mul (hZ j).2.2 _
    · simp only [hF, Sum.elim_inr, Sum.elim_inl]
      rw [trace_mul_comm]
      exact trace_diagonal_mul (hZ i).2.2 _
    · exact hZo i j fun h => hij (by rw [h])
  have hself : ∀ a, (F a * F a).trace = m := by
    rintro (i | i)
    · simp [hF, diagonal_mul_diagonal, trace_diagonal, h1]
    · simp [hF, (hZ i).2.1]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hli : LinearIndependent ℝ F :=
    linearIndependent_of_trace F (fun a => by rw [hself]; exact hm') horth
  refine ⟨Z, hZ, horth, hli, fun X hX => ?_⟩
  -- the traceless members span the symmetric matrices of trace zero
  let ι := {i : Fin m // i ≠ ⟨0, hm0⟩} ⊕ Fin (m * (m - 1) / 2)
  let inc : ι → Fin m ⊕ Fin (m * (m - 1) / 2) := Sum.map Subtype.val id
  have hinc : Function.Injective inc := Sum.map_injective.mpr ⟨Subtype.val_injective, fun _ _ h => h⟩
  have hmem : ∀ a : ι, F (inc a) ∈ symmTraceZero m := by
    rintro (⟨i, hi⟩ | i)
    · refine ⟨by simp [inc, hF], ?_⟩
      simp only [inc, hF, Sum.map_inl, Sum.elim_inl, trace_diagonal]
      have := h2 i ⟨0, hm0⟩ hi
      simpa [h0] using this
    · exact ⟨(hZ i).1, trace_of_diag (hZ i).2.2⟩
  let T : ι → symmTraceZero m := fun a => ⟨F (inc a), hmem a⟩
  have hT : LinearIndependent ℝ T := by
    apply LinearIndependent.of_comp (symmTraceZero m).subtype
    exact hli.comp inc hinc
  have hcard : Fintype.card ι = Module.finrank ℝ (symmTraceZero m) := by
    have hc : Fintype.card ι = dimS m := by
      obtain ⟨w, rfl⟩ : ∃ w, m = 4 * w + 4 := by
        obtain ⟨c, rfl⟩ := hm
        exact ⟨c - 1, by omega⟩
      simp only [ι, Fintype.card_sum, Fintype.card_fin, dimS]
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      rw [show 4 * w + 4 - 1 = 4 * w + 3 by omega, show 4 * w + 4 + 2 = 4 * w + 6 by omega,
        show (4 * w + 4) * (4 * w + 3) = 2 * ((2 * w + 2) * (4 * w + 3)) by ring,
        show (4 * w + 3) * (4 * w + 6) = 2 * ((4 * w + 3) * (2 * w + 3)) by ring,
        Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
      ring
    exact le_antisymm hT.fintype_card_le_finrank ((finrank_symmTraceZero_le hm0).trans hc.ge)
  have hspan := hT.span_eq_top_of_card_eq_finrank' hcard
  have hY : X - (X.trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ) ∈ symmTraceZero m := by
    refine ⟨by rw [transpose_sub, transpose_smul, transpose_one, hX], ?_⟩
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hm', sub_self]
  have hY' : (⟨_, hY⟩ : symmTraceZero m) ∈ Submodule.span ℝ (Set.range T) := by rw [hspan]; trivial
  have hY'' : X - (X.trace / m) • (1 : Matrix (Fin m) (Fin m) ℝ) ∈ Submodule.span ℝ (Set.range F) := by
    have := Submodule.mem_map_of_mem (f := (symmTraceZero m).subtype) hY'
    rw [Submodule.map_span, ← Set.range_comp] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨a, rfl⟩
    exact ⟨inc a, rfl⟩
  have h1' : (1 : Matrix (Fin m) (Fin m) ℝ) ∈ Submodule.span ℝ (Set.range F) := by
    have : F (Sum.inl ⟨0, hm0⟩) = 1 := by
      simp only [hF, Sum.elim_inl]
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp [h0]
      · simp [diagonal, hpq, Matrix.one_apply_ne hpq]
    rw [← this]
    exact Submodule.subset_span ⟨_, rfl⟩
  have := Submodule.add_mem _ hY'' (Submodule.smul_mem _ (X.trace / m) h1')
  rwa [sub_add_cancel] at this

/-- A Hadamard matrix of order `12`: Paley's construction from the squares `1, 3, 4, 5, 9` modulo `11`. -/
def h12 (i j : Fin 12) : ℤ :=
  if (i : ℕ) = 0 then 1 else if (j : ℕ) = 0 then -1 else if i = j then 1
  else if ((j : ℕ) + 11 - i) % 11 ∈ [1, 3, 4, 5, 9] then 1 else -1

theorem h12_sq : ∀ i p, h12 i p * h12 i p = 1 := by decide

theorem h12_orth : ∀ i j, i ≠ j → ∑ p, h12 i p * h12 j p = 0 := by decide

/-- **A concrete new case.** There are `154` subspaces of dimension `6` of `ℝ ^ 12` whose pairwise squared chordal
distances are all at least `3`, the largest number the orthoplex bound allows. -/
theorem packing_12 : ∃ P : Fin 154 → Matrix (Fin 12) (Fin 12) ℝ,
    (∀ i, IsProj 6 (P i)) ∧ ∀ i j, i ≠ j → 3 ≤ chordalSq 6 (P i) (P j) := by
  obtain ⟨P, hP, hd⟩ := packing_hadamard 12 (by norm_num) (fun i j => (h12 i j : ℝ))
    (fun i p => by exact_mod_cast h12_sq i p)
    (fun i j hij => by exact_mod_cast h12_orth i j hij)
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := hd i j hij
  norm_num at this
  exact this

end Theorems

end Orthoplex
