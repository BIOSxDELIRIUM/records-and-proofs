import OrthoplexPackings.Bound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Half-dimensional subspaces in every even dimension

For every `v ≥ 1` there are `(2 v) ^ 2` subspaces of dimension `v` in `ℝ ^ (2 v)` whose pairwise squared chordal
distances are at least `v / 2`, the orthoplex bound. The formula is explicit.

Write `ℝ ^ (2 v)` as `v` planes, numbered by `p` modulo `v`. For `s, k` modulo `v` put `t = π k (2 p - s) / v`.
* `A s k` maps the plane `s - p` to the plane `p` by the reflection with angle `t`, where `p` is replaced by `s - p`
  when `s - p < p`;
* `B s k` maps the plane `s - p` to the plane `p` by the rotation with angle `t`, and when `s - p = p` it acts on that
  plane by `cos t` times the reflection that swaps the two coordinates.

These `2 v ^ 2` matrices are symmetric, square to `1`, have trace `0` and are pairwise orthogonal: for different `s` they
occupy disjoint blocks, and for equal `s` the trace is a sum of cosines over a full period. The subspaces are the
eigenspaces for `1` and `-1`.
-/

namespace Orthoplex

open Matrix Finset

/-! ### From involutions to subspaces -/

set_option linter.unusedSectionVars false

section Half
variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- Symmetric involutions with trace zero that are pairwise orthogonal. -/
structure IsOrthoInvol (S : ι → Matrix n n ℝ) : Prop where
  symm : ∀ i, (S i)ᵀ = S i
  sq : ∀ i, S i * S i = 1
  tr : ∀ i, (S i).trace = 0
  orth : ∀ i j, i ≠ j → (S i * S j).trace = 0

/-- The sign of a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The projection onto the eigenspace of the involution `S` for the eigenvalue `sgn b`. -/
noncomputable def eig (S : Matrix n n ℝ) (b : Bool) : Matrix n n ℝ := (1 / 2 : ℝ) • (1 + sgn b • S)

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem eig_transpose {S : Matrix n n ℝ} (h : Sᵀ = S) (b : Bool) : (eig S b)ᵀ = eig S b := by
  simp [eig, transpose_smul, transpose_add, h]

theorem eig_mul (S T : Matrix n n ℝ) (b c : Bool) :
    eig S b * eig T c = (1 / 4 : ℝ) • (1 + sgn b • S + sgn c • T + (sgn b * sgn c) • (S * T)) := by
  simp only [eig, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]
  module

theorem eig_idem {S : Matrix n n ℝ} (h : S * S = 1) (b : Bool) : eig S b * eig S b = eig S b := by
  rw [eig_mul, h, sgn_mul_self, eig]
  module

theorem eig_trace {S : Matrix n n ℝ} (h : S.trace = 0) (b : Bool) : (eig S b).trace = Fintype.card n / 2 := by
  simp [eig, trace_smul, trace_add, h]
  ring

theorem eig_trace_mul {S : ι → Matrix n n ℝ} (h : IsOrthoInvol S) {i j : ι} {b c : Bool} (hne : (i, b) ≠ (j, c)) :
    (eig (S i) b * eig (S j) c).trace ≤ Fintype.card n / 4 := by
  rw [eig_mul]
  simp only [trace_smul, trace_add, trace_one, h.tr, smul_eq_mul, mul_zero, add_zero]
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  by_cases hij : i = j
  · subst hij
    have hbc : b ≠ c := fun e => hne (by rw [e])
    have : sgn b * sgn c = -1 := by cases b <;> cases c <;> simp_all [sgn]
    rw [h.sq, trace_one, this]
    linarith
  · rw [h.orth i j hij]
    linarith

end Half

/-! ### Block matrices supported on one matching of the planes -/

section Blocks
variable {v : ℕ} [NeZero v]

/-- The matrix whose block at `(p, s - p)` is `B p`; all other blocks vanish. -/
def bm (s : Fin v) (B : Fin v → Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin v × Fin 2) (Fin v × Fin 2) ℝ :=
  fun x y => if y.1 = s - x.1 then B x.1 x.2 y.2 else 0

theorem bm_transpose {s : Fin v} {B : Fin v → Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ p, B (s - p) = (B p)ᵀ) :
    (bm s B)ᵀ = bm s B := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp only [transpose_apply, bm]
  by_cases e : q = s - p
  · subst e
    simp [h]
  · have e' : ¬ p = s - q := fun e' => e (by rw [e', sub_sub_cancel])
    simp [e, e']

theorem bm_mul_apply (s s' : Fin v) (B B' : Fin v → Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin v) (a b : Fin 2) :
    (bm s B * bm s' B') (p, a) (q, b) = if q = s' - (s - p) then (B p * B' (s - p)) a b else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (s - p)]
  · by_cases e : q = s' - (s - p)
    · simp [bm, e, Matrix.mul_apply]
    · simp [bm, e]
  · intro r _ hr
    simp [bm, hr]
  · simp

theorem bm_sq {s : Fin v} {B : Fin v → Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ p, B p * B (s - p) = 1) :
    bm s B * bm s B = 1 := by
  ext ⟨p, a⟩ ⟨q, b⟩
  rw [bm_mul_apply, sub_sub_cancel, h]
  by_cases e : q = p
  · subst e
    simp [Matrix.one_apply]
  · have : p ≠ q := fun e' => e e'.symm
    simp [Matrix.one_apply, this, e]

theorem bm_trace {s : Fin v} {B : Fin v → Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ p, s - p = p → (B p).trace = 0) :
    (bm s B).trace = 0 := by
  rw [trace, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases e : s - p = p
  · have := h p e
    rw [trace] at this
    simpa [bm, e] using this
  · have e' : ¬ p = s - p := fun e' => e e'.symm
    simp [bm, e']

theorem bm_trace_mul (s : Fin v) (B B' : Fin v → Matrix (Fin 2) (Fin 2) ℝ) :
    (bm s B * bm s B').trace = ∑ p, (B p * B' (s - p)).trace := by
  rw [trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply, bm_mul_apply, sub_sub_cancel, ite_eq_left rfl, diag_apply]

theorem bm_trace_mul_of_ne {s s' : Fin v} (h : s ≠ s') (B B' : Fin v → Matrix (Fin 2) (Fin 2) ℝ) :
    (bm s B * bm s' B').trace = 0 := by
  rw [trace, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun a _ => ?_
  have : ¬ p = s' - (s - p) := by
    intro e
    apply h
    have := congrArg (· + (s - p)) e
    simpa using this
  rw [diag_apply, bm_mul_apply, ite_eq_right this]

end Blocks

/-! ### The angles -/

section Angles
variable {v : ℕ} [NeZero v]

/-- The angle `π k (2 p - s) / v`. -/
noncomputable def ang (s k p : Fin v) : ℝ := Real.pi * (k : ℕ) * (2 * (p : ℕ) - (s : ℕ)) / v

theorem ang_sub (s k p : Fin v) : ∃ j : ℤ, ang s k (s - p) = -ang s k p + j * (2 * Real.pi) := by
  have hv : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have h1 : ((s - p : Fin v) : ℕ) = (v - p + s) % v := by rw [Fin.sub_def]
  have h2 := Nat.div_add_mod (v - p + s : ℕ) v
  have h3 : ((v - p + s : ℕ) : ℝ) = v - p + s := by
    push_cast [Nat.cast_sub p.isLt.le]
    ring
  have h4 : (((s - p : Fin v) : ℕ) : ℝ) = v - p + s - v * ((v - p + s) / v : ℕ) := by
    rw [h1, ← h3]
    have : ((v * ((v - p + s) / v) + (v - p + s) % v : ℕ) : ℝ) = ((v - p + s : ℕ) : ℝ) := by rw [h2]
    push_cast at this ⊢
    linarith
  refine ⟨(k : ℕ) * (1 - ((v - p + s) / v : ℕ)), ?_⟩
  rw [ang, ang, h4]
  generalize ((v - p + s) / v : ℕ) = c
  push_cast
  field_simp
  ring

theorem cos_ang_sub (s k p : Fin v) : Real.cos (ang s k (s - p)) = Real.cos (ang s k p) := by
  obtain ⟨j, hj⟩ := ang_sub s k p
  rw [hj, Real.cos_add_int_mul_two_pi, Real.cos_neg]

theorem sin_ang_sub (s k p : Fin v) : Real.sin (ang s k (s - p)) = -Real.sin (ang s k p) := by
  obtain ⟨j, hj⟩ := ang_sub s k p
  rw [hj, Real.sin_add_int_mul_two_pi, Real.sin_neg]

theorem sin_ang_fixed {s k p : Fin v} (h : s - p = p) : Real.sin (ang s k p) = 0 := by
  have := sin_ang_sub s k p
  rw [h] at this
  linarith

theorem sum_cos_progression (a d : ℝ) (n : ℕ) :
    2 * Real.sin (d / 2) * ∑ p ∈ range n, Real.cos (a + p * d) =
      Real.sin (a + n * d - d / 2) - Real.sin (a - d / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : a + ((n + 1 : ℕ) : ℝ) * d - d / 2 = (a + n * d) + d / 2 := by push_cast; ring
    rw [e1, Real.sin_add, Real.sin_sub (a + n * d) (d / 2)]
    ring

/-- The sum of the cosines over a full period vanishes. -/
theorem sum_cos_ang {s k k' : Fin v} (h : k ≠ k') :
    ∑ p, (Real.cos (ang s k p) * Real.cos (ang s k' p) + Real.sin (ang s k p) * Real.sin (ang s k' p)) = 0 := by
  have hv : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  set d : ℝ := 2 * Real.pi * ((k : ℕ) - (k' : ℕ)) / v with hd
  set a : ℝ := -(Real.pi * ((k : ℕ) - (k' : ℕ)) * (s : ℕ) / v) with ha
  have e : ∀ p : Fin v, Real.cos (ang s k p) * Real.cos (ang s k' p) + Real.sin (ang s k p) * Real.sin (ang s k' p) =
      Real.cos (a + ((p : ℕ) : ℝ) * d) := by
    intro p
    rw [← Real.cos_sub]
    congr 1
    rw [ang, ang, ha, hd]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun p _ => e p, Fin.sum_univ_eq_sum_range (fun p : ℕ => Real.cos (a + (p : ℝ) * d)) v]
  have key := sum_cos_progression a d v
  have hper : a + v * d - d / 2 = (a - d / 2) + (((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) : ℤ) * (2 * Real.pi) := by
    rw [hd]
    push_cast
    field_simp
    ring
  rw [hper, Real.sin_add_int_mul_two_pi, sub_self] at key
  have hsin : Real.sin (d / 2) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    have hpi := Real.pi_ne_zero
    have h1 : (n : ℝ) * v = (k : ℕ) - (k' : ℕ) := by
      rw [hd] at hn
      field_simp at hn
      linarith
    have h2 : n * (v : ℤ) = ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) := by exact_mod_cast h1
    have h3 : ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (m := (v : ℤ)) ⟨n, by rw [← h2]; ring⟩
      have := k.isLt
      have := k'.isLt
      rw [abs_lt]
      constructor <;> omega
    exact h (Fin.ext (by omega))
  rcases mul_eq_zero.mp key with h1 | h1
  · exact absurd ((mul_eq_zero.mp h1).resolve_left two_ne_zero) hsin
  · exact h1

end Angles

/-! ### The matrices -/

section Family
variable {v : ℕ} [NeZero v]

/-- Rotation block. -/
def rotB (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, -d; d, c]

/-- Reflection block. -/
def refB (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, d; d, -c]

theorem refB_transpose (c d : ℝ) : (refB c d)ᵀ = refB c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rotB_transpose (c d : ℝ) : (rotB c d)ᵀ = rotB c (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotB]

theorem rotB_one : rotB 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotB]

theorem refB_mul_refB (a b c d : ℝ) : refB a b * refB c d = rotB (a * c + b * d) (b * c - a * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refB, rotB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem rotB_mul_rotB (a b c d : ℝ) : rotB a b * rotB c d = rotB (a * c - b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem refB_mul_rotB (a b c d : ℝ) : refB a b * rotB c d = refB (a * c + b * d) (b * c - a * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refB, rotB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem rotB_trace (c d : ℝ) : (rotB c d).trace = 2 * c := by
  simp [rotB, trace_fin_two]
  ring

theorem refB_trace (c d : ℝ) : (refB c d).trace = 0 := by
  simp [refB, trace_fin_two]

/-- The chosen one of `p` and `s - p`. -/
def rep (s p : Fin v) : Fin v := if (p : ℕ) ≤ ((s - p : Fin v) : ℕ) then p else s - p

theorem rep_sub (s p : Fin v) : rep s (s - p) = rep s p := by
  simp only [rep, sub_sub_cancel]
  split_ifs with h1 h2 h2
  · exact Fin.ext (le_antisymm h1 h2)
  · rfl
  · rfl
  · omega

theorem rep_cases (s p : Fin v) : rep s p = p ∨ rep s p = s - p := by
  unfold rep
  split_ifs <;> simp

/-- The block of `A s k` (`t = false`) or `B s k` (`t = true`) in row `p`. -/
noncomputable def blk (s k : Fin v) (t : Bool) (p : Fin v) : Matrix (Fin 2) (Fin 2) ℝ :=
  if t then (if s - p = p then refB 0 (Real.cos (ang s k p)) else rotB (Real.cos (ang s k p)) (Real.sin (ang s k p)))
  else refB (Real.cos (ang s k (rep s p))) (Real.sin (ang s k (rep s p)))

theorem blk_A (s k p : Fin v) :
    blk s k false p = refB (Real.cos (ang s k (rep s p))) (Real.sin (ang s k (rep s p))) := by
  simp [blk]

theorem blk_B_fixed {s k p : Fin v} (h : s - p = p) : blk s k true p = refB 0 (Real.cos (ang s k p)) := by
  simp [blk, h]

theorem blk_B_free {s k p : Fin v} (h : s - p ≠ p) :
    blk s k true p = rotB (Real.cos (ang s k p)) (Real.sin (ang s k p)) := by
  simp [blk, h]

theorem blk_sub (s k : Fin v) (t : Bool) (p : Fin v) : blk s k t (s - p) = (blk s k t p)ᵀ := by
  cases t
  · rw [blk_A, blk_A, rep_sub, refB_transpose]
  · by_cases h : s - p = p
    · rw [h, blk_B_fixed h, refB_transpose]
    · have h' : s - (s - p) ≠ s - p := by
        rw [sub_sub_cancel]
        exact fun e => h e.symm
      rw [blk_B_free h', blk_B_free h, cos_ang_sub, sin_ang_sub, rotB_transpose]

theorem blk_mul_transpose (s k : Fin v) (t : Bool) (p : Fin v) : blk s k t p * (blk s k t p)ᵀ = 1 := by
  cases t
  · have h := Real.cos_sq_add_sin_sq (ang s k (rep s p))
    rw [blk_A, refB_transpose, refB_mul_refB, ← rotB_one]
    congr 1
    · linarith
    · ring
  · have h := Real.cos_sq_add_sin_sq (ang s k p)
    by_cases hp : s - p = p
    · rw [sin_ang_fixed hp] at h
      rw [blk_B_fixed hp, refB_transpose, refB_mul_refB, ← rotB_one]
      congr 1
      · linarith
      · ring
    · rw [blk_B_free hp, rotB_transpose, rotB_mul_rotB, ← rotB_one]
      congr 1
      · linarith
      · ring

theorem blk_trace {s k p : Fin v} {t : Bool} (h : s - p = p) : (blk s k t p).trace = 0 := by
  cases t
  · rw [blk_A, refB_trace]
  · rw [blk_B_fixed h, refB_trace]

theorem blk_trace_same (s k k' : Fin v) (t : Bool) (p : Fin v) : (blk s k t p * (blk s k' t p)ᵀ).trace =
    2 * (Real.cos (ang s k p) * Real.cos (ang s k' p) + Real.sin (ang s k p) * Real.sin (ang s k' p)) := by
  cases t
  · rw [blk_A, blk_A, refB_transpose, refB_mul_refB, rotB_trace]
    rcases rep_cases s p with e | e <;> rw [e]
    rw [cos_ang_sub, cos_ang_sub, sin_ang_sub, sin_ang_sub]
    ring
  · by_cases hp : s - p = p
    · rw [blk_B_fixed hp, blk_B_fixed hp, refB_transpose, refB_mul_refB, rotB_trace, sin_ang_fixed hp, sin_ang_fixed hp]
      ring
    · rw [blk_B_free hp, blk_B_free hp, rotB_transpose, rotB_mul_rotB, rotB_trace]
      ring

theorem blk_trace_mixed (s k k' p : Fin v) : (blk s k false p * (blk s k' true p)ᵀ).trace = 0 := by
  by_cases hp : s - p = p
  · have hr : rep s p = p := by rcases rep_cases s p with e | e <;> simp [e, hp]
    rw [blk_A, blk_B_fixed hp, hr, sin_ang_fixed hp, refB_transpose, refB_mul_refB, rotB_trace]
    ring
  · rw [blk_A, blk_B_free hp, rotB_transpose, refB_mul_rotB, refB_trace]

/-- The `2 v ^ 2` involutions. -/
noncomputable def inv (i : Fin v × Fin v × Bool) : Matrix (Fin v × Fin 2) (Fin v × Fin 2) ℝ :=
  bm i.1 (blk i.1 i.2.1 i.2.2)

theorem inv_isOrthoInvol : IsOrthoInvol (inv (v := v)) where
  symm i := bm_transpose fun p => blk_sub _ _ _ p
  sq i := bm_sq fun p => by rw [blk_sub, blk_mul_transpose]
  tr i := bm_trace fun p h => blk_trace h
  orth := by
    rintro ⟨s, k, t⟩ ⟨s', k', t'⟩ hne
    by_cases hs : s = s'
    · subst hs
      simp only [inv, bm_trace_mul, blk_sub]
      by_cases ht : t = t'
      · subst ht
        have hk : k ≠ k' := fun e => hne (by rw [e])
        simp only [blk_trace_same, ← Finset.mul_sum, sum_cos_ang hk, mul_zero]
      · refine Finset.sum_eq_zero fun p _ => ?_
        cases t <;> cases t'
        · exact absurd rfl ht
        · exact blk_trace_mixed s k k' p
        · rw [← trace_transpose, transpose_mul, transpose_transpose]
          exact blk_trace_mixed s k' k p
        · exact absurd rfl ht
    · exact bm_trace_mul_of_ne hs _ _

end Family

/-! ### Sign vectors give more -/

section Signs
variable {v : ℕ} [NeZero v]

theorem bm_mul_diagonal_trace {s : Fin v} {B : Fin v → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ p, s - p = p → (B p).trace = 0) (d : Fin v → ℝ) :
    (bm s B * diagonal fun x : Fin v × Fin 2 => d x.1).trace = 0 := by
  rw [trace, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [diag_apply, Matrix.mul_diagonal, ← Finset.sum_mul]
  by_cases e : s - p = p
  · have := h p e
    rw [trace] at this
    have h' : ∑ a, bm s B (p, a) (p, a) = 0 := by simpa [bm, e] using this
    rw [h', zero_mul]
  · have e' : ¬ p = s - p := fun e' => e e'.symm
    simp [bm, e']

/-- The involutions `inv` together with `h` diagonal ones, given by balanced and pairwise orthogonal sign vectors. -/
noncomputable def invSigns {h : ℕ} (H : Fin h → Fin v → ℝ) :
    (Fin v × Fin v × Bool) ⊕ Fin h → Matrix (Fin v × Fin 2) (Fin v × Fin 2) ℝ :=
  Sum.elim inv fun i => diagonal fun x => H i x.1

theorem invSigns_isOrthoInvol {h : ℕ} {H : Fin h → Fin v → ℝ} (h1 : ∀ i p, H i p * H i p = 1)
    (h2 : ∀ i, ∑ p, H i p = 0) (h3 : ∀ i j, i ≠ j → ∑ p, H i p * H j p = 0) : IsOrthoInvol (invSigns H) where
  symm := by
    rintro (i | i)
    · exact inv_isOrthoInvol.symm i
    · simp [invSigns]
  sq := by
    rintro (i | i)
    · exact inv_isOrthoInvol.sq i
    · simp [invSigns, h1]
  tr := by
    rintro (i | i)
    · exact inv_isOrthoInvol.tr i
    · simp [invSigns, trace_diagonal, Fintype.sum_prod_type, ← Finset.mul_sum, h2]
  orth := by
    rintro (i | i) (j | j) hij
    · exact inv_isOrthoInvol.orth i j fun e => hij (by rw [e])
    · exact bm_mul_diagonal_trace (fun p hp => blk_trace hp) _
    · rw [trace_mul_comm]
      exact bm_mul_diagonal_trace (fun p hp => blk_trace hp) _
    · have hne : i ≠ j := fun e => hij (by rw [e])
      simp [invSigns, trace_diagonal, Fintype.sum_prod_type, ← Finset.mul_sum, h3 i j hne]

end Signs

/-! ### The theorems -/

/-- Pairwise orthogonal involutions of size `2 v` give twice as many subspaces of dimension `v`. -/
theorem packing_of_isOrthoInvol {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] {S : ι → Matrix n n ℝ}
    (hS : IsOrthoInvol S) {v c : ℕ} (hn : Fintype.card n = 2 * v) (hι : Fintype.card ι * 2 = c) :
    ∃ P : Fin c → Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ, (∀ i, IsProj v (P i)) ∧
      ∀ i j, i ≠ j → (v : ℝ) / 2 ≤ chordalSq v (P i) (P j) := by
  let e : Fin (2 * v) ≃ n := (Fintype.equivFinOfCardEq hn).symm
  let f : Fin c ≃ ι × Bool := (Fintype.equivFinOfCardEq (by simp [hι])).symm
  have hcard : (Fintype.card n : ℝ) = 2 * v := by rw [hn]; push_cast; rfl
  have htr : ∀ M : Matrix n n ℝ, (M.submatrix e e).trace = M.trace := by
    intro M
    simp only [trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp e fun x => M x x
  refine ⟨fun i => (eig (S (f i).1) (f i).2).submatrix e e, fun i => ⟨?_, ?_, ?_⟩, fun i j hij => ?_⟩
  · rw [transpose_submatrix, eig_transpose (hS.symm _)]
  · rw [submatrix_mul_equiv, eig_idem (hS.sq _)]
  · rw [htr, eig_trace (hS.tr _), hcard]
    ring
  · have hne : ((f i).1, (f i).2) ≠ ((f j).1, (f j).2) := fun h => hij (f.injective h)
    have := eig_trace_mul hS hne
    rw [chordalSq, submatrix_mul_equiv, htr]
    rw [hcard] at this
    linarith

/-- In every even dimension `2 v` there are `(2 v) ^ 2` subspaces of dimension `v` with all squared chordal distances
at least `v / 2`. -/
theorem packing_half (v : ℕ) (hv : 0 < v) :
    ∃ P : Fin ((2 * v) ^ 2) → Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ, (∀ i, IsProj v (P i)) ∧
      ∀ i j, i ≠ j → (v : ℝ) / 2 ≤ chordalSq v (P i) (P j) := by
  have : NeZero v := ⟨hv.ne'⟩
  exact packing_of_isOrthoInvol (inv_isOrthoInvol (v := v)) (by simp [mul_comm]) (by simp; ring)

/-- With `h` balanced and pairwise orthogonal sign vectors of length `v` there are `(2 v) ^ 2 + 2 h` such subspaces. -/
theorem packing_half_signs (v : ℕ) (hv : 0 < v) {h : ℕ} (H : Fin h → Fin v → ℝ) (h1 : ∀ i p, H i p * H i p = 1)
    (h2 : ∀ i, ∑ p, H i p = 0) (h3 : ∀ i j, i ≠ j → ∑ p, H i p * H j p = 0) :
    ∃ P : Fin ((2 * v) ^ 2 + 2 * h) → Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ, (∀ i, IsProj v (P i)) ∧
      ∀ i j, i ≠ j → (v : ℝ) / 2 ≤ chordalSq v (P i) (P j) := by
  have : NeZero v := ⟨hv.ne'⟩
  exact packing_of_isOrthoInvol (invSigns_isOrthoInvol h1 h2 h3) (by simp [mul_comm]) (by simp; ring)

/-- A Hadamard matrix of order `v` gives `m ^ 2 + m - 2` subspaces of dimension `m / 2` in dimension `m = 2 v`, the
largest number that the bound allows. -/
theorem packing_half_hadamard (w : ℕ) (M : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ) (h1 : ∀ i p, M i p * M i p = 1)
    (h2 : ∀ i j, i ≠ j → ∑ p, M i p * M j p = 0) :
    ∃ P : Fin ((2 * (w + 1)) ^ 2 + 2 * w) → Matrix (Fin (2 * (w + 1))) (Fin (2 * (w + 1))) ℝ,
      (∀ i, IsProj (w + 1) (P i)) ∧ ∀ i j, i ≠ j → ((w + 1 : ℕ) : ℝ) / 2 ≤ chordalSq (w + 1) (P i) (P j) := by
  refine packing_half_signs (w + 1) w.succ_pos (fun i p => M i.succ p * M 0 p) (fun i p => ?_) (fun i => ?_)
    fun i j hij => ?_
  · linear_combination M 0 p * M 0 p * h1 i.succ p + h1 0 p
  · exact h2 _ _ (Fin.succ_ne_zero i)
  · rw [← h2 i.succ j.succ fun e => hij (Fin.succ_injective _ e)]
    refine Finset.sum_congr rfl fun p _ => ?_
    linear_combination M i.succ p * M j.succ p * h1 0 p

/-- In dimension `4 u` there are two more: `(4 u) ^ 2 + 2` subspaces of dimension `2 u`. -/
theorem packing_half_even (u : ℕ) (hu : 0 < u) :
    ∃ P : Fin ((2 * (2 * u)) ^ 2 + 2 * 1) → Matrix (Fin (2 * (2 * u))) (Fin (2 * (2 * u))) ℝ,
      (∀ i, IsProj (2 * u) (P i)) ∧ ∀ i j, i ≠ j → ((2 * u : ℕ) : ℝ) / 2 ≤ chordalSq (2 * u) (P i) (P j) := by
  refine packing_half_signs (2 * u) (by omega) (fun _ p => (-1) ^ (p : ℕ)) (fun i p => ?_) (fun i => ?_)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  · rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  · rw [Fin.sum_univ_eq_sum_range (fun p : ℕ => (-1 : ℝ) ^ p) (2 * u)]
    clear i hu
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]; ring

/-- No `2 v ^ 2 + v + 1` or more subspaces of dimension `v` in `ℝ ^ (2 v)` can do better. -/
theorem optimal_half (v : ℕ) (hv : 0 < v) {N : ℕ} (hN : 2 * v ^ 2 + v + 1 ≤ N)
    (P : Fin N → Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ) (hP : ∀ i, IsProj v (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq v (P i) (P j) ≤ (v : ℝ) / 2 := by
  have hd : dimS (2 * v) = 2 * v ^ 2 + v - 1 := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    rw [dimS]
    have : (2 * (w + 1) - 1) * (2 * (w + 1) + 2) = 2 * (2 * (w + 1) ^ 2 + (w + 1) - 1) := by
      have h1 : 2 * (w + 1) - 1 = 2 * w + 1 := by omega
      have h2 : 2 * (w + 1) ^ 2 + (w + 1) - 1 = 2 * (w + 1) ^ 2 + w := by omega
      rw [h1, h2]
      ring
    rw [this, Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨i, j, hij, h⟩ := upper_bound (by omega : 0 < 2 * v) P hP (by rw [hd, Fintype.card_fin]; omega)
  refine ⟨i, j, hij, ?_⟩
  have hv' : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have : (v : ℝ) ^ 2 / ((2 * v : ℕ) : ℝ) = v / 2 := by
    push_cast
    field_simp
  rw [this] at h
  rw [chordalSq]
  linarith

/-- There are 36 subspaces of dimension 3 in `ℝ ^ 6` with all squared chordal distances at least `3 / 2`. -/
theorem packing_R6 : ∃ P : Fin 36 → Matrix (Fin 6) (Fin 6) ℝ, (∀ i, IsProj 3 (P i)) ∧
    ∀ i j, i ≠ j → 3 / 2 ≤ chordalSq 3 (P i) (P j) := by
  simpa using packing_half 3 (by norm_num)

/-- Among any 22 or more subspaces of dimension 3 in `ℝ ^ 6` two have squared chordal distance at most `3 / 2`. -/
theorem optimal_R6 {N : ℕ} (hN : 22 ≤ N) (P : Fin N → Matrix (Fin 6) (Fin 6) ℝ) (hP : ∀ i, IsProj 3 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 3 (P i) (P j) ≤ 3 / 2 := by
  simpa using optimal_half 3 (by norm_num) (by omega) P hP

end Orthoplex
