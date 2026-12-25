import OrthoplexPackings.Defs
import OrthoplexPackings.Newton
import OrthoplexPackings.Bound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Block

/-!
# 243 subspaces of dimension 11 in `ℝ ^ 22` from the ternary Golay code

There are 243 subspaces of dimension 11 in `ℝ ^ 22` whose pairwise squared chordal distances are all equal to
`243 / 44`, attaining the simplex bound of Conway, Hardin and Sloane.

The proof has four parts:
1. The `11 × 11` Legendre symbol matrix `K` modulo 11 is skew-symmetric and satisfies `K Kᵀ = 11 I - J`.
2. An even complex function `g = gr + i gi` on `ℤ / 11` with `|g(0)|² = 2`, `|g(t)|² = 1` (`t ≠ 0`), and all nonzero
   autocorrelations equal to `1` exists near the rational approximation from `golay243/point.json`, proved via
   `Orthoplex.exists_zero` in the sup-norm using exact quadratic-bilinear algebra.
3. The real `22 × 22` block matrix `S = (1 / √22) • fromBlocks Gr (Gi - K) (Gi + K) (-Gr)` is a symmetric involution
   of trace `0`, so `P = (1 + S) / 2` and its 243 orthogonal conjugates `P_c = R(c) P R(c)ᵀ` along words `c` of the
   dual `[11, 5]` ternary Golay code are rank-11 orthogonal projections.
4. For every nonzero dual codeword `c`, `tr (S S_c) = -1 / 11` because the 242 syndrome vectors `± d_x`,
   `± d_x ± d_y` (`x < y`) cover all 242 nonzero elements of `𝔽_3 ^ 5` once each (perfection of the ternary Golay
   code), giving `tr (P_a P_b) = 241 / 44` and `chordalSq 11 P_a P_b = 243 / 44`.
-/

namespace Orthoplex

open Matrix Finset

namespace Golay

/-! ### Step 1: The Legendre symbol matrix `K` modulo 11 -/

/-- Legendre symbol modulo 11 on `ZMod 11`, with `0 ↦ 0`. -/
def kFun (t : ZMod 11) : ℤ :=
  match t.val with
  | 0 => 0
  | 1 | 3 | 4 | 5 | 9 => 1
  | _ => -1

/-- The `11 × 11` integer Legendre matrix `K x y = kFun (x - y)`. -/
def KInt : Matrix (ZMod 11) (ZMod 11) ℤ := fun x y => kFun (x - y)

/-- The `11 × 11` real Legendre matrix. -/
def KReal : Matrix (ZMod 11) (ZMod 11) ℝ := fun x y => (KInt x y : ℝ)

private theorem kFun_neg (t : ZMod 11) : kFun (-t) = -kFun t := by
  revert t; decide

private theorem KInt_skew (x y : ZMod 11) : KInt x y = -KInt y x := by
  simp only [KInt]
  rw [show x - y = -(y - x) by ring, kFun_neg]

private theorem KInt_sq_entry (x y : ZMod 11) :
    KInt x y * KInt x y = if x = y then 0 else 1 := by
  revert x y; decide

private theorem KInt_mul_KInt_T (x y : ZMod 11) :
    (∑ z : ZMod 11, KInt x z * KInt y z) = if x = y then 10 else -1 := by
  revert x y; decide

private theorem KReal_transpose : KRealᵀ = -KReal := by
  ext x y
  simp only [transpose_apply, Matrix.neg_apply, KReal]
  have := KInt_skew y x
  exact_mod_cast this

private theorem KReal_sq_entry (x y : ZMod 11) :
    KReal x y * KReal x y = if x = y then 0 else 1 := by
  have h := KInt_sq_entry x y
  simp only [KReal]
  split_ifs at h ⊢ <;> exact_mod_cast h

private theorem KReal_mul_self (x y : ZMod 11) :
    (KReal * KReal) x y = if x = y then -10 else 1 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ z : ZMod 11, KReal x z * KReal z y = -(KReal x z * KReal y z) := fun z => by
    simp only [KReal]
    have := KInt_skew z y
    have hcast : (KInt z y : ℝ) = -(KInt y z : ℝ) := by exact_mod_cast this
    rw [hcast]
    ring
  simp_rw [h1, Finset.sum_neg_distrib]
  have h2 : ∑ z : ZMod 11, KReal x z * KReal y z = if x = y then (10 : ℝ) else -1 := by
    have hi := KInt_mul_KInt_T x y
    have hcast : ((∑ z : ZMod 11, KInt x z * KInt y z : ℤ) : ℝ) =
        ((if x = y then (10 : ℤ) else -1 : ℤ) : ℝ) := by exact_mod_cast hi
    push_cast at hcast
    simpa [KReal] using hcast
  rw [h2]
  split_ifs <;> norm_num

/-- Any two circulant matrices on `ZMod 11` commute. -/
private theorem circulant_comm (f h : ZMod 11 → ℝ) :
    (Matrix.of fun x y : ZMod 11 => f (x - y)) * (Matrix.of fun x y : ZMod 11 => h (x - y)) =
    (Matrix.of fun x y : ZMod 11 => h (x - y)) * (Matrix.of fun x y : ZMod 11 => f (x - y)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (x + y)) _ _ fun z => ?_
  have h1 : x - (x + y - z) = z - y := by ring
  have h2 : (x + y - z) - y = x - z := by ring
  rw [Equiv.subLeft_apply, h1, h2, mul_comm]

/-! ### Step 2: Existence of the flat even function `g` on `ZMod 11` via `Newton.exists_zero` -/

/-- Fold `ZMod 11` to `{0, 1, 2, 3, 4, 5}` by `t ↦ min(t, 11 - t)`. -/
def idx11 (t : ZMod 11) : Fin 6 :=
  match t.val with
  | 0 => 0
  | 1 | 10 => 1
  | 2 | 9 => 2
  | 3 | 8 => 3
  | 4 | 7 => 4
  | _ => 5

private theorem idx11_neg (t : ZMod 11) : idx11 (-t) = idx11 t := by
  revert t; decide

private theorem idx11_eq_zero_iff (t : ZMod 11) : (idx11 t).val = 0 ↔ t = 0 := by
  revert t; decide

private theorem idx11_eq_or_neg (t : ZMod 11) :
    t = ((idx11 t).val : ZMod 11) ∨ t = -((idx11 t).val : ZMod 11) := by
  revert t; decide

/-- Real part of the even function `g` built from `X : Fin 11 → α` (`X 0 = w`, `X 1..5 = x_1..x_5`). -/
def grOf {α : Type*} (X : Fin 11 → α) (t : ZMod 11) : α :=
  X ⟨(idx11 t).val, by omega⟩

/-- Imaginary part of the even function `g` built from `X : Fin 11 → α` (`0` at `0`, `X 6..10 = y_1..y_5`). -/
def giOf {α : Type*} [Zero α] (X : Fin 11 → α) (t : ZMod 11) : α :=
  if h : (idx11 t).val = 0 then 0 else X ⟨(idx11 t).val + 5, by omega⟩

private theorem grOf_neg {α : Type*} (X : Fin 11 → α) (t : ZMod 11) :
    grOf X (-t) = grOf X t := by
  simp [grOf, idx11_neg]

private theorem giOf_neg {α : Type*} [Zero α] (X : Fin 11 → α) (t : ZMod 11) :
    giOf X (-t) = giOf X t := by
  simp [giOf, idx11_neg]

private theorem giOf_zero {α : Type*} [Zero α] (X : Fin 11 → α) : giOf X 0 = 0 := by
  simp [giOf, idx11]

private theorem grOf_add (u v : Fin 11 → ℝ) (t : ZMod 11) :
    grOf (u + v) t = grOf u t + grOf v t := rfl

private theorem giOf_add (u v : Fin 11 → ℝ) (t : ZMod 11) :
    giOf (u + v) t = giOf u t + giOf v t := by
  unfold giOf
  split_ifs <;> simp

private theorem grOf_sub (u v : Fin 11 → ℝ) (t : ZMod 11) :
    grOf (u - v) t = grOf u t - grOf v t := rfl

private theorem giOf_sub (u v : Fin 11 → ℝ) (t : ZMod 11) :
    giOf (u - v) t = giOf u t - giOf v t := by
  unfold giOf
  split_ifs <;> simp

private theorem grOf_smul (c : ℝ) (u : Fin 11 → ℝ) (t : ZMod 11) :
    grOf (c • u) t = c * grOf u t := rfl

private theorem giOf_smul (c : ℝ) (u : Fin 11 → ℝ) (t : ZMod 11) :
    giOf (c • u) t = c * giOf u t := by
  unfold giOf
  split_ifs <;> simp

private theorem abs_grOf_le (u : Fin 11 → ℝ) (t : ZMod 11) : |grOf u t| ≤ ‖u‖ := by
  unfold grOf
  simpa [Real.norm_eq_abs] using norm_le_pi_norm u ⟨(idx11 t).val, by omega⟩

private theorem abs_giOf_le (u : Fin 11 → ℝ) (t : ZMod 11) : |giOf u t| ≤ ‖u‖ := by
  unfold giOf
  split_ifs
  · simp [norm_nonneg]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm u ⟨(idx11 t).val + 5, by omega⟩

/-- The symmetric bilinear form `B(u, v)` underlying the 11 quadratic equations (`B(X, X) = c`). -/
def bilin {R : Type*} [CommRing R] (u v : Fin 11 → R) (i : Fin 11) : R :=
  if h0 : i.val = 0 then
    u 0 * v 0
  else if h5 : i.val ≤ 5 then
    u i * v i + u ⟨i.val + 5, by omega⟩ * v ⟨i.val + 5, by omega⟩
  else
    let t : ZMod 11 := ((i.val - 5 : ℕ) : ZMod 11)
    ∑ s : ZMod 11, (grOf u s * grOf v (s - t) + giOf u s * giOf v (s - t))

/-- Target right-hand side `c = (2, 1, ..., 1)`. -/
def rhsInt (i : Fin 11) : ℤ := if i.val = 0 then 2 else 1

/-- The system `F(X) = B(X, X) - c`. -/
def Fsys (X : Fin 11 → ℝ) (i : Fin 11) : ℝ := bilin X X i - (rhsInt i : ℝ)

private theorem bilin_symm (u v : Fin 11 → ℝ) (i : Fin 11) :
    bilin u v i = bilin v u i := by
  unfold bilin
  split_ifs with h0 h5
  · ring
  · ring
  · dsimp only
    set t : ZMod 11 := ((i.val - 5 : ℕ) : ZMod 11)
    refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun s => ?_
    rw [Equiv.subLeft_apply]
    have h2 : (t - s) - t = -s := by ring
    have h1 : t - s = -(s - t) := by ring
    rw [h2, h1, grOf_neg, grOf_neg, giOf_neg, giOf_neg]
    ring

private theorem bilin_add_left (u₁ u₂ v : Fin 11 → ℝ) (i : Fin 11) :
    bilin (u₁ + u₂) v i = bilin u₁ v i + bilin u₂ v i := by
  unfold bilin
  split_ifs with h0 h5
  · simp [add_mul]
  · simp [add_mul]; ring
  · dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [grOf_add, giOf_add]
    ring

private theorem bilin_add_right (u v₁ v₂ : Fin 11 → ℝ) (i : Fin 11) :
    bilin u (v₁ + v₂) i = bilin u v₁ i + bilin u v₂ i := by
  rw [bilin_symm, bilin_add_left, bilin_symm v₁ u, bilin_symm v₂ u]

private theorem bilin_sub_right (u v₁ v₂ : Fin 11 → ℝ) (i : Fin 11) :
    bilin u (v₁ - v₂) i = bilin u v₁ i - bilin u v₂ i := by
  unfold bilin
  split_ifs with h0 h5
  · simp [mul_sub]
  · simp [mul_sub]; ring
  · dsimp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [grOf_sub, giOf_sub]
    ring

private theorem bilin_smul_left (c : ℝ) (u v : Fin 11 → ℝ) (i : Fin 11) :
    bilin (c • u) v i = c * bilin u v i := by
  unfold bilin
  split_ifs with h0 h5
  · simp [mul_assoc]
  · simp; ring
  · dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [grOf_smul, giOf_smul]
    ring

private theorem bilin_smul_right (c : ℝ) (u v : Fin 11 → ℝ) (i : Fin 11) :
    bilin u (c • v) i = c * bilin u v i := by
  rw [bilin_symm, bilin_smul_left, bilin_symm]

private theorem bilin_sum_right {ι : Type*} (s : Finset ι) (u : Fin 11 → ℝ)
    (f : ι → Fin 11 → ℝ) (i : Fin 11) :
    bilin u (∑ k ∈ s, f k) i = ∑ k ∈ s, bilin u (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := bilin_smul_right (0 : ℝ) u 0 i
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, bilin_add_right, ih, Finset.sum_insert ha]

private theorem Fsys_sub (u v : Fin 11 → ℝ) (i : Fin 11) :
    Fsys u i - Fsys v i = bilin (u + v) (u - v) i := by
  rw [Fsys, Fsys, bilin_add_left, bilin_sub_right, bilin_sub_right, bilin_symm v u]
  ring

private theorem abs_bilin_le (u v : Fin 11 → ℝ) (i : Fin 11) :
    |bilin u v i| ≤ 22 * ‖u‖ * ‖v‖ := by
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  have huv : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg hu hv
  unfold bilin
  split_ifs with h0 h5
  · rw [abs_mul]
    have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0) (abs_nonneg _) hu
    linarith
  · have h1 : |u i * v i| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _) hu
    have h2 : |u ⟨i.val + 5, by omega⟩ * v ⟨i.val + 5, by omega⟩| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u ⟨i.val + 5, by omega⟩)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v ⟨i.val + 5, by omega⟩) (abs_nonneg _) hu
    have := abs_add_le (u i * v i) (u ⟨i.val + 5, by omega⟩ * v ⟨i.val + 5, by omega⟩)
    linarith
  · dsimp only
    set t : ZMod 11 := ((i.val - 5 : ℕ) : ZMod 11)
    calc |∑ s : ZMod 11, (grOf u s * grOf v (s - t) + giOf u s * giOf v (s - t))|
        ≤ ∑ s : ZMod 11, |grOf u s * grOf v (s - t) + giOf u s * giOf v (s - t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : ZMod 11, (2 * (‖u‖ * ‖v‖)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have h1 : |grOf u s * grOf v (s - t)| ≤ ‖u‖ * ‖v‖ := by
            rw [abs_mul]
            exact mul_le_mul (abs_grOf_le u s) (abs_grOf_le v (s - t)) (abs_nonneg _) hu
          have h2 : |giOf u s * giOf v (s - t)| ≤ ‖u‖ * ‖v‖ := by
            rw [abs_mul]
            exact mul_le_mul (abs_giOf_le u s) (abs_giOf_le v (s - t)) (abs_nonneg _) hu
          linarith [abs_add_le (grOf u s * grOf v (s - t)) (giOf u s * giOf v (s - t))]
      _ = 22 * ‖u‖ * ‖v‖ := by simp [Finset.sum_const]; ring

/-- Operator sup-norm bound for matrix-vector multiplication on `Fin 11 → ℝ`. -/
private theorem norm_mulVec_le (M : Matrix (Fin 11) (Fin 11) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ i, ∑ j, |M i j| ≤ C) (w : Fin 11 → ℝ) :
    ‖M.mulVec w‖ ≤ C * ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg w))]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin 11, M i j * w j|
      ≤ ∑ j : Fin 11, |M i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 11, |M i j| * ‖w‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w j) (abs_nonneg _)
    _ = (∑ j : Fin 11, |M i j|) * ‖w‖ := by rw [← Finset.sum_mul]
    _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (hM i) (norm_nonneg w)

/-- Denominators `D = 10 ^ 6` for the approximate point and `S = 10 ^ 4` for the approximate Jacobian inverse. -/
def D_int : ℤ := 1000000
def S_int : ℤ := 10000

/-- Rounded point from `golay243/point.json`, scaled by `D_int = 10 ^ 6`. -/
def Z_int : Fin 11 → ℤ :=
  ![1414214, -221137, 767461, -683586, -907528, -131791,
    -975243, -641095, 729870, -419991, -991277]

/-- Approximate inverse of the Jacobian at `Z_int / D_int`, scaled by `S_int = 10 ^ 4`. -/
def A_int : Matrix (Fin 11) (Fin 11) ℤ :=
  !![3536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -209, -1463, 5170, -1213, -679, -3456, 2149, -548, -1163, -599, 1116;
     -1267, 1140, 7576, -3039, 2475, -338, 204, 151, -2021, -476, 702;
     -174, 246, 226, -3017, -2163, 3270, -702, -431, 1055, -1208, -345;
     -519, -1151, 2243, 5, -4913, -494, 289, 374, -324, -455, 926;
     678, -1732, 4751, -3559, 2642, -4816, 564, -1246, -1643, 776, 2249;
     47, -4795, -1172, 275, 154, 784, -487, 124, 264, 136, -253;
     -1517, 1364, 1271, -3638, 2962, -405, 245, 180, -2420, -570, 840;
     -163, 231, 212, 4025, -2026, 3062, -658, -403, 988, -1132, -324;
     1122, 2487, -4846, -12, -1288, 1066, -624, -807, 699, 983, -2002;
     -90, 230, -632, 473, -351, -4404, -75, 166, 218, -103, -299]

/-- Exact integer Jacobian `J_int = D_int * F'(Z_int / D_int)`, given by `J_int i j = 2 * bilin Z_int e_j i`. -/
def J_int : Matrix (Fin 11) (Fin 11) ℤ :=
  fun i j => 2 * bilin Z_int (fun k => if k = j then 1 else 0) i

private theorem check_resid_int :
    ∀ i : Fin 11, |bilin Z_int Z_int i - rhsInt i * D_int ^ 2| * 20000 ≤ D_int ^ 2 := by
  decide +kernel

private theorem check_A_norm_int :
    ∀ i : Fin 11, ∑ j : Fin 11, |A_int i j| ≤ 3 * S_int := by
  decide +kernel

private theorem check_JA_int :
    ∀ i : Fin 11,
      ∑ j : Fin 11, |(J_int * A_int) i j - if i = j then D_int * S_int else 0| * 4 ≤ D_int * S_int := by
  decide +kernel

private theorem bilin_int_cast (u v : Fin 11 → ℤ) (i : Fin 11) :
    ((bilin (R := ℤ) u v i : ℤ) : ℝ) = bilin (R := ℝ) (fun k => (u k : ℝ)) (fun k => (v k : ℝ)) i := by
  unfold bilin
  split_ifs with h0 h5
  · simp
  · simp
  · dsimp only
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hgr : ∀ (w : Fin 11 → ℤ) (a : ZMod 11),
        ((grOf (α := ℤ) w a : ℤ) : ℝ) = grOf (α := ℝ) (fun k => (w k : ℝ)) a := fun _ _ => rfl
    have hgi : ∀ (w : Fin 11 → ℤ) (a : ZMod 11),
        ((giOf (α := ℤ) w a : ℤ) : ℝ) = giOf (α := ℝ) (fun k => (w k : ℝ)) a := by
      intro w a; unfold giOf; split_ifs <;> simp
    rw [hgr, hgr, hgi, hgi]

/-- Exact existence of the flat even function `g = gr + i gi` on `ZMod 11`. -/
theorem exists_flat_g :
    ∃ (gr gi : ZMod 11 → ℝ),
      (∀ t, gr (-t) = gr t) ∧
      (∀ t, gi (-t) = gi t) ∧
      gi 0 = 0 ∧
      gr 0 ^ 2 = 2 ∧
      (∀ t : ZMod 11, t ≠ 0 → gr t ^ 2 + gi t ^ 2 = 1) ∧
      (∀ t : ZMod 11, t ≠ 0 → ∑ s : ZMod 11, (gr s * gr (s - t) + gi s * gi (s - t)) = 1) := by
  let z : Fin 11 → ℝ := fun j => (Z_int j : ℝ) / (D_int : ℝ)
  let A : Matrix (Fin 11) (Fin 11) ℝ := fun i j => (A_int i j : ℝ) / (S_int : ℝ)
  let J : Matrix (Fin 11) (Fin 11) ℝ := fun i j => (J_int i j : ℝ) / (D_int : ℝ)
  let Φ : (Fin 11 → ℝ) → (Fin 11 → ℝ) := fun y => Fsys (z + A.mulVec y)
  have hD : (0 : ℝ) < D_int := by norm_num [D_int]
  have hS : (0 : ℝ) < S_int := by norm_num [S_int]
  have hz_eq : z = (1 / (D_int : ℝ)) • (fun k => (Z_int k : ℝ)) := by
    ext k; simp [z, div_eq_inv_mul]
  -- Exact relation `2 * bilin z w = J.mulVec w`
  have hJ_mulVec : ∀ w : Fin 11 → ℝ, ∀ i : Fin 11, 2 * bilin z w i = (J.mulVec w) i := by
    intro w i
    have hw : w = ∑ j : Fin 11, w j • (fun k : Fin 11 => if k = j then (1 : ℝ) else 0) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    nth_rw 1 [hw]
    rw [bilin_sum_right, Finset.mul_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bilin_smul_right, hz_eq, bilin_smul_left]
    have heq : (fun k : Fin 11 => if k = j then (1 : ℝ) else 0) =
        (fun k : Fin 11 => ((if k = j then (1 : ℤ) else 0 : ℤ) : ℝ)) := by
      ext k; split_ifs <;> simp
    rw [heq, ← bilin_int_cast Z_int (fun k => if k = j then (1 : ℤ) else 0) i]
    simp only [J, J_int, Int.cast_mul, Int.cast_ofNat]
    ring
  -- `‖A.mulVec w‖ ≤ 3 * ‖w‖`
  have hA_bound : ∀ w : Fin 11 → ℝ, ‖A.mulVec w‖ ≤ 3 * ‖w‖ := by
    refine norm_mulVec_le A 3 (by norm_num) fun i => ?_
    have hi : ((∑ j : Fin 11, |A_int i j| : ℤ) : ℝ) ≤ ((3 * S_int : ℤ) : ℝ) := by
      exact_mod_cast check_A_norm_int i
    have hsum : ∑ j : Fin 11, |A i j| = ((∑ j : Fin 11, |A_int i j| : ℤ) : ℝ) / (S_int : ℝ) := by
      simp only [A, abs_div, abs_of_pos hS, ← Finset.sum_div, Int.cast_sum, Int.cast_abs]
    rw [hsum, div_le_iff₀ hS]
    push_cast at hi ⊢
    linarith
  -- `‖(J * A - 1).mulVec w‖ ≤ (1 / 4) * ‖w‖`
  have hJA_bound : ∀ w : Fin 11 → ℝ, ‖(J * A - 1).mulVec w‖ ≤ (1 / 4 : ℝ) * ‖w‖ := by
    refine norm_mulVec_le (J * A - 1) (1 / 4) (by norm_num) fun i => ?_
    have hi : ((∑ j : Fin 11, |(J_int * A_int) i j - if i = j then D_int * S_int else 0| * 4 : ℤ) : ℝ) ≤
        ((D_int * S_int : ℤ) : ℝ) := by
      exact_mod_cast check_JA_int i
    have hentry : ∀ j : Fin 11,
        |(J * A - 1) i j| =
          ((|(J_int * A_int) i j - if i = j then D_int * S_int else 0| : ℤ) : ℝ) / ((D_int : ℝ) * (S_int : ℝ)) := by
      intro j
      have hmul : (J * A) i j = (((J_int * A_int) i j : ℤ) : ℝ) / ((D_int : ℝ) * (S_int : ℝ)) := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [J, A, Int.cast_mul]
        ring
      have h1 : (1 : Matrix (Fin 11) (Fin 11) ℝ) i j =
          ((if i = j then D_int * S_int else 0 : ℤ) : ℝ) / ((D_int : ℝ) * (S_int : ℝ)) := by
        simp only [Matrix.one_apply]
        split_ifs
        · push_cast; field_simp
        · simp
      rw [Matrix.sub_apply, hmul, h1, ← sub_div, abs_div, abs_of_pos (mul_pos hD hS), Int.cast_abs, Int.cast_sub]
    have hsum : ∑ j : Fin 11, |(J * A - 1) i j| =
        ((∑ j : Fin 11, |(J_int * A_int) i j - if i = j then D_int * S_int else 0| : ℤ) : ℝ) /
          ((D_int : ℝ) * (S_int : ℝ)) := by
      rw [Int.cast_sum (R := ℝ), Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => hentry j
    rw [hsum, div_le_iff₀ (mul_pos hD hS)]
    have hi' : ((∑ j : Fin 11, |(J_int * A_int) i j - if i = j then D_int * S_int else 0| : ℤ) : ℝ) * 4 ≤
        (D_int : ℝ) * (S_int : ℝ) := by
      have hpull : (∑ j : Fin 11, |(J_int * A_int) i j - if i = j then D_int * S_int else 0| * 4 : ℤ) =
          (∑ j : Fin 11, |(J_int * A_int) i j - if i = j then D_int * S_int else 0|) * 4 := by
        rw [Finset.sum_mul]
      rw [hpull] at hi
      simpa [Int.cast_mul] using hi
    linarith
  -- `‖Φ 0‖ ≤ (1 - 1 / 2) * (1 / 10000)`
  have hPhi0 : ‖Φ 0‖ ≤ (1 - (1 / 2 : ℝ)) * (1 / 10000 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    have h0 : Φ 0 i = Fsys z i := by simp [Φ]
    rw [h0, Fsys, hz_eq, bilin_smul_left, bilin_smul_right, ← bilin_int_cast Z_int Z_int i]
    have hi : ((|bilin (R := ℤ) Z_int Z_int i - rhsInt i * D_int ^ 2| * 20000 : ℤ) : ℝ) ≤
        ((D_int ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast check_resid_int i
    have hrew : (1 / (D_int : ℝ)) * ((1 / (D_int : ℝ)) * ((bilin (R := ℤ) Z_int Z_int i : ℤ) : ℝ)) -
          (rhsInt i : ℝ) =
        (((bilin (R := ℤ) Z_int Z_int i - rhsInt i * D_int ^ 2 : ℤ) : ℝ)) / (D_int : ℝ) ^ 2 := by
      push_cast
      field_simp
    rw [hrew, abs_div, abs_of_pos (sq_pos_of_pos hD), div_le_iff₀ (sq_pos_of_pos hD)]
    push_cast at hi ⊢
    linarith
  -- Contraction on the closed ball `‖y‖ ≤ 1 / 10000` with `q = 1 / 2`
  have hPhi_lip : ∀ y y' : Fin 11 → ℝ, ‖y‖ ≤ 1 / 10000 → ‖y'‖ ≤ 1 / 10000 →
      ‖Φ y - Φ y' - (y - y')‖ ≤ (1 / 2 : ℝ) * ‖y - y'‖ := by
    intro y y' hy hy'
    have hdecomp : Φ y - Φ y' - (y - y') =
        (J * A - 1).mulVec (y - y') + bilin (A.mulVec (y + y')) (A.mulVec (y - y')) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Φ]
      rw [Fsys_sub]
      have hsub : (z + A.mulVec y) - (z + A.mulVec y') = A.mulVec (y - y') := by
        rw [add_sub_add_left_eq_sub, Matrix.mulVec_sub]
      have hadd : (z + A.mulVec y) + (z + A.mulVec y') = (2 : ℝ) • z + A.mulVec (y + y') := by
        rw [Matrix.mulVec_add]
        ext k; simp; ring
      rw [hsub, hadd, bilin_add_left, bilin_smul_left, hJ_mulVec, Matrix.mulVec_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply]
      ring
    rw [hdecomp]
    have hq1 := hJA_bound (y - y')
    have hq2 : ‖bilin (A.mulVec (y + y')) (A.mulVec (y - y'))‖ ≤ (1 / 4 : ℝ) * ‖y - y'‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
      intro i
      rw [Real.norm_eq_abs]
      have h1 := abs_bilin_le (A.mulVec (y + y')) (A.mulVec (y - y')) i
      have h2 : ‖A.mulVec (y + y')‖ ≤ 3 * (2 / 10000 : ℝ) := by
        calc ‖A.mulVec (y + y')‖ ≤ 3 * ‖y + y'‖ := hA_bound (y + y')
          _ ≤ 3 * (‖y‖ + ‖y'‖) := mul_le_mul_of_nonneg_left (norm_add_le y y') (by norm_num)
          _ ≤ 3 * (2 / 10000 : ℝ) := by linarith
      have h3 : ‖A.mulVec (y - y')‖ ≤ 3 * ‖y - y'‖ := hA_bound (y - y')
      have h4 : 22 * ‖A.mulVec (y + y')‖ * ‖A.mulVec (y - y')‖ ≤
          22 * (3 * (2 / 10000 : ℝ)) * (3 * ‖y - y'‖) := by
        gcongr
      linarith [norm_nonneg (y - y')]
    exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨y, -, hzero⟩ := exists_zero Φ (by norm_num : (0 : ℝ) ≤ 1 / 10000)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hPhi_lip hPhi0
  let X : Fin 11 → ℝ := z + A.mulVec y
  have hFX : ∀ i : Fin 11, Fsys X i = 0 := fun i => congrFun hzero i
  refine ⟨grOf X, giOf X, grOf_neg X, giOf_neg X, giOf_zero X, ?_, ?_, ?_⟩
  · have h := hFX 0
    simp only [Fsys, bilin, rhsInt, Fin.val_zero, dite_true, ite_true] at h
    norm_num at h
    have hgr0 : grOf X 0 = X 0 := rfl
    rw [hgr0]
    nlinarith
  · intro t ht
    have hidx_ne : (idx11 t).val ≠ 0 := mt (idx11_eq_zero_iff t).mp ht
    have hidx_le : (idx11 t).val ≤ 5 := Nat.lt_succ_iff.mp (idx11 t).isLt
    let i : Fin 11 := ⟨(idx11 t).val, by omega⟩
    have h := hFX i
    simp only [Fsys, bilin, rhsInt, i, hidx_ne, hidx_le, dite_false, dite_true, ite_false] at h
    norm_num at h
    have hgr : grOf X t = X ⟨(idx11 t).val, by omega⟩ := rfl
    have hgi : giOf X t = X ⟨(idx11 t).val + 5, by omega⟩ := by simp [giOf, hidx_ne]
    rw [hgr, hgi]
    nlinarith
  · intro t ht
    have hidx_ne : (idx11 t).val ≠ 0 := mt (idx11_eq_zero_iff t).mp ht
    have hidx_le : (idx11 t).val ≤ 5 := Nat.lt_succ_iff.mp (idx11 t).isLt
    let i : Fin 11 := ⟨(idx11 t).val + 5, by omega⟩
    have hi0 : i.val ≠ 0 := by dsimp [i]; omega
    have hi5 : ¬ i.val ≤ 5 := by dsimp [i]; omega
    have h := hFX i
    simp only [Fsys, bilin, rhsInt, hi0, hi5, dite_false, ite_false] at h
    norm_num at h
    have hsub : ((i.val - 5 : ℕ) : ZMod 11) = ((idx11 t).val : ZMod 11) := by simp [i]
    rw [hsub] at h
    rcases idx11_eq_or_neg t with ht' | ht'
    · rw [ht']; linarith
    · rw [ht']
      have heq : ∑ s : ZMod 11, (grOf X s * grOf X (s - -((idx11 t).val : ZMod 11)) +
          giOf X s * giOf X (s - -((idx11 t).val : ZMod 11))) =
          ∑ s : ZMod 11, (grOf X s * grOf X (s - ((idx11 t).val : ZMod 11)) +
          giOf X s * giOf X (s - ((idx11 t).val : ZMod 11))) := by
        refine Fintype.sum_equiv (Equiv.addRight ((idx11 t).val : ZMod 11)) _ _ fun s => ?_
        have h1 : s + ((idx11 t).val : ZMod 11) - ((idx11 t).val : ZMod 11) = s := by ring
        have h2 : s - -((idx11 t).val : ZMod 11) = s + ((idx11 t).val : ZMod 11) := by ring
        change grOf X s * grOf X (s - -((idx11 t).val : ZMod 11)) +
            giOf X s * giOf X (s - -((idx11 t).val : ZMod 11)) =
            grOf X (s + ((idx11 t).val : ZMod 11)) * grOf X (s + ((idx11 t).val : ZMod 11) - ((idx11 t).val : ZMod 11)) +
            giOf X (s + ((idx11 t).val : ZMod 11)) * giOf X (s + ((idx11 t).val : ZMod 11) - ((idx11 t).val : ZMod 11))
        rw [h1, h2]
        ring
      rw [heq]
      linarith

/-! ### Step 3: Cube roots of unity in real `2 × 2` blocks, `S`, and `P` -/

/-- `cos (2 π t / 3)` for `t : ZMod 3`. -/
noncomputable def c3 (t : ZMod 3) : ℝ :=
  if t = 0 then 1 else -(1 / 2 : ℝ)

/-- `sin (2 π t / 3)` for `t : ZMod 3`. -/
noncomputable def s3 (t : ZMod 3) : ℝ :=
  if t = 0 then 0 else if t = 1 then √3 / 2 else -(√3 / 2)

private theorem c3_0 : c3 0 = 1 := by simp [c3]
private theorem c3_1 : c3 1 = -(1 / 2 : ℝ) := by simp [c3]
private theorem c3_2 : c3 2 = -(1 / 2 : ℝ) := by
  have h : (2 : ZMod 3) ≠ 0 := by decide
  simp [c3, h]

private theorem s3_0 : s3 0 = 0 := by simp [s3]
private theorem s3_1 : s3 1 = √3 / 2 := by simp [s3]
private theorem s3_2 : s3 2 = -(√3 / 2) := by
  have h0 : (2 : ZMod 3) ≠ 0 := by decide
  have h1 : (2 : ZMod 3) ≠ 1 := by decide
  simp [s3, h0, h1]

private theorem c3_zero : c3 0 = 1 := c3_0
private theorem s3_zero : s3 0 = 0 := s3_0

private theorem zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  revert t; decide

private theorem c3_neg (t : ZMod 3) : c3 (-t) = c3 t := by
  rcases zmod3_cases t with rfl | rfl | rfl
  · simp [c3_0]
  · change c3 2 = c3 1; rw [c3_2, c3_1]
  · change c3 1 = c3 2; rw [c3_1, c3_2]

private theorem s3_neg (t : ZMod 3) : s3 (-t) = -s3 t := by
  rcases zmod3_cases t with rfl | rfl | rfl
  · simp [s3_0]
  · change s3 2 = -s3 1; rw [s3_2, s3_1]
  · change s3 1 = -s3 2; rw [s3_1, s3_2]; ring

private theorem c3_add (a b : ZMod 3) : c3 (a + b) = c3 a * c3 b - s3 a * s3 b := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · change c3 0 = c3 0 * c3 0 - s3 0 * s3 0; rw [c3_0, s3_0]; ring
  · change c3 1 = c3 0 * c3 1 - s3 0 * s3 1; rw [c3_0, c3_1, s3_0, s3_1]; ring
  · change c3 2 = c3 0 * c3 2 - s3 0 * s3 2; rw [c3_0, c3_2, s3_0, s3_2]; ring
  · change c3 1 = c3 1 * c3 0 - s3 1 * s3 0; rw [c3_0, c3_1, s3_0, s3_1]; ring
  · change c3 2 = c3 1 * c3 1 - s3 1 * s3 1; rw [c3_1, c3_2, s3_1]; nlinarith
  · change c3 0 = c3 1 * c3 2 - s3 1 * s3 2; rw [c3_0, c3_1, c3_2, s3_1, s3_2]; nlinarith
  · change c3 2 = c3 2 * c3 0 - s3 2 * s3 0; rw [c3_0, c3_2, s3_0, s3_2]; ring
  · change c3 0 = c3 2 * c3 1 - s3 2 * s3 1; rw [c3_0, c3_1, c3_2, s3_1, s3_2]; nlinarith
  · change c3 1 = c3 2 * c3 2 - s3 2 * s3 2; rw [c3_1, c3_2, s3_2]; nlinarith

private theorem s3_add (a b : ZMod 3) : s3 (a + b) = s3 a * c3 b + c3 a * s3 b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · change s3 0 = s3 0 * c3 0 + c3 0 * s3 0; rw [c3_0, s3_0]; ring
  · change s3 1 = s3 0 * c3 1 + c3 0 * s3 1; rw [c3_0, c3_1, s3_0, s3_1]; ring
  · change s3 2 = s3 0 * c3 2 + c3 0 * s3 2; rw [c3_0, c3_2, s3_0, s3_2]; ring
  · change s3 1 = s3 1 * c3 0 + c3 1 * s3 0; rw [c3_0, c3_1, s3_0, s3_1]; ring
  · change s3 2 = s3 1 * c3 1 + c3 1 * s3 1; rw [c3_1, s3_1, s3_2]; ring
  · change s3 0 = s3 1 * c3 2 + c3 1 * s3 2; rw [c3_1, c3_2, s3_0, s3_1, s3_2]; ring
  · change s3 2 = s3 2 * c3 0 + c3 2 * s3 0; rw [c3_0, c3_2, s3_0, s3_2]; ring
  · change s3 0 = s3 2 * c3 1 + c3 2 * s3 1; rw [c3_1, c3_2, s3_0, s3_1, s3_2]; ring
  · change s3 1 = s3 2 * c3 2 + c3 2 * s3 2; rw [c3_2, s3_1, s3_2]; ring

private theorem c3_sub (a b : ZMod 3) : c3 (a - b) = c3 a * c3 b + s3 a * s3 b := by
  rw [sub_eq_add_neg, c3_add, c3_neg, s3_neg]; ring

private theorem c3_sum_shift (u r : ZMod 3) (hr : r ≠ 0) :
    c3 u + c3 (u + r) + c3 (u + r + r) = 0 := by
  rcases zmod3_cases u with rfl | rfl | rfl <;> rcases zmod3_cases r with rfl | rfl | rfl
  · exact absurd rfl hr
  · change c3 0 + c3 1 + c3 2 = 0; rw [c3_0, c3_1, c3_2]; norm_num
  · change c3 0 + c3 2 + c3 1 = 0; rw [c3_0, c3_1, c3_2]; norm_num
  · exact absurd rfl hr
  · change c3 1 + c3 2 + c3 0 = 0; rw [c3_0, c3_1, c3_2]; norm_num
  · change c3 1 + c3 0 + c3 2 = 0; rw [c3_0, c3_1, c3_2]; norm_num
  · exact absurd rfl hr
  · change c3 2 + c3 0 + c3 1 = 0; rw [c3_0, c3_1, c3_2]; norm_num
  · change c3 2 + c3 1 + c3 0 = 0; rw [c3_0, c3_1, c3_2]; norm_num

private theorem c3_twice (t : ZMod 3) : c3 (t + t) = c3 t := by
  rcases zmod3_cases t with rfl | rfl | rfl
  · change c3 0 = c3 0; rfl
  · change c3 2 = c3 1; rw [c3_2, c3_1]
  · change c3 1 = c3 2; rw [c3_1, c3_2]

/-- Orthogonal block rotation `R(c)` on `ZMod 11 ⊕ ZMod 11` multiplying coordinate `x` by `ω ^ (c x)`. -/
noncomputable def rotMat (c : ZMod 11 → ZMod 3) : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ :=
  Matrix.fromBlocks
    (diagonal fun x => c3 (c x))
    (-diagonal fun x => s3 (c x))
    (diagonal fun x => s3 (c x))
    (diagonal fun x => c3 (c x))

private theorem rotMat_zero : rotMat 0 = 1 := by
  simp only [rotMat, Pi.zero_apply, c3_zero, s3_zero]
  rw [← Matrix.fromBlocks_one]
  congr 1 <;> ext x y <;> simp [Matrix.diagonal]

private theorem rotMat_transpose (c : ZMod 11 → ZMod 3) : (rotMat c)ᵀ = rotMat (-c) := by
  simp only [rotMat, Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.diagonal_transpose,
    Pi.neg_apply, c3_neg, s3_neg]
  congr 1 <;> ext x y <;> simp only [Matrix.neg_apply, Matrix.diagonal, Matrix.of_apply] <;> split_ifs <;> ring

private theorem rotMat_mul (a b : ZMod 11 → ZMod 3) : rotMat a * rotMat b = rotMat (a + b) := by
  simp only [rotMat, Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.diagonal_mul_diagonal]
  congr 1 <;> ext x y <;> simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal, Matrix.of_apply,
    Pi.add_apply] <;> split_ifs <;> (try simp only [c3_add, s3_add]) <;> ring

private theorem trace_fromBlocks' {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem trace_ortho_AB (X Y U V : Matrix (ZMod 11) (ZMod 11) ℝ) :
    (Matrix.fromBlocks X (-Y) Y X * Matrix.fromBlocks U V V (-U)).trace = 0 := by
  rw [Matrix.fromBlocks_multiply, trace_fromBlocks']
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg]
  ring

private theorem trace_ortho_BA (X Y U V : Matrix (ZMod 11) (ZMod 11) ℝ) :
    (Matrix.fromBlocks U V V (-U) * Matrix.fromBlocks X (-Y) Y X).trace = 0 := by
  rw [Matrix.fromBlocks_multiply, trace_fromBlocks']
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg]
  ring

/-! ### Step 4: Perfection of the ternary Golay code and character sum -/

/-- Columns `d_0, ..., d_10` of a parity-check matrix of the `[11, 6, 5]` ternary Golay code
(`X^x mod (X^5 + X^4 + 2 X^3 + X^2 + 2)` over `𝔽_3`), stored as 5-tuples in `{0, 1, 2}`. -/
def dTuple (x : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match x with
  | 0 => (1, 0, 0, 0, 0)
  | 1 => (0, 1, 0, 0, 0)
  | 2 => (0, 0, 1, 0, 0)
  | 3 => (0, 0, 0, 1, 0)
  | 4 => (0, 0, 0, 0, 1)
  | 5 => (1, 0, 2, 1, 2)
  | 6 => (2, 1, 1, 1, 2)
  | 7 => (2, 2, 2, 0, 2)
  | 8 => (2, 2, 0, 1, 1)
  | 9 => (1, 2, 1, 1, 0)
  | _ => (0, 1, 2, 1, 1)

def dVec (x : ZMod 11) (k : Fin 5) : ZMod 3 :=
  let (c0, c1, c2, c3', c4) := dTuple x.val
  match k.val with
  | 0 => (c0 : ZMod 3)
  | 1 => (c1 : ZMod 3)
  | 2 => (c2 : ZMod 3)
  | 3 => (c3' : ZMod 3)
  | _ => (c4 : ZMod 3)

/-- Dot product on `𝔽_3 ^ 5`. -/
def dot5 (a v : Fin 5 → ZMod 3) : ZMod 3 := ∑ k : Fin 5, a k * v k

/-- Dual ternary Golay codeword associated to `a : Fin 5 → ZMod 3`. -/
def dualWord (a : Fin 5 → ZMod 3) (x : ZMod 11) : ZMod 3 := dot5 a (dVec x)

private theorem dot5_add (a u v : Fin 5 → ZMod 3) : dot5 a (u + v) = dot5 a u + dot5 a v := by
  simp [dot5, mul_add, Finset.sum_add_distrib]

private theorem dot5_sub (a u v : Fin 5 → ZMod 3) : dot5 a (u - v) = dot5 a u - dot5 a v := by
  simp [dot5, mul_sub, Finset.sum_sub_distrib]

private theorem dot5_neg (a v : Fin 5 → ZMod 3) : dot5 a (-v) = -dot5 a v := by
  simp [dot5, Finset.sum_neg_distrib]

private theorem dot5_zero (a : Fin 5 → ZMod 3) : dot5 a 0 = 0 := by
  simp [dot5]

private theorem dualWord_sub (a b : Fin 5 → ZMod 3) : dualWord b - dualWord a = dualWord (b - a) := by
  ext x
  simp [dualWord, dot5, sub_mul, Finset.sum_sub_distrib]

/-- Base-3 encoding `𝔽_3 ^ 5 → ℕ` in `{0, ..., 242}`. -/
def code3 (v : Fin 5 → ZMod 3) : ℕ :=
  (v ⟨0, by omega⟩).val + 3 * ((v ⟨1, by omega⟩).val + 3 * ((v ⟨2, by omega⟩).val +
    3 * ((v ⟨3, by omega⟩).val + 3 * (v ⟨4, by omega⟩).val)))

/-- Inverse base-3 decoding `ℕ → 𝔽_3 ^ 5`. -/
def decode3 (n : ℕ) (k : Fin 5) : ZMod 3 :=
  match k.val with
  | 0 => ((n % 3 : ℕ) : ZMod 3)
  | 1 => (((n / 3) % 3 : ℕ) : ZMod 3)
  | 2 => (((n / 9) % 3 : ℕ) : ZMod 3)
  | 3 => (((n / 27) % 3 : ℕ) : ZMod 3)
  | _ => (((n / 81) % 3 : ℕ) : ZMod 3)

private theorem code3_lt (v : Fin 5 → ZMod 3) : code3 v < 243 := by
  have h0 := (v ⟨0, by omega⟩).val_lt
  have h1 := (v ⟨1, by omega⟩).val_lt
  have h2 := (v ⟨2, by omega⟩).val_lt
  have h3 := (v ⟨3, by omega⟩).val_lt
  have h4 := (v ⟨4, by omega⟩).val_lt
  unfold code3; omega

private theorem decode3_code3 (v : Fin 5 → ZMod 3) : decode3 (code3 v) = v := by
  ext k
  have h0 := (v ⟨0, by omega⟩).val_lt
  have h1 := (v ⟨1, by omega⟩).val_lt
  have h2 := (v ⟨2, by omega⟩).val_lt
  have h3 := (v ⟨3, by omega⟩).val_lt
  have h4 := (v ⟨4, by omega⟩).val_lt
  fin_cases k <;> simp only [decode3, code3]
  · have : ((v ⟨0, by omega⟩).val + 3 * ((v ⟨1, by omega⟩).val + 3 * ((v ⟨2, by omega⟩).val +
        3 * ((v ⟨3, by omega⟩).val + 3 * (v ⟨4, by omega⟩).val)))) % 3 = (v ⟨0, by omega⟩).val := by omega
    rw [this, ZMod.natCast_zmod_val]
  · have : (((v ⟨0, by omega⟩).val + 3 * ((v ⟨1, by omega⟩).val + 3 * ((v ⟨2, by omega⟩).val +
        3 * ((v ⟨3, by omega⟩).val + 3 * (v ⟨4, by omega⟩).val)))) / 3) % 3 = (v ⟨1, by omega⟩).val := by omega
    rw [this, ZMod.natCast_zmod_val]
  · have : (((v ⟨0, by omega⟩).val + 3 * ((v ⟨1, by omega⟩).val + 3 * ((v ⟨2, by omega⟩).val +
        3 * ((v ⟨3, by omega⟩).val + 3 * (v ⟨4, by omega⟩).val)))) / 9) % 3 = (v ⟨2, by omega⟩).val := by omega
    rw [this, ZMod.natCast_zmod_val]
  · have : (((v ⟨0, by omega⟩).val + 3 * ((v ⟨1, by omega⟩).val + 3 * ((v ⟨2, by omega⟩).val +
        3 * ((v ⟨3, by omega⟩).val + 3 * (v ⟨4, by omega⟩).val)))) / 27) % 3 = (v ⟨3, by omega⟩).val := by omega
    rw [this, ZMod.natCast_zmod_val]
  · have : (((v ⟨0, by omega⟩).val + 3 * ((v ⟨1, by omega⟩).val + 3 * ((v ⟨2, by omega⟩).val +
        3 * ((v ⟨3, by omega⟩).val + 3 * (v ⟨4, by omega⟩).val)))) / 81) % 3 = (v ⟨4, by omega⟩).val := by omega
    rw [this, ZMod.natCast_zmod_val]

private theorem code3_decode3 (n : Fin 243) : code3 (decode3 n.val) = n.val := by
  have hn := n.isLt
  simp only [code3, decode3, ZMod.val_natCast]
  omega

private theorem decode3_zero : decode3 0 = 0 := by
  ext k; fin_cases k <;> rfl

/-- Explicit equivalence `Fin 243 ≃ (Fin 5 → ZMod 3)`. -/
def equiv243 : Fin 243 ≃ (Fin 5 → ZMod 3) where
  toFun n := decode3 n.val
  invFun v := ⟨code3 v, code3_lt v⟩
  left_inv n := Fin.ext (code3_decode3 n)
  right_inv v := decode3_code3 v

/-- Structurally recursive insertion sort on `List ℕ` for fast kernel `decide`. -/
def ins (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def insSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (insSort xs)

private theorem ins_perm (x : ℕ) (l : List ℕ) : (ins x l).Perm (x :: l) := by
  induction l with
  | nil => simp [ins]
  | cons y ys ih =>
    unfold ins
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem insSort_perm (l : List ℕ) : (insSort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (ins_perm x (insSort xs)).trans (List.Perm.cons x ih)

/-- Pure `Nat` arithmetic on 5-tuples mod 3 for instant kernel `decide`. -/
def tupCode (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (a0, a1, a2, a3, a4) := t
  (a0 % 3) + 3 * ((a1 % 3) + 3 * ((a2 % 3) + 3 * ((a3 % 3) + 3 * (a4 % 3))))

def tupNeg (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (a0, a1, a2, a3, a4) := t
  ((3 - a0 % 3) % 3, (3 - a1 % 3) % 3, (3 - a2 % 3) % 3, (3 - a3 % 3) % 3, (3 - a4 % 3) % 3)

def tupAdd (t u : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (a0, a1, a2, a3, a4) := t
  let (b0, b1, b2, b3, b4) := u
  ((a0 + b0) % 3, (a1 + b1) % 3, (a2 + b2) % 3, (a3 + b3) % 3, (a4 + b4) % 3)

def tupSub (t u : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (a0, a1, a2, a3, a4) := t
  let (b0, b1, b2, b3, b4) := u
  ((a0 + 3 - b0 % 3) % 3, (a1 + 3 - b1 % 3) % 3, (a2 + 3 - b2 % 3) % 3,
   (a3 + 3 - b3 % 3) % 3, (a4 + 3 - b4 % 3) % 3)

/-- The 242 syndrome codes grouped into 33 short rows (each of length ≤ 10) so bucket checks stay shallow. -/
def golayRows : List (List ℕ) :=
  (List.range 11).map (fun x => [tupCode (dTuple x), tupCode (tupNeg (dTuple x))]) ++
  (List.range 11).map (fun x =>
    (List.range 11).filterMap (fun y =>
      if x = y then none else some (tupCode (tupSub (dTuple x) (dTuple y))))) ++
  (List.range 11).map (fun x =>
    (List.range 11).filterMap (fun y =>
      if x = y then none else
        some (tupCode (if x < y then tupAdd (dTuple x) (dTuple y) else tupNeg (tupAdd (dTuple x) (dTuple y))))))

/-- The 242 syndrome codes as a flat `List ℕ`. -/
def golayCodesNat : List ℕ := golayRows.flatten

/-- Elements of `golayCodesNat` in bucket `b` (`x / 32 = b`), computed per short row. -/
def golayBucket (b : ℕ) : List ℕ :=
  (golayRows.map fun r => r.filter fun x => x / 32 == b).flatten

private theorem golayRows_lt_256 :
    golayRows.all (fun r => r.all (fun x => decide (x < 256))) = true := by
  decide +kernel

private theorem golayBucket_sort_0 : insSort (golayBucket 0) = List.range' 1 31 := by decide +kernel
private theorem golayBucket_sort_1 : insSort (golayBucket 1) = List.range' 32 32 := by decide +kernel
private theorem golayBucket_sort_2 : insSort (golayBucket 2) = List.range' 64 32 := by decide +kernel
private theorem golayBucket_sort_3 : insSort (golayBucket 3) = List.range' 96 32 := by decide +kernel
private theorem golayBucket_sort_4 : insSort (golayBucket 4) = List.range' 128 32 := by decide +kernel
private theorem golayBucket_sort_5 : insSort (golayBucket 5) = List.range' 160 32 := by decide +kernel
private theorem golayBucket_sort_6 : insSort (golayBucket 6) = List.range' 192 32 := by decide +kernel
private theorem golayBucket_sort_7 : insSort (golayBucket 7) = List.range' 224 19 := by decide +kernel

private theorem filter_flatten' {α : Type*} (p : α → Bool) (ls : List (List α)) :
    ls.flatten.filter p = (ls.map (List.filter p)).flatten := by
  induction ls with
  | nil => simp
  | cons r rs ih => simp [List.filter_append, ih]

private theorem perm_filter_split' {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons x ih

private theorem perm_buckets (k : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x / 32 < k) :
    l.Perm ((List.range k).flatMap fun b => l.filter fun x => x / 32 == b) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x xs => exact absurd (hl x (by simp)) (by omega)
  | succ k ih =>
    have hsplit := perm_filter_split' (fun x : ℕ => decide (x / 32 < k)) l
    have hlow : ∀ x ∈ l.filter (fun x => decide (x / 32 < k)), x / 32 < k := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have hhi : l.filter (fun x => !decide (x / 32 < k)) = l.filter (fun x => x / 32 == k) := by
      refine List.filter_congr fun x hx => ?_
      have hlt : x / 32 < k + 1 := hl x hx
      by_cases h : x / 32 < k
      · have hne : (x / 32 == k) = false := beq_false_of_ne (by omega)
        simp [h, hne]
      · have heq : (x / 32 == k) = true := beq_iff_eq.mpr (by omega)
        simp [h, heq]
    have hlow_eq : ∀ b ∈ List.range k,
        (l.filter (fun x => decide (x / 32 < k))).filter (fun x => x / 32 == b) =
        l.filter (fun x => x / 32 == b) := by
      intro b hb
      have hbk : b < k := List.mem_range.mp hb
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases h : x / 32 = b
      · simp [h, hbk]
      · have hne : (x / 32 == b) = false := beq_false_of_ne h
        simp [hne]
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hrec := ih (l.filter (fun x => decide (x / 32 < k))) hlow
    have hcongr : ((List.range k).flatMap fun b =>
        (l.filter (fun x => decide (x / 32 < k))).filter fun x => x / 32 == b) =
        ((List.range k).flatMap fun b => l.filter fun x => x / 32 == b) := by
      simp only [List.flatMap_def]
      congr 1
      exact List.map_congr_left hlow_eq
    rw [hcongr] at hrec
    rw [hhi] at hsplit
    exact hsplit.trans (hrec.append_right _)

/-- Perfection of the ternary Golay code: the 242 syndrome codes are a permutation of `{1, ..., 242}`. -/
private theorem golayCodesNat_perm : golayCodesNat.Perm (List.range' 1 242) := by
  have hlt : ∀ x ∈ golayCodesNat, x / 32 < 8 := by
    intro x hx
    have hall := List.all_eq_true.mp golayRows_lt_256
    obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hx
    have h256 : x < 256 := of_decide_eq_true (List.all_eq_true.mp (hall r hr) x hxr)
    omega
  have hbuck := perm_buckets 8 golayCodesNat hlt
  have h8 : ((List.range 8).flatMap fun b => golayCodesNat.filter fun x => x / 32 == b) =
      golayBucket 0 ++ golayBucket 1 ++ golayBucket 2 ++ golayBucket 3 ++
      golayBucket 4 ++ golayBucket 5 ++ golayBucket 6 ++ golayBucket 7 := by
    have hfb : ∀ b, golayCodesNat.filter (fun x => x / 32 == b) = golayBucket b := fun b =>
      filter_flatten' (fun x => x / 32 == b) golayRows
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    rw [hr8]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfb, List.append_assoc]
  rw [h8] at hbuck
  have hp0 : (golayBucket 0).Perm (List.range' 1 31) := golayBucket_sort_0 ▸ (insSort_perm _).symm
  have hp1 : (golayBucket 1).Perm (List.range' 32 32) := golayBucket_sort_1 ▸ (insSort_perm _).symm
  have hp2 : (golayBucket 2).Perm (List.range' 64 32) := golayBucket_sort_2 ▸ (insSort_perm _).symm
  have hp3 : (golayBucket 3).Perm (List.range' 96 32) := golayBucket_sort_3 ▸ (insSort_perm _).symm
  have hp4 : (golayBucket 4).Perm (List.range' 128 32) := golayBucket_sort_4 ▸ (insSort_perm _).symm
  have hp5 : (golayBucket 5).Perm (List.range' 160 32) := golayBucket_sort_5 ▸ (insSort_perm _).symm
  have hp6 : (golayBucket 6).Perm (List.range' 192 32) := golayBucket_sort_6 ▸ (insSort_perm _).symm
  have hp7 : (golayBucket 7).Perm (List.range' 224 19) := golayBucket_sort_7 ▸ (insSort_perm _).symm
  have hall_perm :
      (golayBucket 0 ++ golayBucket 1 ++ golayBucket 2 ++ golayBucket 3 ++
       golayBucket 4 ++ golayBucket 5 ++ golayBucket 6 ++ golayBucket 7).Perm
      (List.range' 1 31 ++ List.range' 32 32 ++ List.range' 64 32 ++ List.range' 96 32 ++
       List.range' 128 32 ++ List.range' 160 32 ++ List.range' 192 32 ++ List.range' 224 19) :=
    ((((((hp0.append hp1).append hp2).append hp3).append hp4).append hp5).append hp6).append hp7
  have hcat :
      List.range' 1 31 ++ List.range' 32 32 ++ List.range' 64 32 ++ List.range' 96 32 ++
      List.range' 128 32 ++ List.range' 160 32 ++ List.range' 192 32 ++ List.range' 224 19 =
      List.range' 1 242 := by
    have hr : ∀ s a b, List.range' s a ++ List.range' (s + a) b = List.range' s (a + b) := fun s a b => by
      simp
    rw [show (32 : ℕ) = 1 + 31 from rfl, hr]
    rw [show (64 : ℕ) = 1 + (31 + 32) from rfl, hr]
    rw [show (96 : ℕ) = 1 + (31 + 32 + 32) from rfl, hr]
    rw [show (128 : ℕ) = 1 + (31 + 32 + 32 + 32) from rfl, hr]
    rw [show (160 : ℕ) = 1 + (31 + 32 + 32 + 32 + 32) from rfl, hr]
    rw [show (192 : ℕ) = 1 + (31 + 32 + 32 + 32 + 32 + 32) from rfl, hr]
    rw [show (224 : ℕ) = 1 + (31 + 32 + 32 + 32 + 32 + 32 + 32) from rfl, hr]
  rw [hcat] at hall_perm
  exact hbuck.trans hall_perm

private theorem zmod3_neg_val (x : ℕ) : (-(x : ZMod 3)).val = (3 - x % 3) % 3 := by
  have h1 : (x : ZMod 3) = ((x % 3 : ℕ) : ZMod 3) := by rw [← ZMod.natCast_mod]
  rw [h1]
  have hm : x % 3 < 3 := Nat.mod_lt x (by omega)
  interval_cases (x % 3) <;> decide

private theorem zmod3_add_val (x y : ℕ) : ((x : ZMod 3) + (y : ZMod 3)).val = (x + y) % 3 := by
  rw [← Nat.cast_add, ZMod.val_natCast]

private theorem zmod3_sub_val (x y : ℕ) : ((x : ZMod 3) - (y : ZMod 3)).val = (x + 3 - y % 3) % 3 := by
  have h1 : (y : ZMod 3) = ((y % 3 : ℕ) : ZMod 3) := by rw [← ZMod.natCast_mod]
  have h2 : (x : ZMod 3) = ((x % 3 : ℕ) : ZMod 3) := by rw [← ZMod.natCast_mod]
  rw [h1, h2]
  have hx : x % 3 < 3 := Nat.mod_lt x (by omega)
  have hy : y % 3 < 3 := Nat.mod_lt y (by omega)
  have hmod : (x + 3 - y % 3) % 3 = (x % 3 + 3 - y % 3) % 3 := by omega
  rw [hmod]
  interval_cases (x % 3) <;> interval_cases (y % 3) <;> decide

private theorem code3_dVec (x : ℕ) (hx : x < 11) :
    code3 (dVec (x : ZMod 11)) = tupCode (dTuple x) := by
  have hval : ((x : ZMod 11)).val = x := ZMod.val_natCast_of_lt hx
  simp only [code3, dVec, hval, tupCode, ZMod.val_natCast]

private theorem code3_neg_dVec (x : ℕ) (hx : x < 11) :
    code3 (-dVec (x : ZMod 11)) = tupCode (tupNeg (dTuple x)) := by
  have hval : ((x : ZMod 11)).val = x := ZMod.val_natCast_of_lt hx
  simp only [code3, Pi.neg_apply, dVec, hval, tupCode, tupNeg, zmod3_neg_val, Nat.mod_mod]

private theorem code3_sub_dVec (x y : ℕ) (hx : x < 11) (hy : y < 11) :
    code3 (dVec (x : ZMod 11) - dVec (y : ZMod 11)) = tupCode (tupSub (dTuple x) (dTuple y)) := by
  have hx' : ((x : ZMod 11)).val = x := ZMod.val_natCast_of_lt hx
  have hy' : ((y : ZMod 11)).val = y := ZMod.val_natCast_of_lt hy
  simp only [code3, Pi.sub_apply, dVec, hx', hy', tupCode, tupSub, zmod3_sub_val, Nat.mod_mod]

private theorem code3_add_dVec (x y : ℕ) (hx : x < 11) (hy : y < 11) :
    code3 (dVec (x : ZMod 11) + dVec (y : ZMod 11)) = tupCode (tupAdd (dTuple x) (dTuple y)) := by
  have hx' : ((x : ZMod 11)).val = x := ZMod.val_natCast_of_lt hx
  have hy' : ((y : ZMod 11)).val = y := ZMod.val_natCast_of_lt hy
  simp only [code3, Pi.add_apply, dVec, hx', hy', tupCode, tupAdd, zmod3_add_val, Nat.mod_mod]

private theorem code3_neg_add_dVec (x y : ℕ) (hx : x < 11) (hy : y < 11) :
    code3 (-(dVec (x : ZMod 11) + dVec (y : ZMod 11))) = tupCode (tupNeg (tupAdd (dTuple x) (dTuple y))) := by
  have hx' : ((x : ZMod 11)).val = x := ZMod.val_natCast_of_lt hx
  have hy' : ((y : ZMod 11)).val = y := ZMod.val_natCast_of_lt hy
  simp only [code3, Pi.neg_apply, Pi.add_apply, dVec, hx', hy', tupCode, tupNeg, tupAdd,
    ← Nat.cast_add, zmod3_neg_val, Nat.mod_mod]

private theorem sum_c3_dot5_eq_zero (a : Fin 5 → ZMod 3) (ha : a ≠ 0) :
    ∑ v : Fin 5 → ZMod 3, c3 (dot5 a v) = 0 := by
  have hk : ∃ k : Fin 5, a k ≠ 0 := by
    by_contra! hall
    exact ha (funext hall)
  obtain ⟨k₀, hk₀⟩ := hk
  let e : Fin 5 → ZMod 3 := fun k => if k = k₀ then 1 else 0
  have he : dot5 a e = a k₀ := by simp [dot5, e]
  have hshift1 : ∑ v : Fin 5 → ZMod 3, c3 (dot5 a (v + e)) = ∑ v : Fin 5 → ZMod 3, c3 (dot5 a v) :=
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl
  have hshift2 : ∑ v : Fin 5 → ZMod 3, c3 (dot5 a (v + e + e)) = ∑ v : Fin 5 → ZMod 3, c3 (dot5 a v) :=
    Fintype.sum_equiv (Equiv.addRight (e + e))
      (fun v => c3 (dot5 a (v + e + e))) (fun v => c3 (dot5 a v))
      (fun v => by change c3 (dot5 a (v + e + e)) = c3 (dot5 a (v + (e + e))); rw [add_assoc])
  have h3 : (3 : ℝ) * ∑ v : Fin 5 → ZMod 3, c3 (dot5 a v) = 0 := by
    calc (3 : ℝ) * ∑ v : Fin 5 → ZMod 3, c3 (dot5 a v)
        = (∑ v : Fin 5 → ZMod 3, c3 (dot5 a v)) +
          (∑ v : Fin 5 → ZMod 3, c3 (dot5 a (v + e))) +
          (∑ v : Fin 5 → ZMod 3, c3 (dot5 a (v + e + e))) := by rw [hshift1, hshift2]; ring
      _ = ∑ v : Fin 5 → ZMod 3, (c3 (dot5 a v) + c3 (dot5 a (v + e)) + c3 (dot5 a (v + e + e))) := by
          simp only [← Finset.sum_add_distrib]
      _ = ∑ _v : Fin 5 → ZMod 3, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [dot5_add, dot5_add, dot5_add, he]
          exact c3_sum_shift (dot5 a v) (a k₀) hk₀
      _ = 0 := by simp
  linarith

private theorem list_sum_range_eq_fin {n : ℕ} (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private theorem list_sum_flatMap {α : Type*} (l : List α) (g : α → List ℝ) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_map_filterMap_sum {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p]
    (g : α → ℝ) :
    ((l.filterMap fun y => if p y then none else some (g y))).sum =
      (l.map fun y => if p y then 0 else g y).sum := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    by_cases h : p y <;> simp [h, ih]

private theorem golayCodesNat_char_sum (a : Fin 5 → ZMod 3) (ha : a ≠ 0) :
    (golayCodesNat.map fun n => c3 (dot5 a (decode3 n))).sum = -1 := by
  have hsum_perm : (golayCodesNat.map fun n => c3 (dot5 a (decode3 n))).sum =
      ((List.range' 1 242).map fun n => c3 (dot5 a (decode3 n))).sum :=
    (golayCodesNat_perm.map (fun n => c3 (dot5 a (decode3 n)))).sum_eq
  have hcons : 0 :: List.range' 1 242 = List.range 243 := by
    rw [List.range_eq_range']
    rfl
  have hfull : ((List.range 243).map fun n => c3 (dot5 a (decode3 n))).sum =
      ∑ v : Fin 5 → ZMod 3, c3 (dot5 a v) := by
    rw [list_sum_range_eq_fin]
    exact Fintype.sum_equiv equiv243 _ _ fun _ => rfl
  have h0 : c3 (dot5 a (decode3 0)) = 1 := by
    simp [decode3_zero, dot5_zero, c3_zero]
  have hsplit : ((List.range 243).map fun n => c3 (dot5 a (decode3 n))).sum =
      1 + ((List.range' 1 242).map fun n => c3 (dot5 a (decode3 n))).sum := by
    rw [← hcons, List.map_cons, List.sum_cons, h0]
  rw [hsum_perm]
  linarith [sum_c3_dot5_eq_zero a ha]

/-! ### Reindexing and modular block-matrix lemmas -/

/-- Equivalence `Fin 11 ≃ ZMod 11`. -/
def equiv11 : Fin 11 ≃ ZMod 11 where
  toFun i := (i.val : ZMod 11)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

/-- Equivalence `Fin 22 ≃ ZMod 11 ⊕ ZMod 11`. -/
def equiv22 : Fin 22 ≃ ZMod 11 ⊕ ZMod 11 where
  toFun i := if h : i.val < 11 then Sum.inl (i.val : ZMod 11) else Sum.inr ((i.val - 11 : ℕ) : ZMod 11)
  invFun s := match s with
    | Sum.inl x => ⟨x.val, by have := x.val_lt; omega⟩
    | Sum.inr x => ⟨x.val + 11, by have := x.val_lt; omega⟩
  left_inv i := by
    have hi : i.val < 22 := i.isLt
    ext
    dsimp only
    split_ifs with h <;> dsimp only
    · exact ZMod.val_natCast_of_lt h
    · have h2 : i.val - 11 < 11 := by omega
      rw [ZMod.val_natCast_of_lt h2]; omega
  right_inv s := by
    cases s with
    | inl x =>
      have hx : x.val < 11 := x.val_lt
      simp only [hx, dite_true, ZMod.natCast_zmod_val]
    | inr x =>
      have hx : ¬ x.val + 11 < 11 := by omega
      simp only [hx, dite_false, Nat.add_sub_cancel, ZMod.natCast_zmod_val]

private theorem submatrix_mul_equiv' {α β : Type*} [Fintype α] [Fintype β]
    (M N : Matrix β β ℝ) (e : α ≃ β) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem trace_submatrix_equiv' {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β β ℝ) (e : α ≃ β) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem sum_range11_eq_zmod11 (f : ZMod 11 → ℝ) :
    ((List.range 11).map fun x : ℕ => f (x : ZMod 11)).sum = ∑ x : ZMod 11, f x := by
  rw [list_sum_range_eq_fin (fun x : ℕ => f (x : ZMod 11))]
  exact Fintype.sum_equiv equiv11 _ _ fun _ => rfl

/-- Matching the character sum over `ZMod 11` with `golayCodesNat`. -/
private theorem sum_golay_match (a : Fin 5 → ZMod 3) :
    (∑ x : ZMod 11, (c3 (dualWord a x) + c3 (-dualWord a x))) +
    (∑ x : ZMod 11, ∑ y : ZMod 11, if x = y then 0 else c3 (dualWord a x - dualWord a y)) +
    (∑ x : ZMod 11, ∑ y : ZMod 11, if x = y then 0 else
      c3 (if x.val < y.val then dualWord a x + dualWord a y else -(dualWord a x + dualWord a y))) =
    (golayCodesNat.map fun n => c3 (dot5 a (decode3 n))).sum := by
  let f : ℕ → ℝ := fun n => c3 (dot5 a (decode3 n))
  have hflat : golayCodesNat =
      (List.range 11).flatMap (fun x => [tupCode (dTuple x), tupCode (tupNeg (dTuple x))]) ++
      (List.range 11).flatMap (fun x =>
        (List.range 11).filterMap (fun y =>
          if x = y then none else some (tupCode (tupSub (dTuple x) (dTuple y))))) ++
      (List.range 11).flatMap (fun x =>
        (List.range 11).filterMap (fun y =>
          if x = y then none else
            some (tupCode (if x < y then tupAdd (dTuple x) (dTuple y)
              else tupNeg (tupAdd (dTuple x) (dTuple y)))))) := by
    simp only [golayCodesNat, golayRows, List.flatten_append, List.flatMap_def]
  rw [hflat]
  simp only [List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap]
  have h1 : ((List.range 11).map fun x =>
      (([tupCode (dTuple x), tupCode (tupNeg (dTuple x))].map f).sum)).sum =
      ∑ x : ZMod 11, (c3 (dualWord a x) + c3 (-dualWord a x)) := by
    rw [← sum_range11_eq_zmod11]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hx11 : x < 11 := List.mem_range.mp hx
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, f]
    rw [← code3_dVec x hx11, ← code3_neg_dVec x hx11, decode3_code3, decode3_code3, dot5_neg]
    rfl
  have h2 : ((List.range 11).map fun x =>
      (((List.range 11).filterMap fun y =>
          if x = y then none else some (tupCode (tupSub (dTuple x) (dTuple y)))).map f).sum).sum =
      ∑ x : ZMod 11, ∑ y : ZMod 11, if x = y then 0 else c3 (dualWord a x - dualWord a y) := by
    rw [← sum_range11_eq_zmod11]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hx11 : x < 11 := List.mem_range.mp hx
    have hfm : ((List.range 11).filterMap fun y =>
          if x = y then none else some (tupCode (tupSub (dTuple x) (dTuple y)))).map f =
        (List.range 11).filterMap fun y =>
          if x = y then none else some (f (tupCode (tupSub (dTuple x) (dTuple y)))) := by
      rw [List.map_filterMap]
      congr 1; funext y
      split_ifs <;> rfl
    rw [hfm, list_map_filterMap_sum, ← sum_range11_eq_zmod11]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    have hy11 : y < 11 := List.mem_range.mp hy
    have hxy : (x = y) ↔ ((x : ZMod 11) = (y : ZMod 11)) := by
      constructor
      · rintro rfl; rfl
      · intro h
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hx11, ZMod.val_natCast_of_lt hy11] at this
    by_cases h : x = y
    · simp [h]
    · have hz : (x : ZMod 11) ≠ (y : ZMod 11) := mt hxy.mpr h
      simp only [h, hz, ite_false, f]
      rw [← code3_sub_dVec x y hx11 hy11, decode3_code3, dot5_sub]
      rfl
  have h3 : ((List.range 11).map fun x =>
      (((List.range 11).filterMap fun y =>
          if x = y then none else
            some (tupCode (if x < y then tupAdd (dTuple x) (dTuple y)
              else tupNeg (tupAdd (dTuple x) (dTuple y))))).map f).sum).sum =
      ∑ x : ZMod 11, ∑ y : ZMod 11, if x = y then 0 else
        c3 (if x.val < y.val then dualWord a x + dualWord a y else -(dualWord a x + dualWord a y)) := by
    rw [← sum_range11_eq_zmod11]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hx11 : x < 11 := List.mem_range.mp hx
    have hfm : ((List.range 11).filterMap fun y =>
          if x = y then none else
            some (tupCode (if x < y then tupAdd (dTuple x) (dTuple y)
              else tupNeg (tupAdd (dTuple x) (dTuple y))))).map f =
        (List.range 11).filterMap fun y =>
          if x = y then none else
            some (f (tupCode (if x < y then tupAdd (dTuple x) (dTuple y)
              else tupNeg (tupAdd (dTuple x) (dTuple y))))) := by
      rw [List.map_filterMap]
      congr 1; funext y
      split_ifs <;> rfl
    rw [hfm, list_map_filterMap_sum, ← sum_range11_eq_zmod11]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    have hy11 : y < 11 := List.mem_range.mp hy
    have hxval : ((x : ZMod 11)).val = x := ZMod.val_natCast_of_lt hx11
    have hyval : ((y : ZMod 11)).val = y := ZMod.val_natCast_of_lt hy11
    have hxy : (x = y) ↔ ((x : ZMod 11) = (y : ZMod 11)) := by
      constructor
      · rintro rfl; rfl
      · intro h
        have := congrArg ZMod.val h
        rwa [hxval, hyval] at this
    by_cases h : x = y
    · simp [h]
    · have hz : (x : ZMod 11) ≠ (y : ZMod 11) := mt hxy.mpr h
      simp only [h, hz, ite_false, hxval, hyval, f]
      split_ifs
      · rw [← code3_add_dVec x y hx11 hy11, decode3_code3, dot5_add]; rfl
      · rw [← code3_neg_add_dVec x y hx11 hy11, decode3_code3, dot5_neg, dot5_add]; rfl
  rw [h1, h2, h3]

/-- Generic block conjugation of `A = fromBlocks 0 (-K) K 0` by `fromBlocks C (-D) D C`. -/
private theorem conj_A_blocks {α : Type*} [Fintype α] [DecidableEq α] (C D K : Matrix α α ℝ) :
    Matrix.fromBlocks C (-D) D C * Matrix.fromBlocks 0 (-K) K 0 * Matrix.fromBlocks C D (-D) C =
      Matrix.fromBlocks (-(D * K * C) + C * K * D) (-(C * K * C + D * K * D))
        (C * K * C + D * K * D) (-(D * K * C) + C * K * D) := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, zero_add, add_zero,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  congr 1 <;> abel

/-- Generic block conjugation of `B = fromBlocks Gr Gi Gi (-Gr)` by `fromBlocks C (-D) D C`. -/
private theorem conj_B_blocks {α : Type*} [Fintype α] [DecidableEq α] (C D Gr Gi : Matrix α α ℝ) :
    Matrix.fromBlocks C (-D) D C * Matrix.fromBlocks Gr Gi Gi (-Gr) * Matrix.fromBlocks C D (-D) C =
      Matrix.fromBlocks
        (C * Gr * C - D * Gi * C - C * Gi * D - D * Gr * D)
        (C * Gr * D - D * Gi * D + C * Gi * C + D * Gr * C)
        (C * Gr * D - D * Gi * D + C * Gi * C + D * Gr * C)
        (-(C * Gr * C - D * Gi * C - C * Gi * D - D * Gr * D)) := by
  simp only [Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.add_mul, Matrix.mul_assoc]
  congr 1 <;> abel

/-- Trace of the rotated `A`-block part: `2 ∑_{x ≠ y} c3 (c x - c y)`. -/
private theorem trace_A_rot (c : ZMod 11 → ZMod 3) :
    let A_mat : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := Matrix.fromBlocks 0 (-KReal) KReal 0
    (A_mat * (rotMat c * A_mat * (rotMat c)ᵀ)).trace =
      2 * ∑ x : ZMod 11, ∑ y : ZMod 11, if x = y then 0 else c3 (c x - c y) := by
  intro A_mat
  set C : Matrix (ZMod 11) (ZMod 11) ℝ := diagonal fun x => c3 (c x)
  set D : Matrix (ZMod 11) (ZMod 11) ℝ := diagonal fun x => s3 (c x)
  have hRc : rotMat c = Matrix.fromBlocks C (-D) D C := rfl
  have hRcT : (rotMat c)ᵀ = Matrix.fromBlocks C D (-D) C := by
    rw [hRc, Matrix.fromBlocks_transpose, transpose_neg, diagonal_transpose, diagonal_transpose]
  let X : Matrix (ZMod 11) (ZMod 11) ℝ := -(D * KReal * C) + C * KReal * D
  let Y : Matrix (ZMod 11) (ZMod 11) ℝ := C * KReal * C + D * KReal * D
  have hAc : rotMat c * A_mat * (rotMat c)ᵀ = Matrix.fromBlocks X (-Y) Y X := by
    rw [hRcT, hRc]
    exact conj_A_blocks C D KReal
  rw [hAc]
  simp only [A_mat, Matrix.fromBlocks_multiply, Matrix.zero_mul, zero_add, add_zero,
    Matrix.neg_mul, Matrix.mul_neg, trace_fromBlocks', Matrix.trace_neg]
  have htrY : -(KReal * Y).trace = ∑ x : ZMod 11, ∑ y : ZMod 11, if x = y then 0 else c3 (c x - c y) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hY : Y y x = c3 (c y) * KReal y x * c3 (c x) + s3 (c y) * KReal y x * s3 (c x) := by
      simp [Y, C, D, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hKskew : KReal y x = -KReal x y := by
      have := congrFun₂ KReal_transpose x y
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    rw [hY, hKskew]
    have halg : -(KReal x y * (c3 (c y) * -KReal x y * c3 (c x) +
        s3 (c y) * -KReal x y * s3 (c x))) =
        (KReal x y * KReal x y) * (c3 (c x) * c3 (c y) + s3 (c x) * s3 (c y)) := by ring
    rw [halg, KReal_sq_entry x y, ← c3_sub]
    split_ifs <;> simp
  linarith

/-- Trace of the rotated `B`-block part. -/
private theorem trace_B_rot (Gr Gi : Matrix (ZMod 11) (ZMod 11) ℝ)
    (hGrT : Grᵀ = Gr) (hGiT : Giᵀ = Gi)
    (hGsq : ∀ x y : ZMod 11, Gr x y ^ 2 + Gi x y ^ 2 = if x = y then 2 else 1)
    (c : ZMod 11 → ZMod 3) :
    let B_mat : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := Matrix.fromBlocks Gr Gi Gi (-Gr)
    (B_mat * (rotMat c * B_mat * (rotMat c)ᵀ)).trace =
      2 * ((∑ x : ZMod 11, (c3 (c x) + c3 (-c x))) +
           ∑ x : ZMod 11, ∑ y : ZMod 11, if x = y then 0 else
             c3 (if x.val < y.val then c x + c y else -(c x + c y))) := by
  intro B_mat
  set C : Matrix (ZMod 11) (ZMod 11) ℝ := diagonal fun x => c3 (c x)
  set D : Matrix (ZMod 11) (ZMod 11) ℝ := diagonal fun x => s3 (c x)
  have hRc : rotMat c = Matrix.fromBlocks C (-D) D C := rfl
  have hRcT : (rotMat c)ᵀ = Matrix.fromBlocks C D (-D) C := by
    rw [hRc, Matrix.fromBlocks_transpose, transpose_neg, diagonal_transpose, diagonal_transpose]
  let U : Matrix (ZMod 11) (ZMod 11) ℝ := C * Gr * C - D * Gi * C - C * Gi * D - D * Gr * D
  let V : Matrix (ZMod 11) (ZMod 11) ℝ := C * Gr * D - D * Gi * D + C * Gi * C + D * Gr * C
  have hBc : rotMat c * B_mat * (rotMat c)ᵀ = Matrix.fromBlocks U V V (-U) := by
    rw [hRcT, hRc]
    exact conj_B_blocks C D Gr Gi
  rw [hBc]
  simp only [B_mat, Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    trace_fromBlocks', Matrix.trace_add]
  have hmain : (Gr * U).trace + (Gi * V).trace =
      ∑ x : ZMod 11, ∑ y : ZMod 11, (if x = y then (2 : ℝ) else 1) * c3 (c x + c y) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hGrxy : Gr y x = Gr x y := congrFun₂ hGrT x y
    have hGixy : Gi y x = Gi x y := congrFun₂ hGiT x y
    have hU : U y x = c3 (c y) * Gr x y * c3 (c x) - s3 (c y) * Gi x y * c3 (c x) -
        c3 (c y) * Gi x y * s3 (c x) - s3 (c y) * Gr x y * s3 (c x) := by
      simp [U, C, D, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hGrxy, hGixy]
    have hV : V y x = c3 (c y) * Gr x y * s3 (c x) - s3 (c y) * Gi x y * s3 (c x) +
        c3 (c y) * Gi x y * c3 (c x) + s3 (c y) * Gr x y * c3 (c x) := by
      simp [V, C, D, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hGrxy, hGixy]
    rw [hU, hV]
    have halg : Gr x y * (c3 (c y) * Gr x y * c3 (c x) - s3 (c y) * Gi x y * c3 (c x) -
        c3 (c y) * Gi x y * s3 (c x) - s3 (c y) * Gr x y * s3 (c x)) +
        Gi x y * (c3 (c y) * Gr x y * s3 (c x) - s3 (c y) * Gi x y * s3 (c x) +
        c3 (c y) * Gi x y * c3 (c x) + s3 (c y) * Gr x y * c3 (c x)) =
        (Gr x y ^ 2 + Gi x y ^ 2) * (c3 (c x) * c3 (c y) - s3 (c x) * s3 (c y)) := by ring
    rw [halg, hGsq x y, ← c3_add]
  have hsplit2 : (∑ x : ZMod 11, ∑ y : ZMod 11, (if x = y then (2 : ℝ) else 1) * c3 (c x + c y)) =
      (∑ x : ZMod 11, (c3 (c x) + c3 (-c x))) +
      ∑ x : ZMod 11, ∑ y : ZMod 11, if x = y then 0 else
        c3 (if x.val < y.val then c x + c y else -(c x + c y)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    simp only [ite_true]
    have hdiag : (2 : ℝ) * c3 (c x + c x) = c3 (c x) + c3 (-c x) := by
      rw [c3_twice, c3_neg]; ring
    have hoff : ∑ y ∈ Finset.univ.erase x, (if x = y then (2 : ℝ) else 1) * c3 (c x + c y) =
        ∑ y ∈ Finset.univ.erase x, if x = y then 0 else
          c3 (if x.val < y.val then c x + c y else -(c x + c y)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      simp only [hne, ite_false, one_mul]
      split_ifs
      · rfl
      · rw [c3_neg]
    linarith
  linarith

/-- Cross-term vanishing between `A`-block and `B`-block under `rotMat c` conjugation. -/
private theorem trace_S0_split (Gr Gi : Matrix (ZMod 11) (ZMod 11) ℝ) (c : ZMod 11 → ZMod 3) :
    let A_mat : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := Matrix.fromBlocks 0 (-KReal) KReal 0
    let B_mat : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := Matrix.fromBlocks Gr Gi Gi (-Gr)
    ((A_mat + B_mat) * (rotMat c * (A_mat + B_mat) * (rotMat c)ᵀ)).trace =
      (A_mat * (rotMat c * A_mat * (rotMat c)ᵀ)).trace +
      (B_mat * (rotMat c * B_mat * (rotMat c)ᵀ)).trace := by
  intro A_mat B_mat
  set C : Matrix (ZMod 11) (ZMod 11) ℝ := diagonal fun x => c3 (c x)
  set D : Matrix (ZMod 11) (ZMod 11) ℝ := diagonal fun x => s3 (c x)
  have hRc : rotMat c = Matrix.fromBlocks C (-D) D C := rfl
  have hRcT : (rotMat c)ᵀ = Matrix.fromBlocks C D (-D) C := by
    rw [hRc, Matrix.fromBlocks_transpose, transpose_neg, diagonal_transpose, diagonal_transpose]
  let X : Matrix (ZMod 11) (ZMod 11) ℝ := -(D * KReal * C) + C * KReal * D
  let Y : Matrix (ZMod 11) (ZMod 11) ℝ := C * KReal * C + D * KReal * D
  have hAc : rotMat c * A_mat * (rotMat c)ᵀ = Matrix.fromBlocks X (-Y) Y X := by
    rw [hRcT, hRc]
    exact conj_A_blocks C D KReal
  let U : Matrix (ZMod 11) (ZMod 11) ℝ := C * Gr * C - D * Gi * C - C * Gi * D - D * Gr * D
  let V : Matrix (ZMod 11) (ZMod 11) ℝ := C * Gr * D - D * Gi * D + C * Gi * C + D * Gr * C
  have hBc : rotMat c * B_mat * (rotMat c)ᵀ = Matrix.fromBlocks U V V (-U) := by
    rw [hRcT, hRc]
    exact conj_B_blocks C D Gr Gi
  have hconj : rotMat c * (A_mat + B_mat) * (rotMat c)ᵀ =
      rotMat c * A_mat * (rotMat c)ᵀ + rotMat c * B_mat * (rotMat c)ᵀ := by
    simp only [mul_add, add_mul]
  rw [hconj]
  have hexp : (A_mat + B_mat) * (rotMat c * A_mat * (rotMat c)ᵀ + rotMat c * B_mat * (rotMat c)ᵀ) =
      A_mat * (rotMat c * A_mat * (rotMat c)ᵀ) +
      A_mat * (rotMat c * B_mat * (rotMat c)ᵀ) +
      B_mat * (rotMat c * A_mat * (rotMat c)ᵀ) +
      B_mat * (rotMat c * B_mat * (rotMat c)ᵀ) := by
    simp only [add_mul, mul_add]; abel
  rw [hexp]
  simp only [Matrix.trace_add]
  have hAB : (A_mat * (rotMat c * B_mat * (rotMat c)ᵀ)).trace = 0 := by
    rw [hBc]; exact trace_ortho_AB 0 KReal U V
  have hBA : (B_mat * (rotMat c * A_mat * (rotMat c)ᵀ)).trace = 0 := by
    rw [hAc]; exact trace_ortho_BA X Y Gr Gi
  rw [hAB, hBA]; ring

end Golay

/-- There are 243 subspaces of dimension 11 in `ℝ ^ 22` whose pairwise squared chordal distances are all `243 / 44`. -/
theorem packing_golay :
    ∃ P : Fin 243 → Matrix (Fin 22) (Fin 22) ℝ,
      (∀ i, IsProj 11 (P i)) ∧ ∀ i j, i ≠ j → chordalSq 11 (P i) (P j) = 243 / 44 := by
  obtain ⟨gr, gi, hgr_even, hgi_even, hgi0, hgr0, hunit, hauto⟩ := Golay.exists_flat_g
  let K : Matrix (ZMod 11) (ZMod 11) ℝ := Golay.KReal
  let Gr : Matrix (ZMod 11) (ZMod 11) ℝ := Matrix.of fun x y => gr (x - y)
  let Gi : Matrix (ZMod 11) (ZMod 11) ℝ := Matrix.of fun x y => gi (x - y)
  have hGrT : Grᵀ = Gr := by
    ext x y; simp only [transpose_apply, Gr, Matrix.of_apply]
    rw [show y - x = -(x - y) by ring, hgr_even]
  have hGiT : Giᵀ = Gi := by
    ext x y; simp only [transpose_apply, Gi, Matrix.of_apply]
    rw [show y - x = -(x - y) by ring, hgi_even]
  have hKT : Kᵀ = -K := Golay.KReal_transpose
  have hKGr : K * Gr = Gr * K := Golay.circulant_comm (fun t => (Golay.kFun t : ℝ)) gr
  have hKGi : K * Gi = Gi * K := Golay.circulant_comm (fun t => (Golay.kFun t : ℝ)) gi
  have hGrGi : Gr * Gi = Gi * Gr := Golay.circulant_comm gr gi
  have hGsq_entry : ∀ x y : ZMod 11, Gr x y ^ 2 + Gi x y ^ 2 = if x = y then 2 else 1 := by
    intro x y
    simp only [Gr, Gi, Matrix.of_apply]
    by_cases h : x = y
    · subst h; simp [hgi0, hgr0]
    · simp only [h, ite_false]
      exact hunit (x - y) (sub_ne_zero.mpr h)
  have hGmul : ∀ x y : ZMod 11, (Gr * Gr + Gi * Gi) x y = if x = y then 12 else 1 := by
    intro x y
    simp only [Matrix.add_apply, Matrix.mul_apply, Gr, Gi, Matrix.of_apply, ← Finset.sum_add_distrib]
    have hrew : ∑ z : ZMod 11, (gr (x - z) * gr (z - y) + gi (x - z) * gi (z - y)) =
        ∑ s : ZMod 11, (gr s * gr (s - (x - y)) + gi s * gi (s - (x - y))) := by
      refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun z => ?_
      rw [Equiv.subLeft_apply]
      have h3 : z - y = -((x - z) - (x - y)) := by ring
      rw [h3, hgr_even, hgi_even]
    rw [hrew]
    by_cases h : x = y
    · subst h
      simp only [sub_self, sub_zero, ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 11))]
      have h0 : gr 0 * gr 0 + gi 0 * gi 0 = 2 := by rw [hgi0]; nlinarith
      have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod 11), (gr s * gr s + gi s * gi s) = 10 := by
        have h1 : ∀ s ∈ Finset.univ.erase (0 : ZMod 11), gr s * gr s + gi s * gi s = 1 := fun s hs => by
          have := hunit s (Finset.ne_of_mem_erase hs)
          nlinarith
        rw [Finset.sum_congr rfl h1, Finset.sum_const]
        have hcard : (Finset.univ.erase (0 : ZMod 11)).card = 10 := by decide
        rw [hcard]; norm_num
      linarith
    · simp only [h, ite_false]
      exact hauto (x - y) (sub_ne_zero.mpr h)
  let A_mat : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := Matrix.fromBlocks 0 (-K) K 0
  let B_mat : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := Matrix.fromBlocks Gr Gi Gi (-Gr)
  let S0 : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := A_mat + B_mat
  have hS0_blocks : S0 = Matrix.fromBlocks Gr (Gi - K) (Gi + K) (-Gr) := by
    simp only [S0, A_mat, B_mat, Matrix.fromBlocks_add, zero_add]
    congr 1 <;> abel
  have hS0_symm : S0ᵀ = S0 := by
    rw [hS0_blocks, Matrix.fromBlocks_transpose]
    simp only [transpose_add, transpose_sub, transpose_neg, hGrT, hGiT, hKT]
    congr 1; abel
  have hS0_trace : S0.trace = 0 := by
    rw [hS0_blocks, Golay.trace_fromBlocks', Matrix.trace_neg, add_neg_cancel]
  have hS0_sq : S0 * S0 = (22 : ℝ) • (1 : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ) := by
    rw [hS0_blocks, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    have hdiag_block : Gr * Gr + (Gi - K) * (Gi + K) = (22 : ℝ) • (1 : Matrix (ZMod 11) (ZMod 11) ℝ) := by
      have h1 : Gr * Gr + (Gi - K) * (Gi + K) = (Gr * Gr + Gi * Gi) - K * K := by
        simp only [sub_mul, mul_add]
        rw [hKGi]
        abel
      rw [h1]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hGmul x y,
        K, Golay.KReal_mul_self x y]
      split_ifs <;> norm_num
    have hdiag_block2 : (Gi + K) * (Gi - K) + (-Gr) * (-Gr) = (22 : ℝ) • (1 : Matrix (ZMod 11) (ZMod 11) ℝ) := by
      have h1 : (Gi + K) * (Gi - K) + (-Gr) * (-Gr) = (Gr * Gr + Gi * Gi) - K * K := by
        simp only [add_mul, mul_sub, neg_mul, mul_neg, neg_neg]
        rw [hKGi]
        abel
      rw [h1]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hGmul x y,
        K, Golay.KReal_mul_self x y]
      split_ifs <;> norm_num
    have hoff1 : Gr * (Gi - K) + (Gi - K) * (-Gr) = 0 := by
      simp only [mul_sub, sub_mul, mul_neg]
      rw [hGrGi, hKGr]
      abel
    have hoff2 : (Gi + K) * Gr + (-Gr) * (Gi + K) = 0 := by
      simp only [add_mul, mul_add, neg_mul]
      rw [hGrGi, hKGr]
      abel
    simp only [hdiag_block, hdiag_block2, hoff1, hoff2, smul_zero]
  let S : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := (1 / √22) • S0
  have h22 : √22 * √22 = (22 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hS_symm : Sᵀ = S := by simp [S, transpose_smul, hS0_symm]
  have hS_trace : S.trace = 0 := by simp [S, trace_smul, hS0_trace]
  have hS_sq : S * S = 1 := by
    simp only [S, smul_mul_smul_comm, hS0_sq, smul_smul]
    have : (1 / √22 * (1 / √22) * 22 : ℝ) = 1 := by
      have hne : √22 ≠ 0 := by positivity
      field_simp
      linarith
    rw [this, one_smul]
  let P0 : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ := (1 / 2 : ℝ) • (1 + S)
  have hP0_symm : P0ᵀ = P0 := by simp [P0, transpose_smul, transpose_add, hS_symm]
  have hP0_idem : P0 * P0 = P0 := by
    simp only [P0, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hS_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have h1tr_22 : (1 : Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ).trace = 22 := by
    rw [← Matrix.fromBlocks_one, Golay.trace_fromBlocks']
    simp [Matrix.trace_one]
    norm_num
  have hP0_trace : P0.trace = 11 := by
    simp [P0, trace_smul, trace_add, h1tr_22, hS_trace]
    norm_num
  let Q : (Fin 5 → ZMod 3) → Matrix (ZMod 11 ⊕ ZMod 11) (ZMod 11 ⊕ ZMod 11) ℝ :=
    fun a => Golay.rotMat (Golay.dualWord a) * P0 * (Golay.rotMat (Golay.dualWord a))ᵀ
  let P : Fin 243 → Matrix (Fin 22) (Fin 22) ℝ :=
    fun i => (Q (Golay.equiv243 i)).submatrix Golay.equiv22 Golay.equiv22
  have hR_orth : ∀ c, Golay.rotMat c * (Golay.rotMat c)ᵀ = 1 := fun c => by
    rw [Golay.rotMat_transpose, Golay.rotMat_mul, add_neg_cancel, Golay.rotMat_zero]
  have hR_orth' : ∀ c, (Golay.rotMat c)ᵀ * Golay.rotMat c = 1 := fun c => by
    rw [Golay.rotMat_transpose, Golay.rotMat_mul, neg_add_cancel, Golay.rotMat_zero]
  have hS0_pair_trace : ∀ a : Fin 5 → ZMod 3, a ≠ 0 →
      (S0 * (Golay.rotMat (Golay.dualWord a) * S0 * (Golay.rotMat (Golay.dualWord a))ᵀ)).trace = -2 := by
    intro a ha
    have h1 := Golay.trace_S0_split Gr Gi (Golay.dualWord a)
    have h2 := Golay.trace_A_rot (Golay.dualWord a)
    have h3 := Golay.trace_B_rot Gr Gi hGrT hGiT hGsq_entry (Golay.dualWord a)
    have h4 := Golay.sum_golay_match a
    have h5 := Golay.golayCodesNat_char_sum a ha
    change ((A_mat + B_mat) * (Golay.rotMat (Golay.dualWord a) * (A_mat + B_mat) *
      (Golay.rotMat (Golay.dualWord a))ᵀ)).trace = -2
    linarith
  refine ⟨P, ?_, ?_⟩
  · intro i
    let a := Golay.equiv243 i
    let R := Golay.rotMat (Golay.dualWord a)
    have hQ_symm : (Q a)ᵀ = Q a := by
      simp only [Q, transpose_mul, transpose_transpose, hP0_symm, Matrix.mul_assoc]
    have hQ_idem : Q a * Q a = Q a := by
      change (R * P0 * Rᵀ) * (R * P0 * Rᵀ) = R * P0 * Rᵀ
      calc (R * P0 * Rᵀ) * (R * P0 * Rᵀ)
          = R * P0 * (Rᵀ * R) * P0 * Rᵀ := by simp only [Matrix.mul_assoc]
        _ = R * (P0 * P0) * Rᵀ := by rw [hR_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = R * P0 * Rᵀ := by rw [hP0_idem]
    have hQ_trace : (Q a).trace = 11 := by
      change (R * P0 * Rᵀ).trace = 11
      calc (R * P0 * Rᵀ).trace = (Rᵀ * (R * P0)).trace := by rw [Matrix.trace_mul_comm]
        _ = (Rᵀ * R * P0).trace := by rw [Matrix.mul_assoc]
        _ = P0.trace := by rw [hR_orth', Matrix.one_mul]
        _ = 11 := hP0_trace
    refine ⟨?_, ?_, ?_⟩
    · change ((Q a).submatrix Golay.equiv22 Golay.equiv22)ᵀ = (Q a).submatrix Golay.equiv22 Golay.equiv22
      rw [Matrix.transpose_submatrix, hQ_symm]
    · change (Q a).submatrix Golay.equiv22 Golay.equiv22 * (Q a).submatrix Golay.equiv22 Golay.equiv22 =
          (Q a).submatrix Golay.equiv22 Golay.equiv22
      rw [Golay.submatrix_mul_equiv', hQ_idem]
    · change ((Q a).submatrix Golay.equiv22 Golay.equiv22).trace = ((11 : ℕ) : ℝ)
      rw [Golay.trace_submatrix_equiv', hQ_trace]
      norm_num
  · intro i j hij
    let a := Golay.equiv243 i
    let b := Golay.equiv243 j
    have hab : b - a ≠ 0 := sub_ne_zero.mpr fun h => hij (Golay.equiv243.injective h.symm)
    have htr_re : (P i * P j).trace = (Q a * Q b).trace := by
      change ((Q a).submatrix Golay.equiv22 Golay.equiv22 * (Q b).submatrix Golay.equiv22 Golay.equiv22).trace =
        (Q a * Q b).trace
      rw [Golay.submatrix_mul_equiv', Golay.trace_submatrix_equiv']
    have htr_shift : (Q a * Q b).trace = (P0 * Q (b - a)).trace := by
      let Ra := Golay.rotMat (Golay.dualWord a)
      let Rb := Golay.rotMat (Golay.dualWord b)
      have hRab : Raᵀ * Rb = Golay.rotMat (Golay.dualWord (b - a)) := by
        simp only [Ra, Rb]
        rw [Golay.rotMat_transpose, Golay.rotMat_mul, ← sub_eq_neg_add, Golay.dualWord_sub]
      have hRba : Rbᵀ * Ra = (Golay.rotMat (Golay.dualWord (b - a)))ᵀ := by
        rw [← hRab, transpose_mul, transpose_transpose]
      change ((Ra * P0 * Raᵀ) * (Rb * P0 * Rbᵀ)).trace = (P0 * Q (b - a)).trace
      calc ((Ra * P0 * Raᵀ) * (Rb * P0 * Rbᵀ)).trace
          = (Ra * (P0 * (Raᵀ * Rb) * P0 * Rbᵀ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((P0 * (Raᵀ * Rb) * P0 * Rbᵀ) * Ra).trace := Matrix.trace_mul_comm _ _
        _ = (P0 * (Raᵀ * Rb) * P0 * (Rbᵀ * Ra)).trace := by simp only [Matrix.mul_assoc]
        _ = (P0 * Q (b - a)).trace := by rw [hRab, hRba]; simp only [Q, Matrix.mul_assoc]
    have htr_P0Q : (P0 * Q (b - a)).trace = 241 / 44 := by
      let R := Golay.rotMat (Golay.dualWord (b - a))
      have hQR : Q (b - a) = (1 / 2 : ℝ) • (1 + R * S * Rᵀ) := by
        change R * P0 * Rᵀ = (1 / 2 : ℝ) • (1 + R * S * Rᵀ)
        simp only [P0, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one]
        rw [show R * Rᵀ = 1 from hR_orth (Golay.dualWord (b - a))]
      have hRSR_tr : (R * S * Rᵀ).trace = 0 := by
        calc (R * S * Rᵀ).trace = (Rᵀ * (R * S)).trace := Matrix.trace_mul_comm _ _
          _ = (Rᵀ * R * S).trace := by rw [Matrix.mul_assoc]
          _ = S.trace := by rw [hR_orth', Matrix.one_mul]
          _ = 0 := hS_trace
      have hSS_tr : (S * (R * S * Rᵀ)).trace = -1 / 11 := by
        have hrew : S * (R * S * Rᵀ) = ((1 / √22) * (1 / √22)) • (S0 * (R * S0 * Rᵀ)) := by
          simp only [S, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        rw [hrew, Matrix.trace_smul, smul_eq_mul, hS0_pair_trace (b - a) hab]
        have hne : √22 ≠ 0 := by positivity
        field_simp
        linarith
      rw [hQR]
      simp only [P0, smul_mul_smul_comm, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, h1tr_22, hS_trace, hRSR_tr, hSS_tr]
      norm_num
    rw [chordalSq, htr_re, htr_shift, htr_P0Q]
    norm_num

/-- Among any 243 or more subspaces of dimension 11 in `ℝ ^ 22` two have squared chordal distance at most `243 / 44`. -/
theorem optimal_golay {N : ℕ} (hN : 243 ≤ N) (P : Fin N → Matrix (Fin 22) (Fin 22) ℝ)
    (hP : ∀ i, IsProj 11 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 11 (P i) (P j) ≤ 243 / 44 := by
  obtain ⟨i, j, hij, h⟩ := simplex_bound (by norm_num : 0 < 22) P hP (by rw [Fintype.card_fin]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [Fintype.card_fin] at h
  have hN' : (242 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (243 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hdiv : (11 : ℝ) * ((22 : ℝ) - 11) / ((22 : ℝ) * ((N : ℝ) - 1)) ≤
      (11 : ℝ) * ((22 : ℝ) - 11) / ((22 : ℝ) * 242) := by
    gcongr
  rw [chordalSq]
  norm_num at h hdiv ⊢
  linarith

end Orthoplex
