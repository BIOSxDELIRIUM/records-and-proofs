import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Arithmetic does not obstruct a Moore graph of degree 57.

`Piece S T C M j`: a lattice with Gram matrix S (integral, symmetric, invertible over ℤ, 4 S = C Cᵀ,
hence positive definite), a self-adjoint integral operator M with M² + M = 56 + j jᵀ, M j = 57 j,
and a characteristic vector j.

* `moore_lattice_exists`: there is such a lattice of rank 3250 with j·j = 3250, j primitive and trace 0.
* `standard_lattice_gives_graph`: for S = 1 (the lattice ℤ³²⁵⁰) one obtains a Moore graph.
-/

open Matrix BigOperators

structure Piece {ι : Type} [Fintype ι] [DecidableEq ι] (S T C M : Matrix ι ι ℤ) (j : ι → ℤ) : Prop where
  symm : Sᵀ = S
  unim : S * T = 1
  pos : (4 : ℤ) • S = C * Cᵀ
  adj : (S * M)ᵀ = S * M
  quad : M * M + M = (56 : ℤ) • (1 : Matrix ι ι ℤ) + vecMulVec j (S *ᵥ j)
  eig : M *ᵥ j = (57 : ℤ) • j
  char : ∀ i, (2 : ℤ) ∣ S i i - (S *ᵥ j) i

def S18 : Matrix (Fin 18) (Fin 18) ℤ := !![2, 1, 0, 0, 0, -1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 1, 0;
    1, 3, -1, -1, -1, 0, 0, 0, 0, -1, -1, 1, -1, -1, -1, -1, 0, 1;
    0, -1, 2, 1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, -1;
    0, -1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0;
    0, -1, 1, 1, 2, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, 0, -1;
    -1, 0, 0, 0, 0, 2, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, 0;
    -1, 0, 0, 0, 0, 1, 2, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 1, 1, -1, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    -1, -1, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, -1, 0;
    0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1, -1, 0, 1;
    0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 2, 1, 1, 1, 0, -1;
    0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 2, 1, 1, 0, -1;
    0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, 2, 1, 0, -1;
    0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 2, 0, -1;
    1, 0, 1, 1, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 4, 1;
    0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 3]
def T18 : Matrix (Fin 18) (Fin 18) ℤ := !![3, -2, 1, -1, 0, 2, 0, -2, -1, 0, -1, 1, 0, 0, 0, 0, -1, 1;
    -2, 4, -1, 5, -1, -4, 0, 2, 2, 2, 2, -4, -1, -1, -1, -1, 0, -2;
    1, -1, 2, -1, 0, 1, 0, -1, -1, 0, -1, 1, 0, 0, 0, 0, -1, 1;
    -1, 5, -1, 15, -4, -5, 0, 1, 1, 4, 1, -11, -4, -4, -4, -4, -3, -4;
    0, -1, 0, -4, 2, 1, 0, 0, 0, -1, 0, 3, 1, 1, 1, 1, 1, 1;
    2, -4, 1, -5, 1, 6, -1, -3, -3, -2, -3, 4, 1, 1, 1, 1, 0, 2;
    0, 0, 0, 0, 0, -1, 2, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0;
    -2, 2, -1, 1, 0, -3, 1, 3, 2, 0, 2, -1, 0, 0, 0, 0, 1, -1;
    -1, 2, -1, 1, 0, -3, 0, 2, 3, 1, 2, -1, 0, 0, 0, 0, 1, -1;
    0, 2, 0, 4, -1, -2, -1, 0, 1, 3, 0, -3, -1, -1, -1, -1, -1, -1;
    -1, 2, -1, 1, 0, -3, 1, 2, 2, 0, 3, -1, 0, 0, 0, 0, 1, -1;
    1, -4, 1, -11, 3, 4, 0, -1, -1, -3, -1, 9, 3, 3, 3, 3, 2, 3;
    0, -1, 0, -4, 1, 1, 0, 0, 0, -1, 0, 3, 2, 1, 1, 1, 1, 1;
    0, -1, 0, -4, 1, 1, 0, 0, 0, -1, 0, 3, 1, 2, 1, 1, 1, 1;
    0, -1, 0, -4, 1, 1, 0, 0, 0, -1, 0, 3, 1, 1, 2, 1, 1, 1;
    0, -1, 0, -4, 1, 1, 0, 0, 0, -1, 0, 3, 1, 1, 1, 2, 1, 1;
    -1, 0, -1, -3, 1, 0, 0, 1, 1, -1, 1, 2, 1, 1, 1, 1, 2, 0;
    1, -2, 1, -4, 1, 2, 0, -1, -1, -1, -1, 3, 1, 1, 1, 1, 0, 2]
def C18 : Matrix (Fin 18) (Fin 18) ℤ := !![0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 1, 1, 0, 0, 0, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0;
    0, -1, 1, 1, 0, 0, 0, -1, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    -1, 0, -1, 0, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1;
    -1, -1, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 1]
def M18 : Matrix (Fin 18) (Fin 18) ℤ := !![7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, -3;
    -14, -12, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, -18, -10;
    0, -5, 7, 0, 5, 0, 0, 0, 0, 0, 0, -10, 5, 5, 5, 5, 5, -10;
    -49, -64, 0, 7, 5, 0, 0, 0, 0, -7, -7, 5, 5, 5, 5, 5, -100, -117;
    14, 19, 0, 0, -8, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 32, 39;
    14, 19, 0, 0, 0, 7, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 17, 9;
    0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, -4, 11;
    0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 4, 19;
    -14, -19, 0, 0, 0, 0, 0, 0, 0, 5, -2, 0, 0, 0, 0, 0, -13, -20;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 4, 19;
    35, 40, 0, 0, 0, 0, 0, 0, 0, 5, 5, -8, 0, 0, 0, 0, 73, 83;
    14, 19, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, -8, 0, 0, 0, 32, 39;
    14, 19, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, -8, 0, 0, 32, 39;
    14, 19, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, -8, 0, 32, 39;
    14, 19, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, -8, 32, 39;
    14, 19, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 24, 39;
    14, 19, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 32, 31]
def j18 : Fin 18 → ℤ := ![-9, 22, 0, 161, -50, -20, 0, -7, -23, 27, -23, -111, -50, -50, -50, -50, -50, -50]
def u18 : Fin 18 → ℤ := ![4, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def S8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, -1, 0, 0, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0, 0, 0;
    0, -1, 2, -1, 0, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, -1, 2, -1, -1, 0;
    0, 0, 0, 0, -1, 2, 0, 0;
    0, 0, 0, 0, -1, 0, 2, -1;
    0, 0, 0, 0, 0, 0, -1, 2]
def T8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, 3, 4, 5, 6, 3, 4, 2;
    3, 6, 8, 10, 12, 6, 8, 4;
    4, 8, 12, 15, 18, 9, 12, 6;
    5, 10, 15, 20, 24, 12, 16, 8;
    6, 12, 18, 24, 30, 15, 20, 10;
    3, 6, 9, 12, 15, 8, 10, 5;
    4, 8, 12, 16, 20, 10, 14, 7;
    2, 4, 6, 8, 10, 5, 7, 4]
def C8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, -2, 0, 0, 0, 0, 0, 0;
    0, 2, -2, 0, 0, 0, 0, 0;
    0, 0, 2, -2, 0, 0, 0, 0;
    0, 0, 0, 2, -2, 0, 0, 0;
    0, 0, 0, 0, 2, -2, 0, 0;
    0, 0, 0, 0, 0, 2, -2, 0;
    0, 0, 0, 0, 0, 2, 2, 0;
    -1, -1, -1, -1, -1, -1, -1, -1]

theorem piece18 : Piece S18 T18 C18 M18 j18 where
  symm := by decide +kernel
  unim := by decide +kernel
  pos := by decide +kernel
  adj := by decide +kernel
  quad := by decide +kernel
  eig := by decide +kernel
  char := by decide +kernel

/-- The lattice E8 with the operator equal to the number 7 or -8. -/
theorem pieceE8 (l : ℤ) (hl : l * l + l = 56) : Piece S8 T8 C8 (l • (1 : Matrix (Fin 8) (Fin 8) ℤ)) 0 where
  symm := by decide +kernel
  unim := by decide +kernel
  pos := by decide +kernel
  adj := by
    have h : S8ᵀ = S8 := by decide +kernel
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, h]
  quad := by
    simp only [Matrix.mulVec_zero, Matrix.vecMulVec_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [← add_smul, hl]
  eig := by simp
  char := by
    simp only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
    decide +kernel

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Piece.sum {S T C M : Matrix ι ι ℤ} {j : ι → ℤ} {S' T' C' M' : Matrix κ κ ℤ}
    (h : Piece S T C M j) (h' : Piece S' T' C' M' 0) :
    Piece (fromBlocks S 0 0 S') (fromBlocks T 0 0 T') (fromBlocks C 0 0 C') (fromBlocks M 0 0 M')
      (Sum.elim j 0) where
  symm := by rw [fromBlocks_transpose, h.symm, h'.symm]; simp
  unim := by rw [fromBlocks_multiply]; simp [h.unim, h'.unim]
  pos := by
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, h.pos, h'.pos]; simp
  adj := by
    rw [fromBlocks_multiply, fromBlocks_transpose]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero]
    rw [h.adj, h'.adj]
  quad := by
    have q := h.quad
    have q' := h'.quad
    have hv : fromBlocks S 0 0 S' *ᵥ Sum.elim j 0 = Sum.elim (S *ᵥ j) 0 := by
      rw [fromBlocks_mulVec]; simp
    have hw : vecMulVec (Sum.elim j (0 : κ → ℤ)) (Sum.elim (S *ᵥ j) (0 : κ → ℤ)) = fromBlocks (vecMulVec j (S *ᵥ j)) 0 0 0 := by
      ext a b; cases a <;> cases b <;> simp [vecMulVec_apply]
    simp only [Matrix.mulVec_zero, Matrix.vecMulVec_zero, add_zero] at q'
    rw [hv, hw, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rw [q, q']
  eig := by
    rw [fromBlocks_mulVec]
    have e := h.eig
    ext a; cases a <;> simp [e]
  char := by
    have hv : fromBlocks S 0 0 S' *ᵥ Sum.elim j 0 = Sum.elim (S *ᵥ j) 0 := by
      rw [fromBlocks_mulVec]; simp
    intro i; rw [hv]
    cases i with
    | inl a => simpa using h.char a
    | inr b => simpa using h'.char b

theorem Piece.copies {S T C : Matrix κ κ ℤ} {l : ℤ} (hl : l * l + l = 56) (n : ℕ)
    (h : Piece S T C (l • (1 : Matrix κ κ ℤ)) 0) :
    Piece (blockDiagonal fun _ : Fin n => S) (blockDiagonal fun _ : Fin n => T)
      (blockDiagonal fun _ : Fin n => C) (l • (1 : Matrix (κ × Fin n) (κ × Fin n) ℤ)) 0 where
  symm := by rw [blockDiagonal_transpose]; simp [h.symm]
  unim := by
    rw [← blockDiagonal_mul]; simp only [h.unim]; exact blockDiagonal_one
  pos := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1; funext k; simpa using h.pos
  adj := by
    have e : (blockDiagonal fun _ : Fin n => S)ᵀ = blockDiagonal fun _ : Fin n => S := by
      rw [blockDiagonal_transpose]; simp [h.symm]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, e]
  quad := by
    simp only [Matrix.mulVec_zero, Matrix.vecMulVec_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [← add_smul, hl]
  eig := by simp
  char := by
    intro i
    have := h.char i.1
    simp only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at this ⊢
    simpa [blockDiagonal_apply] using this

/-- Positivity: x·Sx > 0 for non-zero integral x. -/
theorem Piece.posdef {S T C M : Matrix ι ι ℤ} {j : ι → ℤ} (h : Piece S T C M j) (x : ι → ℤ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (S *ᵥ x) := by
  have e : 4 * (x ⬝ᵥ (S *ᵥ x)) = (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) := by
    have h1 : x ⬝ᵥ (((4 : ℤ) • S) *ᵥ x) = 4 * (x ⬝ᵥ (S *ᵥ x)) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← h1, h.pos, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have nn : 0 ≤ (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases lt_or_eq_of_le (by linarith : 0 ≤ x ⬝ᵥ (S *ᵥ x)) with hlt | heq
  · exact hlt
  · exfalso; apply hx
    have z : (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) = 0 := by rw [← e, ← heq]; ring
    have z' : Cᵀ *ᵥ x = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg ((Cᵀ *ᵥ x) i))).mp z i (Finset.mem_univ i)
      simpa using this
    have s4 : ((4 : ℤ) • S) *ᵥ x = 0 := by rw [h.pos, ← Matrix.mulVec_mulVec, z', Matrix.mulVec_zero]
    have s0 : S *ᵥ x = 0 := by
      funext i
      have := congrFun s4 i
      rw [Matrix.smul_mulVec] at this
      simpa using this
    have ts : Tᵀ * S = 1 := by
      have a := congrArg Matrix.transpose h.unim
      rwa [Matrix.transpose_mul, h.symm, Matrix.transpose_one] at a
    calc x = (Tᵀ * S) *ᵥ x := by rw [ts, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, s0, Matrix.mulVec_zero]

/-- No arithmetic obstruction: a lattice of rank 3250 with all properties of a Moore graph of degree 57 exists. -/
theorem moore_lattice_exists :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S T C M : Matrix ι ι ℤ) (j : ι → ℤ),
      Fintype.card ι = 3250 ∧ Piece S T C M j ∧ j ⬝ᵥ (S *ᵥ j) = 3250 ∧ (∃ u, u ⬝ᵥ (S *ᵥ j) = 1) ∧
      Matrix.trace M = 0 := by
  have p7 := (pieceE8 7 (by norm_num)).copies (by norm_num) 215
  have p8 := (pieceE8 (-8) (by norm_num)).copies (by norm_num) 189
  refine ⟨(Fin 18 ⊕ (Fin 8 × Fin 215)) ⊕ (Fin 8 × Fin 189), inferInstance, inferInstance, _, _, _, _, _, ?_,
    (piece18.sum p7).sum p8, ?_, ⟨Sum.elim (Sum.elim u18 0) 0, ?_⟩, ?_⟩
  · simp
  · have h : j18 ⬝ᵥ (S18 *ᵥ j18) = 3250 := by decide +kernel
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero]
    rw [sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, h]; simp
  · have h : u18 ⬝ᵥ (S18 *ᵥ j18) = 1 := by decide +kernel
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero]
    rw [sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, h]; simp
  · have h : Matrix.trace M18 = 56 := by decide +kernel
    have tr : ∀ {α β : Type} [Fintype α] [Fintype β] (P : Matrix α α ℤ) (Q : Matrix β β ℤ),
        Matrix.trace (fromBlocks P 0 0 Q) = Matrix.trace P + Matrix.trace Q := by
      intro α β _ _ P Q; simp [Matrix.trace, Fintype.sum_sum_type]
    rw [tr, tr, h, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one]
    simp

/-- Conversely, the same structure on ℤⁿ (S = 1) with j·j = n is a Moore graph of degree 57. -/
theorem standard_lattice_gives_graph {T C M : Matrix ι ι ℤ} {j : ι → ℤ} (h : Piece (1 : Matrix ι ι ℤ) T C M j)
    (hn : j ⬝ᵥ j = Fintype.card ι) :
    ∃ A : Matrix ι ι ℤ, Aᵀ = A ∧ (∀ i, A i i = 0) ∧ (∀ i k, A i k = 0 ∨ A i k = 1) ∧
      (∀ i, ∑ k, A i k = 57) ∧ ∀ i k, (A * A) i k + A i k = (if i = k then 56 else 0) + 1 := by
  -- all coordinates of j are odd and their squares add up to the number of coordinates, so j_i = ±1
  have sq1 : ∀ i, j i * j i = 1 := by
    have odd : ∀ i, 1 ≤ j i * j i := by
      intro i
      have hc := h.char i
      simp only [Matrix.one_mulVec, Matrix.one_apply_eq] at hc
      have : j i ≠ 0 := by
        intro h0; rw [h0] at hc; norm_num at hc
      rcases lt_or_gt_of_ne this with a | a <;> nlinarith
    have s : ∑ i, (j i * j i - 1) = 0 := by
      rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have : ∑ i, j i * j i = (Fintype.card ι : ℤ) := hn
      rw [this]; ring
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by linarith [odd i])).mp s i (Finset.mem_univ i)
    linarith
  have sy : ∀ i k, M i k = M k i := by
    have a := h.adj; rw [Matrix.one_mul] at a
    intro i k; exact (congrFun (congrFun a k) i).symm ▸ rfl
  have q : ∀ i k, (∑ l, M i l * M l k) + M i k = (if i = k then 56 else 0) + j i * j k := by
    intro i k
    have := congrFun (congrFun h.quad i) k
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.one_mulVec, smul_eq_mul] at this
    rw [this]; split <;> simp
  have ev : ∀ i, ∑ k, M i k * j k = 57 * j i := fun i => by simpa [Matrix.mulVec, dotProduct] using congrFun h.eig i
  let A : Matrix ι ι ℤ := fun i k => j i * M i k * j k
  have rowA : ∀ i, ∑ k, A i k = 57 := by
    intro i
    have : ∑ k, A i k = j i * ∑ k, M i k * j k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [A]; ring
    rw [this, ev]; linear_combination 57 * sq1 i
  have qA : ∀ i k, (∑ l, A i l * A l k) + A i k = (if i = k then 56 else 0) + 1 := by
    intro i k
    have e1 : ∑ l, A i l * A l k = j i * j k * ∑ l, M i l * M l k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      simp only [A]; linear_combination (j i * M i l * M l k * j k) * sq1 l
    have e2 : j i * j k * ((∑ l, M i l * M l k) + M i k) = j i * j k * ((if i = k then 56 else 0) + j i * j k) := by rw [q]
    have e3 : j i * j k * (j i * j k) = 1 := by linear_combination (j k * j k) * sq1 i + sq1 k
    have e4 : j i * j k * (if i = k then (56 : ℤ) else 0) = if i = k then 56 else 0 := by
      split
      · rename_i hik; rw [hik]; linear_combination 56 * sq1 k
      · simp
    calc (∑ l, A i l * A l k) + A i k = j i * j k * ((∑ l, M i l * M l k) + M i k) := by rw [e1]; simp only [A]; ring
      _ = (if i = k then 56 else 0) + 1 := by rw [e2, mul_add, e4, e3]
  have syA : ∀ i k, A i k = A k i := fun i k => by simp only [A]; rw [sy i k]; ring
  -- integral entries: the sum of x(x-1) over a row together with A_ii is zero
  have pp : ∀ x : ℤ, 0 ≤ x * (x - 1) := by
    intro x; rcases le_or_gt x 0 with hx | hx
    · exact mul_nonneg_of_nonpos_of_nonpos hx (by linarith)
    · exact mul_nonneg hx.le (by linarith [Int.add_one_le_iff.mpr hx])
  have key : ∀ i, (∑ k ∈ Finset.univ.erase i, A i k * (A i k - 1)) + A i i * A i i = 0 := by
    intro i
    have h1 := qA i i
    simp only [if_true] at h1
    have h2 : ∑ l, A i l * A l i = ∑ l, A i l * A i l := Finset.sum_congr rfl fun l _ => by rw [syA l i]
    have h3 : ∑ k, A i k * (A i k - 1) = (∑ k, A i k * A i k) - ∑ k, A i k := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    have h4 : (∑ k, A i k * (A i k - 1)) + A i i = 0 := by rw [h3, rowA i, ← h2]; linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h4
    linear_combination h4
  have diag : ∀ i, A i i = 0 := by
    intro i
    have h1 := key i
    have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase i, A i k * (A i k - 1) := Finset.sum_nonneg fun k _ => pp _
    have h3 := mul_self_nonneg (A i i)
    exact mul_self_eq_zero.mp (by linarith)
  refine ⟨A, ?_, diag, fun i k => ?_, rowA, fun i k => ?_⟩
  · ext i k; exact syA k i
  · by_cases hik : k = i
    · left; rw [hik]; exact diag i
    · have h0 : ∑ k ∈ Finset.univ.erase i, A i k * (A i k - 1) = 0 := by
        have h1 := key i; rw [diag i] at h1; linarith
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => pp (A i k))).mp h0 k (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ k⟩)
      rcases mul_eq_zero.mp h1 with a | a
      · left; exact a
      · right; linarith
  · rw [Matrix.mul_apply]; exact qA i k

#print axioms moore_lattice_exists
#print axioms Piece.posdef
#print axioms standard_lattice_gives_graph
