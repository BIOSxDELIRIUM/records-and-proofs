import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A field element `t` with `1 + t²` not a square
-/

/-- In a finite field with an odd number of elements there is `t` such that `1 + t ^ 2` is not a
square: a non-square `x` is a sum of two squares `a² + b²`, where `a ≠ 0`; take `t = b / a`. -/
theorem exists_not_isSquare_one_add_sq {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K % 2 = 1) : ∃ t : K, ¬ IsSquare (1 + t ^ 2) := by
  have hchar : ringChar K ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (R := K) (f := Polynomial.X ^ 2)
    (g := Polynomial.X ^ 2 - Polynomial.C x) (Polynomial.degree_X_pow 2)
    (Polynomial.degree_X_pow_sub_C (by norm_num) x) hK
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hab
  have hx' : x = a ^ 2 + b ^ 2 := by linear_combination -hab
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx ⟨b, by rw [hx']; ring⟩
  refine ⟨b / a, fun ⟨r, hr⟩ => hx ⟨a * r, ?_⟩⟩
  have h1 : (a * r) * (a * r) = a ^ 2 * (1 + (b / a) ^ 2) := by rw [hr]; ring
  rw [h1, hx']
  field_simp
