import OrthoplexPackings.Bound
import OrthoplexPackings.System

/-! # From a valid certificate with groups to a packing that meets the orthoplex bound -/

namespace Orthoplex

open Matrix

theorem packing_of_cert {N n m k g : ℕ} (C : Cert N n m k) (hC : C.Valid) (comp : Fin N → Fin g) (extra : Fin g → Fin N)
    (hextra : ∀ c, comp (extra c) = c) (hcount : dimS m + g ≤ N)
    (hcover : ∀ i j, comp i ≠ comp j → (i ≠ extra (comp i) ∨ j ≠ extra (comp j)) →
      ∃ e, (C.fst e = i ∧ C.snd e = j) ∨ (C.fst e = j ∧ C.snd e = i))
    (hinside : ∀ i j, i ≠ j → comp i = comp j →
      2 ^ 11 * ((m : ℤ) * C.tr4 i j) + m * (C.D : ℤ) ^ 4 ≤ 2 ^ 11 * ((n : ℤ) ^ 2 * (C.D : ℤ) ^ 4)) :
    ∃ P : Fin N → Matrix (Fin m) (Fin m) ℝ, (∀ i, IsProj n (P i)) ∧
      ∀ i j, i ≠ j → (P i * P j).trace ≤ (n : ℝ) ^ 2 / m := by
  obtain ⟨P, hP, heq, hnear⟩ := exists_exact C hC
  have hm : (0 : ℝ) < m := by exact_mod_cast hC.m_pos
  have hD : (0 : ℝ) < (C.D : ℝ) ^ 4 := pow_pos (by exact_mod_cast hC.D_pos) 4
  -- inside a group the trace is strictly below `n ^ 2 / m`
  have hin : ∀ i j, i ≠ j → comp i = comp j → (P i * P j).trace < (n : ℝ) ^ 2 / m := by
    intro i j hij hc
    have h : (2 : ℝ) ^ 11 * (m * C.tr4 i j) + m * (C.D : ℝ) ^ 4 ≤ 2 ^ 11 * ((n : ℝ) ^ 2 * (C.D : ℝ) ^ 4) := by
      exact_mod_cast hinside i j hij hc
    have h1 : (C.tr4 i j : ℝ) / (C.D : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 / m - 2⁻¹ ^ 11 := by
      rw [div_le_iff₀ hD, sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hm]
      linarith
    have h2 := (abs_le.1 (hnear i j)).2
    norm_num at h1 h2 ⊢
    linarith
  -- between groups it is `n ^ 2 / m`: by an equation, or because the equations imply it
  have hout := implied_equalities hC.m_pos P hP comp extra hextra hin
    (fun i j hc he => by
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcover i j hc he
      · exact heq e
      · rw [Matrix.trace_mul_comm]; exact heq e)
    (by simpa using hcount)
  refine ⟨P, hP, fun i j hij => ?_⟩
  by_cases hc : comp i = comp j
  · exact (hin i j hij hc).le
  · exact (hout i j hc).le

end Orthoplex
