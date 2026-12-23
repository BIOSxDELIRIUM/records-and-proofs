import OrthoplexPackings.Cert11a
import OrthoplexPackings.Cert11b

/-! # Seventy four-dimensional subspaces of `ℝ ^ 11`

The largest possible minimal squared chordal distance of `N` subspaces of dimension 4 in `ℝ ^ 11` is `28 / 11` for
`N = 67, …, 70`: `packing_R11` gives 70 subspaces with all squared distances at least `28 / 11`, and by `optimal_R11` no 67
subspaces can do better. -/

namespace Orthoplex

/-- There are 70 subspaces of dimension 4 in `ℝ ^ 11` with all squared chordal distances at least `28 / 11`. -/
theorem packing_R11 : ∃ P : Fin 70 → Matrix (Fin 11) (Fin 11) ℝ, (∀ i, IsProj 4 (P i)) ∧
    ∀ i j, i ≠ j → 28 / 11 ≤ chordalSq 4 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert11a.checks.packing Cert11a.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 67 or more subspaces of dimension 4 in `ℝ ^ 11` two have squared chordal distance at most `28 / 11`. -/
theorem optimal_R11 {N : ℕ} (hN : 67 ≤ N) (P : Fin N → Matrix (Fin 11) (Fin 11) ℝ) (hP : ∀ i, IsProj 4 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 4 (P i) (P j) ≤ 28 / 11 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

end Orthoplex
