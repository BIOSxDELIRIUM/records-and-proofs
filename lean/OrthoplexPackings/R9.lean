import OrthoplexPackings.Cert9

/-! # Fifty four-dimensional subspaces of `ℝ ^ 9`

The largest possible minimal squared chordal distance of `N` subspaces of dimension 4 in `ℝ ^ 9` is `20 / 9` for
`N = 46, …, 50`: `packing_R9` gives 50 subspaces with all squared distances at least `20 / 9`, and by `optimal_R9` no 46
subspaces can do better. -/

namespace Orthoplex

/-- There are 50 subspaces of dimension 4 in `ℝ ^ 9` with all squared chordal distances at least `20 / 9`. -/
theorem packing_R9 : ∃ P : Fin 50 → Matrix (Fin 9) (Fin 9) ℝ, (∀ i, IsProj 4 (P i)) ∧
    ∀ i j, i ≠ j → 20 / 9 ≤ chordalSq 4 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert9.checks.packing Cert9.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 46 or more subspaces of dimension 4 in `ℝ ^ 9` two have squared chordal distance at most `20 / 9`. -/
theorem optimal_R9 {N : ℕ} (hN : 46 ≤ N) (P : Fin N → Matrix (Fin 9) (Fin 9) ℝ) (hP : ∀ i, IsProj 4 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 4 (P i) (P j) ≤ 20 / 9 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

end Orthoplex
