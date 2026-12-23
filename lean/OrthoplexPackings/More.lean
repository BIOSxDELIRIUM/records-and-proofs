import OrthoplexPackings.Cert7n2
import OrthoplexPackings.Cert7n3
import OrthoplexPackings.Cert8n3
import OrthoplexPackings.Cert10n3
import OrthoplexPackings.Cert10n4
import OrthoplexPackings.Cert11n3
import OrthoplexPackings.Cert13n5

/-! # More packings on the orthoplex bound

For each `(m, n, N)` below `packing_…` gives `N` subspaces of dimension `n` in `ℝ ^ m` with all squared chordal distances at
least `n (m - n) / m`, and by `optimal_…` no `(m - 1) (m + 2) / 2 + 2` or more subspaces can do better. So the largest
possible minimal squared distance is exactly this number for all sizes from there up to `N`. The approximate packings are
from the collection of N. J. A. Sloane (1997), except the one in `ℝ ^ 10` with `n = 4`, which is ours, and the one in
`ℝ ^ 13`, which is by B. Meadows (2026). All points were moved a little to gain a margin. -/

namespace Orthoplex

/-- There are 29 subspaces of dimension 2 in `ℝ ^ 7` with all squared chordal distances at least `10 / 7`. -/
theorem packing_7_2_29 : ∃ P : Fin 29 → Matrix (Fin 7) (Fin 7) ℝ, (∀ i, IsProj 2 (P i)) ∧
    ∀ i j, i ≠ j → 10 / 7 ≤ chordalSq 2 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert7n2.checks.packing Cert7n2.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 29 or more subspaces of dimension 2 in `ℝ ^ 7` two have squared chordal distance at most `10 / 7`. -/
theorem optimal_7_2 {N : ℕ} (hN : 29 ≤ N) (P : Fin N → Matrix (Fin 7) (Fin 7) ℝ) (hP : ∀ i, IsProj 2 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 2 (P i) (P j) ≤ 10 / 7 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

/-- There are 31 subspaces of dimension 3 in `ℝ ^ 7` with all squared chordal distances at least `12 / 7`. -/
theorem packing_7_3_31 : ∃ P : Fin 31 → Matrix (Fin 7) (Fin 7) ℝ, (∀ i, IsProj 3 (P i)) ∧
    ∀ i j, i ≠ j → 12 / 7 ≤ chordalSq 3 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert7n3.checks.packing Cert7n3.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 29 or more subspaces of dimension 3 in `ℝ ^ 7` two have squared chordal distance at most `12 / 7`. -/
theorem optimal_7_3 {N : ℕ} (hN : 29 ≤ N) (P : Fin N → Matrix (Fin 7) (Fin 7) ℝ) (hP : ∀ i, IsProj 3 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 3 (P i) (P j) ≤ 12 / 7 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

/-- There are 39 subspaces of dimension 3 in `ℝ ^ 8` with all squared chordal distances at least `15 / 8`. -/
theorem packing_8_3_39 : ∃ P : Fin 39 → Matrix (Fin 8) (Fin 8) ℝ, (∀ i, IsProj 3 (P i)) ∧
    ∀ i j, i ≠ j → 15 / 8 ≤ chordalSq 3 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert8n3.checks.packing Cert8n3.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 37 or more subspaces of dimension 3 in `ℝ ^ 8` two have squared chordal distance at most `15 / 8`. -/
theorem optimal_8_3 {N : ℕ} (hN : 37 ≤ N) (P : Fin N → Matrix (Fin 8) (Fin 8) ℝ) (hP : ∀ i, IsProj 3 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 3 (P i) (P j) ≤ 15 / 8 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

/-- There are 57 subspaces of dimension 3 in `ℝ ^ 10` with all squared chordal distances at least `21 / 10`. -/
theorem packing_10_3_57 : ∃ P : Fin 57 → Matrix (Fin 10) (Fin 10) ℝ, (∀ i, IsProj 3 (P i)) ∧
    ∀ i j, i ≠ j → 21 / 10 ≤ chordalSq 3 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert10n3.checks.packing Cert10n3.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 56 or more subspaces of dimension 3 in `ℝ ^ 10` two have squared chordal distance at most `21 / 10`. -/
theorem optimal_10_3 {N : ℕ} (hN : 56 ≤ N) (P : Fin N → Matrix (Fin 10) (Fin 10) ℝ) (hP : ∀ i, IsProj 3 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 3 (P i) (P j) ≤ 21 / 10 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

/-- There are 59 subspaces of dimension 4 in `ℝ ^ 10` with all squared chordal distances at least `12 / 5`. -/
theorem packing_10_4_59 : ∃ P : Fin 59 → Matrix (Fin 10) (Fin 10) ℝ, (∀ i, IsProj 4 (P i)) ∧
    ∀ i j, i ≠ j → 12 / 5 ≤ chordalSq 4 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert10n4.checks.packing Cert10n4.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 56 or more subspaces of dimension 4 in `ℝ ^ 10` two have squared chordal distance at most `12 / 5`. -/
theorem optimal_10_4 {N : ℕ} (hN : 56 ≤ N) (P : Fin N → Matrix (Fin 10) (Fin 10) ℝ) (hP : ∀ i, IsProj 4 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 4 (P i) (P j) ≤ 12 / 5 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

/-- There are 67 subspaces of dimension 3 in `ℝ ^ 11` with all squared chordal distances at least `24 / 11`. -/
theorem packing_11_3_67 : ∃ P : Fin 67 → Matrix (Fin 11) (Fin 11) ℝ, (∀ i, IsProj 3 (P i)) ∧
    ∀ i j, i ≠ j → 24 / 11 ≤ chordalSq 3 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert11n3.checks.packing Cert11n3.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 67 or more subspaces of dimension 3 in `ℝ ^ 11` two have squared chordal distance at most `24 / 11`. -/
theorem optimal_11_3 {N : ℕ} (hN : 67 ≤ N) (P : Fin N → Matrix (Fin 11) (Fin 11) ℝ) (hP : ∀ i, IsProj 3 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 3 (P i) (P j) ≤ 24 / 11 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

/-- There are 92 subspaces of dimension 5 in `ℝ ^ 13` with all squared chordal distances at least `40 / 13`. -/
theorem packing_13_5_92 : ∃ P : Fin 92 → Matrix (Fin 13) (Fin 13) ℝ, (∀ i, IsProj 5 (P i)) ∧
    ∀ i j, i ≠ j → 40 / 13 ≤ chordalSq 5 (P i) (P j) := by
  obtain ⟨P, hP, h⟩ := Cert13n5.checks.packing Cert13n5.groups
  refine ⟨P, hP, fun i j hij => ?_⟩
  have := h i j hij
  rw [chordalSq]
  norm_num at this ⊢
  linarith

/-- Among any 92 or more subspaces of dimension 5 in `ℝ ^ 13` two have squared chordal distance at most `40 / 13`. -/
theorem optimal_13_5 {N : ℕ} (hN : 92 ≤ N) (P : Fin N → Matrix (Fin 13) (Fin 13) ℝ) (hP : ∀ i, IsProj 5 (P i)) :
    ∃ i j, i ≠ j ∧ chordalSq 5 (P i) (P j) ≤ 40 / 13 := by
  obtain ⟨i, j, hij, h⟩ := upper_bound (by norm_num) P hP (by simp [dimS]; omega)
  refine ⟨i, j, hij, ?_⟩
  rw [chordalSq]
  norm_num at h ⊢
  linarith

end Orthoplex
