import RamseyC4K3_MooreMain
import RamseyC4K3_MooreHoffmanSingletonTheorem

/-!
# Theorem C together with the Hoffman–Singleton theorem

* `mooreExists_iff_degree`: Moore graphs of diameter 2 exist for the degrees 2, 3, 7 and for no
  other degree except possibly 57.
* `ramsey_le_sq`: `R(C₄, K_{3,q²-q+1}) ≤ (q+1)²` for all `q ≥ 3` other than 6 and 56.
* `ramsey_eq_iff`: for `q ≥ 2` the value `R(C₄, K_{3,q²-q+1}) = (q+1)²+2` occurs for `q = 2`,
  `q = 6`, possibly for `q = 56`, and for no other `q`.
-/

/-- **Moore graphs of diameter 2** (Hoffman–Singleton): the degree is 2, 3 or 7, or it is 57 and the
existence is open.  (Degrees 0 and 1 are the trivial graphs with one and two vertices.) -/
theorem mooreExists_iff_degree {d : ℕ} :
    MooreExists d ↔ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ (d = 57 ∧ MooreExists 57) := by
  constructor
  · intro h
    rcases h.degree with h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h1 ▸ h⟩))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨rfl, h⟩)
    · exact mooreExists_zero
    · exact mooreExists_one
    · exact mooreExists_two
    · exact mooreExists_three
    · exact mooreExists_seven
    · exact h

/-- For `q ≥ 2` there is a graph on `(q+1)²` vertices without `C₄` and without `K_{3,q²-q+1}` in the
complement if and only if `q = 2`, or `q = 6`, or `q = 56` and the Moore graph of degree 57
exists. -/
theorem not_arrows_iff (q : ℕ) (hq : 2 ≤ q) :
    ¬ Arrows ((q + 1) ^ 2) (q ^ 2 - q + 1) ↔ q = 2 ∨ q = 6 ∨ (q = 56 ∧ MooreExists 57) := by
  rw [not_arrows_iff_moore q hq, mooreExists_iff_degree]
  constructor
  · rintro (h | h | h | h | h | ⟨h, h'⟩)
    · omega
    · omega
    · omega
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨by omega, h'⟩)
  · rintro (h | h | ⟨h, h'⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h'⟩))))

/-- For `q ≥ 3`, `q ≠ 6, 56`: every graph on `(q+1)²` vertices contains a `C₄` or has a
`K_{3,q²-q+1}` in its complement. -/
theorem arrows_sq (q : ℕ) (hq : 3 ≤ q) (h6 : q ≠ 6) (h56 : q ≠ 56) :
    Arrows ((q + 1) ^ 2) (q ^ 2 - q + 1) := by
  by_contra h
  rcases (not_arrows_iff q (by omega)).mp h with h | h | ⟨h, -⟩
  · omega
  · exact h6 h
  · exact h56 h

/-- **`R(C₄, K_{3,q²-q+1}) ≤ (q+1)²` for every `q ≥ 3` other than 6 and 56.** -/
theorem ramsey_le_sq (q : ℕ) (hq : 3 ≤ q) (h6 : q ≠ 6) (h56 : q ≠ 56) :
    ramseyC4K3 (q ^ 2 - q + 1) ≤ (q + 1) ^ 2 :=
  Nat.sInf_le (arrows_sq q hq h6 h56)

/-- For `q ≥ 2` the value `(q+1)²+2` (the bound of Harborth and Mengersen) is attained for `q = 2`,
for `q = 6`, possibly for `q = 56`, and for no other `q`. -/
theorem ramsey_eq_iff (q : ℕ) (hq : 2 ≤ q) :
    ramseyC4K3 (q ^ 2 - q + 1) = (q + 1) ^ 2 + 2 ↔ q = 2 ∨ q = 6 ∨ (q = 56 ∧ MooreExists 57) := by
  rw [ramsey_eq_iff_moore q hq, ← not_arrows_iff_moore q hq, not_arrows_iff q hq]

/-- `R(C₄, K_{3,21}) ≤ 36` -/
theorem ramsey_21_le : ramseyC4K3 21 ≤ 36 :=
  ramsey_le_sq 5 (by omega) (by omega) (by omega)
