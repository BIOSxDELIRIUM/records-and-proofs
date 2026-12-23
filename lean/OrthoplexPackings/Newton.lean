import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Continuity
import OrthoplexPackings.Defs

/-! # A zero near an approximate zero (the contraction mapping theorem) -/

namespace Orthoplex

/-- If `Φ` is close to the identity on the ball of radius `ρ` and `Φ 0` is small, then `Φ` has a zero in that ball. -/
theorem exists_zero {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (Φ : E → E) {ρ q : ℝ} (hρ : 0 ≤ ρ)
    (hq0 : 0 ≤ q) (hq : q < 1)
    (hΦ : ∀ y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ → ‖Φ y - Φ y' - (y - y')‖ ≤ q * ‖y - y'‖) (h0 : ‖Φ 0‖ ≤ (1 - q) * ρ) :
    ∃ y, ‖y‖ ≤ ρ ∧ Φ y = 0 := by
  -- `y ↦ y - Φ y` maps the closed ball into itself and contracts it; its fixed point is the zero.
  let s : Set E := {y | ‖y‖ ≤ ρ}
  have hs : IsComplete s := (isClosed_le continuous_norm continuous_const).isComplete
  have hmaps : Set.MapsTo (fun y => y - Φ y) s s := by
    intro y (hy : ‖y‖ ≤ ρ)
    have h1 := hΦ y 0 hy (by simpa using hρ)
    have h2 : y - Φ y = -(Φ y - Φ 0 - (y - 0)) - Φ 0 := by abel
    have h3 : ‖y - Φ y‖ ≤ ‖Φ y - Φ 0 - (y - 0)‖ + ‖Φ 0‖ := by
      rw [h2, ← norm_neg (Φ y - Φ 0 - (y - 0))]
      exact norm_sub_le _ _
    have h4 : q * ‖y - 0‖ ≤ q * ρ := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hy hq0
    change ‖y - Φ y‖ ≤ ρ
    linarith
  have hc : ContractingWith ⟨q, hq0⟩ (hmaps.restrict _ s s) := by
    refine ⟨by exact_mod_cast hq, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    have h1 := hΦ y y' y.2 y'.2
    have h2 : (y - Φ y : E) - (y' - Φ y') = -(Φ y - Φ y' - (y - y')) := by abel
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖(y - Φ y : E) - (y' - Φ y')‖ ≤ q * ‖(y - y' : E)‖
    rwa [h2, norm_neg]
  obtain ⟨y, hy, hfix, -⟩ := hc.exists_fixedPoint' hs hmaps (x := 0) (by simpa [s] using hρ) (edist_ne_top _ _)
  exact ⟨y, hy, by simpa [Function.IsFixedPt] using hfix⟩

end Orthoplex
