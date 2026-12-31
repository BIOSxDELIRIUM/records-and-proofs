theorem neg_schur_weyl_strict_even : ∀ δ g : Nat, g ≤ δ → 4 * (g * (δ - g)) < δ * δ := by
  intro δ g _; omega
