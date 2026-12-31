import RamseyC4K3_Sharp
import RamseyC4K3_LowerCount
import RamseyC4K3_LowerField
import RamseyC4K3_LowerPlane
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# `R(C₄, K_{3,(q-1)²}) = q² + q - 1` for every odd prime power `q`
-/

open Polarity Projectivization
open scoped LinearAlgebra.Projectivization

/-- The lower bound for a given finite field: a good triangle gives the graph. -/
theorem not_arrows_of_field (K : Type) [Field K] [Finite K] {q : ℕ} (hq : Nat.card K = q) {t : K}
    (ht : 1 + t ^ 2 ≠ 0) (hgood : GoodTriangle t) : ¬ Arrows (q ^ 2 + q - 2) ((q - 1) ^ 2) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hq
  refine not_arrows_of_polarity (P := ℙ K (Fin 3 → K)) q (by rw [← hq]; exact Fintype.card_pos)
    orthogonal (fun x y h => orthogonal_comm.mp h) ?_ ?_ ?_ s₁ (s₂ t) (s₃ t) (triangle ht hgood)
  · rw [← Nat.card_eq_fintype_card, card_plane, hq]
  · intro x
    rw [card_orthogonal, hq]
  · intro a b c d h1 h2 h3 h4
    exact Configuration.ofField.eq_or_eq_of_orthogonal h1 h2 h3 h4

/-- **Lower bound.**  For every prime power `q` there is a graph on `q² + q - 2` vertices without `C₄`
whose complement has no `K_{3,(q-1)²}`: the Erdős–Rényi polarity graph of `PG(2,q)` minus a suitable
self-polar triangle. -/
theorem not_arrows_lower (q : ℕ) (hq : IsPrimePow q) :
    ¬ Arrows (q ^ 2 + q - 2) ((q - 1) ^ 2) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have hK : Nat.card (GaloisField p k) = p ^ k := GaloisField.card p k hk.ne'
  rcases hp.eq_two_or_odd with rfl | hodd
  · -- characteristic 2: `t = 0`
    exact not_arrows_of_field (GaloisField 2 k) hK (t := 0) (by simp) goodTriangle_two
  · -- odd characteristic: `1 + t²` not a square
    let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
    obtain ⟨t, ht⟩ := exists_not_isSquare_one_add_sq (K := GaloisField p k) (by
      rw [← Nat.card_eq_fintype_card, hK, Nat.pow_mod, hodd, Nat.one_pow])
    exact not_arrows_of_field (GaloisField p k) hK (fun h => ht ⟨0, by rw [h]; ring⟩)
      (goodTriangle_of_not_isSquare ht)

/-- **Upper bound**, for every odd `q ≥ 3`: Theorem A with `p = q - 1` and `s = 2p - 1`. -/
theorem arrows_upper (q : ℕ) (h3 : 3 ≤ q) (hodd : q % 2 = 1) :
    Arrows (q ^ 2 + q - 1) ((q - 1) ^ 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have h := arrows_of_parity (r + 1) (2 * r + 1) (by omega) (by omega) (by omega) (by omega)
  have e1 : (r + 2) ^ 2 = r ^ 2 + 4 * r + 4 := by ring
  have e2 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
  rw [show (r + 1) ^ 2 + (r + 1) + 2 + (2 * r + 1) = (r + 2) ^ 2 + (r + 2) - 1 by omega,
    show (r + 1 - 1) ^ 2 + (2 * r + 1) = (r + 2 - 1) ^ 2 by
      rw [Nat.add_sub_cancel, show r + 2 - 1 = r + 1 by omega]; omega] at h
  exact h

/-- **Upper bound**, for every `q ≥ 3` (Harborth and Mengersen 1996). -/
theorem arrows_upper_weak (q : ℕ) (h3 : 3 ≤ q) : Arrows (q ^ 2 + q) ((q - 1) ^ 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have h := arrows_HM (r + 1) (2 * r + 1) (by omega) (by omega)
  have e1 : (r + 2) ^ 2 = r ^ 2 + 4 * r + 4 := by ring
  have e2 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
  rw [show (r + 1) ^ 2 + (r + 1) + 3 + (2 * r + 1) = (r + 2) ^ 2 + (r + 2) by omega,
    show (r + 1 - 1) ^ 2 + (2 * r + 1) = (r + 2 - 1) ^ 2 by
      rw [Nat.add_sub_cancel, show r + 2 - 1 = r + 1 by omega]; omega] at h
  exact h

/-- **Main theorem.**  `R(C₄, K_{3,(q-1)²}) = q² + q - 1` for every odd prime power `q`. -/
theorem ramsey_C4_K3_all (q : ℕ) (hq : IsPrimePow q) (hodd : q % 2 = 1) :
    ramseyC4K3 ((q - 1) ^ 2) = q ^ 2 + q - 1 := by
  have h2 := hq.two_le
  have hup := arrows_upper q (by omega) hodd
  have hlow := not_arrows_lower q hq
  have e : q ^ 2 + q - 1 = (q ^ 2 + q - 2) + 1 := by omega
  rw [e] at hup ⊢
  exact ramseyC4K3_eq hup hlow

/-- The main theorem for `q ≥ 5`, where the value is new (`q = 3` gives `R(C₄, K_{3,4}) = 11`). -/
theorem ramsey_C4_K3 (q : ℕ) (hq : IsPrimePow q) (hodd : q % 2 = 1) (_h5 : 5 ≤ q) :
    ramseyC4K3 ((q - 1) ^ 2) = q ^ 2 + q - 1 :=
  ramsey_C4_K3_all q hq hodd

/-- For a power `q ≥ 4` of 2 only two values are possible. -/
theorem ramsey_C4_K3_even (q : ℕ) (hq : IsPrimePow q) (h4 : 4 ≤ q) :
    ramseyC4K3 ((q - 1) ^ 2) = q ^ 2 + q - 1 ∨ ramseyC4K3 ((q - 1) ^ 2) = q ^ 2 + q := by
  have hlow := not_arrows_lower q hq
  have hup := arrows_upper_weak q (by omega)
  by_cases h : Arrows (q ^ 2 + q - 1) ((q - 1) ^ 2)
  · left
    have e : q ^ 2 + q - 1 = (q ^ 2 + q - 2) + 1 := by omega
    rw [e] at h ⊢
    exact ramseyC4K3_eq h hlow
  · right
    have e : q ^ 2 + q = (q ^ 2 + q - 1) + 1 := by omega
    rw [e] at hup ⊢
    exact ramseyC4K3_eq hup h

/-- The main theorem without the infimum: graphs on `N` vertices are forced to contain a `C₄` or a
`K_{3,(q-1)²}` in the complement exactly when `N ≥ q² + q - 1`. -/
theorem arrows_iff_le (q : ℕ) (hq : IsPrimePow q) (hodd : q % 2 = 1) (N : ℕ) :
    Arrows N ((q - 1) ^ 2) ↔ q ^ 2 + q - 1 ≤ N := by
  have h2 := hq.two_le
  constructor
  · intro h
    by_contra hlt
    exact not_arrows_lower q hq (h.mono (by omega))
  · exact fun h => (arrows_upper q (by omega) hodd).mono h
