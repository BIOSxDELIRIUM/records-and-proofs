import RamseyC4K3_MooreExtend
import RamseyC4K3_MooreLower
import RamseyC4K3_MooreUpperTwo
import RamseyC4K3_MooreSmall
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Theorem C

Let `q ≥ 2` and `n = q²-q+1`.

* `not_arrows_iff_moore`: there is a graph on `(q+1)²` vertices without `C₄` and without `K_{3,n}`
  in the complement if and only if there is a Moore graph of diameter 2 and degree `q+1`.
* `good_iff_moore_minus_vertex`: for `q ≥ 3` these graphs are exactly the Moore graphs of degree
  `q+1` with one vertex removed.
* `ramsey_le_of_no_moore`, `ramsey_eq_iff_moore`: `R(C₄, K_{3,n}) = (q+1)²+2` if there is such a
  Moore graph, and `R(C₄, K_{3,n}) ≤ (q+1)²` if there is none.
-/

open MooreC LocalCount in
/-- The standing hypotheses hold for a good graph on `(q+1)²` vertices. -/
theorem hyp_of_good {q : ℕ} (hq : 3 ≤ q) {adj : Fin ((q + 1) ^ 2) → Fin ((q + 1) ^ 2) → Prop}
    [DecidableRel adj] (hs : ∀ x y, adj x y → adj y x) (hi : ∀ x, ¬ adj x x)
    (hC : ¬ ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b ∧ adj b c ∧ adj c d ∧ adj d a)
    (hK : ¬ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin ((q + 1) ^ 2)),
      S.card = q ^ 2 - q + 1 ∧
      ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ adj a x ∧ ¬ adj b x ∧ ¬ adj c x) : Hyp adj q := by
  have e1 : (q + 1) ^ 2 = q * q + 2 * q + 1 := by ring
  have e2 : q ^ 2 = q * q := by ring
  have e3 : q ≤ q * q := Nat.le_mul_of_pos_left q (by omega)
  refine ⟨base_of hs hi hC, ?_, hq, ?_⟩
  · intro a b c hab hac hbc
    have := U3_large hK hab hac hbc
    omega
  · rw [Fintype.card_fin]
    exact e1

open MooreC LocalCount in
/-- **Structure.** For `q ≥ 3` a graph on `(q+1)²` vertices has no `C₄` and no `K_{3,q²-q+1}` in the
complement if and only if it is a Moore graph of degree `q+1` with a vertex (the last one)
removed. -/
theorem good_iff_moore_minus_vertex (q : ℕ) (hq : 3 ≤ q)
    (adj : Fin ((q + 1) ^ 2) → Fin ((q + 1) ^ 2) → Prop)
    (hs : ∀ x y, adj x y → adj y x) (hi : ∀ x, ¬ adj x x) :
    ((¬ ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adj a b ∧ adj b c ∧ adj c d ∧ adj d a) ∧
      (¬ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin ((q + 1) ^ 2)),
        S.card = q ^ 2 - q + 1 ∧
        ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ adj a x ∧ ¬ adj b x ∧ ¬ adj c x)) ↔
    ∃ G : SimpleGraph (Fin ((q + 1) ^ 2 + 1)), IsMoore (q + 1) G ∧
      ∀ x y : Fin ((q + 1) ^ 2), G.Adj x.castSucc y.castSucc ↔ adj x y := by
  classical
  constructor
  · rintro ⟨hC, hK⟩
    obtain ⟨G, hG, hGa⟩ := (hyp_of_good hq hs hi hC hK).moore_ext finSuccEquivLast.symm
    refine ⟨G, hG, fun x y => ?_⟩
    have h1 := hGa (some x) (some y)
    rw [finSuccEquivLast_symm_some, finSuccEquivLast_symm_some] at h1
    exact h1
  · rintro ⟨G, hG, hGa⟩
    have hgood := good_of_isMoore q (by omega) hG
    have hinj := Fin.castSucc_injective ((q + 1) ^ 2)
    constructor
    · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
      exact hG.2.2 a.castSucc b.castSucc c.castSucc d.castSucc (hinj.ne hac) (hinj.ne hbd)
        ((hGa _ _).mpr h1) ((hGa _ _).mpr h2) ((hGa _ _).mpr h3) ((hGa _ _).mpr h4)
    · rintro ⟨a, b, c, hab, hac, hbc, S, hS, hS'⟩
      refine hgood ⟨a.castSucc, b.castSucc, c.castSucc, hinj.ne hab, hinj.ne hac, hinj.ne hbc,
        S.map Fin.castSuccEmb, by rw [Finset.card_map, hS], fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hS' x hx
      exact ⟨hinj.ne g1, hinj.ne g2, hinj.ne g3, fun h => g4 ((hGa _ _).mp h),
        fun h => g5 ((hGa _ _).mp h), fun h => g6 ((hGa _ _).mp h)⟩

open MooreC LocalCount in
/-- A good graph on `(q+1)²` vertices gives a Moore graph of degree `q+1`. -/
theorem moore_of_not_arrows (q : ℕ) (hq : 2 ≤ q)
    (h : ¬ Arrows ((q + 1) ^ 2) (q ^ 2 - q + 1)) : MooreExists (q + 1) := by
  rcases (show q = 2 ∨ 3 ≤ q by omega) with rfl | hq3
  · exact mooreExists_three
  · simp only [Arrows, not_forall, not_or] at h
    obtain ⟨adj, hs, hi, h1, h2⟩ := h
    obtain ⟨G, hG, -⟩ := (good_iff_moore_minus_vertex q hq3 adj hs hi).mp ⟨h1, h2⟩
    exact ⟨G, hG⟩

/-- **Theorem C.** -/
theorem not_arrows_iff_moore (q : ℕ) (hq : 2 ≤ q) :
    ¬ Arrows ((q + 1) ^ 2) (q ^ 2 - q + 1) ↔ MooreExists (q + 1) :=
  ⟨moore_of_not_arrows q hq, fun h ha =>
    not_arrows_succ_of_moore q hq h (ha.mono (Nat.le_succ _))⟩

/-- If there is no Moore graph of degree `q+1`, then `R(C₄, K_{3,q²-q+1}) ≤ (q+1)²`. -/
theorem ramsey_le_of_no_moore (q : ℕ) (hq : 2 ≤ q) (h : ¬ MooreExists (q + 1)) :
    ramseyC4K3 (q ^ 2 - q + 1) ≤ (q + 1) ^ 2 := by
  refine Nat.sInf_le ?_
  by_contra hA
  exact h ((not_arrows_iff_moore q hq).mp hA)

/-- If there is a Moore graph of degree `q+1`, then `R(C₄, K_{3,q²-q+1}) = (q+1)²+2`. -/
theorem ramsey_eq_of_moore (q : ℕ) (hq : 2 ≤ q) (h : MooreExists (q + 1)) :
    ramseyC4K3 (q ^ 2 - q + 1) = (q + 1) ^ 2 + 2 :=
  ramseyC4K3_eq (N := (q + 1) ^ 2 + 1) (arrows_add_two q hq) (not_arrows_succ_of_moore q hq h)

/-- `R(C₄, K_{3,q²-q+1}) = (q+1)²+2` if and only if there is a Moore graph of degree `q+1`;
otherwise `R(C₄, K_{3,q²-q+1}) ≤ (q+1)²` (`ramsey_le_of_no_moore`). -/
theorem ramsey_eq_iff_moore (q : ℕ) (hq : 2 ≤ q) :
    ramseyC4K3 (q ^ 2 - q + 1) = (q + 1) ^ 2 + 2 ↔ MooreExists (q + 1) := by
  refine ⟨fun h => ?_, ramsey_eq_of_moore q hq⟩
  by_contra hM
  have := ramsey_le_of_no_moore q hq hM
  omega

/-- The value `(q+1)²+1` never occurs. -/
theorem ramsey_dichotomy (q : ℕ) (hq : 2 ≤ q) :
    ramseyC4K3 (q ^ 2 - q + 1) ≤ (q + 1) ^ 2 ∨ ramseyC4K3 (q ^ 2 - q + 1) = (q + 1) ^ 2 + 2 := by
  by_cases h : MooreExists (q + 1)
  · exact Or.inr (ramsey_eq_of_moore q hq h)
  · exact Or.inl (ramsey_le_of_no_moore q hq h)

/-- The missing Moore graph: `R(C₄, K_{3,3081}) = 3251` if and only if there is a Moore graph of
degree 57. -/
theorem ramsey_3081_iff : ramseyC4K3 3081 = 3251 ↔ MooreExists 57 :=
  ramsey_eq_iff_moore 56 (by omega)

/-- **`R(C₄, K_{3,31}) = 51`** (the Hoffman–Singleton graph). -/
theorem ramsey_31 : ramseyC4K3 31 = 51 := ramsey_eq_of_moore 6 (by omega) mooreExists_seven
