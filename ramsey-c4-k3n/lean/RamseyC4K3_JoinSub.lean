import RamseyC4K3_JoinDegrees

/-!
# Theorem I, part 2: the graph without the very low vertices

Without `V0` all degrees are within `4 m² + m + 3` of the square root of the order; light vertices are a
positive proportion; covers of sets far from `V0` are the same in both graphs.
-/

open Finset LocalCount K4 Km

set_option linter.unusedSectionVars false

namespace KI

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- many vertices of degree at most `√N + 1/2 + η` -/
lemma many_light (H : C4Free adj) {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hN : 1 ≤ Fintype.card V)
    (hdeg : ∀ v, √(Fintype.card V : ℝ) - K ≤ (nb adj v).card) :
    η / (K + 1 / 2 + η) * Fintype.card V ≤
      ((univ.filter (fun v => ((nb adj v).card : ℝ) ≤ √(Fintype.card V : ℝ) + 1 / 2 + η)).card : ℝ) := by
  have hs := KG.sum_deg_lt H hN
  set x := √(Fintype.card V : ℝ) with hx
  set A := univ.filter (fun v => ((nb adj v).card : ℝ) ≤ x + 1 / 2 + η) with hA
  have h5 := sum_filter_add_sum_filter_not univ (fun v => ((nb adj v).card : ℝ) ≤ x + 1 / 2 + η)
    (fun v => ((nb adj v).card : ℝ))
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => ((nb adj v).card : ℝ) ≤ x + 1 / 2 + η)
  rw [card_univ] at h3
  have hA1 : A.card • (x - K) ≤ ∑ v ∈ A, ((nb adj v).card : ℝ) :=
    card_nsmul_le_sum A (fun v => ((nb adj v).card : ℝ)) (x - K) (fun v _ => hdeg v)
  have hA2 : (univ.filter (fun v => ¬ ((nb adj v).card : ℝ) ≤ x + 1 / 2 + η)).card • (x + 1 / 2 + η) ≤
      ∑ v ∈ univ.filter (fun v => ¬ ((nb adj v).card : ℝ) ≤ x + 1 / 2 + η), ((nb adj v).card : ℝ) :=
    card_nsmul_le_sum _ (fun v => ((nb adj v).card : ℝ)) (x + 1 / 2 + η) (fun v hv => by
      rw [mem_filter] at hv
      push Not at hv
      exact hv.2.le)
  rw [nsmul_eq_mul] at hA1 hA2
  have h6 : ((univ.filter (fun v => ¬ ((nb adj v).card : ℝ) ≤ x + 1 / 2 + η)).card : ℝ) =
      Fintype.card V - A.card := by
    rw [← h3]
    push_cast
    ring
  rw [h6] at hA2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- few vertices without a common neighbour -/
lemma nc_le (H : C4Free adj) {K : ℝ}
    (hdeg : ∀ v, |((nb adj v).card : ℝ) - √(Fintype.card V : ℝ)| ≤ K)
    (hx : K + 1 ≤ √(Fintype.card V : ℝ)) (v : V) :
    ((nc adj v).card : ℝ) ≤ (2 * K + 1) * √(Fintype.card V : ℝ) := by
  have hx2 : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  set x := √(Fintype.card V : ℝ) with hxd
  have h1 : ∑ w ∈ nb adj v, (((nb adj w).card : ℝ) - 1) + (nc adj v).card + 1 = x ^ 2 := by
    rw [hx2]
    exact_mod_cast sum_deg_nb H v
  have h2 : (nb adj v).card • (x - K - 1) ≤ ∑ w ∈ nb adj v, (((nb adj w).card : ℝ) - 1) :=
    card_nsmul_le_sum (nb adj v) (fun w => ((nb adj w).card : ℝ) - 1) (x - K - 1)
      (fun w _ => by linarith [(abs_le.mp (hdeg w)).1])
  rw [nsmul_eq_mul] at h2
  have h3 : (x - K) * (x - K - 1) ≤ ((nb adj v).card : ℝ) * (x - K - 1) :=
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hdeg v)).1]) (by linarith)
  nlinarith [sq_nonneg (K + 1 / 2)]

/-- the graph without `V0`: order and degrees -/
lemma sub_bounds (H : C4Free adj) {m : ℕ} (hV0 : (V0 adj m).card < 4 * m ^ 2)
    (hx : ((m : ℝ) + 1) * (m + 2) + 4 * m ^ 2 ≤ √(Fintype.card V : ℝ)) :
    √(Fintype.card V : ℝ) - 1 ≤ √(Fintype.card {v // v ∉ V0 adj m} : ℝ) ∧
    √(Fintype.card {v // v ∉ V0 adj m} : ℝ) ≤ √(Fintype.card V : ℝ) ∧
    ∀ v : {v // v ∉ V0 adj m}, |((nb (subAdj adj (V0 adj m)) v).card : ℝ) -
      √(Fintype.card {v // v ∉ V0 adj m} : ℝ)| ≤ 4 * m ^ 2 + m + 3 := by
  have hx2 : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hB : (V0 adj m).card ≤ Fintype.card V := card_le_univ _
  have hc : (Fintype.card {v // v ∉ V0 adj m} : ℝ) = Fintype.card V - (V0 adj m).card := by
    rw [card_sub, Nat.cast_sub hB]
  have hB4 : ((V0 adj m).card : ℝ) ≤ 4 * m ^ 2 := by
    have : (V0 adj m).card ≤ 4 * m ^ 2 := hV0.le
    exact_mod_cast this
  set x := √(Fintype.card V : ℝ) with hxd
  have hx1 : 4 * (m : ℝ) ^ 2 + 2 ≤ x := by nlinarith
  have e1 : x - 1 ≤ √(Fintype.card {v // v ∉ V0 adj m} : ℝ) := by
    rw [show x - 1 = √((x - 1) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by rw [hc]; nlinarith)
  have e2 : √(Fintype.card {v // v ∉ V0 adj m} : ℝ) ≤ x :=
    Real.sqrt_le_sqrt (by rw [hc]; have := Nat.cast_nonneg (α := ℝ) (V0 adj m).card; linarith)
  refine ⟨e1, e2, fun v => ?_⟩
  have d1 := deg_le H hV0 (by nlinarith) v
  have d2 : (((nb (subAdj adj (V0 adj m)) v).card : ℕ) : ℝ) ≤ (nb adj v).card := by
    exact_mod_cast card_nb_sub_le (V0 adj m) v
  have d3 : ((nb adj v).card : ℝ) ≤ (nb (subAdj adj (V0 adj m)) v).card + (V0 adj m).card := by
    exact_mod_cast card_nb_sub_ge (V0 adj m) v
  have d4 : x - m < (nb adj v).card := by
    have := v.2
    rw [mem_V0] at this
    push Not at this
    exact this
  rw [abs_le]
  constructor <;> linarith

/-- the vertices outside `B` that are adjacent to a vertex of `B` -/
def nearB (adj : V → V → Prop) [DecidableRel adj] (B : Finset V) : Finset {v // v ∉ B} :=
  univ.filter (fun v => ∃ w ∈ B, adj v w)

lemma card_nearB (H : C4Free adj) (B : Finset V) {D : ℕ} (hd : ∀ v, (nb adj v).card ≤ D) :
    (nearB adj B).card ≤ B.card * D := by
  have h1 : (nearB adj B).map (Function.Embedding.subtype _) ⊆ B.biUnion (nb adj) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    obtain ⟨b, hb, hvb⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨b, hb, mem_nb.mpr (H.symm _ _ hvb)⟩
  have h2 := card_le_card h1
  rw [card_map] at h2
  exact h2.trans (card_biUnion_le_card_mul _ _ _ (fun b _ => hd b))

/-- covers far from `B` are the same with and without `B` -/
lemma cov_sub_eq (B : Finset V) (T : Finset {v // v ∉ B}) (hT : ∀ t ∈ T, t ∉ nearB adj B) :
    (cov adj (T.map (Function.Embedding.subtype _))).card = (cov (subAdj adj B) T).card := by
  have e : cov adj (T.map (Function.Embedding.subtype _)) =
      (cov (subAdj adj B) T).map (Function.Embedding.subtype _) := by
    ext w
    simp only [cov, mem_biUnion, mem_map, mem_cl, Function.Embedding.coe_subtype, subAdj]
    constructor
    · rintro ⟨t', ⟨t, ht, rfl⟩, hw⟩
      rcases hw with rfl | hw
      · exact ⟨t, ⟨t, ht, Or.inl rfl⟩, rfl⟩
      · have hwB : w ∉ B := fun h => hT t ht (mem_filter.mpr ⟨mem_univ _, w, h, hw⟩)
        exact ⟨⟨w, hwB⟩, ⟨t, ht, Or.inr hw⟩, rfl⟩
    · rintro ⟨u, ⟨t, ht, hu⟩, rfl⟩
      refine ⟨t, ⟨t, ht, rfl⟩, ?_⟩
      rcases hu with rfl | hu
      · exact Or.inl rfl
      · exact Or.inr hu
  rw [e, card_map]

end KI
