import RamseyC4K3_JoinBasic
import RamseyC4K3_ConstMain

/-!
# Theorem I, part 1: degrees outside an exceptional set

If every `m` independent vertices cover more than `m √N - c` vertices with `c ≤ m² - m`, then fewer
than `4 m²` vertices have degree at most `√N - m` (the set `V0`), and every degree is at most
`√N + 4 m² + m + 2`.  Without `V0` the graph has all degrees within a constant of the square root of
its order.
-/

open Finset LocalCount K4 Km

set_option linter.unusedSectionVars false

namespace KI

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- the vertices of degree at most `√N - m` -/
noncomputable def V0 (adj : V → V → Prop) [DecidableRel adj] (m : ℕ) : Finset V :=
  univ.filter (fun v => ((nb adj v).card : ℝ) ≤ √(Fintype.card V : ℝ) - m)

lemma mem_V0 {m : ℕ} {v : V} :
    v ∈ V0 adj m ↔ ((nb adj v).card : ℝ) ≤ √(Fintype.card V : ℝ) - m := by
  simp [V0]

/-- few very low vertices -/
lemma card_V0 (H : C4Free adj) {m : ℕ} {c : ℝ} (hc : c ≤ (m : ℝ) ^ 2 - m)
    (hind : ∀ T : Finset V, T.card = m → (∀ x ∈ T, ∀ y ∈ T, ¬ adj x y) →
      (m : ℝ) * √(Fintype.card V : ℝ) - c < (cov adj T).card) :
    (V0 adj m).card < 4 * m ^ 2 := by
  by_contra h
  push Not at h
  obtain ⟨I, hI, hIc, hIi⟩ := Kh.exists_indep H m (V0 adj m) h
  have h1 := hind I hIc hIi
  have h2 : (cov adj I).card ≤ ∑ x ∈ I, (cl adj x).card := card_biUnion_le
  have h3 : ∀ x ∈ I, ((cl adj x).card : ℝ) ≤ √(Fintype.card V : ℝ) - m + 1 := by
    intro x hx
    have := mem_V0.mp (hI hx)
    rw [card_cl H]
    push_cast
    linarith
  have h4 : ∑ x ∈ I, ((cl adj x).card : ℝ) ≤ I.card • (√(Fintype.card V : ℝ) - m + 1) :=
    sum_le_card_nsmul I (fun x => ((cl adj x).card : ℝ)) _ h3
  rw [nsmul_eq_mul, hIc] at h4
  have h5 : ((cov adj I).card : ℝ) ≤ ∑ x ∈ I, ((cl adj x).card : ℝ) := by
    have : ((cov adj I).card : ℝ) ≤ ((∑ x ∈ I, (cl adj x).card : ℕ) : ℝ) := by exact_mod_cast h2
    rwa [Nat.cast_sum] at this
  linarith

/-- all degrees are at most `√N + 4 m² + m + 2` -/
lemma deg_le (H : C4Free adj) {m : ℕ} (hV0 : (V0 adj m).card < 4 * m ^ 2)
    (hx : ((m : ℝ) + 1) * (m + 2) ≤ √(Fintype.card V : ℝ)) (v : V) :
    ((nb adj v).card : ℝ) ≤ √(Fintype.card V : ℝ) + 4 * m ^ 2 + m + 2 := by
  have hx2 : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  set x := √(Fintype.card V : ℝ) with hxdef
  set T := V0 adj m with hT
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hxm : (m : ℝ) + 1 ≤ x := by nlinarith
  have h1 : ∑ u ∈ nb adj v, (((nb adj u).card : ℝ) - 1) + (nc adj v).card + 1 = x ^ 2 := by
    rw [hx2]
    exact_mod_cast sum_deg_nb H v
  have h2 := sum_sdiff (f := fun u => ((nb adj u).card : ℝ) - 1)
    (inter_subset_left (s₁ := nb adj v) (s₂ := T))
  have h3 : 0 ≤ ∑ u ∈ nb adj v ∩ T, (((nb adj u).card : ℝ) - 1) := by
    refine sum_nonneg (fun u hu => ?_)
    have : 0 < (nb adj u).card :=
      card_pos.mpr ⟨v, mem_nb.mpr (H.symm _ _ (mem_nb.mp (mem_inter.mp hu).1))⟩
    have : (1 : ℝ) ≤ (nb adj u).card := by exact_mod_cast this
    linarith
  have h4 : ((nb adj v \ (nb adj v ∩ T)).card : ℝ) * (x - m - 1) ≤
      ∑ u ∈ nb adj v \ (nb adj v ∩ T), (((nb adj u).card : ℝ) - 1) := by
    have := card_nsmul_le_sum (nb adj v \ (nb adj v ∩ T))
      (fun u => ((nb adj u).card : ℝ) - 1) (x - m - 1) (fun u hu => by
        have h5 := mem_sdiff.mp hu
        have h6 : u ∉ T := fun h => h5.2 (mem_inter.mpr ⟨h5.1, h⟩)
        have h7 : ¬ ((nb adj u).card : ℝ) ≤ x - m := fun h => h6 (mem_V0.mpr h)
        push Not at h7
        linarith)
    rwa [nsmul_eq_mul] at this
  have h5 : ((nb adj v).card : ℝ) - 4 * m ^ 2 ≤ (nb adj v \ (nb adj v ∩ T)).card := by
    have a1 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := nb adj v) (s₂ := T))
    have a2 := card_le_card (inter_subset_right (s₁ := nb adj v) (s₂ := T))
    have a3 : ((nb adj v \ (nb adj v ∩ T)).card : ℝ) + (nb adj v ∩ T).card = (nb adj v).card := by
      exact_mod_cast a1
    have a4 : ((nb adj v ∩ T).card : ℝ) ≤ T.card := by exact_mod_cast a2
    have a5 : (T.card : ℝ) ≤ 4 * m ^ 2 := by
      have : T.card ≤ 4 * m ^ 2 := hV0.le
      exact_mod_cast this
    linarith
  have h6 : ((nb adj v \ (nb adj v ∩ T)).card : ℝ) * (x - m - 1) ≤ x ^ 2 - 1 := by
    have := (Nat.cast_nonneg (nc adj v).card : (0 : ℝ) ≤ (nc adj v).card)
    linarith
  by_contra hcon
  push Not at hcon
  have h7 : (x + m + 2) * (x - m - 1) < ((nb adj v \ (nb adj v ∩ T)).card : ℝ) * (x - m - 1) := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x - m - 1 by linarith) with h0 | h0
    · nlinarith
    · exact mul_lt_mul_of_pos_right (by linarith) h0
  nlinarith

/-! ### The graph without a set `B` -/

/-- the relation on the vertices outside `B` -/
def subAdj (adj : V → V → Prop) (B : Finset V) : {v // v ∉ B} → {v // v ∉ B} → Prop :=
  fun a b => adj a b

instance (B : Finset V) : DecidableRel (subAdj adj B) := fun a b =>
  (inferInstance : Decidable (adj a b))

lemma c4_sub (H : C4Free adj) (B : Finset V) : C4Free (subAdj adj B) :=
  ⟨fun x y h => H.symm _ _ h, fun x => H.irr _, fun a b c d hac hbd h1 h2 h3 h4 =>
    H.noC4 a b c d (fun e => hac (Subtype.ext e)) (fun e => hbd (Subtype.ext e)) h1 h2 h3 h4⟩

lemma card_sub (B : Finset V) : Fintype.card {v // v ∉ B} = Fintype.card V - B.card := by
  rw [Fintype.card_subtype, filter_not, filter_mem_eq_inter, univ_inter, card_sdiff, card_univ]
  · simp

lemma nb_sub (B : Finset V) (v : {v // v ∉ B}) :
    ((nb (subAdj adj B) v).map (Function.Embedding.subtype _)) = (nb adj v).filter (fun w => w ∉ B) := by
  ext w
  simp only [mem_map, mem_nb, Function.Embedding.coe_subtype, mem_filter, subAdj]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, u.2⟩
  · rintro ⟨hw, hB⟩
    exact ⟨⟨w, hB⟩, hw, rfl⟩

lemma card_nb_sub (B : Finset V) (v : {v // v ∉ B}) :
    (nb (subAdj adj B) v).card = ((nb adj v).filter (fun w => w ∉ B)).card := by
  rw [← nb_sub B v, card_map]

lemma card_nb_sub_le (B : Finset V) (v : {v // v ∉ B}) :
    (nb (subAdj adj B) v).card ≤ (nb adj v).card := by
  rw [card_nb_sub]
  exact card_filter_le _ _

lemma card_nb_sub_ge (B : Finset V) (v : {v // v ∉ B}) :
    (nb adj v).card ≤ (nb (subAdj adj B) v).card + B.card := by
  rw [card_nb_sub]
  have h1 := card_filter_add_card_filter_not (s := nb adj v) (fun w => w ∉ B)
  have h2 : ((nb adj v).filter (fun w => ¬ w ∉ B)).card ≤ B.card :=
    card_le_card (fun w hw => by
      have := (mem_filter.mp hw).2
      push Not at this
      exact this)
  omega

end KI
