import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp

/-!
# Potential t-subgraphs of the missing Moore graph of degree 57

D. H. Smith and R. Montemanni call a graph a *potential t-subgraph* of a Moore graph of degree k and diameter 2 if it has
t vertices of degree k - 1, each adjacent to its own set of k - 1 vertices of degree t, and girth 5
(Symmetry 16 (2024) 1563, Definition 2; the t vertices are the neighbours of a root, which is left out).
They conjectured that for k = 57 none exists for t ≥ 21 (Axioms 15 (2026) 332, Conjecture 2), and in particular none obtained by the
cyclic construction (Conjecture 1). Both statements are refuted here.

* `exists_potential_of_field`: for every finite field with q elements there is a potential (q + 1)-subgraph for degree 2q - 1.
* `exists_potential_57_30`: the case q = 29, that is, k = 57 and t = 30.
* `conjecture_2_is_false`, `exists_cyclic_57_22`, `conjecture_1_is_false`: the negations of the two conjectures.
* `exists_potential_thin`, `exists_potential_56_31`: another construction, with more branches than a bipartite leaf graph allows.
-/

open SimpleGraph

/-- A potential t-subgraph for degree k: branch vertices `w i` of degree k - 1, pairwise non-adjacent; all other vertices have degree t and
exactly one neighbour among the `w i`; the girth is 5. -/
structure IsPotentialSubgraph {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k t : ℕ) (w : Fin t → V) : Prop where
  injective : Function.Injective w
  degree_branch : ∀ i, G.degree (w i) = k - 1
  not_adj : ∀ i j, ¬ G.Adj (w i) (w j)
  degree_leaf : ∀ v, v ∉ Set.range w → G.degree v = t
  one_branch : ∀ v, v ∉ Set.range w → ∃! i, G.Adj (w i) v
  girth : G.girth = 5

/-- A graph without triangles and 4-cycles that contains a 5-cycle has girth 5. -/
theorem girth_eq_five {V : Type} {G : SimpleGraph V}
    (h3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (h4 : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (h5 : ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ p.length = 5) : G.girth = 5 := by
  have lower : (5 : ℕ∞) ≤ G.egirth := by
    rw [le_egirth]
    intro a p hp
    by_contra hlt
    have l3 := hp.three_le_length
    have l5 : p.length < 5 := by
      have := not_le.mp hlt
      exact_mod_cast this
    have : p.length = 3 ∨ p.length = 4 := by omega
    rcases this with h | h
    · match p, h with
      | .cons e1 (.cons e2 (.cons e3 .nil)), _ => exact h3 _ _ _ e1 e2 e3
    · match p, hp, h with
      | .cons (v := b) e1 (.cons (v := c) e2 (.cons (v := d) e3 (.cons e4 .nil))), hp, _ =>
        have nd := hp.support_nodup
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at nd
        exact h4 _ _ _ _ (Ne.symm nd.2.1.2) nd.1.2.1 e1 e2 e3 e4
  obtain ⟨a, p, hp, hl⟩ := h5
  have upper : G.egirth ≤ 5 := by
    have := (le_egirth (G := G) (n := G.egirth)).mp le_rfl a p hp
    rw [hl] at this
    exact_mod_cast this
  have e : G.egirth = 5 := le_antisymm upper lower
  simp [SimpleGraph.girth, e]

namespace Plane

variable {F : Type} [Field F]

/-- Coordinates of the direction belonging to a point of the projective line `Option F`. -/
def X : Option F → F
  | some _ => 1
  | none => 0
def Y : Option F → F
  | some s => s
  | none => 1

def det (D E : Option F) : F := X D * Y E - Y D * X E

theorem det_eq_zero {D E : Option F} : det D E = 0 ↔ D = E := by
  cases D <;> cases E <;> simp [det, X, Y, sub_eq_zero, eq_comm]

variable (F)

/-- Vertices: a branch for every one-dimensional subspace D; the vectors a·D, a ≠ 0; the functionals b·det(·, D), b ≠ 0. -/
abbrev Vtx := Option F ⊕ ((Option F × Fˣ) ⊕ (Option F × Fˣ))

/-- A branch is joined to its vectors and its functionals; a vector v is joined to a functional f when f(v) = 1. -/
def adj : Vtx F → Vtx F → Prop
  | .inl D, .inr (.inl (E, _)) => D = E
  | .inl D, .inr (.inr (E, _)) => D = E
  | .inr (.inl (E, _)), .inl D => D = E
  | .inr (.inr (E, _)), .inl D => D = E
  | .inr (.inl (D, a)), .inr (.inr (E, b)) => (a : F) * b * det D E = 1
  | .inr (.inr (E, b)), .inr (.inl (D, a)) => (a : F) * b * det D E = 1
  | _, _ => False

def G : SimpleGraph (Vtx F) where
  Adj := adj F
  symm := ⟨by
    rintro (D | ⟨D, a⟩ | ⟨D, a⟩) (E | ⟨E, b⟩ | ⟨E, b⟩) h <;> first | exact (h : False).elim | simpa [adj] using h⟩
  loopless := ⟨by rintro (D | ⟨D, a⟩ | ⟨D, a⟩) h <;> simp [adj] at h⟩

variable {F}

/-- Two vectors on which the same two functionals take the value 1 coincide, or the functionals do. -/
theorem key {x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : F} (e11 : x₁ * u₁ + y₁ * v₁ = 1) (e21 : x₂ * u₁ + y₂ * v₁ = 1)
    (e12 : x₁ * u₂ + y₁ * v₂ = 1) (e22 : x₂ * u₂ + y₂ * v₂ = 1) : (x₁ = x₂ ∧ y₁ = y₂) ∨ (u₁ = u₂ ∧ v₁ = v₂) := by
  by_cases h : x₁ * y₂ - x₂ * y₁ = 0
  · left
    constructor
    · linear_combination x₂ * e11 - x₁ * e21 + v₁ * h
    · linear_combination y₂ * e11 - y₁ * e21 - u₁ * h
  · right
    constructor
    · have : (x₁ * y₂ - x₂ * y₁) * (u₁ - u₂) = 0 := by linear_combination y₂ * (e11 - e12) - y₁ * (e21 - e22)
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h)
    · have : (x₁ * y₂ - x₂ * y₁) * (v₁ - v₂) = 0 := by linear_combination x₁ * (e21 - e22) - x₂ * (e11 - e12)
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h)

/-- A vector determines its direction and its factor. -/
theorem vec_inj {D E : Option F} {a b : Fˣ} (h1 : (a : F) * X D = b * X E) (h2 : (a : F) * Y D = b * Y E) : D = E ∧ a = b := by
  rcases D with _ | s <;> rcases E with _ | r
  · simp only [Y, mul_one] at h2; exact ⟨rfl, Units.ext h2⟩
  · simp only [X, mul_zero, mul_one] at h1; exact absurd h1.symm b.ne_zero
  · simp only [X, mul_zero, mul_one] at h1; exact absurd h1 a.ne_zero
  · simp only [X, Y, mul_one] at h1 h2
    obtain rfl : a = b := Units.ext h1
    exact ⟨congrArg some (mul_left_cancel₀ a.ne_zero h2), rfl⟩

theorem det_self (D : Option F) : det D D = 0 := det_eq_zero.mpr rfl

theorem no_triangle (a b c : Vtx F) : (G F).Adj a b → (G F).Adj b c → ¬ (G F).Adj c a := by
  rcases a with (A | ⟨A, x⟩ | ⟨A, x⟩) <;> rcases b with (B | ⟨B, y⟩ | ⟨B, y⟩) <;> rcases c with (C | ⟨C, z⟩ | ⟨C, z⟩) <;>
    intro h1 h2 h3 <;> simp only [G, adj] at h1 h2 h3
  all_goals
    subst_vars
    exact absurd ‹(_ : F) = 1› (by simp [det_self])

theorem no_four_cycle (a b c d : Vtx F) (hac : a ≠ c) (hbd : b ≠ d) :
    (G F).Adj a b → (G F).Adj b c → (G F).Adj c d → ¬ (G F).Adj d a := by
  have two : ∀ {D₁ D₂ E₁ E₂ : Option F} {a₁ a₂ b₁ b₂ : Fˣ}, (a₁ : F) * b₁ * det D₁ E₁ = 1 → (a₂ : F) * b₁ * det D₂ E₁ = 1 →
      (a₁ : F) * b₂ * det D₁ E₂ = 1 → (a₂ : F) * b₂ * det D₂ E₂ = 1 → (D₁ = D₂ ∧ a₁ = a₂) ∨ (E₁ = E₂ ∧ b₁ = b₂) := by
    intro D₁ D₂ E₁ E₂ a₁ a₂ b₁ b₂ h11 h21 h12 h22
    rcases key (x₁ := a₁ * X D₁) (y₁ := a₁ * Y D₁) (x₂ := a₂ * X D₂) (y₂ := a₂ * Y D₂) (u₁ := b₁ * Y E₁) (v₁ := -(b₁ * X E₁))
      (u₂ := b₂ * Y E₂) (v₂ := -(b₂ * X E₂)) (by rw [← h11, det]; ring) (by rw [← h21, det]; ring) (by rw [← h12, det]; ring)
      (by rw [← h22, det]; ring) with h | h
    · exact Or.inl (vec_inj h.1 h.2)
    · exact Or.inr (vec_inj (neg_injective h.2) h.1)
  have same : ∀ {D E : Option F} {a₁ a₂ b : Fˣ}, (a₁ : F) * b * det D E = 1 → (a₂ : F) * b * det D E = 1 → a₁ = a₂ := by
    intro D E a₁ a₂ b h1 h2
    have hd : det D E ≠ 0 := by rintro h; simp [h] at h1
    have : ((a₁ : F) - a₂) * (b * det D E) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact Units.ext (sub_eq_zero.mp h)
    · exact absurd h (mul_ne_zero b.ne_zero hd)
  have same' : ∀ {D E : Option F} {a b₁ b₂ : Fˣ}, (a : F) * b₁ * det D E = 1 → (a : F) * b₂ * det D E = 1 → b₁ = b₂ := by
    intro D E a b₁ b₂ h1 h2
    exact same (D := D) (E := E) (b := a) (by rw [mul_comm (b₁ : F)]; exact h1) (by rw [mul_comm (b₂ : F)]; exact h2)
  rcases a with (A | ⟨A, x⟩ | ⟨A, x⟩) <;> rcases b with (B | ⟨B, y⟩ | ⟨B, y⟩) <;> rcases c with (C | ⟨C, z⟩ | ⟨C, z⟩) <;>
    rcases d with (D | ⟨D, w⟩ | ⟨D, w⟩) <;> intro h1 h2 h3 h4 <;> simp only [G, adj] at h1 h2 h3 h4
  all_goals first
    | (subst_vars; exact hac rfl)
    | (subst_vars; exact hbd rfl)
    | (subst_vars; exact hac (by rw [same h1 h2]))
    | (subst_vars; exact hac (by rw [same' h1 h2]))
    | (subst_vars; exact hbd (by rw [same h2 h3]))
    | (subst_vars; exact hbd (by rw [same' h2 h3]))
    | (subst_vars; exact hac (by rw [same h4 h3]))
    | (subst_vars; exact hac (by rw [same' h4 h3]))
    | (subst_vars; exact hbd (by rw [same h1 h4]))
    | (subst_vars; exact hbd (by rw [same' h1 h4]))
    | (rcases two h1 h2 h4 h3 with ⟨p, q⟩ | ⟨p, q⟩
       · exact hac (by rw [p, q])
       · exact hbd (by rw [p, q]))
    | (rcases two h1 h4 h2 h3 with ⟨p, q⟩ | ⟨p, q⟩
       · exact hbd (by rw [p, q])
       · exact hac (by rw [p, q]))

section Degrees

variable [Fintype F] [DecidableEq F]

instance : DecidableRel (G F).Adj := by
  rintro (D | ⟨D, a⟩ | ⟨D, a⟩) (E | ⟨E, b⟩ | ⟨E, b⟩) <;> simp only [G, adj] <;> infer_instance

/-- The neighbours of a branch: its vectors and its functionals. -/
def branchNbrs (D : Option F) : (G F).neighborSet (.inl D) ≃ Fˣ ⊕ Fˣ where
  toFun v := match v with
    | ⟨.inl _, h⟩ => (h : False).elim
    | ⟨.inr (.inl (_, a)), _⟩ => .inl a
    | ⟨.inr (.inr (_, a)), _⟩ => .inr a
  invFun u := match u with
    | .inl a => ⟨.inr (.inl (D, a)), (rfl : D = D)⟩
    | .inr a => ⟨.inr (.inr (D, a)), (rfl : D = D)⟩
  left_inv := by
    rintro ⟨_ | ⟨E, a⟩ | ⟨E, a⟩, h⟩
    · exact (h : False).elim
    · obtain rfl : D = E := h
      rfl
    · obtain rfl : D = E := h
      rfl
  right_inv := by rintro (a | a) <;> rfl

theorem degree_branch (D : Option F) : (G F).degree (.inl D) = 2 * (Fintype.card F - 1) := by
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (branchNbrs D), Fintype.card_sum, Fintype.card_units]
  ring

/-- The factor of the unique neighbour in another branch. -/
def fac (a : Fˣ) (D : Option F) (E : {E : Option F // E ≠ D}) : Fˣ :=
  (a * Units.mk0 (det D E.1) (fun h => E.2 (det_eq_zero.mp h).symm))⁻¹

omit [Fintype F] [DecidableEq F] in
theorem fac_spec (a : Fˣ) (D : Option F) (E : {E : Option F // E ≠ D}) : (a : F) * fac a D E * det D E.1 = 1 := by
  have h : det D E.1 ≠ 0 := fun h => E.2 (det_eq_zero.mp h).symm
  have ha := a.ne_zero
  simp only [fac, mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp

def vecNbrs (D : Option F) (a : Fˣ) : (G F).neighborSet (.inr (.inl (D, a))) ≃ Option {E : Option F // E ≠ D} where
  toFun v := match v with
    | ⟨.inl _, _⟩ => none
    | ⟨.inr (.inl _), h⟩ => (h : False).elim
    | ⟨.inr (.inr (E, b)), h⟩ => some ⟨E, by
        rintro rfl
        have h' : (a : F) * b * det E E = 1 := h
        simp [det_self] at h'⟩
  invFun u := match u with
    | none => ⟨.inl D, (rfl : D = D)⟩
    | some E => ⟨.inr (.inr (E.1, fac a D E)), fac_spec a D E⟩
  left_inv := by
    rintro ⟨E | ⟨E, b⟩ | ⟨E, b⟩, h⟩
    · obtain rfl : E = D := h
      rfl
    · exact (h : False).elim
    · have h' : (a : F) * b * det D E = 1 := h
      have hE : E ≠ D := by rintro rfl; simp [det_self] at h'
      have hs := fac_spec a D ⟨E, hE⟩
      have hd : det D E ≠ 0 := fun h => hE (det_eq_zero.mp h).symm
      have : fac a D ⟨E, hE⟩ = b := by
        apply Units.ext
        have : ((fac a D ⟨E, hE⟩ : F) - b) * (a * det D E) = 0 := by linear_combination hs - h'
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero a.ne_zero hd))
      simp only [this]
  right_inv := by rintro (_ | E) <;> rfl

def funNbrs (D : Option F) (a : Fˣ) : (G F).neighborSet (.inr (.inr (D, a))) ≃ Option {E : Option F // E ≠ D} where
  toFun v := match v with
    | ⟨.inl _, _⟩ => none
    | ⟨.inr (.inr _), h⟩ => (h : False).elim
    | ⟨.inr (.inl (E, b)), h⟩ => some ⟨E, by
        rintro rfl
        have h' : (b : F) * a * det E E = 1 := h
        simp [det_self] at h'⟩
  invFun u := match u with
    | none => ⟨.inl D, (rfl : D = D)⟩
    | some E => ⟨.inr (.inl (E.1, -fac a D E)), by
        have h := fac_spec a D E
        have e : det E.1 D = -det D E.1 := by simp only [det]; ring
        show ((-fac a D E : Fˣ) : F) * a * det E.1 D = 1
        rw [e, Units.val_neg, ← h]; ring⟩
  left_inv := by
    rintro ⟨E | ⟨E, b⟩ | ⟨E, b⟩, h⟩
    · obtain rfl : E = D := h
      rfl
    · have h' : (b : F) * a * det E D = 1 := h
      have e : det E D = -det D E := by simp only [det]; ring
      have hE : E ≠ D := by rintro rfl; simp [det_self] at h'
      have hs := fac_spec a D ⟨E, hE⟩
      have hd : det D E ≠ 0 := fun h => hE (det_eq_zero.mp h).symm
      rw [e] at h'
      have : -fac a D ⟨E, hE⟩ = b := by
        apply Units.ext
        have : (((-fac a D ⟨E, hE⟩ : Fˣ) : F) - b) * (a * det D E) = 0 := by
          rw [Units.val_neg]; linear_combination h' - hs
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero a.ne_zero hd))
      simp only [this]
    · exact (h : False).elim
  right_inv := by rintro (_ | E) <;> rfl

omit [Field F] in
theorem card_others (D : Option F) : Fintype.card (Option {E : Option F // E ≠ D}) = Fintype.card F + 1 := by
  have h : Fintype.card {E : Option F // E ≠ D} = Fintype.card F := by
    rw [Fintype.card_subtype_compl, Fintype.card_option, Fintype.card_subtype_eq, Nat.add_sub_cancel]
  rw [Fintype.card_option, h]

theorem degree_leaf (x : (Option F × Fˣ) ⊕ (Option F × Fˣ)) : (G F).degree (.inr x) = Fintype.card F + 1 := by
  rcases x with ⟨D, a⟩ | ⟨D, a⟩
  · rw [← card_neighborSet_eq_degree, Fintype.card_congr (vecNbrs D a), card_others]
  · rw [← card_neighborSet_eq_degree, Fintype.card_congr (funNbrs D a), card_others]

omit [Fintype F] [DecidableEq F] in
theorem one_branch (x : (Option F × Fˣ) ⊕ (Option F × Fˣ)) : ∃! D : Option F, (G F).Adj (.inl D) (.inr x) := by
  rcases x with ⟨D, a⟩ | ⟨D, a⟩ <;> exact ⟨D, rfl, fun E h => h⟩

omit [Fintype F] [DecidableEq F] in
/-- The 5-cycle: branch of (1,0), the vector (1,0), the functional det(·,(1,1)), the vector -(0,1), the functional det(·,(1,0)). -/
theorem five_cycle : ∃ (a : Vtx F) (p : (G F).Walk a a), p.IsCycle ∧ p.length = 5 := by
  let a : Vtx F := .inl (some 0)
  let b : Vtx F := .inr (.inl (some 0, 1))
  let c : Vtx F := .inr (.inr (some 1, 1))
  let d : Vtx F := .inr (.inl (none, -1))
  let e : Vtx F := .inr (.inr (some 0, 1))
  have h1 : (G F).Adj a b := (rfl : (some 0 : Option F) = some 0)
  have h2 : (G F).Adj b c := by show ((1 : Fˣ) : F) * ((1 : Fˣ) : F) * det (some 0) (some 1) = 1; simp [det, X, Y]
  have h3 : (G F).Adj c d := by show ((-1 : Fˣ) : F) * ((1 : Fˣ) : F) * det none (some 1) = 1; simp [det, X, Y]
  have h4 : (G F).Adj d e := by show ((-1 : Fˣ) : F) * ((1 : Fˣ) : F) * det none (some 0) = 1; simp [det, X, Y]
  have h5 : (G F).Adj e a := (rfl : (some 0 : Option F) = some 0)
  refine ⟨a, .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩ <;> simp [a, b, c, d, e]

end Degrees

end Plane

/-- For every finite field with q elements there is a potential (q + 1)-subgraph for degree 2q - 1. -/
theorem exists_potential_of_field (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (w : Fin (Fintype.card F + 1) → V),
      IsPotentialSubgraph G (2 * Fintype.card F - 1) (Fintype.card F + 1) w := by
  have e : Fin (Fintype.card F + 1) ≃ Option F := (Fintype.equivFinOfCardEq (by simp)).symm
  have hq : 0 < Fintype.card F := Fintype.card_pos
  refine ⟨Plane.Vtx F, inferInstance, Plane.G F, inferInstance, fun i => .inl (e i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h; exact e.injective (Sum.inl_injective h)
  · intro i; rw [Plane.degree_branch]; omega
  · intro i j h; exact h
  · rintro (D | x) hv
    · exact absurd ⟨e.symm D, by simp⟩ hv
    · exact Plane.degree_leaf x
  · rintro (D | x) hv
    · exact absurd ⟨e.symm D, by simp⟩ hv
    · obtain ⟨D, h, u⟩ := Plane.one_branch x
      exact ⟨e.symm D, by simpa using h, fun i hi => by rw [← u _ hi, e.symm_apply_apply]⟩
  · exact girth_eq_five Plane.no_triangle Plane.no_four_cycle Plane.five_cycle

/-- k = 57: a potential 30-subgraph exists. -/
theorem exists_potential_57_30 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (w : Fin 30 → V), IsPotentialSubgraph G 57 30 w := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have h := exists_potential_of_field (ZMod 29)
  rw [ZMod.card] at h
  exact h

/-- Conjecture 2 of Smith and Montemanni (Axioms 15 (2026) 332) is false. -/
theorem conjecture_2_is_false :
    ¬ ∀ t, 21 ≤ t → ¬ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (w : Fin t → V),
      IsPotentialSubgraph G 57 t w :=
  fun h => h 30 (by norm_num) exists_potential_57_30

/-! ## More branches than a bipartite leaf graph allows -/

namespace Thin

variable {F : Type} [Field F]

/-- Leaves: points (s, β), and lines (s, α) with α not in U. -/
abbrev Leaf (U : Finset Fˣ) := (F × Fˣ) ⊕ (F × {a : Fˣ // a ∉ U})

/-- A point (s, β) and a line (s', α) are joined when α β (s - s') = 1. Points (s, β) and (s', -β) are joined when u β (s - s') = 1 for some u in U. -/
def adj (U : Finset Fˣ) : F ⊕ Leaf U → F ⊕ Leaf U → Prop
  | .inl s, .inr (.inl (s', _)) => s = s'
  | .inl s, .inr (.inr (s', _)) => s = s'
  | .inr (.inl (s', _)), .inl s => s = s'
  | .inr (.inr (s', _)), .inl s => s = s'
  | .inr (.inl (s, b)), .inr (.inr (s', a)) => (a.1 : F) * b * (s - s') = 1
  | .inr (.inr (s', a)), .inr (.inl (s, b)) => (a.1 : F) * b * (s - s') = 1
  | .inr (.inl (s, b)), .inr (.inl (s', b')) => b' = -b ∧ ∃ u ∈ U, (u : F) * b * (s - s') = 1
  | .inr (.inr _), .inr (.inr _) => False
  | .inl _, .inl _ => False

def G (U : Finset Fˣ) : SimpleGraph (F ⊕ Leaf U) where
  Adj := adj U
  symm := ⟨by
    rintro (s | ⟨s, b⟩ | ⟨s, a⟩) (s' | ⟨s', b'⟩ | ⟨s', a'⟩) h
    · exact (h : False).elim
    · exact h
    · exact h
    · exact h
    · obtain ⟨rfl, u, hu, e⟩ := h
      exact ⟨by simp, u, hu, by rw [← e, Units.val_neg]; ring⟩
    · exact h
    · exact h
    · exact h
    · exact (h : False).elim⟩
  loopless := ⟨by
    rintro (s | ⟨s, b⟩ | ⟨s, a⟩) h
    · exact h
    · obtain ⟨_, u, _, e⟩ := h
      simp at e
    · exact h⟩

/-- The two properties of U used in the theorem. -/
def Doubling (U : Finset Fˣ) : Prop := ∀ u ∈ U, ∀ a : Fˣ, (a : F) = 2 * u → a ∈ U
def Sidon (U : Finset Fˣ) : Prop := ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ u₃ ∈ U, ∀ u₄ ∈ U,
  (u₁ : F)⁻¹ + (u₃ : F)⁻¹ = (u₂ : F)⁻¹ + (u₄ : F)⁻¹ → u₁ = u₂ ∨ u₁ = u₄

variable {U : Finset Fˣ}

theorem neg_ne (h2 : (2 : F) ≠ 0) (b : Fˣ) : -b ≠ b := by
  intro h
  have : (2 : F) * b = 0 := by
    have := congrArg (Units.val) h
    rw [Units.val_neg] at this
    linear_combination -this
  exact (mul_ne_zero h2 b.ne_zero) this

/-- Two points on two common lines coincide, or the lines coincide. -/
theorem two_lines {s₁ s₂ r₁ r₂ : F} {b₁ b₂ a₁ a₂ : Fˣ} (e11 : (a₁ : F) * b₁ * (s₁ - r₁) = 1) (e12 : (a₁ : F) * b₂ * (s₂ - r₁) = 1)
    (e21 : (a₂ : F) * b₁ * (s₁ - r₂) = 1) (e22 : (a₂ : F) * b₂ * (s₂ - r₂) = 1) :
    (s₁ = s₂ ∧ b₁ = b₂) ∨ (r₁ = r₂ ∧ a₁ = a₂) := by
  by_cases hb : b₁ = b₂
  · left
    subst hb
    have : (a₁ : F) * b₁ * (s₁ - s₂) = 0 := by linear_combination e11 - e12
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero a₁.ne_zero b₁.ne_zero)), rfl⟩
  · right
    have hb' : (b₂ : F) - b₁ ≠ 0 := fun h => hb (Units.ext (sub_eq_zero.mp h)).symm
    have f1 : (b₁ : F) * (s₁ - r₁) = b₂ * (s₂ - r₁) :=
      mul_left_cancel₀ a₁.ne_zero (by linear_combination e11 - e12)
    have f2 : (b₁ : F) * (s₁ - r₂) = b₂ * (s₂ - r₂) :=
      mul_left_cancel₀ a₂.ne_zero (by linear_combination e21 - e22)
    have hr : r₁ = r₂ := by
      have : ((b₂ : F) - b₁) * (r₁ - r₂) = 0 := by linear_combination f1 - f2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb')
    subst hr
    refine ⟨rfl, Units.ext ?_⟩
    have hn : (b₁ : F) * (s₁ - r₁) ≠ 0 := by
      intro h; rw [mul_assoc, h, mul_zero] at e11; exact zero_ne_one e11
    exact mul_right_cancel₀ hn (by linear_combination e11 - e21)

theorem same_type {s₁ s₂ r : F} {b a : Fˣ} (e1 : (a : F) * b * (s₁ - r) = 1) (e2 : (a : F) * b * (s₂ - r) = 1) : s₁ = s₂ := by
  have : (a : F) * b * (s₁ - s₂) = 0 := by linear_combination e1 - e2
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero a.ne_zero b.ne_zero))

/-- Adjacent points have no common line. -/
theorem no_line (hd : Doubling U) {s s' r : F} {b u : Fˣ} {a : Fˣ} (ha : a ∉ U) (hu : u ∈ U) (e : (u : F) * b * (s - s') = 1)
    (e1 : (a : F) * b * (s - r) = 1) (e2 : (a : F) * ((-b : Fˣ) : F) * (s' - r) = 1) : False := by
  refine ha (hd u hu a ?_)
  rw [Units.val_neg] at e2
  have h : (a : F) * b * (s - s') = 2 := by linear_combination e1 + e2
  have hn : (b : F) * (s - s') ≠ 0 := by
    intro h0; rw [mul_assoc, h0, mul_zero] at e; exact zero_ne_one e
  exact mul_right_cancel₀ hn (by linear_combination h - 2 * e)

theorem no_triangle (h2 : (2 : F) ≠ 0) (hd : Doubling U) (a b c : F ⊕ Leaf U) :
    (G U).Adj a b → (G U).Adj b c → ¬ (G U).Adj c a := by
  have self : ∀ {s : F} {x y : Fˣ}, (x : F) * y * (s - s) = 1 → False := by
    intro s x y h; simp at h
  rcases a with (a | ⟨a, x⟩ | ⟨a, x⟩) <;> rcases b with (b | ⟨b, y⟩ | ⟨b, y⟩) <;> rcases c with (c | ⟨c, z⟩ | ⟨c, z⟩) <;>
    intro h1 h2' h3 <;> simp only [G, adj] at h1 h2' h3
  all_goals first
    | (obtain ⟨_, u, _, e⟩ := h1; subst_vars; exact self e)
    | (obtain ⟨_, u, _, e⟩ := h2'; subst_vars; exact self e)
    | (obtain ⟨_, u, _, e⟩ := h3; subst_vars; exact self e)
    | (subst_vars; exact self h1)
    | (subst_vars; exact self h2')
    | (subst_vars; exact self h3)
    | (obtain ⟨rfl, _⟩ := h1; obtain ⟨rfl, _⟩ := h2'; obtain ⟨h, _⟩ := h3; simp at h; exact neg_ne h2 _ h.symm)
    | (obtain ⟨rfl, u, hu, e⟩ := h1; exact no_line hd z.2 hu e h3 h2')
    | (obtain ⟨rfl, u, hu, e⟩ := h2'; exact no_line hd x.2 hu e h1 h3)
    | (obtain ⟨rfl, u, hu, e⟩ := h3; exact no_line hd y.2 hu e h2' h1)

/-- The branch of a leaf. -/
def br : Leaf U → F
  | .inl (s, _) => s
  | .inr (s, _) => s

/-- Two leaves of one branch with a common neighbour among the leaves coincide. -/
theorem leaf_unique {x y z : Leaf U} (hb : br x = br z) (h1 : (G U).Adj (.inr x) (.inr y)) (h2 : (G U).Adj (.inr y) (.inr z)) : x = z := by
  have cancel : ∀ {c d : F} {p r : Fˣ}, (p : F) * c * d = 1 → (r : F) * c * d = 1 → p = r := by
    intro c d p r e1 e2
    have hn : c * d ≠ 0 := by intro h; rw [mul_assoc, h, mul_zero] at e1; exact zero_ne_one e1
    exact Units.ext (mul_right_cancel₀ hn (by linear_combination e1 - e2))
  have cancel' : ∀ {c d : F} {p r : Fˣ}, c * p * d = 1 → c * r * d = 1 → p = r := by
    intro c d p r e1 e2
    exact cancel (c := c) (d := d) (by rw [mul_comm (p : F)]; exact e1) (by rw [mul_comm (r : F)]; exact e2)
  rcases x with ⟨s, b⟩ | ⟨s, a⟩ <;> rcases y with ⟨s', b'⟩ | ⟨s', a'⟩ <;> rcases z with ⟨r, c⟩ | ⟨r, c⟩ <;>
    simp only [br] at hb <;> subst hb <;> simp only [G, adj] at h1 h2
  · obtain ⟨rfl, _⟩ := h1
    obtain ⟨rfl, _⟩ := h2
    simp
  · obtain ⟨rfl, u, hu, e⟩ := h1
    have : u = c.1 := cancel (c := (b : F)) (d := s - s') e (by rw [← h2, Units.val_neg]; ring)
    exact absurd (this ▸ hu) c.2
  · rw [cancel' h1 h2]
  · obtain ⟨rfl, u, hu, e⟩ := h2
    have : u = a.1 := cancel e h1
    exact absurd (this ▸ hu) a.2
  · rw [Subtype.ext (cancel h1 h2)]

/-- In every other branch a leaf has a neighbour. -/
theorem exists_nbr (x : Leaf U) {r : F} (hr : r ≠ br x) : ∃ y : Leaf U, br y = r ∧ (G U).Adj (.inr x) (.inr y) := by
  rcases x with ⟨s, b⟩ | ⟨s, a⟩ <;> simp only [br] at hr
  · have hd : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
    let c : Fˣ := (b * Units.mk0 (s - r) hd)⁻¹
    have e : (c : F) * b * (s - r) = 1 := by
      have hb := b.ne_zero
      simp only [c, mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
    by_cases hc : c ∈ U
    · exact ⟨.inl (r, -b), rfl, rfl, c, hc, e⟩
    · exact ⟨.inr (r, ⟨c, hc⟩), rfl, e⟩
  · have hd : r - s ≠ 0 := sub_ne_zero.mpr hr
    let c : Fˣ := (a.1 * Units.mk0 (r - s) hd)⁻¹
    have e : (a.1 : F) * c * (r - s) = 1 := by
      have ha := a.1.ne_zero
      simp only [c, mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
    exact ⟨.inl (r, c), rfl, e⟩

theorem br_ne {x y : Leaf U} (h : (G U).Adj (.inr x) (.inr y)) : br x ≠ br y := by
  rcases x with ⟨s, b⟩ | ⟨s, a⟩ <;> rcases y with ⟨s', b'⟩ | ⟨s', a'⟩ <;> simp only [G, adj] at h <;> simp only [br] <;> rintro rfl
  · obtain ⟨_, u, _, e⟩ := h; simp at e
  · simp at h
  · simp at h

theorem four_points (hs : Sidon U) {s₁ s₂ s₃ s₄ : F} {b u₁ u₂ u₃ u₄ : Fˣ} (m₁ : u₁ ∈ U) (m₂ : u₂ ∈ U) (m₃ : u₃ ∈ U) (m₄ : u₄ ∈ U)
    (e₁ : (u₁ : F) * b * (s₁ - s₂) = 1) (e₂ : (u₂ : F) * b * (s₃ - s₂) = 1) (e₃ : (u₃ : F) * b * (s₃ - s₄) = 1)
    (e₄ : (u₄ : F) * b * (s₁ - s₄) = 1) : s₁ = s₃ ∨ s₂ = s₄ := by
  have inv : ∀ {u : Fˣ} {c d : F}, (u : F) * c * d = 1 → (u : F)⁻¹ = c * d := by
    intro u c d h; exact inv_eq_of_mul_eq_one_right (by rw [← h]; ring)
  have hb := b.ne_zero
  rcases hs u₁ m₁ u₂ m₂ u₃ m₃ u₄ m₄ (by rw [inv e₁, inv e₂, inv e₃, inv e₄]; ring) with h | h
  · left
    have := inv e₁
    rw [h, inv e₂] at this
    linear_combination -(mul_left_cancel₀ hb this)
  · right
    have := inv e₁
    rw [h, inv e₄] at this
    linear_combination (mul_left_cancel₀ hb this)

theorem leaf_four (hs : Sidon U) (x y z w : Leaf U) (hxz : x ≠ z) (hyw : y ≠ w) (h1 : (G U).Adj (.inr x) (.inr y))
    (h2 : (G U).Adj (.inr y) (.inr z)) (h3 : (G U).Adj (.inr z) (.inr w)) (h4 : (G U).Adj (.inr w) (.inr x)) : False := by
  have flip : ∀ {u b : Fˣ} {s r : F}, (u : F) * ((-b : Fˣ) : F) * (s - r) = 1 → (u : F) * b * (r - s) = 1 := by
    intro u b s r h; rw [Units.val_neg] at h; linear_combination h
  rcases x with ⟨s₁, b₁⟩ | ⟨s₁, a₁⟩ <;> rcases y with ⟨s₂, b₂⟩ | ⟨s₂, a₂⟩ <;> rcases z with ⟨s₃, b₃⟩ | ⟨s₃, a₃⟩ <;>
    rcases w with ⟨s₄, b₄⟩ | ⟨s₄, a₄⟩ <;> simp only [G, adj] at h1 h2 h3 h4
  · obtain ⟨rfl, u₁, m₁, e₁⟩ := h1
    obtain ⟨rfl, u₂, m₂, e₂⟩ := h2
    obtain ⟨rfl, u₃, m₃, e₃⟩ := h3
    obtain ⟨_, u₄, m₄, e₄⟩ := h4
    simp only [neg_neg] at e₃ e₄ hxz hyw
    rcases four_points hs m₁ m₂ m₃ m₄ e₁ (flip e₂) e₃ (flip e₄) with h | h
    · exact hxz (by rw [h])
    · exact hyw (by rw [h])
  · obtain ⟨rfl, _⟩ := h1
    obtain ⟨rfl, _⟩ := h2
    simp only [neg_neg] at h3 hxz
    exact hxz (by rw [same_type h4 h3])
  · obtain ⟨rfl, _⟩ := h1
    obtain ⟨h, _⟩ := h4
    have hb : b₄ = -b₁ := by rw [h, neg_neg]
    subst hb
    exact hyw (by rw [same_type h2 h3])
  · obtain ⟨rfl, _⟩ := h3
    obtain ⟨h, _⟩ := h4
    have hb : b₃ = b₁ := by rw [h, neg_neg]
    subst hb
    exact hxz (by rw [same_type h1 h2])
  · rcases two_lines h1 h2 h4 h3 with ⟨p, q⟩ | ⟨p, q⟩
    · exact hxz (by rw [p, q])
    · exact hyw (by rw [p, Subtype.ext q])
  · obtain ⟨rfl, _⟩ := h2
    obtain ⟨rfl, _⟩ := h3
    simp only [neg_neg] at h4 hyw
    exact hyw (by rw [same_type h1 h4])
  · rcases two_lines h1 h4 h2 h3 with ⟨p, q⟩ | ⟨p, q⟩
    · exact hyw (by rw [p, q])
    · exact hxz (by rw [p, Subtype.ext q])

theorem no_four_cycle (hs : Sidon U) (a b c d : F ⊕ Leaf U) (hac : a ≠ c) (hbd : b ≠ d) :
    (G U).Adj a b → (G U).Adj b c → (G U).Adj c d → ¬ (G U).Adj d a := by
  have inl_adj : ∀ {s : F} {x : Leaf U}, (G U).Adj (.inl s) (.inr x) → s = br x := by
    rintro s (⟨r, b⟩ | ⟨r, a⟩) h <;> exact h
  have bb : ∀ {s r : F}, ¬ (G U).Adj (.inl s) (.inl r) := fun h => h
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;> intro h1 h2 h3 h4
  all_goals first
    | exact bb h1
    | exact bb h2
    | exact bb h3
    | exact bb h4
    | exact leaf_four hs a b c d (fun h => hac (by rw [h])) (fun h => hbd (by rw [h])) h1 h2 h3 h4
    | exact hac (by rw [inl_adj h1, inl_adj h2.symm])
    | exact hbd (by rw [inl_adj h2, inl_adj h3.symm])
    | exact hbd (congrArg Sum.inr (leaf_unique (by rw [← inl_adj h1, ← inl_adj h4.symm]) h2 h3))
    | exact hac (congrArg Sum.inr (leaf_unique (by rw [← inl_adj h1.symm, ← inl_adj h2]) h4.symm h3.symm))
    | exact hbd (congrArg Sum.inr (leaf_unique (by rw [← inl_adj h2.symm, ← inl_adj h3]) h1.symm h4.symm))
    | exact hac (congrArg Sum.inr (leaf_unique (by rw [← inl_adj h4, ← inl_adj h3.symm]) h1 h2))

section Count

variable [Fintype F] [DecidableEq F]

instance : DecidableRel (G U).Adj := by
  rintro (s | ⟨s, b⟩ | ⟨s, a⟩) (s' | ⟨s', b'⟩ | ⟨s', a'⟩) <;> simp only [G, adj] <;> infer_instance

def branchNbrs (U : Finset Fˣ) (s : F) : (G U).neighborSet (.inl s) ≃ Fˣ ⊕ {a : Fˣ // a ∉ U} where
  toFun v := match v with
    | ⟨.inl _, h⟩ => (h : False).elim
    | ⟨.inr (.inl (_, b)), _⟩ => .inl b
    | ⟨.inr (.inr (_, a)), _⟩ => .inr a
  invFun u := match u with
    | .inl b => ⟨.inr (.inl (s, b)), (rfl : s = s)⟩
    | .inr a => ⟨.inr (.inr (s, a)), (rfl : s = s)⟩
  left_inv := by
    rintro ⟨_ | ⟨r, b⟩ | ⟨r, a⟩, h⟩
    · exact (h : False).elim
    · obtain rfl : s = r := h
      rfl
    · obtain rfl : s = r := h
      rfl
  right_inv := by rintro (b | a) <;> rfl

theorem degree_branch (U : Finset Fˣ) (s : F) : (G U).degree (.inl s) = 2 * (Fintype.card F - 1) - U.card := by
  have h : Fintype.card {a : Fˣ // a ∉ U} = Fintype.card F - 1 - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_units]
  have hU : U.card ≤ Fintype.card F - 1 := by rw [← Fintype.card_units]; exact Finset.card_le_univ U
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (branchNbrs U s), Fintype.card_sum, h, Fintype.card_units]
  omega

/-- A neighbour of a leaf is sent to its branch, and the branch of the leaf itself to `none`. -/
def toBranch (x : Leaf U) : (G U).neighborSet (.inr x) → Option {r : F // r ≠ br x}
  | ⟨.inl _, _⟩ => none
  | ⟨.inr y, h⟩ => some ⟨br y, (br_ne h).symm⟩

omit [Fintype F] [DecidableEq F] in
theorem toBranch_bijective (x : Leaf U) : Function.Bijective (toBranch x) := by
  have inl_adj : ∀ {s : F}, (G U).Adj (.inr x) (.inl s) → s = br x := by
    intro s h; rcases x with ⟨r, b⟩ | ⟨r, a⟩ <;> exact h
  constructor
  · rintro ⟨s | y, h⟩ ⟨s' | y', h'⟩ e
    · have h1 := inl_adj h
      have h2 := inl_adj h'
      subst h1
      simp only [h2]
    · simp [toBranch] at e
    · simp [toBranch] at e
    · simp only [toBranch, Option.some.injEq, Subtype.mk.injEq] at e
      have : y = y' := leaf_unique e h.symm h'
      subst this
      rfl
  · rintro (_ | ⟨r, hr⟩)
    · exact ⟨⟨.inl (br x), by rcases x with ⟨s, b⟩ | ⟨s, a⟩ <;> exact (rfl : s = s)⟩, rfl⟩
    · obtain ⟨y, hy, h⟩ := exists_nbr x hr
      subst hy
      exact ⟨⟨.inr y, h⟩, rfl⟩

theorem degree_leaf (x : Leaf U) : (G U).degree (.inr x) = Fintype.card F := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (Equiv.ofBijective _ (toBranch_bijective x)), Fintype.card_option,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

end Count

theorem one_branch (x : Leaf U) : ∃! s : F, (G U).Adj (.inl s) (.inr x) := by
  rcases x with ⟨s, b⟩ | ⟨s, a⟩ <;> exact ⟨s, rfl, fun r h => h⟩

theorem five_cycle (h2 : (2 : F) ≠ 0) (hd : Doubling U) : ∃ (a : F ⊕ Leaf U) (p : (G U).Walk a a), p.IsCycle ∧ p.length = 5 := by
  let x : Leaf U := .inl (0, 1)
  obtain ⟨y, hy, h1⟩ := exists_nbr x (r := 1) (by simp [x, br])
  have h12 : (-1 : F) ≠ 1 := by intro h; exact h2 (by linear_combination -h)
  obtain ⟨z, hz, h2'⟩ := exists_nbr y (r := -1) (by rw [hy]; exact h12)
  obtain ⟨w, hw, h3⟩ := exists_nbr z (r := 0) (by rw [hz]; simp)
  have hwx : w ≠ x := by
    rintro rfl
    exact no_triangle h2 hd _ _ _ h1 h2' h3
  have e1 : (G U).Adj (.inl 0) (.inr x) := (rfl : (0 : F) = 0)
  have e5 : (G U).Adj (.inr w) (.inl 0) := by
    rcases w with ⟨s, b⟩ | ⟨s, a⟩ <;> exact (hw.symm : (0 : F) = s)
  have hx : br x = 0 := rfl
  have xy : x ≠ y := by intro h; rw [h, hy] at hx; exact one_ne_zero hx
  have xz : x ≠ z := by intro h; rw [h, hz] at hx; simp at hx
  have yz : y ≠ z := by intro h; rw [h, hz] at hy; exact h12 hy
  have yw : y ≠ w := by intro h; rw [h, hw] at hy; exact zero_ne_one hy
  have zw : z ≠ w := by intro h; rw [h, hw] at hz; simp at hz
  refine ⟨.inl 0, .cons e1 (.cons h1 (.cons h2' (.cons h3 (.cons e5 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩ <;> simp [xy, xz, yz, yw, zw, hwx.symm]

end Thin

/-- Let F be a finite field with q elements in which 2 ≠ 0, and let U be a set of non-zero elements closed under doubling for which the sums of two
inverses are different. Then there is a potential q-subgraph for degree 2q - 1 - |U|. -/
theorem exists_potential_thin (F : Type) [Field F] [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) (U : Finset Fˣ)
    (hd : Thin.Doubling U) (hs : Thin.Sidon U) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (w : Fin (Fintype.card F) → V),
      IsPotentialSubgraph G (2 * Fintype.card F - 1 - U.card) (Fintype.card F) w := by
  have e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  refine ⟨F ⊕ Thin.Leaf U, inferInstance, Thin.G U, inferInstance, fun i => .inl (e i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h; exact e.injective (Sum.inl_injective h)
  · intro i; rw [Thin.degree_branch]; omega
  · intro i j h; exact h
  · rintro (s | x) hv
    · exact absurd ⟨e.symm s, by simp⟩ hv
    · exact Thin.degree_leaf x
  · rintro (s | x) hv
    · exact absurd ⟨e.symm s, by simp⟩ hv
    · obtain ⟨s, h, u⟩ := Thin.one_branch x
      exact ⟨e.symm s, by simpa using h, fun i hi => by rw [← u _ hi, e.symm_apply_apply]⟩
  · exact girth_eq_five (Thin.no_triangle h2 hd) (Thin.no_four_cycle hs) (Thin.five_cycle h2 hd)

instance fact_prime_31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩

/-- The powers of 2 in the field with 31 elements. -/
def U31 : Finset (ZMod 31)ˣ := Finset.univ.filter fun a => (a : ZMod 31) ∈ ({1, 2, 4, 8, 16} : Finset (ZMod 31))

theorem U31_card : U31.card = 5 := by decide +kernel
theorem U31_doubling : Thin.Doubling U31 := by unfold Thin.Doubling; decide +kernel
theorem U31_sidon : Thin.Sidon U31 := by unfold Thin.Sidon; decide +kernel

/-- k = 56: a potential 31-subgraph exists. For this degree a bipartite leaf graph allows only 29 branches. -/
theorem exists_potential_56_31 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (w : Fin 31 → V), IsPotentialSubgraph G 56 31 w := by
  have h := exists_potential_thin (ZMod 31) (by decide) U31 U31_doubling U31_sidon
  rw [ZMod.card, U31_card] at h
  exact h


/-! ## The cyclic construction -/

namespace Cyclic

variable {n t : ℕ}

/-- The cyclic construction: leaf a of branch i is joined to leaf a + x i j (mod n) of every other branch j. -/
def adj (x : Fin t → Fin t → ZMod n) : Fin t ⊕ (Fin t × ZMod n) → Fin t ⊕ (Fin t × ZMod n) → Prop
  | .inl i, .inr (j, _) => i = j
  | .inr (j, _), .inl i => i = j
  | .inr (i, a), .inr (j, b) => i ≠ j ∧ b = a + x i j
  | .inl _, .inl _ => False

def G (x : Fin t → Fin t → ZMod n) (anti : ∀ i j, x j i = -x i j) : SimpleGraph (Fin t ⊕ (Fin t × ZMod n)) where
  Adj := adj x
  symm := ⟨by
    rintro (i | ⟨i, a⟩) (j | ⟨j, b⟩) h
    · exact (h : False).elim
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [h.2, anti i j]; ring⟩⟩
  loopless := ⟨by
    rintro (i | ⟨i, a⟩) h
    · exact h
    · exact h.1 rfl⟩

variable {x : Fin t → Fin t → ZMod n} {anti : ∀ i j, x j i = -x i j}

instance : DecidableRel (G x anti).Adj := by
  rintro (i | ⟨i, a⟩) (j | ⟨j, b⟩) <;> simp only [G, adj] <;> infer_instance

/-- No closed walk of length 3 through three different branches has sum 0. -/
def NoThree (x : Fin t → Fin t → ZMod n) : Prop := ∀ i j l, i ≠ j → j ≠ l → l ≠ i → x i j + x j l + x l i ≠ 0
/-- No closed walk of length 4 through four different branches has sum 0. -/
def NoFour (x : Fin t → Fin t → ZMod n) : Prop :=
  ∀ i j l m, i ≠ j → j ≠ l → l ≠ m → m ≠ i → i ≠ l → j ≠ m → x i j + x j l + x l m + x m i ≠ 0

theorem no_triangle (h : NoThree x) (a b c : Fin t ⊕ (Fin t × ZMod n)) :
    (G x anti).Adj a b → (G x anti).Adj b c → ¬ (G x anti).Adj c a := by
  rcases a with (i | ⟨i, a⟩) <;> rcases b with (j | ⟨j, b⟩) <;> rcases c with (l | ⟨l, c⟩) <;> intro h1 h2 h3 <;>
    simp only [G, adj] at h1 h2 h3
  · exact h2.1 (h1.symm.trans h3)
  · exact h3.1 (h2.symm.trans h1)
  · exact h1.1 (h3.symm.trans h2)
  · refine h i j l h1.1 h2.1 h3.1 ?_
    have e := h3.2
    rw [h2.2, h1.2] at e
    linear_combination -e

theorem no_four_cycle (h : NoFour x) (a b c d : Fin t ⊕ (Fin t × ZMod n)) (hac : a ≠ c) (hbd : b ≠ d) :
    (G x anti).Adj a b → (G x anti).Adj b c → (G x anti).Adj c d → ¬ (G x anti).Adj d a := by
  have back : ∀ {i j : Fin t} {a b c : ZMod n}, b = a + x i j → c = b + x j i → c = a := by
    intro i j a b c h1 h2; rw [h2, h1, anti i j]; ring
  rcases a with (i | ⟨i, a⟩) <;> rcases b with (j | ⟨j, b⟩) <;> rcases c with (l | ⟨l, c⟩) <;> rcases d with (m | ⟨m, d⟩) <;>
    intro h1 h2 h3 h4 <;> simp only [G, adj] at h1 h2 h3 h4
  · exact hac (by rw [h1, h2])
  · obtain rfl : i = j := h1
    obtain rfl : i = m := h4
    exact hbd (by rw [back h2.2 h3.2])
  · exact hbd (by rw [h2, h3])
  · obtain rfl : j = i := h1
    obtain rfl : j = l := h2
    exact hac (by rw [back h3.2 h4.2])
  · obtain rfl : l = j := h2
    obtain rfl : l = m := h3
    exact hbd (by rw [back h4.2 h1.2])
  · obtain rfl : m = l := h3
    obtain rfl : m = i := h4
    exact hac (by rw [back h1.2 h2.2])
  · by_cases e1 : i = l
    · subst e1; exact hac (by rw [back h1.2 h2.2])
    · by_cases e2 : j = m
      · subst e2; exact hbd (by rw [back h2.2 h3.2])
      · refine h i j l m h1.1 h2.1 h3.1 h4.1 e1 e2 ?_
        have e := h4.2
        rw [h3.2, h2.2, h1.2] at e
        linear_combination -e

theorem five_cycle (h : NoThree x) (i j l : Fin t) (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) :
    ∃ (a : Fin t ⊕ (Fin t × ZMod n)) (p : (G x anti).Walk a a), p.IsCycle ∧ p.length = 5 := by
  have h1 : (G x anti).Adj (.inl i) (.inr (i, 0)) := (rfl : i = i)
  have h2 : (G x anti).Adj (.inr (i, 0)) (.inr (j, 0 + x i j)) := ⟨hij, rfl⟩
  have h3 : (G x anti).Adj (.inr (j, 0 + x i j)) (.inr (l, 0 + x i j + x j l)) := ⟨hjl, rfl⟩
  have h4 : (G x anti).Adj (.inr (l, 0 + x i j + x j l)) (.inr (i, 0 + x i j + x j l + x l i)) := ⟨hli, rfl⟩
  have h5 : (G x anti).Adj (.inr (i, 0 + x i j + x j l + x l i)) (.inl i) := (rfl : i = i)
  have ne : x i j + x j l + x l i ≠ 0 := h i j l hij hjl hli
  refine ⟨_, .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))), ?_, rfl⟩
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩ <;> simp [hij, hjl, hli, hij.symm, hli.symm, ne.symm]

variable [NeZero n]

def branchNbrs (i : Fin t) : (G x anti).neighborSet (.inl i) ≃ ZMod n where
  toFun v := match v with
    | ⟨.inl _, h⟩ => (h : False).elim
    | ⟨.inr (_, a), _⟩ => a
  invFun a := ⟨.inr (i, a), (rfl : i = i)⟩
  left_inv := by
    rintro ⟨_ | ⟨j, a⟩, h⟩
    · exact (h : False).elim
    · obtain rfl : i = j := h
      rfl
  right_inv _ := rfl

def leafNbrs (i : Fin t) (a : ZMod n) : (G x anti).neighborSet (.inr (i, a)) ≃ Option {j : Fin t // j ≠ i} where
  toFun v := match v with
    | ⟨.inl _, _⟩ => none
    | ⟨.inr (j, _), h⟩ => some ⟨j, (h : i ≠ j ∧ _).1.symm⟩
  invFun u := match u with
    | none => ⟨.inl i, (rfl : i = i)⟩
    | some j => ⟨.inr (j.1, a + x i j.1), ⟨j.2.symm, rfl⟩⟩
  left_inv := by
    rintro ⟨j | ⟨j, b⟩, h⟩
    · obtain rfl : j = i := h
      rfl
    · obtain ⟨_, rfl⟩ : i ≠ j ∧ b = a + x i j := h
      rfl
  right_inv := by rintro (_ | j) <;> rfl

theorem isPotential (h3 : NoThree x) (h4 : NoFour x) (ht : 3 ≤ t) :
    IsPotentialSubgraph (G x anti) (n + 1) t (fun i => .inl i) := by
  refine ⟨Sum.inl_injective, ?_, fun i j h => h, ?_, ?_, ?_⟩
  · intro i; rw [← card_neighborSet_eq_degree, Fintype.card_congr (branchNbrs i), ZMod.card]; rfl
  · rintro (i | ⟨i, a⟩) hv
    · exact absurd ⟨i, rfl⟩ hv
    · rw [← card_neighborSet_eq_degree, Fintype.card_congr (leafNbrs i a), Fintype.card_option, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]
      omega
  · rintro (i | ⟨i, a⟩) hv
    · exact absurd ⟨i, rfl⟩ hv
    · exact ⟨i, rfl, fun j h => h⟩
  · exact girth_eq_five (no_triangle h3) (no_four_cycle h4)
      (five_cycle h3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp))

/-- Shifts for 22 branches, normalised as in the paper: the first row is zero. -/
def table : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 45, 17, 37, 9, 52, 49, 44, 6, 30, 15, 29, 36, 16, 20, 33, 46, 39, 14, 53, 34],
   [0, 11, 0, 29, 21, 37, 26, 40, 20, 13, 15, 8, 46, 24, 39, 55, 32, 54, 35, 52, 22, 47],
   [0, 39, 27, 0, 53, 41, 19, 50, 3, 33, 22, 17, 2, 25, 7, 30, 11, 21, 20, 4, 16, 28],
   [0, 19, 35, 3, 0, 13, 44, 51, 33, 40, 46, 32, 41, 9, 48, 18, 34, 8, 26, 21, 36, 25],
   [0, 47, 19, 15, 43, 0, 35, 36, 10, 50, 53, 12, 4, 8, 52, 27, 2, 39, 42, 23, 37, 38],
   [0, 4, 30, 37, 12, 21, 0, 41, 54, 9, 20, 36, 55, 27, 45, 47, 5, 51, 46, 32, 29, 35],
   [0, 7, 16, 6, 5, 20, 15, 0, 32, 3, 26, 10, 11, 38, 46, 28, 51, 22, 23, 27, 52, 48],
   [0, 12, 36, 53, 23, 46, 2, 24, 0, 10, 1, 45, 39, 47, 50, 38, 17, 33, 31, 29, 32, 6],
   [0, 50, 43, 23, 16, 6, 47, 53, 46, 0, 18, 14, 20, 1, 21, 40, 49, 13, 25, 51, 24, 2],
   [0, 26, 41, 34, 10, 3, 36, 30, 55, 38, 0, 19, 8, 50, 47, 39, 35, 37, 17, 53, 54, 14],
   [0, 41, 48, 39, 24, 44, 20, 46, 11, 42, 37, 0, 31, 5, 27, 16, 45, 38, 14, 28, 23, 33],
   [0, 27, 10, 54, 15, 52, 1, 45, 17, 36, 48, 25, 0, 26, 19, 6, 46, 41, 16, 40, 8, 3],
   [0, 20, 32, 31, 47, 48, 29, 18, 9, 55, 6, 51, 30, 0, 54, 23, 27, 16, 43, 2, 49, 13],
   [0, 40, 17, 49, 8, 4, 11, 10, 6, 35, 9, 29, 37, 2, 0, 50, 20, 53, 44, 45, 47, 27],
   [0, 36, 1, 26, 38, 29, 9, 28, 18, 16, 17, 40, 50, 33, 6, 0, 39, 14, 30, 46, 34, 37],
   [0, 23, 24, 45, 22, 54, 51, 5, 39, 7, 21, 11, 10, 29, 36, 17, 0, 40, 8, 19, 26, 18],
   [0, 10, 2, 35, 48, 17, 5, 34, 23, 43, 19, 18, 15, 40, 3, 42, 16, 0, 11, 8, 46, 22],
   [0, 17, 21, 36, 30, 14, 10, 33, 25, 31, 39, 42, 40, 13, 12, 26, 48, 45, 0, 6, 5, 32],
   [0, 42, 4, 52, 35, 33, 24, 29, 27, 5, 3, 28, 16, 54, 11, 10, 37, 48, 50, 0, 13, 12],
   [0, 3, 34, 40, 20, 19, 27, 4, 24, 32, 2, 33, 48, 7, 9, 22, 30, 10, 51, 43, 0, 41],
   [0, 22, 9, 28, 31, 18, 21, 8, 50, 54, 42, 23, 53, 43, 29, 19, 38, 34, 24, 44, 15, 0]]

/-- The entry of the table for branches i and j. -/
def val (i j : ℕ) : ℕ := (table.getD i []).getD j 0

/-- For l = i the shift from i to j, otherwise the shift along the path i, l, j. -/
def path (i j l : ℕ) : ℕ := bif l == i then val i j else (val i l + val l j) % 56

/-- The shifts along all paths of length at most 2 from branch i to branch j. -/
def paths (i j : ℕ) : List ℕ := ((List.range 22).filter fun l => !(l == j)).map (path i j)

def distinct : List ℕ → Bool
  | [] => true
  | a :: r => r.all (fun b => !(a == b)) && distinct r

theorem nodup_of_distinct : ∀ {L : List ℕ}, distinct L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: r, h => by
    simp only [distinct, Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_distinct h.2⟩
    have := h.1 a ha
    simp at this

/-- Checked by the kernel: the table is antisymmetric modulo 56, has zero first row, and for any two branches the shifts along the paths of
length at most 2 are different. -/
def check : Bool := (List.range 22).all fun i => (List.range 22).all fun j =>
  (val i j + val j i) % 56 == 0 && decide (val i j < 56) && val 0 j == 0 && (i == j || distinct (paths i j))

theorem check_ok : check = true := by decide +kernel

theorem check_at (i j : Fin 22) : (val i j + val j i) % 56 = 0 ∧ val i j < 56 ∧ val 0 j = 0 ∧ (i ≠ j → (paths i j).Nodup) := by
  have h := check_ok
  simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h i i.2 j j.2
  exact ⟨h1, h2, h3, fun ne => nodup_of_distinct (h4.resolve_left fun e => ne (Fin.ext e))⟩

theorem path_inj {i j l m : Fin 22} (hij : i ≠ j) (hl : l ≠ j) (hm : m ≠ j) (h : path i j l = path i j m) : l = m := by
  have mem : ∀ {k : Fin 22}, k ≠ j → (k : ℕ) ∈ (List.range 22).filter fun l => !(l == (j : ℕ)) := fun {k} hk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr k.2, by simpa using fun e => hk (Fin.ext e)⟩
  exact Fin.ext (List.inj_on_of_nodup_map ((check_at i j).2.2.2 hij) (mem hl) (mem hm) h)

/-- The shifts as elements of ZMod 56. -/
def x22 (i j : Fin 22) : ZMod 56 := (val i j : ZMod 56)

theorem x22_anti (i j : Fin 22) : x22 j i = -x22 i j := by
  rw [eq_neg_iff_add_eq_zero, add_comm, x22, x22, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero (check_at i j).1

theorem path_self (i j : Fin 22) : path i j i = val i j := by simp [path]
theorem path_other {i j l : Fin 22} (h : l ≠ i) : path i j l = (val i l + val l j) % 56 := by
  have : ((l : ℕ) == (i : ℕ)) = false := by simpa using fun e => h (Fin.ext e)
  simp [path, this]

theorem x22_three : NoThree x22 := by
  intro i j l hij hjl hli h
  have e : x22 i l + x22 l j = x22 i j := by linear_combination -h + x22_anti l j + x22_anti i l
  have e' : (val i l + val l j) % 56 = val i j % 56 := by
    rw [← ZMod.natCast_eq_natCast_iff']; push_cast; exact e
  rw [Nat.mod_eq_of_lt (check_at i j).2.1] at e'
  exact hli (path_inj hij hjl.symm hij (by rw [path_other hli, path_self, e']))

theorem x22_four : NoFour x22 := by
  intro i j l m hij hjl hlm hmi hil hjm h
  have e : x22 i j + x22 j l = x22 i m + x22 m l := by linear_combination h - x22_anti m l - x22_anti i m
  have e' : (val i j + val j l) % 56 = (val i m + val m l) % 56 := by
    rw [← ZMod.natCast_eq_natCast_iff']; push_cast; exact e
  exact hjm (path_inj hil hjl hlm.symm (by rw [path_other hij.symm, path_other hmi, e']))

end Cyclic

/-- k = 57: the cyclic construction gives a potential 22-subgraph. -/
theorem exists_cyclic_57_22 : ∃ (x : Fin 22 → Fin 22 → ZMod 56) (anti : ∀ i j, x j i = -x i j),
    (∀ j, x 0 j = 0) ∧ IsPotentialSubgraph (Cyclic.G x anti) 57 22 (fun i => .inl i) :=
  ⟨Cyclic.x22, Cyclic.x22_anti, fun j => by
    have h := (Cyclic.check_at 0 j).2.2.1
    simp only [Cyclic.x22, Fin.val_zero, h, Nat.cast_zero], Cyclic.isPotential Cyclic.x22_three Cyclic.x22_four (by norm_num)⟩

/-- Conjecture 1 of Smith and Montemanni (Axioms 15 (2026) 332) is false. -/
theorem conjecture_1_is_false : ¬ ∀ t, 21 ≤ t → ¬ ∃ (x : Fin t → Fin t → ZMod 56) (anti : ∀ i j, x j i = -x i j),
    IsPotentialSubgraph (Cyclic.G x anti) 57 t (fun i => .inl i) := fun h => by
  obtain ⟨x, anti, _, hx⟩ := exists_cyclic_57_22
  exact h 22 (by norm_num) ⟨x, anti, hx⟩

#print axioms conjecture_2_is_false
#print axioms conjecture_1_is_false
#print axioms exists_potential_56_31
