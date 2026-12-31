import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.Two

/-!
# The projective plane over a finite field, orthogonality, and a self-polar triangle

Points are the elements of `ℙ K (Fin 3 → K)`; two points are orthogonal if the dot product of their
coordinate vectors vanishes.  This is the polarity that defines the Erdős–Rényi graph.
-/

open Configuration Projectivization Matrix
open scoped LinearAlgebra.Projectivization

namespace Polarity

variable {K : Type*} [Field K]

/-- The number of points of the plane. -/
theorem card_plane [Fintype K] :
    Nat.card (ℙ K (Fin 3 → K)) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp), Nat.card_eq_fintype_card]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Every point is orthogonal to exactly `q + 1` points. -/
theorem card_orthogonal [Fintype K] (x : ℙ K (Fin 3 → K)) :
    Nat.card {y : ℙ K (Fin 3 → K) // orthogonal x y} = Fintype.card K + 1 := by
  classical
  let _ : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite _
  have h1 := ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  have h2 := card_plane (K := K)
  rw [Nat.card_eq_fintype_card, h1] at h2
  have h3 : ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = Fintype.card K := by
    nlinarith
  have h4 := ProjectivePlane.pointCount_eq (ℙ K (Fin 3 → K)) x
  rw [h3] at h4
  rw [← h4]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => orthogonal_comm)

/-- `(0, 0, 1)` -/
def v₁ : Fin 3 → K := ![0, 0, 1]
/-- `(1, t, 0)` -/
def v₂ (t : K) : Fin 3 → K := ![1, t, 0]
/-- `(-t, 1, 0)` -/
def v₃ (t : K) : Fin 3 → K := ![-t, 1, 0]

theorem v₁_ne : (v₁ : Fin 3 → K) ≠ 0 := fun h => by simpa [v₁] using congrFun h 2
theorem v₂_ne (t : K) : v₂ t ≠ 0 := fun h => by simpa [v₂] using congrFun h 0
theorem v₃_ne (t : K) : v₃ t ≠ 0 := fun h => by simpa [v₃] using congrFun h 1

theorem dot_v₁ (a : Fin 3 → K) : a ⬝ᵥ v₁ = a 2 := by
  rw [vec3_dotProduct]; simp [v₁]
theorem dot_v₂ (t : K) (a : Fin 3 → K) : a ⬝ᵥ v₂ t = a 0 + a 1 * t := by
  rw [vec3_dotProduct]; simp [v₂]
theorem dot_v₃ (t : K) (a : Fin 3 → K) : a ⬝ᵥ v₃ t = -(a 0 * t) + a 1 := by
  rw [vec3_dotProduct]; simp [v₃]

/-- `A² + A'² = 0` and `C² + β c² = 0` with `A, c ≠ 0` force `β` to be a square. -/
theorem isSquare_of_two {A A' C c β : K} (hA : A ≠ 0) (hc : c ≠ 0) (e1 : A ^ 2 + A' ^ 2 = 0)
    (e2 : C ^ 2 + β * c ^ 2 = 0) : IsSquare β := by
  refine ⟨A' * C / (A * c), ?_⟩
  field_simp
  linear_combination A ^ 2 * e2 - C ^ 2 * e1

/-- The algebraic core.  `a` lies on the side `s₂s₃`, `b` on `s₁s₃`, `c` on `s₁s₂`, none of them a
vertex.  If each of `a` and `c` is orthogonal to one of `a, b, c`, then `1 + t²` is a square. -/
theorem core {t : K} (ht : ¬ IsSquare (1 + t ^ 2)) {a b c : Fin 3 → K}
    (ha1 : a ⬝ᵥ v₁ = 0) (ha2 : a ⬝ᵥ v₂ t ≠ 0) (ha3 : a ⬝ᵥ v₃ t ≠ 0)
    (hb1 : b ⬝ᵥ v₁ ≠ 0) (hb2 : b ⬝ᵥ v₂ t = 0) (hb3 : b ⬝ᵥ v₃ t ≠ 0)
    (hc1 : c ⬝ᵥ v₁ ≠ 0) (hc2 : c ⬝ᵥ v₂ t ≠ 0) (hc3 : c ⬝ᵥ v₃ t = 0)
    (haU : a ⬝ᵥ a = 0 ∨ b ⬝ᵥ a = 0 ∨ c ⬝ᵥ a = 0)
    (hcU : a ⬝ᵥ c = 0 ∨ b ⬝ᵥ c = 0 ∨ c ⬝ᵥ c = 0) : False := by
  have hβ : (1 + t ^ 2) ≠ 0 := fun h => ht ⟨0, by rw [h]; ring⟩
  rw [dot_v₁] at ha1 hb1 hc1
  rw [dot_v₂] at ha2 hb2 hc2
  rw [dot_v₃] at ha3 hb3 hc3
  rw [vec3_dotProduct, vec3_dotProduct, vec3_dotProduct] at haU hcU
  -- `(1 + t²) (x · y) = (1 + t²) (x·s₁)(y·s₁) + (x·s₂)(y·s₂) + (x·s₃)(y·s₃)`
  have hac : a 0 * c 0 + a 1 * c 1 + a 2 * c 2 ≠ 0 := by
    intro h
    refine mul_ne_zero ha2 hc2 ?_
    linear_combination (1 + t ^ 2) * h - (1 + t ^ 2) * c 2 * ha1 - (-(a 0 * t) + a 1) * hc3
  have hba : b 0 * a 0 + b 1 * a 1 + b 2 * a 2 ≠ 0 := by
    intro h
    refine mul_ne_zero hb3 ha3 ?_
    linear_combination (1 + t ^ 2) * h - (1 + t ^ 2) * b 2 * ha1 - (a 0 + a 1 * t) * hb2
  have hbc : b 0 * c 0 + b 1 * c 1 + b 2 * c 2 ≠ 0 := by
    intro h
    refine mul_ne_zero (mul_ne_zero hβ hb1) hc1 ?_
    linear_combination (1 + t ^ 2) * h - (c 0 + c 1 * t) * hb2 - (-(b 0 * t) + b 1) * hc3
  have haa : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 0 := by
    rcases haU with h | h | h
    · exact h
    · exact absurd h hba
    · exact absurd (by linear_combination h) hac
  have hcc : c 0 * c 0 + c 1 * c 1 + c 2 * c 2 = 0 := by
    rcases hcU with h | h | h
    · exact absurd h hac
    · exact absurd h hbc
    · exact h
  -- `(a·s₂)² + (a·s₃)² = 0` and `(c·s₂)² + (1 + t²) (c·s₁)² = 0`
  have e1 : (a 0 + a 1 * t) ^ 2 + (-(a 0 * t) + a 1) ^ 2 = 0 := by
    linear_combination (1 + t ^ 2) * haa - (1 + t ^ 2) * a 2 * ha1
  have e2 : (c 0 + c 1 * t) ^ 2 + (1 + t ^ 2) * c 2 ^ 2 = 0 := by
    linear_combination (1 + t ^ 2) * hcc - (-(c 0 * t) + c 1) * hc3
  exact ht (isSquare_of_two ha2 hc1 e1 e2)

/-- The algebraic core in characteristic 2, with `t = 0`: if each of `a, b, c` is orthogonal to one of
them, then all three are orthogonal to `(1, 1, 1)`. -/
theorem core_two [CharP K 2] {a b c : Fin 3 → K}
    (ha1 : a ⬝ᵥ v₁ = 0) (ha2 : a ⬝ᵥ v₂ 0 ≠ 0) (ha3 : a ⬝ᵥ v₃ 0 ≠ 0)
    (hb1 : b ⬝ᵥ v₁ ≠ 0) (hb2 : b ⬝ᵥ v₂ 0 = 0) (hb3 : b ⬝ᵥ v₃ 0 ≠ 0)
    (hc1 : c ⬝ᵥ v₁ ≠ 0) (hc2 : c ⬝ᵥ v₂ 0 ≠ 0) (hc3 : c ⬝ᵥ v₃ 0 = 0)
    (haU : a ⬝ᵥ a = 0 ∨ b ⬝ᵥ a = 0 ∨ c ⬝ᵥ a = 0)
    (hbU : a ⬝ᵥ b = 0 ∨ b ⬝ᵥ b = 0 ∨ c ⬝ᵥ b = 0)
    (hcU : a ⬝ᵥ c = 0 ∨ b ⬝ᵥ c = 0 ∨ c ⬝ᵥ c = 0) :
    a ⬝ᵥ ![1, 1, 1] = 0 ∧ b ⬝ᵥ ![1, 1, 1] = 0 ∧ c ⬝ᵥ ![1, 1, 1] = 0 := by
  rw [dot_v₁] at ha1 hb1 hc1
  rw [dot_v₂] at ha2 hb2 hc2
  rw [dot_v₃] at ha3 hb3 hc3
  simp only [mul_zero, add_zero, neg_zero, zero_add] at ha2 ha3 hb2 hb3 hc2 hc3
  rw [vec3_dotProduct, vec3_dotProduct, vec3_dotProduct, ha1, hb2, hc3] at haU hbU hcU
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_eq_zero, ha2, ha3, hb1, hb3, hc1, hc2,
    or_false, false_or, or_self] at haU hbU hcU
  -- in characteristic 2, `x² + y² = 0` gives `x + y = 0`
  have two : ∀ x y : K, x * x + y * y = 0 → x + y = 0 := by
    intro x y h
    have h2 : (x + y) ^ 2 = 0 := by
      rw [CharTwo.add_sq]
      linear_combination h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  have hw : ∀ x : Fin 3 → K, x ⬝ᵥ ![1, 1, 1] = x 0 + x 1 + x 2 := by
    intro x
    rw [vec3_dotProduct]
    simp
  rw [hw, hw, hw, ha1, hb2, hc3]
  exact ⟨by linear_combination two _ _ haU, by linear_combination two _ _ hbU,
    by linear_combination two _ _ hcU⟩

/-- The three points of the self-polar triangle. -/
def s₁ : ℙ K (Fin 3 → K) := mk K v₁ v₁_ne
/-- second vertex -/
def s₂ (t : K) : ℙ K (Fin 3 → K) := mk K (v₂ t) (v₂_ne t)
/-- third vertex -/
def s₃ (t : K) : ℙ K (Fin 3 → K) := mk K (v₃ t) (v₃_ne t)

theorem orth_s₁_s₂ (t : K) : orthogonal (s₁ : ℙ K (Fin 3 → K)) (s₂ t) := by
  rw [s₁, s₂, orthogonal_mk, dot_v₂]; simp [v₁]
theorem orth_s₁_s₃ (t : K) : orthogonal (s₁ : ℙ K (Fin 3 → K)) (s₃ t) := by
  rw [s₁, s₃, orthogonal_mk, dot_v₃]; simp [v₁]
theorem orth_s₂_s₃ (t : K) : orthogonal (s₂ t) (s₃ t) := by
  rw [s₂, s₃, orthogonal_mk, dot_v₃]; simp [v₂]

theorem not_orth_s₁_s₁ : ¬ orthogonal (s₁ : ℙ K (Fin 3 → K)) s₁ := by
  rw [s₁, orthogonal_mk, dot_v₁]; simp [v₁]
theorem not_orth_s₂_s₂ {t : K} (ht : 1 + t ^ 2 ≠ 0) : ¬ orthogonal (s₂ t) (s₂ t) := by
  rw [s₂, orthogonal_mk, dot_v₂]
  intro h
  refine ht ?_
  simp only [v₂] at h
  have h' : (1 : K) + t * t = 0 := by simpa using h
  linear_combination h'

theorem s₁_ne_s₂ (t : K) : (s₁ : ℙ K (Fin 3 → K)) ≠ s₂ t := fun h =>
  not_orth_s₁_s₁ (by have := orth_s₁_s₂ t; rwa [← h] at this)
theorem s₁_ne_s₃ (t : K) : (s₁ : ℙ K (Fin 3 → K)) ≠ s₃ t := fun h =>
  not_orth_s₁_s₁ (by have := orth_s₁_s₃ t; rwa [← h] at this)
theorem s₂_ne_s₃ {t : K} (ht : 1 + t ^ 2 ≠ 0) : s₂ t ≠ s₃ t := fun h =>
  not_orth_s₂_s₂ ht (by have := orth_s₂_s₃ t; rwa [← h] at this)

/-- The property of the triangle that is used in the count: whenever `a` lies on the side `s₂s₃`, `b` on
`s₁s₃`, `c` on `s₁s₂`, none of them a vertex, and each of them is orthogonal to one of `a, b, c`,
they have a common orthogonal point. -/
def GoodTriangle (t : K) : Prop :=
  ∀ a b c : ℙ K (Fin 3 → K),
    orthogonal a s₁ → ¬ orthogonal a (s₂ t) → ¬ orthogonal a (s₃ t) →
    ¬ orthogonal b s₁ → orthogonal b (s₂ t) → ¬ orthogonal b (s₃ t) →
    ¬ orthogonal c s₁ → ¬ orthogonal c (s₂ t) → orthogonal c (s₃ t) →
    (orthogonal a a ∨ orthogonal b a ∨ orthogonal c a) →
    (orthogonal a b ∨ orthogonal b b ∨ orthogonal c b) →
    (orthogonal a c ∨ orthogonal b c ∨ orthogonal c c) →
    ∃ z, orthogonal a z ∧ orthogonal b z ∧ orthogonal c z

/-- `1 + t²` not a square: there are no such `a, b, c`. -/
theorem goodTriangle_of_not_isSquare {t : K} (ht : ¬ IsSquare (1 + t ^ 2)) : GoodTriangle t := by
  intro a b c ha1 ha2 ha3 hb1 hb2 hb3 hc1 hc2 hc3 haU _ hcU
  exfalso
  induction a with | h a ha =>
  induction b with | h b hb =>
  induction c with | h c hc =>
  exact core ht ha1 ha2 ha3 hb1 hb2 hb3 hc1 hc2 hc3 haU hcU

/-- Characteristic 2, `t = 0`: the common point is `(1, 1, 1)`. -/
theorem goodTriangle_two [CharP K 2] : GoodTriangle (0 : K) := by
  intro a b c ha1 ha2 ha3 hb1 hb2 hb3 hc1 hc2 hc3 haU hbU hcU
  have hw : (![1, 1, 1] : Fin 3 → K) ≠ 0 := fun h => by simpa using congrFun h 0
  refine ⟨mk K ![1, 1, 1] hw, ?_⟩
  induction a with | h a ha =>
  induction b with | h b hb =>
  induction c with | h c hc =>
  exact core_two ha1 ha2 ha3 hb1 hb2 hb3 hc1 hc2 hc3 haU hbU hcU

/-- Bookkeeping for the triangle lemma: each of the three vertices is orthogonal to one of the
points `a, b, c` and each of these to at most one vertex, so the six matchings remain. -/
theorem matching {P : Type*} {o : P → P → Prop} {Out : P → Prop} {s₁ s₂ s₃ : P}
    (n12 : ∀ x, Out x → o x s₁ → ¬ o x s₂) (n13 : ∀ x, Out x → o x s₁ → ¬ o x s₃)
    (n23 : ∀ x, Out x → o x s₂ → ¬ o x s₃)
    (main : ∀ x y z, Out x → Out y → Out z → o x s₁ → o y s₂ → o z s₃ →
      (o x x ∨ o y x ∨ o z x) → (o x y ∨ o y y ∨ o z y) → (o x z ∨ o y z ∨ o z z) →
      ∃ w, o x w ∧ o y w ∧ o z w)
    {a b c : P} (ha : Out a) (hb : Out b) (hc : Out c)
    (haU : o a a ∨ o b a ∨ o c a) (hbU : o a b ∨ o b b ∨ o c b) (hcU : o a c ∨ o b c ∨ o c c)
    (h1 : o a s₁ ∨ o b s₁ ∨ o c s₁) (h2 : o a s₂ ∨ o b s₂ ∨ o c s₂)
    (h3 : o a s₃ ∨ o b s₃ ∨ o c s₃) : ∃ w, o a w ∧ o b w ∧ o c w := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    first
    | exact absurd h2 (n12 _ (by assumption) h1)
    | exact absurd h3 (n13 _ (by assumption) h1)
    | exact absurd h3 (n23 _ (by assumption) h2)
    | (obtain ⟨w, g1, g2, g3⟩ := main _ _ _ (by assumption) (by assumption) (by assumption)
        h1 h2 h3 (by tauto) (by tauto) (by tauto)
       exact ⟨w, by assumption, by assumption, by assumption⟩)

/-- **The triangle lemma.**  Let `s₁ s₂ s₃` be a good triangle and let `a, b, c` be points outside it
such that each of `a, b, c, s₁, s₂, s₃` is orthogonal to one of `a, b, c`.  Then `a, b, c` have a
common orthogonal point. -/
theorem triangle {t : K} (ht : 1 + t ^ 2 ≠ 0) (hgood : GoodTriangle t) (a b c : ℙ K (Fin 3 → K))
    (ha : a ≠ s₁ ∧ a ≠ s₂ t ∧ a ≠ s₃ t) (hb : b ≠ s₁ ∧ b ≠ s₂ t ∧ b ≠ s₃ t)
    (hc : c ≠ s₁ ∧ c ≠ s₂ t ∧ c ≠ s₃ t)
    (haU : orthogonal a a ∨ orthogonal b a ∨ orthogonal c a)
    (hbU : orthogonal a b ∨ orthogonal b b ∨ orthogonal c b)
    (hcU : orthogonal a c ∨ orthogonal b c ∨ orthogonal c c)
    (h1 : orthogonal a s₁ ∨ orthogonal b s₁ ∨ orthogonal c s₁)
    (h2 : orthogonal a (s₂ t) ∨ orthogonal b (s₂ t) ∨ orthogonal c (s₂ t))
    (h3 : orthogonal a (s₃ t) ∨ orthogonal b (s₃ t) ∨ orthogonal c (s₃ t)) :
    ∃ z, orthogonal a z ∧ orthogonal b z ∧ orthogonal c z := by
  -- a point outside the triangle is orthogonal to at most one vertex
  have n12 : ∀ x : ℙ K (Fin 3 → K), (x ≠ s₁ ∧ x ≠ s₂ t ∧ x ≠ s₃ t) →
      orthogonal x s₁ → ¬ orthogonal x (s₂ t) := by
    intro x hx h h'
    rcases ofField.eq_or_eq_of_orthogonal h (orthogonal_comm.mp (orth_s₁_s₃ t)) h'
      (orthogonal_comm.mp (orth_s₂_s₃ t)) with e | e
    · exact hx.2.2 e
    · exact s₁_ne_s₂ t e
  have n13 : ∀ x : ℙ K (Fin 3 → K), (x ≠ s₁ ∧ x ≠ s₂ t ∧ x ≠ s₃ t) →
      orthogonal x s₁ → ¬ orthogonal x (s₃ t) := by
    intro x hx h h'
    rcases ofField.eq_or_eq_of_orthogonal h (orthogonal_comm.mp (orth_s₁_s₂ t)) h'
      (orth_s₂_s₃ t) with e | e
    · exact hx.2.1 e
    · exact s₁_ne_s₃ t e
  have n23 : ∀ x : ℙ K (Fin 3 → K), (x ≠ s₁ ∧ x ≠ s₂ t ∧ x ≠ s₃ t) →
      orthogonal x (s₂ t) → ¬ orthogonal x (s₃ t) := by
    intro x hx h h'
    rcases ofField.eq_or_eq_of_orthogonal h (orth_s₁_s₂ t) h' (orth_s₁_s₃ t) with e | e
    · exact hx.1 e
    · exact s₂_ne_s₃ ht e
  -- the general position statement for an ordered triple
  have main : ∀ x y z : ℙ K (Fin 3 → K), (x ≠ s₁ ∧ x ≠ s₂ t ∧ x ≠ s₃ t) →
      (y ≠ s₁ ∧ y ≠ s₂ t ∧ y ≠ s₃ t) → (z ≠ s₁ ∧ z ≠ s₂ t ∧ z ≠ s₃ t) →
      orthogonal x s₁ → orthogonal y (s₂ t) → orthogonal z (s₃ t) →
      (orthogonal x x ∨ orthogonal y x ∨ orthogonal z x) →
      (orthogonal x y ∨ orthogonal y y ∨ orthogonal z y) →
      (orthogonal x z ∨ orthogonal y z ∨ orthogonal z z) →
      ∃ w, orthogonal x w ∧ orthogonal y w ∧ orthogonal z w := by
    intro x y z hx hy hz h1 h2 h3 hxU hyU hzU
    exact hgood x y z h1 (n12 x hx h1) (n13 x hx h1) (fun h => n12 y hy h h2) h2 (n23 y hy h2)
      (fun h => n13 z hz h h3) (fun h => n23 z hz h h3) h3 hxU hyU hzU
  exact matching (o := orthogonal) (Out := fun x => x ≠ s₁ ∧ x ≠ s₂ t ∧ x ≠ s₃ t) n12 n13 n23 main
    ha hb hc haU hbU hcU h1 h2 h3

end Polarity
