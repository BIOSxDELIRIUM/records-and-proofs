import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Primitivity of the local matchings

We restrict adjacency to the product of invariant zero-sum spaces on the branches.
A two-step walk count gives its quadratic equation. The trace of its spectral
projection then gives divisibility, including for spaces of class functions.

* `primitive_57` is the degree-57 result, and `primitive` covers all three degrees.
* `Invariant.divisibility` gives both divisibilities for any integral spectral gap.
* `dimension_57` and `dimension_dvd` work over any characteristic-zero field.
-/

open SimpleGraph Finset Module
open scoped Classical
noncomputable section
namespace LocalMatching

variable {V : Type*} (G : SimpleGraph V) (r : V)

/-- A leaf is a vertex distinct from the root and nonadjacent to it. -/
abbrev Leaf := {x : V // x ≠ r ∧ ¬ G.Adj r x}

/-- The neighbours of the root index the branches. -/
abbrev Centre := {i : V // G.Adj r i}

variable {G r}

/-- The vertices adjacent to the centre other than the root. -/
abbrev Branch (i : Centre G r) := {x : V // G.Adj i x ∧ x ≠ r}

/-- Two leaves share a neighbour of the root. -/
def Same (x y : Leaf G r) : Prop :=
  ∃ i : Centre G r, G.Adj i x ∧ G.Adj i y

/-- An equivalence on leaves refining the branches and preserved along parallel edges. -/
structure Invariant (R : Leaf G r → Leaf G r → Prop) : Prop where
  equiv : Equivalence R
  refines : ∀ {x y}, R x y → Same x y
  transport : ∀ {x y u v : Leaf G r}, R x y → G.Adj x u → G.Adj y v → Same u v → R u v

variable [Fintype V] [DecidableRel G.Adj] {k : ℕ}
  (H : G.IsSRGWith (k^2 + 1) k 0 1)

include H in
theorem centres (r : V) : Fintype.card (Centre G r) = k :=
  (G.card_neighborSet_eq_degree r).trans (H.regular r)

include H in
theorem branch_size (i : Centre G r) : Fintype.card (Branch i) = k - 1 := by
  let e : Branch i ≃ ↥((G.neighborFinset i).erase r) :=
    { toFun := fun x => ⟨x, mem_erase.mpr ⟨x.prop.2, (G.mem_neighborFinset _ _).mpr x.prop.1⟩⟩
      invFun := fun x => ⟨x, (G.mem_neighborFinset _ _).mp (mem_erase.mp x.prop).2,
        (mem_erase.mp x.prop).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_erase_of_mem
    ((G.mem_neighborFinset _ _).mpr i.prop.symm), G.card_neighborFinset_eq_degree, H.regular i]

include H in
theorem triangle {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) : ¬ G.Adj b c := by
  intro bc
  have he := Fintype.card_eq_zero_iff.mp (H.of_adj a b ab)
  exact he.false (⟨c, ac, bc⟩ : G.commonNeighbors a b)

include H in
theorem common {a b : V} (h : a ≠ b) (hn : ¬ G.Adj a b) :
    ∃! c, G.Adj a c ∧ G.Adj b c := by
  obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp (H.of_not_adj h hn)
  exact ⟨c, c.prop, fun d hd => congrArg Subtype.val (hc ⟨d, hd⟩)⟩

include H in
theorem unique {a b c d : V} (h : a ≠ b)
    (ac : G.Adj a c) (bc : G.Adj b c) (ad : G.Adj a d) (bd : G.Adj b d) : c = d :=
  (common H h (triangle H ac.symm bc.symm)).unique ⟨ac, bc⟩ ⟨ad, bd⟩

variable {i j : Centre G r}

/-- View a branch vertex as a leaf using triangle-freeness. -/
def leaf (H : G.IsSRGWith (k^2 + 1) k 0 1) (x : Branch i) : Leaf G r :=
  ⟨x, x.prop.2, triangle H i.prop.symm x.prop.1⟩

include H in
theorem centre_unique (x : Branch i) (h : G.Adj j x) : i = j :=
  Subtype.ext (unique H x.prop.2 x.prop.1.symm i.prop h.symm j.prop)

include H in
theorem match_exists (h : i ≠ j) (x : Branch i) : ∃! y : Branch j, G.Adj x y := by
  have hn : ¬ G.Adj j x := fun e => h (centre_unique H x e)
  obtain ⟨y, ⟨hy, e⟩, hu⟩ := common H (show j.val ≠ x.val from
    fun eq => (leaf H x).prop.2 (eq ▸ j.prop)) hn
  have yr : y ≠ r := fun eq => (leaf H x).prop.2 (eq ▸ e.symm)
  exact ⟨⟨y, hy, yr⟩, e, fun z hz => Subtype.ext (hu z ⟨z.prop.1, hz⟩)⟩

/-- The perfect matching between distinct branches, oriented from i to j. -/
def matching (H : G.IsSRGWith (k^2 + 1) k 0 1) (h : i ≠ j) : Branch i ≃ Branch j where
  toFun x := (match_exists H h x).choose
  invFun y := (match_exists H h.symm y).choose
  left_inv x := ((match_exists H h.symm _).choose_spec.2 x
    (match_exists H h x).choose_spec.1.symm).symm
  right_inv y := ((match_exists H h _).choose_spec.2 y
    (match_exists H h.symm y).choose_spec.1.symm).symm

include H in
theorem edge (h : i ≠ j) (x : Branch i) : G.Adj x (matching H h x) :=
  (match_exists H h x).choose_spec.1

include H in
theorem match_eq (h : i ≠ j) (x : Branch i) (y : Branch j) (e : G.Adj x y) :
    matching H h x = y := ((match_exists H h x).choose_spec.2 y e).symm

include H in
theorem two_steps (h : i ≠ j) (x : Branch i) (y : Branch j) (hn : ¬ G.Adj x y) :
    ∃ l : Centre G r, l ≠ i ∧ l ≠ j ∧ ∃ z : Branch l, G.Adj x z ∧ G.Adj y z := by
  have xy : x.val ≠ y.val := fun e => h (centre_unique H x (j := j) (e.symm ▸ y.prop.1))
  obtain ⟨z, ⟨xz, yz⟩, _⟩ := common H xy hn
  have zr : z ≠ r := fun e => (leaf H x).prop.2 (e ▸ xz.symm)
  have rn : ¬ G.Adj r z := by
    intro rz
    exact h ((centre_unique H x (j := ⟨z, rz⟩) xz.symm).trans
      (centre_unique H y (j := ⟨z, rz⟩) yz.symm).symm)
  obtain ⟨a, ⟨ra, za⟩, _⟩ := common H zr.symm rn
  refine ⟨⟨a, ra⟩, ?_, ?_, ⟨z, za.symm, zr⟩, xz, yz⟩
  · intro e
    exact triangle H x.prop.1 (show G.Adj i z from (congrArg Subtype.val e) ▸ za.symm) xz
  · intro e
    exact triangle H y.prop.1 (show G.Adj j z from (congrArg Subtype.val e) ▸ za.symm) yz

section Algebra
variable {K : Type*} [Field K] [CharZero K]

/-- A traceless operator with roots t and -(t+1) has dimension constrained
by the integral trace of the projection onto the second eigenspace. -/
theorem trace_dvd {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (T : End K E) (t : ℕ) (hz : LinearMap.trace K E T = 0)
    (hq : ∀ x, T (T x) + T x = ((t : K) * (t + 1)) • x) :
    2*t + 1 ∣ t * finrank K E := by
  let s : K := 2 * (t : K) + 1
  have hs : s ≠ 0 := by
    have : (2*t+1 : ℕ) ≠ 0 := by omega
    simpa [s] using (Nat.cast_ne_zero (R := K)).mpr this
  let U : End K E := (t : K) • (1 : End K E) - T
  have hu (x : E) : U (U x) = s • U x := by
    simp only [U, s, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul, eq_sub_of_add_eq (hq x)]
    module
  let F : End K E := s⁻¹ • U
  have hf : IsIdempotentElem F := by
    change F * F = F
    apply LinearMap.ext
    intro x
    change s⁻¹ • U (s⁻¹ • U x) = s⁻¹ • U x
    rw [map_smul, hu, inv_smul_smul₀ hs]
  have ht := (LinearMap.IsIdempotentElem.isProj_range F hf).trace
  simp only [F, U, map_smul, map_sub, LinearMap.trace_one, hz, sub_zero, smul_eq_mul] at ht
  refine ⟨finrank K (LinearMap.range F), ?_⟩
  have he : (t : K) * finrank K E = (2 * (t : K) + 1) * finrank K (LinearMap.range F) :=
    by rw [← ht, mul_inv_cancel_left₀ hs]
  exact_mod_cast he

omit [CharZero K] in
/-- A block operator with vanishing diagonal has trace zero. -/
theorem trace_blocks {I : Type*} [Fintype I] {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)]
    (B : ∀ i j, U j →ₗ[K] U i) (h : ∀ i, B i i = 0)
    (T : End K (∀ i, U i)) (ht : ∀ x i, T x i = ∑ j, B i j (x j)) :
    LinearMap.trace K _ T = 0 := by
  let row (i : I) := (LinearMap.proj i : (∀ j, U j) →ₗ[K] U i) ∘ₗ T
  have decomp : T = ∑ i, (LinearMap.single K U i) ∘ₗ row i := by
    apply LinearMap.ext
    intro x
    funext j
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [row]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  rw [decomp, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.trace_comp_comm']
  have zero : row i ∘ₗ LinearMap.single K U i = 0 := by
    apply LinearMap.ext
    intro x
    change T (Pi.single i x) i = 0
    rw [ht]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = i
    · subst j
      simp [h]
    · simp [Pi.single_eq_of_ne hj]
  rw [zero, map_zero]

end Algebra

variable {K : Type*} [Field K]

/-- A family of branch subspaces of dimension d, consisting of zero-sum functions
and closed under pullback along each matching (in both orientations). -/
structure Stable (H : G.IsSRGWith (k^2 + 1) k 0 1)
    (W : ∀ i : Centre G r, Submodule K (Branch i → K)) (d : ℕ) : Prop where
  dim : ∀ i, finrank K (W i) = d
  zeroSum : ∀ i (f : W i), ∑ x, f.val x = 0
  pull : ∀ {i j} (h : i ≠ j) (f : W j), f.val ∘ matching H h ∈ W i

variable {H} {W : ∀ i : Centre G r, Submodule K (Branch i → K)} {d : ℕ}
  (S : Stable H W d)

namespace Stable

/-- The (i,j) block of adjacency on the product of the spaces. -/
def block (S : Stable H W d) (i j : Centre G r) : W j →ₗ[K] W i :=
  if h : i ≠ j then
    { toFun := fun f => ⟨f.val ∘ matching H h, S.pull h f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

include S

theorem diag (i : Centre G r) : S.block i i = 0 := by simp [block]

theorem eval (h : i ≠ j) (f : W j) (x : Branch i) :
    (S.block i j f).val x = f.val (matching H h x) := by
  rw [block, dite_eq_left h]
  rfl

theorem back (h : i ≠ j) (f : W i) : S.block i j (S.block j i f) = f := by
  apply Subtype.ext
  funext x
  rw [S.eval h, S.eval h.symm, match_eq H h.symm _ x (edge H h x).symm]

/-- In an off-diagonal block the one-step and two-step terms together
visit every point of the target exactly once. -/
theorem off (h : i ≠ j) (f : W j) :
    (∑ l, S.block i l (S.block l j f)) + S.block i j f = 0 := by
  let p (l : Centre G r) := S.block i l (S.block l j f)
  let s := (univ.erase i).erase j
  have cut : ∑ l, p l = ∑ l ∈ s, p l := by
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm, mem_univ _⟩
    have a := sum_erase_add univ p (mem_univ i)
    have b := sum_erase_add (univ.erase i) p hj
    have pi : p i = 0 := by simp [p, S.diag]
    have pj : p j = 0 := by simp [p, S.diag]
    rw [pi, add_zero] at a
    rw [pj, add_zero] at b
    exact (b.trans a).symm
  change (∑ l, p l) + _ = _
  rw [cut]
  apply Subtype.ext
  funext x
  rw [Submodule.coe_add, Pi.add_apply, Submodule.coe_sum,
    Finset.sum_apply x s (fun l => (p l).val), S.eval h]
  change _ + _ = (0 : K)
  rw [← S.zeroSum j f, ← sum_erase_add univ f.val (mem_univ (matching H h x))]
  congr 1
  have il (l) (hl : l ∈ s) : i ≠ l :=
    (mem_erase.mp (mem_erase.mp hl).2).1.symm
  have lj (l) (hl : l ∈ s) : l ≠ j := (mem_erase.mp hl).1
  let z (l) (hl : l ∈ s) := matching H (il l hl) x
  let y (l) (hl : l ∈ s) := matching H (lj l hl) (z l hl)
  have xz (l) (hl : l ∈ s) : G.Adj x (z l hl) := edge H _ _
  have zy (l) (hl : l ∈ s) : G.Adj (z l hl) (y l hl) := edge H _ _
  apply sum_bij y
  · intro l hl
    refine mem_erase.mpr ⟨fun e => ?_, mem_univ _⟩
    exact triangle H (xz l hl).symm (zy l hl) (e.symm ▸ edge H h x)
  · intro a ha b hb e
    have ne : x.val ≠ (y a ha).val := fun eq =>
      h (centre_unique H x (j := j) (eq.symm ▸ (y a ha).prop.1))
    have eq := unique H ne (xz a ha) (zy a ha).symm (xz b hb)
      (show G.Adj (y a ha) (z b hb) from e.symm ▸ (zy b hb).symm)
    exact centre_unique H (z a ha) (j := b) (eq.symm ▸ (z b hb).prop.1)
  · intro u hu
    have hn : ¬ G.Adj x u := fun e => (mem_erase.mp hu).1 (match_eq H h x u e).symm
    obtain ⟨l, li, lj', w, xw, uw⟩ := two_steps H h x u hn
    have hl : l ∈ s := mem_erase.mpr ⟨lj', mem_erase.mpr ⟨li, mem_univ _⟩⟩
    refine ⟨l, hl, ?_⟩
    unfold y z
    rw [match_eq H _ x w xw, match_eq H _ w u uw.symm]
  · intro l hl
    unfold p
    rw [S.eval (il l hl), S.eval (lj l hl)]

theorem diagonal_sum (i : Centre G r) (f : W i) :
    (∑ l, S.block i l (S.block l i f)) + S.block i i f = (k - 1) • f := by
  rw [S.diag, LinearMap.zero_apply, add_zero, ← sum_erase_add _ _ (mem_univ i),
    S.diag, LinearMap.zero_apply, add_zero]
  calc
    _ = ∑ _l ∈ univ.erase i, f := sum_congr rfl fun l hl =>
      S.back (mem_erase.mp hl).1.symm f
    _ = _ := by rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, centres H]

end Stable

/-- For k = t(t+1)+1 and a stable family of common dimension d,
the spectral gap 2t+1 divides t k d. -/
theorem dimension_dvd [CharZero K] (S : Stable H W d) (t : ℕ) (hk : k - 1 = t * (t+1)) :
    2*t + 1 ∣ t * k * d := by
  let T : End K (∀ i, W i) :=
    { toFun := fun x i => ∑ j, S.block i j (x j)
      map_add' := by intro x y; funext i; simp [sum_add_distrib]
      map_smul' := by intro c x; funext i; simp [Finset.smul_sum] }
  have ht (x : ∀ i, W i) (i) : T x i = ∑ j, S.block i j (x j) := rfl
  have dim : finrank K (∀ i, W i) = k * d := by
    rw [finrank_pi_fintype]
    simp [S.dim, centres H]
  rw [mul_assoc, ← dim]
  apply trace_dvd T t (trace_blocks S.block S.diag T ht)
  intro x
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, ht, map_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · rw [S.diagonal_sum, hk, ← Nat.cast_smul_eq_nsmul K]
    simp
  · intro j _ hj
    exact S.off hj.symm _
  · simp

/-- In degree 57 the common dimension of any stable family is a multiple of five. -/
theorem dimension_57 [CharZero K] {H : G.IsSRGWith 3250 57 0 1}
    (S : Stable (k := 57) H W d) : 5 ∣ d := by
  have := dimension_dvd S 7 rfl
  omega

section ClassFunctions
variable {X : Type*} [Fintype X] (s : Setoid X)

/-- Sum over the original points, counting each class with its multiplicity. -/
def total : Module.Dual ℚ (Quotient s → ℚ) where
  toFun f := ∑ x : X, f (Quotient.mk s x)
  map_add' := by intro f g; simp [sum_add_distrib]
  map_smul' := by intro a f; simp [Finset.mul_sum]

/-- Pull zero-sum class functions back to the original set. -/
def expand : LinearMap.ker (total s) →ₗ[ℚ] (X → ℚ) where
  toFun f x := f.val (Quotient.mk s x)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem expand_dim (hne : 0 < Fintype.card X) :
    finrank ℚ (LinearMap.range (expand s)) = Fintype.card (Quotient s) - 1 := by
  have hin : Function.Injective (expand s) := by
    intro f g e
    apply Subtype.ext
    funext q
    induction q using Quotient.inductionOn with
    | _ x => exact congrFun e x
  have hn : total s ≠ 0 := by
    intro e
    have := LinearMap.congr_fun e (fun _ => (1 : ℚ))
    simp [total, hne.ne'] at this
  rw [LinearMap.finrank_range_of_inj hin]
  have ht := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_pi] at ht
  omega

end ClassFunctions

namespace Invariant

variable (H) {R : Leaf G r → Leaf G r → Prop} (D : Invariant R)

/-- The restriction of the given equivalence to a single branch. -/
def part (i : Centre G r) : Setoid (Branch i) where
  r x y := R (leaf H x) (leaf H y)
  iseqv := ⟨fun _ => D.equiv.refl _, fun h => D.equiv.symm h, fun a b => D.equiv.trans a b⟩

/-- The number of equivalence classes in branch i. -/
def count (i : Centre G r) : ℕ := Fintype.card (Quotient (D.part H i))

theorem respects (h : i ≠ j) (x y : Branch i) :
    (D.part H i).r x y ↔ (D.part H j).r (matching H h x) (matching H h y) := by
  constructor
  · intro a
    exact D.transport a (edge H h x) (edge H h y)
      ⟨j, (matching H h x).prop.1, (matching H h y).prop.1⟩
  · intro a
    exact D.transport a (edge H h x).symm (edge H h y).symm ⟨i, x.prop.1, y.prop.1⟩

/-- The matching descends to a bijection of quotient sets. -/
def onClasses (h : i ≠ j) : Quotient (D.part H i) ≃ Quotient (D.part H j) :=
  Quotient.congr (matching H h) (D.respects H h)

theorem count_eq (i j : Centre G r) : D.count H i = D.count H j := by
  by_cases h : i = j
  · subst j; rfl
  · exact Fintype.card_congr (D.onClasses H h)

theorem class_stable (hk : 1 < k) (a : Centre G r) :
    Stable H (fun i => LinearMap.range (expand (D.part H i))) (D.count H a - 1) where
  dim i := by
    rw [expand_dim, D.count_eq H a i]
    · rfl
    · rw [branch_size H]; omega
  zeroSum i f := by
    obtain ⟨g, he⟩ := f.prop
    rw [← he]
    exact g.prop
  pull := by
    intro i j h f
    obtain ⟨g, he⟩ := f.prop
    let u := g.val ∘ D.onClasses H h
    have hu : u ∈ LinearMap.ker (total (D.part H i)) := by
      change (∑ x, u (Quotient.mk (D.part H i) x)) = 0
      exact (Fintype.sum_equiv (matching H h) _
        (fun y => g.val (Quotient.mk (D.part H j) y)) (fun x => rfl)).trans g.prop
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [← he]
    rfl

/-- The spectral divisibility condition on the number of classes in any branch. -/
theorem count_dvd (i : Centre G r) (t : ℕ) (hk : k - 1 = t * (t+1)) :
    2*t + 1 ∣ t * k * (D.count H i - 1) := by
  by_cases h : 1 < k
  · exact dimension_dvd (D.class_stable H h i) t hk
  · have ht : t = 0 := by
      rw [Nat.mul_add, Nat.mul_one] at hk
      omega
    simp [ht]

/-- The size of the class containing x, measured in its own branch. -/
def size (x : Branch i) : ℕ :=
  Fintype.card {y : Branch i // Quotient.mk (D.part H i) y = Quotient.mk (D.part H i) x}

theorem size_edge (h : i ≠ j) (x : Branch i) (y : Branch j) (e : G.Adj x y) :
    D.size H x = D.size H y := by
  rw [← match_eq H h x y e]
  unfold size
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (matching H h)
  intro z
  exact (D.onClasses H h).injective.eq_iff.symm

theorem size_cross (h : i ≠ j) (x : Branch i) (y : Branch j) :
    D.size H x = D.size H y := by
  by_cases e : G.Adj x y
  · exact D.size_edge H h x y e
  obtain ⟨l, li, lj, z, xz, yz⟩ := two_steps H h x y e
  exact (D.size_edge H li.symm x z xz).trans (D.size_edge H lj.symm y z yz).symm

/-- Every class has the same size. Within one branch compare via another branch. -/
theorem size_eq (hk : 1 < k) (x : Branch i) (y : Branch j) :
    D.size H x = D.size H y := by
  by_cases e : i = j
  · subst j
    have hc : 0 < (univ.erase i).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, centres H]
      omega
    obtain ⟨l, hl⟩ := card_pos.mp hc
    have h := (mem_erase.mp hl).1.symm
    exact (D.size_cross H h x (matching H h x)).trans
      (D.size_cross H h y (matching H h x)).symm
  · exact D.size_cross H e x y

theorem count_mul_size (hk : 1 < k) (x : Branch i) :
    D.count H i * D.size H x = k - 1 := by
  let q := Quotient.mk (D.part H i)
  have hc (a : Quotient (D.part H i)) :
      Fintype.card {y : Branch i // q y = a} = D.size H x := by
    induction a using Quotient.inductionOn with
    | _ y => exact D.size_eq H hk y x
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv q)
  rw [Fintype.card_sigma, branch_size H] at e
  simp only [hc, sum_const, card_univ, smul_eq_mul] at e
  exact e

/-- The class count also divides the branch size, independently of the spectrum. -/
theorem count_dvd_branch (i : Centre G r) : D.count H i ∣ k - 1 := by
  by_cases hk : 1 < k
  · have hp : 0 < Fintype.card (Branch i) := by rw [branch_size H]; omega
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp
    exact ⟨D.size H x, (D.count_mul_size H hk x).symm⟩
  · rw [show k - 1 = 0 by omega]
    exact dvd_zero _

/-- For any degree with integral spectral gap s, the number b of classes in a
branch divides its size, and s divides θ k (b-1), where θ = (s-1)/2. -/
theorem divisibility (i : Centre G r) (s : ℕ) (hs : 4 * k = s^2 + 3) :
    D.count H i ∣ k - 1 ∧ s ∣ ((s - 1) / 2) * k * (D.count H i - 1) := by
  refine ⟨D.count_dvd_branch H i, ?_⟩
  have odd : s = 2 * (s / 2) + 1 := by
    by_contra he
    have e : s = 2 * (s / 2) := by omega
    have sq : s^2 = 4 * (s / 2)^2 := by
      calc
        _ = (2 * (s / 2))^2 := congrArg (fun n : ℕ => n^2) e
        _ = _ := by ring
    omega
  let t := s / 2
  have hp : s^2 = 4 * (t * (t + 1)) + 1 := by
    calc
      _ = (2 * t + 1)^2 := congrArg (fun n : ℕ => n^2) odd
      _ = _ := by ring
  have ht : (s - 1) / 2 = t := by unfold t; omega
  rw [ht, odd]
  exact D.count_dvd H i t (by omega)

theorem full_of_one (a : Centre G r) (h : D.count H a = 1) : R = Same := by
  funext x y
  apply propext
  refine ⟨D.refines, ?_⟩
  rintro ⟨i, ix, iy⟩
  let u : Branch i := ⟨x, ix, x.prop.1⟩
  let v : Branch i := ⟨y, iy, y.prop.1⟩
  have one : Fintype.card (Quotient (D.part H i)) = 1 := (D.count_eq H i a).trans h
  obtain ⟨q, hq⟩ := Fintype.card_eq_one_iff.mp one
  exact Quotient.exact ((hq (Quotient.mk _ u)).trans (hq (Quotient.mk _ v)).symm)

theorem eq_of_max (a : Centre G r) (h : D.count H a = k - 1) : R = Eq := by
  funext x y
  apply propext
  refine ⟨fun e => ?_, fun e => e ▸ D.equiv.refl x⟩
  obtain ⟨i, ix, iy⟩ := D.refines e
  let u : Branch i := ⟨x, ix, x.prop.1⟩
  let v : Branch i := ⟨y, iy, y.prop.1⟩
  have hc : Fintype.card (Branch i) = Fintype.card (Quotient (D.part H i)) :=
    (branch_size H i).trans (h.symm.trans (D.count_eq H a i))
  have hin := ((Fintype.bijective_iff_surjective_and_card (Quotient.mk (D.part H i))).mpr
    ⟨Quotient.mk_surjective, hc⟩).1
  have huv : u = v := hin (Quotient.sound e)
  exact congrArg (fun z : Branch i => leaf H z) huv

end Invariant

variable {R : Leaf G r → Leaf G r → Prop}

/-- At degree 57 the spectral condition reduces to b ≡ 1 modulo 5. -/
theorem count_dvd_57 (H : G.IsSRGWith 3250 57 0 1) (D : Invariant R) (i : Centre G r) :
    5 ∣ D.count (k := 57) H i - 1 :=
  dimension_57 (D.class_stable (k := 57) H (by decide) i)

/-- Among divisors of 56, only the endpoints are 1 modulo 5. -/
theorem endpoints (b : ℕ) (hb : b ∣ 56) (hd : 5 ∣ b - 1) : b = 1 ∨ b = 56 := by
  have bound := Nat.le_of_dvd (by decide : 0 < 56) hb
  have check : ∀ x : Fin 57, x.val ∣ 56 → 5 ∣ x.val - 1 → x.val = 1 ∨ x.val = 56 := by
    decide
  exact check ⟨b, Nat.lt_succ_of_le bound⟩ hb hd

/-- All three degrees give primitivity. For degree 3 the branch size alone
suffices. For degree 7 the spectral condition forces 5 to divide b-1. -/
theorem primitive (H : G.IsSRGWith (k^2 + 1) k 0 1) (hk : k = 3 ∨ k = 7 ∨ k = 57)
    (D : Invariant R) : R = Eq ∨ R = Same := by
  have hp : 0 < Fintype.card (Centre G r) := by rw [centres H]; omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hp
  have hb := D.count_dvd_branch H a
  have ends : D.count H a = 1 ∨ D.count H a = k - 1 := by
    rcases hk with rfl | rfl | rfl
    · have h1 := Nat.pos_of_dvd_of_pos hb (by decide)
      have h2 := Nat.le_of_dvd (by decide) hb
      omega
    · have h1 := Nat.pos_of_dvd_of_pos hb (by decide)
      have h2 := Nat.le_of_dvd (by decide) hb
      have h3 := D.count_dvd H a 2 rfl
      omega
    · exact endpoints _ hb (count_dvd_57 H D a)
  exact ends.symm.imp (D.eq_of_max H a) (D.full_of_one H a)

/-- The local matchings at any root of a (3250,57,0,1) strongly regular graph
have only equality and the same-branch relation as invariant equivalences. -/
theorem primitive_57 (H : G.IsSRGWith 3250 57 0 1) (D : Invariant R) :
    R = Eq ∨ R = Same :=
  primitive (k := 57) H (Or.inr (Or.inr rfl)) D

end LocalMatching

#print axioms LocalMatching.dimension_dvd
#print axioms LocalMatching.dimension_57
#print axioms LocalMatching.Invariant.count_dvd
#print axioms LocalMatching.Invariant.count_dvd_branch
#print axioms LocalMatching.Invariant.divisibility
#print axioms LocalMatching.count_dvd_57
#print axioms LocalMatching.primitive
#print axioms LocalMatching.primitive_57
