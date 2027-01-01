import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Kaplan's conjecture 2012.1 for SET

The public results are `kaplan_span`, `maximum_eq`, and `maximum_eq_pred`.
The board is the vector space of functions from `Fin d` to `ZMod 3`.
The proof uses natural numbers for sizes and integers for counts and moment estimates.

* `T_count` passes from lines to ordered triples. The mixed count `M` records
  exactly when every pair in two different levels completes in the third.
* `realize` transfers a set to a board of its affine dimension. The cardinality
  and triple count are preserved, and the new set spans its board.
* `moment` sums the pair and triple weights over the dual space.
  `localization` applies the resulting bound to a largest level.
* With target dimension `j+1`, write `n = 3^j + u`. Filling a level realizes
  the lower bound `F_construct`. The estimates `fill`, `F_small`, `G_strict`,
  and `growth` exclude all but the equality case in `reduce`.
* `optimal_all` proves the count and dimension bounds together by strong induction.
  The same argument covers powers of three and dimension one.
-/

set_option maxHeartbeats 800000

open Finset Module
noncomputable section
namespace SetMaximum

/-- The scalar field of SET. -/
abbrev K := ZMod 3

/-- The standard board of dimension d. -/
abbrev Board (d : ℕ) := Fin d → K

open scoped Classical
variable {E : Type} [AddCommGroup E]

/-- The number of three-element subsets of S whose sum is zero. -/
def L (S : Finset E) : ℕ :=
  ((S.powersetCard 3).filter fun l => ∑ x ∈ l, x = 0).card

/-- Maximum number of lines on n cards in dimension d, with empty supremum zero. -/
def f (d n : ℕ) : ℕ := (univ.powersetCard n : Finset (Finset (Board d))).sup L

/-! ## Ordered triples and lines -/

lemma triple [Module K E] (x : E) : x + x + x = 0 := by
  have h : (1 + 1 + 1 : K) • x = 0 := by
    rw [show (1 + 1 + 1 : K) = 0 by decide, zero_smul]
  simpa only [add_smul, one_smul] using h

lemma comp_iff (x y z : E) : x + y + z = 0 ↔ -(x + y) = z := by
  rw [neg_eq_iff_add_eq_zero]

lemma self_comp [Module K E] (x : E) : -(x+x) = x := (comp_iff _ _ _).mp (triple x)

/-- Mixed count of ordered triples with one entry from each indicated set. -/
def M (A B C : Finset E) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, if x+y+z = 0 then 1 else 0

/-- Ordered triples, including the constant ones. -/
def T (A : Finset E) : ℤ := M A A A

lemma M_pair (A B C : Finset E) :
    M A B C = ∑ x ∈ A, ∑ y ∈ B, if -(x+y) ∈ C then 1 else 0 := by
  simp only [M, comp_iff, sum_ite_eq]

lemma M_swap (A B C : Finset E) : M A B C = M B A C := by
  rw [M_pair, M_pair, sum_comm]
  simp only [add_comm]

lemma M_swap' (A B C : Finset E) : M A B C = M A C B := by
  unfold M
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [add_right_comm x]

lemma M_union [DecidableEq E] {A B : Finset E} (h : Disjoint A B) (C D : Finset E) :
    M (A ∪ B) C D = M A C D + M B C D := sum_union h

lemma M_union₂ [DecidableEq E] {B C : Finset E} (h : Disjoint B C) (A D : Finset E) :
    M A (B ∪ C) D = M A B D + M A C D := by
  rw [M_swap, M_union h, M_swap B, M_swap C]

lemma M_union₃ [DecidableEq E] {C D : Finset E} (h : Disjoint C D) (A B : Finset E) :
    M A B (C ∪ D) = M A B C + M A B D := by
  rw [M_swap', M_union₂ h, M_swap' A C, M_swap' A D]

lemma T_union [DecidableEq E] {A B : Finset E} (h : Disjoint A B) :
    T (A ∪ B) = T A + T B + 3 * M A A B + 3 * M B B A := by
  simp only [T, M_union h, M_union₂ h, M_union₃ h]
  rw [M_swap B A A, M_swap A B B, M_swap' A B A, M_swap' B A B]
  ring

lemma M_nonneg (A B C : Finset E) : 0 ≤ M A B C := by
  rw [M_pair]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma M_le (A B C : Finset E) : M A B C ≤ (A.card : ℤ) * B.card := by
  rw [M_pair]
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, (1 : ℤ) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp

lemma M_full {A B C : Finset E} :
    M A B C = (A.card : ℤ) * B.card ↔ ∀ x ∈ A, ∀ y ∈ B, -(x+y) ∈ C := by
  rw [M_pair, ← show (∑ _x ∈ A, ∑ _y ∈ B, (1 : ℤ)) = (A.card : ℤ) * B.card by simp]
  have q (x y : E) : (if -(x+y) ∈ C then (1 : ℤ) else 0) ≤ 1 := by split <;> norm_num
  rw [sum_eq_sum_iff_of_le (fun x _ => sum_le_sum (fun y _ => q x y))]
  simp only [sum_eq_sum_iff_of_le (fun y _ => q _ y), ite_eq_left_iff, zero_ne_one,
    imp_false, not_not]

lemma T_le (A : Finset E) : T A ≤ (A.card : ℤ)^2 := by
  rw [sq]; exact M_le _ _ _

lemma line_unique {l : Finset E} {x y : E} (hl : l.card = 3)
    (hs : ∑ z ∈ l, z = 0) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    l = {x,y,-(x+y)} := by
  have hy' : y ∈ l.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
  obtain ⟨z,hz⟩ := card_eq_one.mp (show ((l.erase x).erase y).card = 1 by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, hl])
  have eq := l.sum_erase_add id hx
  have eq' := (l.erase x).sum_erase_add id hy'
  rw [hz, sum_singleton] at eq'
  simp only [id_eq, hs] at eq eq'
  have ez : -(x+y) = z := by
    apply (comp_iff _ _ _).mp
    rw [← eq'] at eq
    exact (show x + y + z = z + y + x by abel).trans eq
  rw [ez, ← hz, insert_erase hy', insert_erase hx]

variable [Module K E]

lemma T_count (S : Finset E) : T S = S.card + 6 * (L S : ℤ) := by
  let P := (S.powersetCard 3).filter fun l => ∑ x ∈ l, x = 0
  have aux (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) :
      (if -(x+y) ∈ S then (1:ℤ) else 0) =
      (if x = y then 1 else 0) + ∑ l ∈ P, if (x,y) ∈ l.offDiag then 1 else 0 := by
    by_cases he : x = y
    · subst y; rw [self_comp]; simp [hx]
    rw [ite_eq_right he, zero_add]
    have unique (l) (hl : l ∈ P) (hp : (x,y) ∈ l.offDiag) : l = {x,y,-(x+y)} := by
      obtain ⟨hl,hs⟩ := mem_filter.mp hl
      obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hp
      exact line_unique (mem_powersetCard.mp hl).2 hs h₁ h₂ he
    by_cases hz : -(x+y) ∈ S
    · have xz : x ≠ -(x+y) := by
        intro e
        exact he (add_left_cancel (neg_injective ((self_comp x).trans e)))
      have yz : y ≠ -(x+y) := by
        intro e
        exact he (add_right_cancel (neg_injective (e.symm.trans (self_comp y).symm)))
      have hmem : {x,y,-(x+y)} ∈ P := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
        · exact card_eq_three.mpr ⟨_,_,_,he,xz,yz,rfl⟩
        · rw [sum_insert (by simp only [mem_insert, mem_singleton, he,xz,or_self,not_false_eq_true]),
              sum_insert (by simpa only [mem_singleton] using yz), sum_singleton, ← add_assoc, add_neg_cancel]
      rw [sum_eq_single_of_mem _ hmem, ite_eq_left hz, ite_eq_left (by simp [he])]
      exact fun l hl hne => ite_eq_right (fun hp => hne (unique l hl hp))
    · rw [ite_eq_right hz]
      symm
      refine sum_eq_zero fun l hl => ite_eq_right fun hp => hz ?_
      have sub := (mem_powersetCard.mp (mem_filter.mp hl).1).1
      rw [unique l hl hp] at sub
      exact sub (by simp)
  have per (l : Finset E) (hl : l ∈ P) :
      (∑ xy ∈ S ×ˢ S, if xy ∈ l.offDiag then (1:ℤ) else 0) = 6 := by
    have t := mem_powersetCard.mp (mem_filter.mp hl).1
    have e : ((S ×ˢ S).filter (· ∈ l.offDiag)) = l.offDiag := by
      ext p
      simp only [mem_filter, mem_product, mem_offDiag, and_iff_right_iff_imp]
      exact fun h => ⟨t.1 h.1, t.1 h.2.1⟩
    rw [sum_boole, e, offDiag_card, t.2]; norm_num
  rw [T, M_pair]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, ((if x = y then (1:ℤ) else 0) +
        ∑ l ∈ P, if (x,y) ∈ l.offDiag then 1 else 0) :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => aux x hx y hy
    _ = (S.card : ℤ) + ∑ xy ∈ S ×ˢ S, ∑ l ∈ P, if xy ∈ l.offDiag then (1:ℤ) else 0 := by
      simp only [sum_add_distrib, sum_ite_eq, sum_product]
      simp
    _ = _ := by
      rw [sum_comm, sum_congr rfl per]
      simp [L, P, mul_comm]

lemma T_min (A : Finset E) : (A.card : ℤ) ≤ T A := by
  rw [T_count]; omega

lemma T_insert [DecidableEq E] {A : Finset E} {x : E} (hx : x ∉ A) :
    T (insert x A) = T A + 1 + 3 * M A A {x} := by
  have hd : Disjoint A {x} := by simp [hx]
  have e : A ∪ {x} = insert x A := by simp
  rw [← e, T_union hd]
  simp only [T, M_pair, sum_singleton, self_comp, mem_singleton, ite_true, ite_eq_right hx, mul_zero, add_zero]

lemma T_mono {A B : Finset E} (h : A ⊆ B) : T A ≤ T B := by
  have le : L A ≤ L B := by
    apply card_le_card
    intro l hl
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
    obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp h₁
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h₃.trans h, h₄⟩, h₂⟩
  rw [T_count,T_count]
  have := card_le_card h
  omega

lemma T_erase [DecidableEq E] {A : Finset E} {x : E} (hx : x ∈ A) :
    T A ≤ T (A.erase x) + 3 * A.card - 2 := by
  have h := T_insert (notMem_erase x A)
  rw [insert_erase hx] at h
  have b := M_le (A.erase x) {x} (A.erase x)
  rw [← M_swap', card_singleton, card_erase_of_mem hx] at b
  have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  simp only [Nat.cast_one,mul_one] at b
  omega

omit [Module K E] in
lemma complement [DecidableEq E] [Fintype E] (A : Finset E) :
    T A + T Aᶜ = (Fintype.card E : ℤ)^2 - 3 * Fintype.card E * Aᶜ.card +
      3 * (Aᶜ.card : ℤ)^2 := by
  have hf (B : Finset E) : M B B univ = (B.card : ℤ)^2 := by
    rw [sq, M_full]; simp
  have h := T_union (disjoint_compl_right (a := A))
  have h₁ := hf A
  have h₂ := hf Aᶜ
  have hu := hf univ
  rw [← union_compl A, M_union₃ disjoint_compl_right] at h₁ h₂
  rw [union_compl] at h
  unfold T at h
  rw [hu, card_univ] at h
  have e : (A.card : ℤ) + Aᶜ.card = Fintype.card E := by
    exact_mod_cast (show A.card + Aᶜ.card = Fintype.card E by
      rw [← card_union_of_disjoint disjoint_compl_right, union_compl, card_univ])
  unfold T
  rw [← e] at h ⊢
  linarith

/-! ## Extrema and transfer to the affine span -/

@[simp] lemma dim_board (d : ℕ) : finrank K (Board d) = d := by
  simp [Board]

@[simp] lemma card_board (d : ℕ) : Fintype.card (Board d) = 3^d := by
  rw [Module.card_eq_pow_finrank (K := K),dim_board,ZMod.card]

/-- Ordered version of the extremal function on the feasible range. -/
def F (d n : ℕ) : ℤ := n + 6 * (f d n : ℤ)

lemma le_F {d n : ℕ} (S : Finset (Board d)) (hc : S.card = n) : T S ≤ F d n := by
  have h : L S ≤ f d n :=
    le_sup (f := L) (mem_powersetCard.mpr ⟨subset_univ S, hc⟩)
  rw [T_count, F]; omega

lemma attain (d : ℕ) {n : ℕ} (hn : n ≤ 3^d) :
    ∃ S : Finset (Board d), S.card = n ∧ T S = F d n := by
  obtain ⟨A,hA,h⟩ := exists_subset_card_eq (s := (univ : Finset (Board d)))
    (show n ≤ #(univ : Finset (Board d)) by simpa)
  obtain ⟨S,hS,e⟩ := exists_mem_eq_sup _ ⟨A, mem_powersetCard.mpr ⟨hA,h⟩⟩ L
  have hc := (mem_powersetCard.mp hS).2
  exact ⟨S,hc, by rw [T_count,hc,F,f,e]⟩

lemma F_le {d n : ℕ} (hn : n ≤ 3^d) : F d n ≤ (n:ℤ)^2 := by
  obtain ⟨S,hS,e⟩ := attain d hn
  rw [← e, ← hS]; exact T_le S

lemma F_min (d n : ℕ) : (n:ℤ) ≤ F d n := by unfold F; omega

lemma F_mono {d a b : ℕ} (hab : a ≤ b) (h : b ≤ 3^d) : F d a ≤ F d b := by
  obtain ⟨A,hA,e⟩ := attain d (hab.trans h)
  obtain ⟨B,hB,_,hb⟩ := exists_subsuperset_card_eq (subset_univ A)
    (hA.trans_le hab) (by simpa)
  exact e.ge.trans ((T_mono hB).trans (le_F B hb))

variable {W : Type} [AddCommGroup W] [Module K W]

lemma T_image [DecidableEq W] (S : Finset E) (g : E →ₗ[K] W) (hg : Function.Injective g) (p : W) :
    T (S.image fun x => g x + p) = T S := by
  have inj : Function.Injective (fun x => g x + p) :=
    fun _ _ e => hg (add_right_cancel e)
  have aux (x y z : E) : g x + p + (g y + p) + (g z + p) = 0 ↔ x+y+z = 0 := by
    rw [show g x + p + (g y + p) + (g z + p) = g (x+y+z) + (p+p+p) by
          simp only [map_add]; abel, triple, add_zero, ← map_zero g, hg.eq_iff]
  simp only [T, M, sum_image inj.injOn, aux]

lemma embedding [Fintype E] [Fintype W] (h : finrank K E ≤ finrank K W) :
    ∃ g : E →ₗ[K] W, Function.Injective g := by
  rcases h.eq_or_lt with e|e
  · obtain ⟨g⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq e
    exact ⟨g.toLinearMap, g.injective⟩
  · apply Module.Free.exists_linearMap_injective_of_rank_lt
    rw [← finrank_eq_rank, ← finrank_eq_rank]
    exact_mod_cast e

lemma transport [Fintype E] {j : ℕ} (h : finrank K E ≤ j) (S : Finset E) :
    T S ≤ F j S.card := by
  obtain ⟨g,hg⟩ := embedding (W := Board j) (by simpa using h : finrank K E ≤ finrank K (Board j))
  rw [← T_image S g hg 0]
  apply le_F
  simpa using card_image_of_injective S hg

lemma F_dim {i j n : ℕ} (hi : n ≤ 3^i) (h : i ≤ j) : F i n ≤ F j n := by
  obtain ⟨S,hS,e⟩ := attain i hi
  simpa only [e,hS] using transport (j := j) (by simpa) S

/-- Affine dimension of a finite set of cards. -/
def dim (S : Finset E) : ℕ := finrank K (vectorSpan K (S : Set E))

lemma dim_le {S : Finset E} {p : E} (hp : p ∈ S) {U : Submodule K E} [FiniteDimensional K E]
    (h : ∀ x ∈ S, x - p ∈ U) : dim S ≤ finrank K U := by
  apply Submodule.finrank_mono
  rw [vectorSpan_eq_span_vsub_set_right K (show p ∈ (S : Set E) from hp)]
  exact Submodule.span_le.mpr fun _ ⟨x,hx,e⟩ => e ▸ h x hx

lemma pullback [Fintype E] {S : Finset E} {p : E} (hp : p ∈ S)
    (U : Submodule K E) (h : ∀ x ∈ S, x - p ∈ U) :
    ∃ A : Finset (Board (finrank K U)), A.card = S.card ∧ T A = T S ∧ dim S ≤ dim A := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (dim_board (finrank K U) : finrank K (Board (finrank K U)) = finrank K U)
  let g := U.subtype.comp e.toLinearMap
  have hg : Function.Injective g := U.subtype_injective.comp e.injective
  let A := univ.filter (fun x => g x + p ∈ S)
  have he : A.image (fun x => g x + p) = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y-p,h y hy⟩
      have eq : g x + p = y := by
        change (e x : E) + p = y
        rw [hx]; exact sub_add_cancel y p
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hy⟩,eq⟩
  have hi : Function.Injective (fun x => g x + p) := fun _ _ h => hg (add_right_cancel h)
  refine ⟨A, (card_image_of_injective A hi).symm.trans (congrArg card he),
    (T_image A g hg p).symm.trans (congrArg T he), ?_⟩
  let D := vectorSpan K (A : Set (Board (finrank K U)))
  have le : dim S ≤ finrank K (D.map g) := by
    apply dim_le hp
    intro x hx
    rw [← he] at hp hx
    obtain ⟨a,ha,ea⟩ := mem_image.mp hx
    obtain ⟨b,hb,eb⟩ := mem_image.mp hp
    refine ⟨a-b, vsub_mem_vectorSpan K (s := (A : Set (Board (finrank K U)))) ha hb, ?_⟩
    rw [← eb,← ea,map_sub]; abel
  exact le.trans (Submodule.finrank_map_le _ _)

lemma realize [Fintype E] {S : Finset E} (hs : S.Nonempty) :
    ∃ A : Finset (Board (dim S)), A.card = S.card ∧ T A = T S ∧ dim S ≤ dim A := by
  obtain ⟨p,hp⟩ := hs
  exact pullback hp _ fun _ hx => vsub_mem_vectorSpan K (s := (S : Set E)) hx hp

lemma within [Fintype E] {S : Finset E} {j : ℕ} (h : dim S ≤ j) : T S ≤ F j S.card := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simpa [T,M] using F_min j 0
  obtain ⟨A,ha,e,_⟩ := realize hs
  simpa only [ha,e] using transport (j := j) (by simpa) A

lemma capacity [Fintype E] (S : Finset E) : S.card ≤ 3^(dim S) := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp
  obtain ⟨A,ha,_,_⟩ := realize h
  simpa only [ha, card_board] using card_le_univ A

/-! ## Cutting the board into three levels -/

lemma dim_level [Fintype E] {j : ℕ} (d : finrank K E = j+1)
    (g : Dual K E) (hg : g ≠ 0) (v : K) (S : Finset E)
    (h : ∀ x ∈ S, g x = v) : dim S ≤ j := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [dim,coe_empty,vectorSpan_empty,finrank_bot]; exact Nat.zero_le _
  obtain ⟨p,hp⟩ := hs
  have he := Dual.finrank_ker_add_one_of_ne_zero hg
  have : finrank K g.ker = j := by omega
  rw [← this]
  apply dim_le hp
  intro x hx
  rw [LinearMap.mem_ker, map_sub, h x hx, h p hp, sub_self]

/-- A single fiber of the linear functional on the cards in S. -/
def level (S : Finset E) (g : Dual K E) (i : K) : Finset E := S.filter (fun x => g x = i)

lemma on_level {S : Finset E} {g : Dual K E} {i : K} {x : E} (hx : x ∈ level S g i) :
    g x = i := (mem_filter.mp hx).2

lemma k_values (i v : K) : i = v ∨ i = v+1 ∨ i = v-1 := by
  revert i v; decide

lemma k_diff (v : K) : v ≠ v+1 ∧ v ≠ v-1 ∧ v+1 ≠ v-1 := by
  revert v; decide

lemma decomp [DecidableEq E] (S : Finset E) (g : Dual K E) (v : K) :
    S = level S g v ∪ (level S g (v+1) ∪ level S g (v-1)) := by
  ext x
  simp only [level, mem_union, mem_filter, ← and_or_left, k_values, and_true]

lemma diff_level (g : Dual K E) {A B : Finset E} {i j : K}
    (ha : ∀ x ∈ A, g x = i) (hb : ∀ x ∈ B, g x = j) (hne : i ≠ j) :
    Disjoint A B ∧ M A A B = 0 := by
  refine ⟨disjoint_left.mpr fun _ hx hy => hne ((ha _ hx).symm.trans (hb _ hy)), ?_⟩
  rw [M_pair]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right fun h => hne ?_
  have e := hb _ h
  rwa [map_neg,map_add,ha x hx,ha y hy,self_comp] at e

lemma three_levels [DecidableEq E] (g : Dual K E) (v : K) {A B C : Finset E}
    (ha : ∀ x ∈ A, g x = v) (hb : ∀ x ∈ B, g x = v+1) (hc : ∀ x ∈ C, g x = v-1) :
    (A ∪ (B ∪ C)).card = A.card + B.card + C.card ∧
    T (A ∪ (B ∪ C)) = T A + T B + T C + 6 * M B C A := by
  obtain ⟨ab,ac,bc⟩ := k_diff v
  obtain ⟨dab,eab⟩ := diff_level g ha hb ab
  obtain ⟨dac,eac⟩ := diff_level g ha hc ac
  obtain ⟨dbc,ebc⟩ := diff_level g hb hc bc
  have eba := (diff_level g hb ha ab.symm).2
  have eca := (diff_level g hc ha ac.symm).2
  have ecb := (diff_level g hc hb bc.symm).2
  have hd := disjoint_union_right.mpr ⟨dab,dac⟩
  constructor
  · rw [card_union_of_disjoint hd, card_union_of_disjoint dbc, add_assoc]
  · rw [T_union hd, T_union dbc, M_union₃ dbc, M_union dbc, M_union₂ dbc,
        M_union₂ dbc, M_swap C B, eab,eac,ebc,eba,eca,ecb]
    ring

lemma cut (S : Finset E) (g : Dual K E) (v : K) :
    let A := level S g v
    let B := level S g (v+1)
    let C := level S g (v-1)
    S.card = A.card + B.card + C.card ∧ T S = T A + T B + T C + 6 * M B C A := by
  have h := three_levels g v (A := level S g v) (B := level S g (v+1)) (C := level S g (v-1))
    (fun _ => on_level) (fun _ => on_level) (fun _ => on_level)
  rwa [← decomp] at h

/-! ## Moments over the dual space

The three translates of the weight sum to zero. Thus translation of the dual space
by a functional taking the value one at a given nonzero vector proves orthogonality.
-/

/-- Twice the real part of the additive character on the three-element field. -/
def wt (i : K) : ℤ := if i = 0 then 2 else -1

/-- Pair moment, scaled by two. -/
def Q (S : Finset E) (g : Dual K E) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ S, wt (g (x-y))

/-- Triple moment, scaled by two. -/
def C (S : Finset E) (g : Dual K E) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, wt (g (x+y+z))

section DualCount
variable [Fintype E]

/-- The finite set of linear functionals, viewed as a subtype of all functions. -/
local instance dualFintype : Fintype (Dual K E) :=
  Fintype.ofInjective (fun g : Dual K E => (g : E → K)) (fun _ _ h => DFunLike.ext' h)

lemma orth (x : E) : (∑ g : Dual K E, wt (g x)) =
    (2 : ℤ) * Fintype.card E * (if x = 0 then 1 else 0) := by
  by_cases hx : x = 0
  · have e : Fintype.card (Dual K E) = Fintype.card E := by
      rw [Module.card_eq_pow_finrank (K := K), Subspace.dual_finrank_eq,
        Module.card_eq_pow_finrank (K := K) (V := E)]
    simp [hx,wt,e,mul_comm]
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hx
  have shift (a : Dual K E) :
      (∑ g : Dual K E, wt (g x + a x)) = ∑ g : Dual K E, wt (g x) :=
    Equiv.sum_comp (Equiv.addRight a) (fun g => wt (g x))
  have hp := shift f
  have hm := shift (-f)
  rw [hf] at hp
  simp only [LinearMap.neg_apply,hf,← sub_eq_add_neg] at hm
  have hh : ∀ i : K, wt i + wt (i+1) + wt (i-1) = 0 := by decide
  have e : (∑ g : Dual K E, (wt (g x) + wt (g x+1) + wt (g x-1))) = 0 :=
    sum_eq_zero fun _ _ => hh _
  rw [sum_add_distrib, sum_add_distrib, hp, hm] at e
  rw [ite_eq_right hx]; linarith

lemma moment_Q (S : Finset E) :
    (∑ g ∈ (univ.erase (0 : Dual K E)), Q S g) =
      2 * (S.card : ℤ) * (Fintype.card E - (S.card : ℤ)) := by
  rw [sum_erase_eq_sub (mem_univ _)]
  have h : (∑ g : Dual K E, Q S g) = ∑ x ∈ S, ∑ y ∈ S, ∑ g : Dual K E, wt (g (x-y)) := by
    unfold Q
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  rw [h]
  simp only [orth, sub_eq_zero, ← mul_sum, sum_ite_eq]
  simp [Q,wt]; ring

lemma moment_C (S : Finset E) :
    (∑ g ∈ (univ.erase (0 : Dual K E)), C S g) =
      2 * (Fintype.card E : ℤ) * T S - 2 * (S.card : ℤ)^3 := by
  rw [sum_erase_eq_sub (mem_univ _)]
  have h : (∑ g : Dual K E, C S g) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ g : Dual K E, wt (g (x+y+z)) := by
    unfold C
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  rw [h]
  simp only [orth, ← mul_sum, T, M]
  have he : C S 0 = 2 * (S.card : ℤ)^3 := by simp [C,wt]; ring
  rw [he]

end DualCount

lemma sum_levels (S : Finset E) (g : Dual K E) (v : K) (f : K → ℤ) :
    (∑ x ∈ S, f (g x - v)) =
      (level S g v).card * f 0 + (level S g (v+1)).card * f 1 +
      (level S g (v-1)).card * f (-1) := by
  have e (i : K) : (∑ x ∈ level S g i, f (g x-v)) = (level S g i).card * f (i-v) := by
    calc
      _ = ∑ _x ∈ level S g i, f (i-v) :=
        sum_congr rfl fun _ hx => by rw [on_level hx]
      _ = _ := by simp
  have dj {i j : K} (h : i ≠ j) : Disjoint (level S g i) (level S g j) :=
    disjoint_left.mpr fun _ hi hj => h ((on_level hi).symm.trans (on_level hj))
  obtain ⟨ab,ac,bc⟩ := k_diff v
  conv => lhs; arg 1; rw [decomp S g v]
  rw [sum_union (disjoint_union_right.mpr ⟨dj ab,dj ac⟩), sum_union (dj bc),
    e, e, e, sub_self, show v+1-v = 1 by abel, show v-1-v = -1 by abel, add_assoc]

lemma levels_Q (S : Finset E) (g : Dual K E) (v : K) :
    let a : ℤ := (level S g v).card
    let b : ℤ := (level S g (v+1)).card
    let c : ℤ := (level S g (v-1)).card
    Q S g = 2*(a^2+b^2+c^2-a*b-b*c-c*a) := by
  have h (x y : E) : g (x-y) = (g x - v) - (g y - v) := by rw [map_sub]; abel
  have inner (i : K) := sum_levels S g v (fun j => wt (i-j))
  simp only [Q, h, inner]
  rw [sum_levels S g v (fun i => (level S g v).card * wt (i-0) +
       (level S g (v+1)).card * wt (i-1) + (level S g (v-1)).card * wt (i- -1))]
  norm_num [wt, show (1 : K) ≠ -1 by decide, show (-1 : K) ≠ 1 by decide,
    sub_eq_zero, show (2:K) ≠ 0 by decide]
  ring

lemma levels_C (S : Finset E) (g : Dual K E) (v : K) :
    let a : ℤ := (level S g v).card
    let b : ℤ := (level S g (v+1)).card
    let c : ℤ := (level S g (v-1)).card
    C S g = 3*(a^3+b^3+c^3+6*a*b*c) - (a+b+c)^3 := by
  have h (x y z : E) : g (x+y+z) = (g x - v) + (g y - v) + (g z - v) := by
    rw [map_add,map_add]
    calc
      _ = g x + g y + g z - (v+v+v) := by rw [triple, sub_zero]
      _ = _ := by abel
  let a : ℤ := (level S g v).card
  let b : ℤ := (level S g (v+1)).card
  let c : ℤ := (level S g (v-1)).card
  let P := fun i : K => a * wt (i+0) + b * wt (i+1) + c * wt (i+ -1)
  let R := fun i : K => a * P (i+0) + b * P (i+1) + c * P (i+ -1)
  have inner (i : K) : (∑ z ∈ S, wt (i + (g z-v))) = P i :=
    sum_levels S g v (fun j => wt (i+j))
  have mid (i : K) : (∑ y ∈ S, P (i + (g y-v))) = R i :=
    sum_levels S g v (fun j => P (i+j))
  simp only [C, h, inner, mid, sum_levels S g v R]
  simp only [R,P,add_zero,zero_add,add_neg_cancel,neg_add_cancel,
    show (1:K)+1 = -1 by decide, show (-1:K)+ -1 = 1 by decide,
    show wt 0 = 2 by decide, show wt 1 = -1 by decide, show wt (-1) = -1 by decide,
    a,b,c]
  ring

lemma pointwise (S : Finset E) (g : Dual K E) (m : ℕ)
    (h : ∀ i, (level S g i).card ≤ m) :
    2 * C S g ≤ (3*(m:ℤ) - S.card) * Q S g := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun i => (level S g i).card) univ_nonempty
  have hn := (cut S g v).1
  rw [levels_Q S g v, levels_C S g v, hn]
  push_cast
  generalize ha : ((level S g v).card : ℤ) = a
  generalize hb : ((level S g (v+1)).card : ℤ) = b
  generalize hc : ((level S g (v-1)).card : ℤ) = c
  have h₁ := hv (v+1) (mem_univ _)
  have h₂ := hv (v-1) (mem_univ _)
  have h₃ := h v
  have am : 0 ≤ (m:ℤ)-a := by omega
  have hp : 0 ≤ 2*a-b-c := by omega
  have hq : 0 ≤ a^2+b^2+c^2-a*b-b*c-c*a := by
    linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  linarith only [mul_nonneg am hq, mul_nonneg hp (sq_nonneg (b-c))]

attribute [local instance] dualFintype

lemma moment [Fintype E] (S : Finset E) (m : ℕ)
    (h : ∀ g : Dual K E, g ≠ 0 → ∀ i, (level S g i).card ≤ m) :
    3 * (S.card : ℤ) * (Fintype.card E - (S.card : ℤ)) * (S.card - (m:ℤ)) ≤
    2 * (Fintype.card E : ℤ) * ((S.card : ℤ)^2 - T S) := by
  have hs := sum_le_sum (s := univ.erase (0 : Dual K E))
    (fun g hg => pointwise S g m (h g (mem_erase.mp hg).1))
  rw [← mul_sum, ← mul_sum, moment_Q, moment_C] at hs
  linarith only [hs]

/-! ## Two levels next to a full level -/

/-- Contribution of two optimal smaller levels when the third level is full. -/
def energy (j b c : ℕ) : ℤ := F j b + F j c + 6 * (b:ℤ) * c

/-- Feasible sizes of the first of two levels sharing u cards. -/
def feasible (j u : ℕ) : Finset ℕ :=
  (range (u+1)).filter (fun b => b ≤ 3^j ∧ u-b ≤ 3^j)

/-- Best contribution of the two remaining levels after filling one level. -/
def G (j u : ℕ) : ℤ :=
  ((feasible j u).sup (fun b => (energy j b (u-b)).toNat) : ℕ)

lemma energy_nn (j b c : ℕ) : 0 ≤ energy j b c := by
  unfold energy
  have hb := F_min j b
  have hc := F_min j c
  have : 0 ≤ 6 * (b:ℤ) * c := by positivity
  omega

lemma le_G {j b c u : ℕ} (hb : b ≤ 3^j) (hc : c ≤ 3^j) (h : b+c = u) :
    energy j b c ≤ G j u := by
  have hm : b ∈ feasible j u := mem_filter.mpr ⟨mem_range.mpr (by omega),hb,by omega⟩
  have le := le_sup (s := feasible j u) (f := fun i => (energy j i (u-i)).toNat) hm
  have e : u-b=c := by omega
  unfold G
  rw [e] at le
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.mpr le)

lemma G_spec {j u : ℕ} (hu : u ≤ 2*3^j) :
    ∃ b c : ℕ, b ≤ 3^j ∧ c ≤ b ∧ b+c = u ∧ G j u = energy j b c := by
  have hm : u/2 ∈ feasible j u :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩
  obtain ⟨b,hb,e⟩ := exists_mem_eq_sup (feasible j u) ⟨_,hm⟩
    (fun b => (energy j b (u-b)).toNat)
  have h := mem_filter.mp hb
  have h' := mem_range.mp h.1
  have he : G j u = energy j b (u-b) := by
    rw [G,e,Int.toNat_of_nonneg (energy_nn _ _ _)]
  rcases le_total (u-b) b with l|l
  · exact ⟨b,u-b,h.2.1,l,by omega,he⟩
  · exact ⟨u-b,b,h.2.2,l,by omega,by rw [he,energy,energy]; ring⟩

lemma G_upper {j u : ℕ} (hu : u ≤ 2*3^j) : G j u ≤ 2*(u:ℤ)^2 := by
  obtain ⟨b,c,hb,hc,rfl,e⟩ := G_spec hu
  rw [e,energy,Nat.cast_add]
  linarith only [F_le hb,F_le (hc.trans hb),sq_nonneg ((b:ℤ)-c)]

lemma G_min {j u : ℕ} (hu : u ≤ 2*3^j) : (u:ℤ) ≤ G j u := by
  obtain ⟨b,c,_,_,rfl,e⟩ := G_spec hu
  rw [e,energy,Nat.cast_add]
  linarith only [F_min j b,F_min j c,show 0 ≤ 6*(b:ℤ)*c by positivity]

lemma G_lower {j u : ℕ} (hu : u ≤ 2*3^j) (h : 2 ≤ u) : 3*(u:ℤ)^2 ≤ 2*G j u := by
  let b := u/2
  let c := u-b
  have bc : b+c = u := by unfold b c; omega
  have hb : b ≤ 3^j := by unfold b; omega
  have hc : c ≤ 3^j := by unfold c b; omega
  have e := le_G hb hc bc
  unfold energy at e
  have br : (b:ℤ)+c = u := by omega
  have hr : (c:ℤ) = b ∨ (c:ℤ) = b+1 := by unfold c b; omega
  rw [← br]
  have h' : 2 ≤ (b:ℤ)+c := by omega
  have sq : ((b:ℤ)-c)^2 ≤ 1 := by
    rcases hr with hr|hr <;> rw [hr] <;> nlinarith
  linarith only [e, F_min j b,F_min j c,sq,h']

/-- Copy of a level at height i in the product with the scalar field. -/
def liftLevel (A : Finset (Board j)) (i : K) : Finset (Board j × K) :=
  A.image fun x => (x,i)

lemma lift_props (A : Finset (Board j)) (i : K) :
    (liftLevel A i).card = A.card ∧ T (liftLevel A i) = T A ∧
    ∀ x ∈ liftLevel A i, x.2 = i := by
  let g := LinearMap.inl K (Board j) K
  have hg : Function.Injective g := fun _ _ e => congrArg Prod.fst e
  have eq : (fun x => g x + (0,i)) = (fun x => (x,i)) := by
    funext x
    change (x + (0 : Board j), (0:K)+i) = _
    simp
  have t := T_image A g hg (0,i)
  rw [eq] at t
  refine ⟨card_image_of_injective A (fun _ _ e => congrArg Prod.fst e), t, ?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rfl

lemma F_construct {j u : ℕ} (hu : u ≤ 2*3^j) :
    (↑(3^j : ℕ):ℤ)^2 + G j u ≤ F (j+1) (3^j+u) := by
  obtain ⟨b,c,hb,hcb,hbc,e⟩ := G_spec hu
  obtain ⟨B,hB,tB⟩ := attain j hb
  obtain ⟨D,hD,tD⟩ := attain j (hcb.trans hb)
  let A : Finset (Board j) := univ
  have hA : A.card = 3^j := by simp [A]
  have tA : T A = (A.card : ℤ)^2 := by rw [T,sq,M_full]; simp [A]
  obtain ⟨ca,ta,ha⟩ := lift_props A 0
  obtain ⟨cb,tb,hb'⟩ := lift_props B (0+1)
  obtain ⟨cd,td,hd'⟩ := lift_props D (0-1)
  let V := liftLevel A 0 ∪ (liftLevel B (0+1) ∪ liftLevel D (0-1))
  have hv := three_levels (LinearMap.snd K (Board j) K) 0 ha hb' hd'
  have hm : M (liftLevel B (0+1)) (liftLevel D (0-1)) (liftLevel A 0) =
      ((liftLevel B (0+1)).card : ℤ) * (liftLevel D (0-1)).card := by
    rw [M_full]
    intro x hx y hy
    refine mem_image.mpr ⟨(-(x+y)).1,mem_univ _,?_⟩
    refine Prod.ext rfl ?_
    simp [hb' x hx,hd' y hy]
  have bound := transport (j := j+1) (by rw [finrank_prod,dim_board,finrank_self]) V
  unfold V at bound
  rw [hv.1,hv.2,hm,ta,tb,td,tA,tB,tD,ca,cb,cd,hA,hB,hD,add_assoc (3^j : ℕ),hbc] at bound
  rw [e,energy]
  linarith only [bound]

lemma F_erase {j b : ℕ} (hb : b ≤ 3^j) (hp : 0 < b) :
    F j b ≤ F j (b-1) + 3 * (b:ℤ) - 2 := by
  obtain ⟨A,hA,e⟩ := attain j hb
  obtain ⟨x,hx⟩ := card_pos.mp (hA.symm ▸ hp : 0 < A.card)
  have t := T_erase hx
  have l := le_F (A.erase x) ((card_erase_of_mem hx).trans (by rw [hA]))
  rw [hA,e] at t
  linarith only [l,t]

lemma F_compl {j a δ : ℕ} (h : a+δ = 3^j) :
    F j a ≤ (↑(3^j : ℕ):ℤ)^2 - 3 * (↑(3^j : ℕ):ℤ) * δ + 3 * (δ:ℤ)^2 := by
  obtain ⟨A,hA,e⟩ := attain j (show a ≤ 3^j by omega)
  have t := complement A
  have hc : Aᶜ.card = δ := by rw [card_compl,hA,card_board]; omega
  rw [card_board,hc,e] at t
  linarith only [t,show 0 ≤ T Aᶜ from M_nonneg _ _ _]

lemma G_step {j v : ℕ} (h : v+1 ≤ 2*3^j) :
    2 * (G j (v+1) - G j v) ≤ 9 * ((v:ℤ)+1) - 4 := by
  obtain ⟨b,c,hb,hc,e,eq⟩ := G_spec h
  have le := le_G (j := j) (b := b-1) (c := c) (u := v) (by omega) (by omega) (by omega)
  have t := F_erase hb (by omega)
  rw [eq,energy]
  unfold energy at le
  have h1 : ((b-1:ℕ):ℤ) = b - 1 := by omega
  rw [h1] at le
  linarith only [t,le,show (c:ℤ) ≤ b by omega, show (b:ℤ)+c=v+1 by omega]

lemma G_delta {j u δ : ℕ} (h : u+δ ≤ 2*3^j) :
    2 * (G j (u+δ) - G j u) ≤ 9 * (u:ℤ) * δ + 5 * (δ:ℤ)^2 := by
  have aux : 4 * (G j (u+δ) - G j u) ≤
      18 * (u:ℤ) * δ + 9 * (δ:ℤ)^2 + δ := by
    induction δ with
    | zero => simp
    | succ δ ih =>
      rw [← Nat.add_assoc] at h ⊢
      have st := G_step h
      rw [Nat.cast_add] at st
      rw [Nat.cast_succ]
      linarith only [st,ih (by omega)]
  nlinarith only [aux, show (δ:ℤ) ≤ (δ:ℤ)^2 by
    rcases Nat.eq_zero_or_pos δ with hd|hd
    · simp [hd]
    · nlinarith [show (1:ℤ) ≤ δ by omega]]

lemma G_join {j v w : ℕ} (hw : 0 < w) (ho : w ≤ v) (h : v+2*w ≤ 2*3^j) :
    G j v + G j w < G j (v+w) := by
  obtain ⟨b,c,hb,hc,eq,e⟩ := G_spec (j := j) (u := v) (by omega)
  have hcw : c+w ≤ 3^j := by omega
  have low := le_G hb hcw (show b+(c+w) = v+w by omega)
  have up := G_upper (j := j) (u := w) (by omega)
  have mono := F_mono (show c ≤ c+w by omega) hcw
  rw [e,energy]
  rw [energy,Nat.cast_add] at low
  have hpos := mul_pos (show (0:ℤ) < 6*b - 2*w by omega) (show (0:ℤ)<w by omega)
  linarith only [low,up,mono,hpos]

lemma G_strict {j s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h₁ : 3*s ≤ 3^j) (h₂ : 4*t ≤ 3*3^j) :
    G j s + G j t < G j (s+t) := by
  rcases le_total t s with h|h
  · exact G_join ht h (by omega)
  · rw [add_comm, Nat.add_comm]; exact G_join hs h (by omega)

lemma fill {j u a b c : ℕ} (hu : u ≤ 2*3^j)
    (ha : a < 3^j) (hb : b ≤ 3^j) (hc : c ≤ 3^j)
    (hn : a+b+c = 3^j+u) (hneg : 9*u+11*(3^j-a) < 6*3^j) :
    F j a + energy j b c < F (j+1) (3^j+u) := by
  let δ := 3^j-a
  have hδ : a+δ = 3^j := by unfold δ; omega
  have hpos : (0:ℤ) < δ := by omega
  have hbr : 0 < 6*(↑(3^j : ℕ):ℤ) - 9*u - 11*δ := by unfold δ; omega
  have h₁ := F_compl hδ
  have h₂ := le_G hb hc (show b+c = u+δ by omega)
  have h₃ := G_delta (j := j) (u := u) (δ := δ) (by omega)
  linarith only [h₁,h₂,h₃,F_construct hu,mul_pos hpos hbr]

/-! ## Size of a largest level -/

lemma best_cut {d : ℕ} (hd : 0 < d) (S : Finset (Board d)) :
    ∃ (g : Dual K (Board d)) (v : K), g ≠ 0 ∧
      (∀ i, (level S g i).card ≤ (level S g v).card) ∧
      3 * (S.card : ℤ) * (↑(3^d : ℕ) - (S.card : ℤ)) *
          (S.card - ((level S g v).card : ℤ)) ≤
        2 * (↑(3^d : ℕ):ℤ) * ((S.card : ℤ)^2 - T S) := by
  have hr : 0 < finrank K (Dual K (Board d)) := by
    rw [Subspace.dual_finrank_eq,dim_board]; exact hd
  let _ : Nontrivial (Dual K (Board d)) := (finrank_pos_iff (R := K)).mp hr
  obtain ⟨f,hf⟩ := exists_ne (0 : Dual K (Board d))
  let U := (univ.erase (0 : Dual K (Board d))) ×ˢ (univ : Finset K)
  have hu (φ : Dual K (Board d)) (h : φ ≠ 0) (v : K) : (φ,v) ∈ U := by simp [U,h]
  obtain ⟨⟨g,v⟩,hm,hmax⟩ := exists_max_image U
    (fun p => (level S p.1 p.2).card) ⟨_,hu f hf 0⟩
  have hg := (mem_erase.mp (mem_product.mp hm).1).1
  refine ⟨g,v,hg,fun i => hmax _ (hu g hg i), ?_⟩
  simpa only [card_board] using moment S (level S g v).card
    (fun φ h i => hmax _ (hu φ h i))

lemma level_bounds {j : ℕ} (S : Finset (Board (j+1))) (g : Dual K (Board (j+1)))
    (hg : g ≠ 0) (i : K) :
    (level S g i).card ≤ 3^j ∧ T (level S g i) ≤ F j (level S g i).card := by
  have h := dim_level (dim_board (j+1)) g hg i (level S g i) (fun _ => on_level)
  exact ⟨(capacity _).trans (Nat.pow_le_pow_right (by decide) h),within h⟩

lemma target_moment {j : ℕ} (A : Finset (Board (j+1))) :
    (A.card:ℤ) * (3*(↑(3^j : ℕ):ℤ)-A.card) * (A.card-(↑(3^j : ℕ):ℤ)) ≤
    2 * (↑(3^j : ℕ):ℤ) * ((A.card:ℤ)^2-T A) := by
  have t := moment A (3^j) (fun g hg i => (level_bounds A g hg i).1)
  rw [card_board,pow_succ,Nat.cast_mul] at t
  norm_num only [Nat.cast_ofNat] at t
  linarith only [t]

-- The moment deficit, with the actual volume replaced by a lower bound.
lemma deficit {V H n t X : ℤ} (hV : H ≤ V) (hp : 0 < V) (hh : 0 ≤ H)
    (ht : 0 ≤ t)
    (h : 3*n*(V-n)*t ≤ 2*V*X) : 3*n*(H-n)*t ≤ 2*H*X := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h hh,
    mul_nonneg (mul_nonneg (sq_nonneg n) ht) (sub_nonneg.mpr hV)]

lemma small_arith {h u t : ℤ} (hp : 0 < h) (hu : 0 ≤ u) (ht : u < t)
    (hs : 3*u ≤ h)
    (h1 : (h+u)*(2*h-u)*t ≤ 2*h*((h+u)^2 - (h^2+u)))
    (h2 : 2 ≤ u → (h+u)*(2*h-u)*t ≤ h*u*(4*h-u)) :
    9*u + 11*(t-u) < 6*h := by
  rcases le_or_gt 2 u with he|he
  · have hq : 0 ≤ h-3*u := by omega
    have hq' : 0 < (h+u)*(2*h-u) :=
      mul_pos (by omega) (by omega)
    have hδ : 4*(t-u) ≤ h := by
      apply le_of_mul_le_mul_left _ hq'
      linarith only [h2 he, show 0 ≤ (h-3*u)^3 by positivity,
        mul_nonneg (sq_nonneg (h-3*u)) hu, mul_nonneg hq (sq_nonneg u),
        show 0 ≤ u^3 by positivity]
    omega
  · have hc : u = 0 ∨ u = 1 := by omega
    rcases hc with rfl|rfl
    · exfalso
      linarith only [h1, mul_pos (mul_pos hp hp) (show 0 < t by omega)]
    · exfalso
      have hq := mul_nonneg
        (mul_nonneg (show 0 ≤ h+1 by omega) (show 0 ≤ 2*h-1 by omega))
        (show 0 ≤ t-2 by omega)
      linarith only [h1,hq,hs]

-- In the larger ambient space, multiply the desired strict bound by
-- (h+u)(8h-u). After using the moment estimate, the remaining polynomial
-- is 11h³ + 37h(h-u)² + (2h-u)u².
lemma large_arith {h u t : ℤ} (hp : 0 < h) (hu : 0 < u) (ht : 0 < t)
    (hs : u ≤ 2*h)
    (h1 : (h+u)*(8*h-u)*t ≤ 6*h*((h+u)^2 - (h^2+u)))
    (h2 : 2 ≤ u → (h+u)*(8*h-u)*t ≤ 3*h*u*(4*h-u)) :
    4*t ≤ 3*h ∧ (u < t → 9*u + 11*(t-u) < 6*h) := by
  have pos : 0 < (h+u)*(8*h-u) := mul_pos (by omega) (by omega)
  rcases le_or_gt 2 u with he|he
  · have h₂ := h2 he
    constructor
    · apply le_of_mul_le_mul_left _ pos
      linarith only [h₂, mul_nonneg hp.le (sq_nonneg (2*u-3*h)),
        show 0 ≤ h^3 by positivity]
    · intro _
      apply lt_of_mul_lt_mul_left _ pos.le
      linarith only [h₂, mul_nonneg hp.le (sq_nonneg (h-u)),
        mul_nonneg (show 0 ≤ 2*h-u by omega) (sq_nonneg u),
        show 0 < h^3 by positivity]
  · have e : u = 1 := by omega
    subst u
    have hq : t ≤ 1 := by
      by_contra! ht'
      linarith only [h1, mul_nonneg pos.le (show 0 ≤ t-2 by omega), hp,sq_nonneg h]
    have hh : 1 < h := by
      by_contra! he
      have eq : h = 1 := by omega
      subst h; linarith only [h1,ht]
    omega

lemma localization {d j u a t : ℕ} (S : Finset (Board d)) (hu : u ≤ 2*3^j)
    (hn : S.card = 3^j+u) (ha : S.card = a+t)
    (hopt : F (j+1) (3^j+u) ≤ T S)
    (hm : 3 * (S.card : ℤ) * (↑(3^d : ℕ) - (S.card : ℤ)) * (S.card - (a:ℤ)) ≤
        2 * (↑(3^d : ℕ):ℤ) * ((S.card : ℤ)^2 - T S)) :
    (d = j+1 → 3*u ≤ 3^j → a < 3^j → 9*u + 11*(3^j-a) < 6*3^j) ∧
    (j+1 < d → 0 < u → 0 < t →
      4*t ≤ 3*3^j ∧ (a < 3^j → 9*u + 11*(3^j-a) < 6*3^j)) := by
  let h : ℤ := ↑(3^j : ℕ)
  let V : ℤ := ↑(3^d : ℕ)
  have hp : 0 < h := by unfold h; positivity
  have vp : 0 < V := by unfold V; positivity
  have he : (S.card:ℤ) - a = t := by omega
  rw [he,hn,Nat.cast_add] at hm
  have opt : h^2 + G j u ≤ T S := (F_construct hu).trans hopt
  have low := G_min hu
  have high := G_lower hu
  have h₁ : h^2 + u ≤ T S := by omega
  have h₂ (e : 2 ≤ (u:ℤ)) : 2*h^2 + 3*(u:ℤ)^2 ≤ 2*T S :=
    by linarith only [opt,high (by omega)]
  constructor
  · intro hd hs hh
    have hv : V = 3*h := by
      unfold V h; rw [hd,pow_succ,Nat.cast_mul]; ring
    have hh' : (u:ℤ) < t := by omega
    have r := deficit hv.ge vp (by positivity) (Nat.cast_nonneg t) hm
    have l := small_arith (h := h) hp (Nat.cast_nonneg u) hh' (by unfold h; omega)
      (by linarith only [r,mul_le_mul_of_nonneg_left h₁ hp.le])
      (fun e => by linarith only [r,mul_le_mul_of_nonneg_left (h₂ e) hp.le])
    omega
  · intro hd hu' ht
    have hv : 9*h ≤ V := by
      have e : 3^(j+2) ≤ (3:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
      rw [pow_succ, pow_succ] at e
      unfold h V; omega
    have r := deficit hv vp (by positivity) (Nat.cast_nonneg t) hm
    have l := large_arith (h := h) (u := u) (t := t) hp (by omega) (by omega)
      (by unfold h; omega)
      (by linarith only [r,mul_le_mul_of_nonneg_left h₁ hp.le])
      (fun e => by linarith only [r,mul_le_mul_of_nonneg_left (h₂ e) hp.le])
    unfold h at l
    omega

omit [Module K E] in
lemma split_bound {A B D S : Finset E} {j : ℕ}
    (h : T S = T A + T B + T D + 6 * M B D A)
    (hB : T B ≤ F j B.card) (hD : T D ≤ F j D.card) :
    T S ≤ T A + energy j B.card D.card := by
  unfold energy
  linarith only [h,hB,hD,M_le B D A]

lemma F_small {j u : ℕ} (h : 3*u ≤ 3^j) :
    F (j+1) (3^j+u) = (↑(3^j : ℕ):ℤ)^2 + G j u := by
  have hu : u ≤ 2*3^j := by omega
  refine le_antisymm ?_ (F_construct hu)
  obtain ⟨S,hn,e⟩ := attain (j+1) (show 3^j+u ≤ 3^(j+1) by rw [pow_succ]; omega)
  obtain ⟨g,v,hg,_,hm⟩ := best_cut (by omega) S
  let A := level S g v
  let B := level S g (v+1)
  let D := level S g (v-1)
  obtain ⟨hc,ht⟩ := cut S g v
  change S.card = A.card+B.card+D.card at hc
  obtain ⟨ha,hA⟩ := level_bounds S g hg v
  obtain ⟨hb,hB⟩ := level_bounds S g hg (v+1)
  obtain ⟨hd,hD⟩ := level_bounds S g hg (v-1)
  have le : T S ≤ T A + energy j B.card D.card := split_bound ht hB hD
  change A.card ≤ 3^j at ha
  rcases ha.eq_or_lt with ha|ha
  · have lg := le_G hb hd (show B.card+D.card = u by omega)
    have l := T_le A
    rw [ha] at l
    exact e.ge.trans (le.trans (add_le_add l lg))
  · have lt := (localization S hu hn (show S.card = A.card+(B.card+D.card) by omega)
      e.ge hm).1 rfl h ha
    have hf := fill hu ha hb hd (hc.symm.trans hn) lt
    exact False.elim ((not_lt_of_ge (e.ge.trans (le.trans (add_le_add_left hA _)))) hf)

/-! ## Growth by adding an outside point -/

omit [Module K E] in
lemma outside_average [Fintype E] [DecidableEq E] {A : Finset E}
    (h : A.card < Fintype.card E) :
    ∃ x ∉ A, (A.card:ℤ)^2 - T A ≤ (Fintype.card E - (A.card:ℤ)) * M A A {x} := by
  have hn : Aᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
  obtain ⟨x,hx,hmax⟩ := exists_max_image Aᶜ (fun y => M A A {y}) hn
  refine ⟨x,mem_compl.mp hx,?_⟩
  have eq : (A.card:ℤ)^2 - T A = M A A Aᶜ := by
    have hh : M A A univ = (A.card:ℤ)^2 := by rw [sq,M_full]; simp
    rw [← union_compl A, M_union₃ disjoint_compl_right] at hh
    unfold T; linarith only [hh]
  have s : M A A Aᶜ = ∑ y ∈ Aᶜ, M A A {y} := by
    have e (B : Finset E) : M A A B = M B A A := by rw [M_swap',M_swap]
    simp only [e]
    simp only [M, sum_singleton]
  rw [eq,s]
  calc
    _ ≤ ∑ _y ∈ Aᶜ, M A A {x} := sum_le_sum hmax
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub h.le]

lemma F_gain {j x : ℕ} (hx : x < 3^(j+1)) :
    2 * (↑(3^j : ℕ):ℤ) * (F (j+1) (x+1) - F (j+1) x - 1) ≥
      3 * (x:ℤ) * (x-(↑(3^j : ℕ):ℤ)) := by
  obtain ⟨A,ha,e⟩ := attain (j+1) hx.le
  obtain ⟨y,hy,hm⟩ := outside_average (A := A) (by rw [ha,card_board]; exact hx)
  have hl := le_F (insert y A) (show (insert y A).card = x+1 by rw [card_insert_of_notMem hy,ha])
  rw [T_insert hy,e] at hl
  have h := target_moment A
  rw [ha,e] at h
  rw [ha,card_board,pow_succ (3:ℕ) j,Nat.cast_mul,Nat.cast_ofNat,e] at hm
  have hp : 0 < 3*(↑(3^j : ℕ):ℤ) - x := by rw [pow_succ] at hx; omega
  have hq : 0 ≤ (↑(3^j : ℕ):ℤ) := by positivity
  have ha' : (x:ℤ)*(x-(↑(3^j : ℕ):ℤ)) ≤ 2 * (↑(3^j : ℕ):ℤ) * M A A {y} := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,mul_le_mul_of_nonneg_left hm hq]
  linarith only [ha',mul_le_mul_of_nonneg_left hl hq]

lemma gain_algebra {h a i X : ℤ} (hp : 0 < h) (ha : 4*h ≤ 3*a)
    (hi : 0 ≤ i) (he : 3*(a+i)*(a+i-h) ≤ 2*h*(X-1)) :
    6 + 4*h + 15*i ≤ 6*X := by
  apply le_of_mul_le_mul_left _ hp
  have l : 0 ≤ (3*a-4*h)*(3*a+h+6*i) := mul_nonneg (by omega) (by omega)
  linarith only [he,l,sq_nonneg i]

lemma growth {j a t : ℕ} (ha : 4*3^j ≤ 3*a) (ht : 0 < t)
    (ht' : 4*t ≤ 3*3^j) (hn : a+t ≤ 3^(j+1)) :
    F (j+1) a + 2 * (t:ℤ)^2 < F (j+1) (a+t) := by
  have hp : 0 < (↑(3^j : ℕ):ℤ) := by positivity
  have aux (i : ℕ) (hi : i ≤ t) :
      (i:ℤ)*(8*(↑(3^j : ℕ):ℤ) + 15*i - 3) ≤ 12*(F (j+1) (a+i) - F (j+1) a) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le := F_gain (j := j) (x := a+i) (by omega)
      rw [Nat.cast_add] at le
      have g := gain_algebra (a := a) hp (by omega) (Nat.cast_nonneg i) le
      rw [← Nat.add_assoc,Nat.cast_succ]
      linarith only [g,ih (by omega)]
  have hl : 0 < 8*(↑(3^j : ℕ):ℤ) - 9*t - 3 := by
    by_cases hh : 3^j ≤ 2
    · have : t = 1 := by omega
      omega
    · omega
  linarith only [aux t le_rfl,mul_pos (show (0:ℤ) < t by omega) hl]

/-! ## Equality in the mixed count

One point outside A supplies one additional direction. When both other levels
are nonempty, completion in A puts each of their points in the enlarged span.
In `full_case`, induction on the size of A bounds the dimension of A itself.
-/

lemma dim_extra [Fintype E] {A S : Finset E} {q : E} (hq : q ∈ S) (p : E)
    (h : ∀ x ∈ S, x - q ∈ vectorSpan K (A : Set E) ⊔
      Submodule.span K ({p-q} : Set E)) : dim S ≤ dim A + 1 := by
  let U := vectorSpan K (A : Set E)
  let V := Submodule.span K ({p-q} : Set E)
  have hv : finrank K V ≤ 1 := by
    simpa [V] using (finrank_span_le_card (R := K) ({p-q} : Set E))
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hh : dim S ≤ finrank K (U ⊔ V : Submodule K E) := dim_le hq h
  change dim S ≤ finrank K U + 1
  omega

lemma closure_pair (U : Submodule K E) {q x y : E}
    (hx : x-q ∈ U) (hz : -(x+y)-q ∈ U) : y-q ∈ U := by
  have he : y-q = -((x-q)+(-(x+y)-q)) := by
    calc
      y-q = y-q+(q+q+q) := by rw [triple,add_zero]
      _ = _ := by abel
  rw [he]; exact U.neg_mem (U.add_mem hx hz)

lemma dim_completed [Fintype E] [DecidableEq E] {A B D S : Finset E}
    (hs : S = A ∪ (B ∪ D)) (ha : A.Nonempty)
    (hsmall : B.card + D.card = 1 ∨ (B.Nonempty ∧ D.Nonempty))
    (hfull : ∀ x ∈ B, ∀ y ∈ D, -(x+y) ∈ A) :
    dim S ≤ dim A + 1 := by
  obtain ⟨q,hq⟩ := ha
  have hqs : q ∈ S := hs.symm ▸ mem_union_left _ hq
  let U (p : E) := vectorSpan K (A : Set E) ⊔ Submodule.span K ({p-q} : Set E)
  have mem (p x : E) (hx : x ∈ A) : x-q ∈ U p :=
    Submodule.mem_sup_left (vsub_mem_vectorSpan K (s := (A : Set E)) hx hq)
  have seed (p : E) : p-q ∈ U p :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  rcases hsmall with h|⟨⟨p,hp⟩,⟨r,hr⟩⟩
  · have one : ∃ p, ∀ x ∈ B ∪ D, x = p := by
      by_cases hb : B.card = 0
      · obtain ⟨p,hp⟩ := card_eq_one.mp (show D.card = 1 by omega)
        exact ⟨p,by simp [hp,card_eq_zero.mp hb]⟩
      · obtain ⟨p,hp⟩ := card_eq_one.mp (show B.card = 1 by omega)
        exact ⟨p,by simp [hp,card_eq_zero.mp (show D.card = 0 by omega)]⟩
    obtain ⟨p,hp⟩ := one
    apply dim_extra (A := A) hqs p
    intro x hx
    rw [hs] at hx
    rcases mem_union.mp hx with hx|hx
    · exact mem p x hx
    · rw [hp x hx]; exact seed p
  · have right (x : E) (hx : x ∈ D) : x-q ∈ U p :=
      closure_pair (U p) (seed p) (mem p _ (hfull p hp x hx))
    apply dim_extra (A := A) hqs p
    intro x hx
    rw [hs,mem_union,mem_union] at hx
    rcases hx with hx|hx|hx
    · exact mem p x hx
    · apply closure_pair (U p) (right r hr)
      rw [add_comm r x]
      exact mem p _ (hfull x hx r hr)
    · exact right x hx

lemma full_case [Fintype E] [DecidableEq E] {j t : ℕ} {A B D S : Finset E}
    (hs : S = A ∪ (B ∪ D)) (h : T S = T A + T B + T D + 6 * M B D A)
    (ha : A.card = 3^j) (hbc : B.card+D.card = t) (ht : 0 < t) (ht' : t ≤ 2*3^j)
    (hopt : F (j+1) (3^j+t) ≤ T S)
    (hB : T B ≤ F j B.card) (hD : T D ≤ F j D.card)
    (hbc' : t ≤ 3^j)
    (ih : F j A.card ≤ T A → dim A ≤ j) :
    dim S ≤ j+1 := by
  have e := (F_construct ht').trans hopt
  have lt := T_le A
  rw [ha] at lt
  have lg := le_G (j := j) (b := B.card) (c := D.card) (by omega) (by omega) hbc
  unfold energy at lg
  have lm := M_le B D A
  have ha' : (↑(3^j : ℕ):ℤ)^2 ≤ T A := by linarith only [e,h,hB,hD,lg,lm]
  have hr := ih (by rw [ha]; exact (F_le le_rfl).trans ha')
  have eq : M B D A = (B.card : ℤ)*D.card := by linarith only [lt,lm,lg,h,hB,hD,e]
  have hn : B.card+D.card = 1 ∨ (B.Nonempty ∧ D.Nonempty) := by
    by_cases h1 : t = 1
    · exact Or.inl (hbc.trans h1)
    right
    by_contra! h0
    have hz : (B.card:ℤ)*D.card = 0 := by
      by_cases hb : B.Nonempty
      · have hd := h0 hb
        simp [hd]
      · simp [not_nonempty_iff_eq_empty.mp hb]
    have hg := G_lower ht' (by omega)
    have he : (t:ℤ)^2 = ((B.card:ℤ)+D.card)^2 := by
      rw [← Nat.cast_add,hbc]
    linarith only [hg,lt,he,T_le B,T_le D,h,e,eq,hz,show 0 < (t:ℤ)^2 by positivity]
  exact (dim_completed hs (card_pos.mp (by rw [ha]; positivity)) hn
    (M_full.mp eq)).trans (Nat.add_le_add_right hr 1)

/-! ## Strong induction in all ambient dimensions -/

/-- The simultaneous induction assertion at a size n, including the equality case. -/
def OptimalBound (n : ℕ) : Prop :=
  ∀ (d : ℕ) (S : Finset (Board d)), S.card = n → ∀ j : ℕ, n ≤ 3^j →
    T S ≤ F j n ∧ (F j n ≤ T S → dim S ≤ j)

omit [Module K E] in
lemma outside_bound {A B D S : Finset E}
    (h : T S = T A + T B + T D + 6 * M B D A) :
    T S ≤ T A + 2 * ((↑(B.card + D.card : ℕ):ℤ))^2 := by
  rw [Nat.cast_add]
  linarith only [h,M_le B D A,T_le B,T_le D,sq_nonneg ((B.card:ℤ)-D.card)]

lemma reduce {d j u : ℕ} {S : Finset (Board d)}
    (hd : j+1 < d) (hs : d ≤ dim S) (hu : 0 < u) (hu' : u ≤ 2*3^j)
    (hn : S.card = 3^j+u) (hopt : F (j+1) (3^j+u) ≤ T S)
    (ih : ∀ m < S.card, OptimalBound m) : False := by
  obtain ⟨g,v,hg,hmax,hm⟩ := best_cut (by omega) S
  let A := level S g v
  let B := level S g (v+1)
  let D := level S g (v-1)
  let t := B.card + D.card
  have split : S = A ∪ (B ∪ D) := decomp S g v
  have hc : S.card = A.card + t := ((cut S g v).1).trans (Nat.add_assoc _ _ _)
  have he : T S = T A + T B + T D + 6 * M B D A := (cut S g v).2
  have ha : A.card < S.card := by
    by_contra! h
    have eq : A = S := eq_of_subset_of_card_le (filter_subset _ _) h
    have e := dim_level (j := d-1) (by rw [dim_board]; omega) g hg v A (fun _ => on_level)
    rw [eq] at e
    omega
  have ht : 0 < t := by omega
  have hb : B.card ≤ A.card := hmax _
  have hd' : D.card ≤ A.card := hmax _
  have loc := localization S hu' hn hc hopt hm
  obtain ⟨hsize,hneg⟩ := loc.2 hd hu ht
  have hbt : B.card ≤ 3^j := by unfold t at hsize; omega
  have hdt : D.card ≤ 3^j := by unfold t at hsize; omega
  have hB := (ih B.card (hb.trans_lt ha) d B rfl j hbt).1
  have hD := (ih D.card (hd'.trans_lt ha) d D rfl j hdt).1
  have hsplit := split_bound he hB hD
  rcases lt_trichotomy A.card (3^j) with l|e|r
  · have hA := (ih A.card ha d A rfl j l.le).1
    have eq : A.card + B.card + D.card = 3^j + u :=
      (Nat.add_assoc _ _ _).trans (hc.symm.trans hn)
    have hf := fill hu' l hbt hdt eq (hneg l)
    exact (not_lt_of_ge (hopt.trans (hsplit.trans (add_le_add_left hA _)))) hf
  · have eq : t = u := by omega
    have ht' : t ≤ 3^j := by omega
    rw [← eq] at hopt
    have hh := full_case split he e (show B.card+D.card = t from rfl) ht
      (by omega) hopt hB hD ht' (ih A.card ha d A rfl j e.le).2
    omega
  · have hcap : A.card+t ≤ 3^(j+1) := by rw [pow_succ]; omega
    have hA := (ih A.card ha d A rfl (j+1) (by omega)).1
    by_cases big : 4*3^j ≤ 3*A.card
    · have hgrowth := growth big ht hsize hcap
      rw [← hc,hn] at hgrowth
      have hbnd : T S ≤ T A + 2 * (t:ℤ)^2 := outside_bound he
      exact (not_lt_of_ge (hopt.trans (hbnd.trans (add_le_add_left hA _)))) hgrowth
    let s := A.card-3^j
    have hsa : A.card = 3^j+s := by unfold s; omega
    have hs' : 3*s ≤ 3^j := by omega
    have hst : s+t = u := by omega
    have g₂ := le_G hbt hdt (show B.card+D.card = t from rfl)
    have hsmall := F_small hs'
    rw [← hsa] at hsmall
    have gj := G_strict (show 0 < s by omega) ht hs' hsize
    rw [hst] at gj
    linarith only [F_construct hu',hopt,hsplit,hA,hsmall,g₂,gj]

lemma least_dimension {j n : ℕ} (hj : n ≤ 3^j) :
    ∃ k, IsLeast {i : ℕ | n ≤ 3^i} k := by
  have h : ∃ i : ℕ, n ≤ 3^i := ⟨j,hj⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hi => Nat.find_min' h hi⟩

lemma optimal_all (n : ℕ) : OptimalBound n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d S hn j hj
    suffices upper : F j n ≤ T S → dim S ≤ j by
      refine ⟨?_,upper⟩
      rcases le_total (T S) (F j n) with h|h
      · exact h
      · have le := within (upper h)
        rwa [hn] at le
    intro hopt
    obtain ⟨k,hk⟩ := least_dimension hj
    have hkn : n ≤ 3^k := hk.1
    have hkj : k ≤ j := hk.2 hj
    refine le_trans ?_ hkj
    have best := (F_dim hkn hkj).trans hopt
    cases k with
    | zero =>
      have he : S.card ≤ 1 := by simpa [hn] using hkn
      rw [dim,vectorSpan_of_subsingleton K (card_le_one_iff_subsingleton.mp he),finrank_bot]
    | succ k =>
      have hk' : 3^k < n := by
        by_contra! hl
        exact Nat.not_succ_le_self k (hk.2 hl)
      by_contra! hdim
      obtain ⟨A,ha,e,hd⟩ := realize (S := S) (card_pos.mp (by omega))
      let u := n-3^k
      have hnu : 3^k+u = n := by unfold u; omega
      have hcap : u ≤ 2*3^k := by rw [pow_succ] at hkn; omega
      exact reduce hdim hd (show 0 < u by omega) hcap (ha.trans (hn.trans hnu.symm))
        (by rwa [hnu,e]) (by rw [ha,hn]; exact ih)

lemma F_stable {d k n : ℕ} (hkd : k ≤ d) (hn : n ≤ 3^k) : F d n = F k n := by
  have hd := hn.trans (Nat.pow_le_pow_right (by decide : 0 < 3) hkd)
  obtain ⟨S,hs,e⟩ := attain d hd
  exact le_antisymm (e.ge.trans (optimal_all n d S hs k hn).1) (F_dim hn hkd)

/-! ## Main theorems -/

/-- Kaplan's conjecture for SET. Every extremizer has the least possible affine dimension. -/
theorem kaplan_span {d n k : ℕ} (hn : 1 ≤ n)
    (hk : IsLeast {i : ℕ | n ≤ 3^i} k) (hd : k ≤ d)
    (S : Finset (Board d)) (hs : S.card = n) (hmax : L S = f d n) :
    Module.finrank (ZMod 3) (vectorSpan (ZMod 3) (S : Set (Board d))) = k := by
  have hn' : n ≤ 3^k := hk.1
  have best : F k n ≤ T S := by
    rw [← F_stable hd hn', T_count, hs, hmax, F]
  have up := (optimal_all n d S hs k hn').2 best
  have low : k ≤ dim S := by
    obtain ⟨A,ha,_,_⟩ := realize (S := S) (card_pos.mp (by omega))
    apply hk.2
    change n ≤ 3^(dim S)
    simpa only [ha,hs,card_board] using card_le_univ A
  exact le_antisymm up low

/-- Once dimension k can hold n cards, passing to any larger dimension preserves the maximum. -/
theorem maximum_eq {d k n : ℕ} (hd : k ≤ d) (hn : n ≤ 3^k) :
    f d n = f k n := by
  have h := F_stable hd hn
  unfold F at h
  omega

/-- A redundant coordinate may be dropped even when the smaller board is exactly full. -/
theorem maximum_eq_pred {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ 3^(d-1)) :
    f d n = f (d-1) n := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  subst d
  exact maximum_eq (Nat.le_succ j) hn

#print axioms kaplan_span
#print axioms maximum_eq
#print axioms maximum_eq_pred

end SetMaximum


/-! # Sharp loss outside the minimum dimension

A violation costs at least seven ordered triples relative to the previous
maximum. Keeping this integer gap throughout the moment and growth bounds
also handles the two smallest nontrivial powers, without tables of maxima.
-/
namespace SetMaximum
open scoped Classical

/-- With n = h + u and t cards off a largest level, the moment estimate
bounds t and gives the linear inequality required by `fill` at size n - 1.
The final branch uses two square bounds valid for all h at least 27. -/
lemma sharp_arith {h u t : ℤ} (hp : 0 < h) (hu : 0 < u) (ht : 0 < t)
    (hs : u ≤ 2*h) (powers : h = 1 ∨ h = 3 ∨ h = 9 ∨ 27 ≤ h)
    (hm : (h+u)*(8*h-u)*t ≤ 3*h*(4*h*u-u^2+6*u-16)) :
    t ≤ h ∧ (5*t ≤ 4*h ∨ t ≤ 3) ∧
      (u ≤ t → 9*(u-1)+11*(t-u+1) < 6*h) := by
  have pos : 0 < (h+u)*(8*h-u) := mul_pos (by omega) (by omega)
  rcases powers with rfl | rfl | rfl | hh
  · exfalso
    linarith only [hm, mul_nonneg pos.le (show 0 ≤ t-1 by omega),hs,sq_nonneg u]
  · have ht3 : t ≤ 3 := by
      by_contra! bad
      linarith only [hm,mul_nonneg pos.le (show 0 ≤ t-4 by omega),sq_nonneg (5*u-39)]
    refine ⟨ht3,Or.inr ht3,fun le => ?_⟩
    exfalso
    linarith only [hm,mul_nonneg pos.le (sub_nonneg.mpr le),
      mul_nonneg (show 0 ≤ 6-u by omega) (sq_nonneg u),sq_nonneg (8*u-15)]
  · have ht7 : t ≤ 7 := by
      by_contra! bad
      linarith only [hm,mul_nonneg pos.le (show 0 ≤ t-8 by omega),sq_nonneg (19*u-315)]
    refine ⟨by omega,Or.inl (by omega),fun le => ?_⟩
    have e : (9+u)*(72-u)*(t-u) ≤ 486*u-72*u^2-432 := by
      linarith only [hm,mul_nonneg (show 0 ≤ 18-u by omega) (sq_nonneg u)]
    have l : u ≤ 5 := by
      by_contra! bad
      linarith only [e,mul_nonneg pos.le (sub_nonneg.mpr le),
        mul_nonneg (show 0 ≤ u-6 by omega) (show 0 ≤ 72*u-54 by omega)]
    have eq : t = u := by
      by_contra ne
      linarith only [e,mul_nonneg pos.le (show 0 ≤ t-u-1 by omega),
        mul_nonneg hu.le (show 0 ≤ 63-u by omega),sq_nonneg (8*u-27)]
    omega
  · have size : 5*t ≤ 4*h := by
      apply le_of_mul_le_mul_left _ pos
      linarith only [hm,mul_nonneg hp.le (sq_nonneg (16*h-9*u)),
        mul_nonneg hp.le (sq_nonneg u),
        mul_nonneg hp.le (mul_nonneg (show 0 ≤ 4*h-90 by omega) hu.le),hp]
    refine ⟨by omega,Or.inl size,fun _ => ?_⟩
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [hm,hp,mul_nonneg hp.le (sq_nonneg (47*h-41*u)),
      mul_nonneg hp.le (sq_nonneg u),sq_nonneg u,
      mul_nonneg (show 0 ≤ h-16 by omega) (sq_nonneg h),
      mul_nonneg (show 0 ≤ 8*h-212 by omega) (mul_nonneg hp.le hu.le),
      mul_nonneg (show 0 ≤ 2*h-u by omega) (sq_nonneg u)]

lemma sharp_localization {d j u a t : ℕ} (S : Finset (Board d))
    (hd : j+1 < d) (hu : 0 < u) (hu' : u ≤ 2*3^j) (ht : 0 < t)
    (hn : S.card = 3^j+u) (ha : S.card = a+t)
    (hopt : F (j+1) (3^j+(u-1)) + 7 ≤ T S)
    (hm : 3 * (S.card : ℤ) * (↑(3^d : ℕ) - (S.card : ℤ)) * (S.card - (a:ℤ)) ≤
        2 * (↑(3^d : ℕ):ℤ) * ((S.card : ℤ)^2 - T S)) :
    t ≤ 3^j ∧ (5*t ≤ 4*3^j ∨ t ≤ 3) ∧
      (a ≤ 3^j → 9*(u-1)+11*(3^j-a+1) < 6*3^j) := by
  let h : ℤ := ↑(3^j : ℕ)
  let V : ℤ := ↑(3^d : ℕ)
  have hp : 0 < h := by unfold h; positivity
  have vp : 0 < V := by unfold V; positivity
  have hv : 9*h ≤ V := by
    have e : 3^(j+2) ≤ (3:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
    rw [pow_succ,pow_succ] at e
    unfold h V; omega
  have he : (S.card:ℤ) - a = t := by omega
  rw [he,hn,Nat.cast_add] at hm
  have r := deficit hv vp (by positivity) (Nat.cast_nonneg t) hm
  have cap : u-1 ≤ 2*3^j := by omega
  have low : 3*((u:ℤ)-1)^2-1 ≤ 2*G j (u-1) := by
    have eq : (u:ℤ)-1 = ↑(u-1:ℕ) := by omega
    rw [eq]
    by_cases h2 : 2 ≤ u-1
    · linarith only [G_lower cap h2]
    have h1 := G_min cap
    have cases : (u-1:ℕ) = 0 ∨ u-1 = 1 := by omega
    rcases cases with e|e <;> rw [e] at h1 ⊢ <;> norm_num at h1 ⊢ <;> omega
  have ts : 2*h^2 + 3*((u:ℤ)-1)^2 + 13 ≤ 2*T S := by
    unfold h
    linarith only [low,hopt,F_construct cap]
  have powers : h = 1 ∨ h = 3 ∨ h = 9 ∨ 27 ≤ h := by
    by_cases e : 3 ≤ j
    · have g := Nat.pow_le_pow_right (by decide : 0 < 3) e
      unfold h
      right; right; right; exact_mod_cast g
    have l : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases l with l|l|l <;> simp [h,l]
  have z := sharp_arith (h := h) (u := u) (t := t) hp (by omega) (by omega)
    (by unfold h; omega) powers (by linarith only [r,mul_le_mul_of_nonneg_left ts hp.le])
  unfold h at z
  omega

/-- Two occupied smaller levels can be merged up to the loss of one point. -/
lemma sharp_join {j v w : ℕ} (hw : 0 < w) (ho : w ≤ v) (h : v+2*w ≤ 2*3^j) :
    G j v + G j w < G j (v+w-1) + 7 := by
  obtain ⟨b,c,hb,hc,eq,e⟩ := G_spec (j := j) (u := v) (by omega)
  have hcw : c+(w-1) ≤ 3^j := by omega
  have low := le_G hb hcw (show b+(c+(w-1)) = v+w-1 by omega)
  have up := G_upper (j := j) (u := w) (by omega)
  have mono := F_mono (show c ≤ c+(w-1) by omega) hcw
  rw [e,energy]
  rw [energy,Nat.cast_add,Nat.cast_sub hw,Nat.cast_one] at low
  have nn := mul_nonneg (show 0 ≤ 2*(b:ℤ)-w by omega) (show 0 ≤ (w:ℤ)-1 by omega)
  linarith only [nn,low,up,mono,sq_nonneg (2*(w:ℤ)-3)]

lemma sharp_merge {j s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h₁ : 3*s ≤ 3^j) (h₂ : t ≤ 3^j) :
    G j s + G j t < G j (s+t-1) + 7 := by
  rcases le_total t s with h|h
  · exact sharp_join ht h (by omega)
  · rw [add_comm (G j s),Nat.add_comm s]; exact sharp_join hs h (by omega)

/-- Sum the one-point gain for the t - 1 steps from a to a + t - 1.
The extra seven absorbs the endpoints, including t = 1. -/
lemma sharp_growth {j a t : ℕ} (ha : 4*3^j < 3*a) (ht : 0 < t)
    (ht' : 5*t ≤ 4*3^j ∨ t ≤ 3) (hn : a+t ≤ 3^(j+1)) :
    F (j+1) a + 2 * (t:ℤ)^2 < F (j+1) (a+t-1) + 7 := by
  by_cases one : t = 1
  · subst t; simp
  have h0 : 0 < j := by
    by_contra! bad
    have : j = 0 := by omega
    rw [this] at ha hn
    norm_num at ha hn
    omega
  have step : 4*3^j ≤ 3*(a-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hk,pow_succ] at ha ⊢
    omega
  let h := (↑(3^j : ℕ):ℤ)
  have hp : 0 < h := by unfold h; positivity
  have aux (i : ℕ) (hi : i ≤ t-1) :
      (i:ℤ)*(8*h + 15*i + 27) ≤ 12*(F (j+1) (a+i) - F (j+1) a) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le := F_gain (j := j) (x := a+i) (by omega)
      rw [Nat.cast_add] at le
      have g := gain_algebra (a := (a:ℤ)-1) (i := (i:ℤ)+1)
        (X := F (j+1) (a+i+1) - F (j+1) (a+i)) hp
        (by unfold h; omega) (by omega) (by
          rw [show (a:ℤ)-1+(i+1) = a+(i:ℤ) by ring]; exact le)
      rw [← Nat.add_assoc,Nat.cast_succ]
      linarith only [g,ih (by omega)]
  have gain := aux (t-1) le_rfl
  rw [show a+(t-1) = a+t-1 by omega,Nat.cast_sub ht,Nat.cast_one] at gain
  have enough : 0 < 8*h*((t:ℤ)-1) - 9*(t:ℤ)^2 - 3*t + 72 := by
    rcases ht' with he|he
    · have p := mul_nonneg (show 0 ≤ 4*h-5*t by unfold h; omega) (show 0 ≤ (t:ℤ)-1 by omega)
      linarith only [p,sq_nonneg (2*(t:ℤ)-13)]
    · have h3 : 3 ≤ h := by
        have l : (3:ℕ)^1 ≤ 3^j := Nat.pow_le_pow_right (by decide) h0
        rw [pow_one] at l
        unfold h; omega
      have e : t = 2 ∨ t = 3 := by omega
      rcases e with rfl|rfl <;> norm_num <;> linarith only [h3]
  linarith only [enough,gain]

attribute [local instance] dualFintype

lemma global_cut {d : ℕ} (hd : 0 < d) (S : Finset (Board d)) :
    ∃ (g : Dual K (Board d)) (v : K), g ≠ 0 ∧
      (∀ φ : Dual K (Board d), φ ≠ 0 → ∀ i, (level S φ i).card ≤ (level S g v).card) ∧
      3 * (S.card : ℤ) * (↑(3^d : ℕ) - (S.card : ℤ)) *
          (S.card - ((level S g v).card : ℤ)) ≤
        2 * (↑(3^d : ℕ):ℤ) * ((S.card : ℤ)^2 - T S) := by
  have hr : 0 < finrank K (Dual K (Board d)) := by
    rw [Subspace.dual_finrank_eq,dim_board]; exact hd
  let _ : Nontrivial (Dual K (Board d)) := (finrank_pos_iff (R := K)).mp hr
  obtain ⟨f,hf⟩ := exists_ne (0 : Dual K (Board d))
  let U := (univ.erase (0 : Dual K (Board d))) ×ˢ (univ : Finset K)
  have hu (φ : Dual K (Board d)) (h : φ ≠ 0) (v : K) : (φ,v) ∈ U := by simp [U,h]
  obtain ⟨⟨g,v⟩,hm,hmax⟩ := exists_max_image U
    (fun p => (level S p.1 p.2).card) ⟨_,hu f hf 0⟩
  have hg := (mem_erase.mp (mem_product.mp hm).1).1
  refine ⟨g,v,hg,fun φ h i => hmax _ (hu φ h i), ?_⟩
  simpa only [card_board] using moment S (level S g v).card
    (fun φ h i => hmax _ (hu φ h i))

/-- A largest hyperplane intersection spans the hyperplane. If it did
not, adjoining any further point would still fit in a hyperplane. -/
lemma largest_dim {d : ℕ} {S A : Finset (Board d)} (sub : A ⊆ S)
    (ha : A.card < S.card) (pos : 0 < A.card)
    (hm : ∀ φ : Dual K (Board d), φ ≠ 0 → ∀ i, (level S φ i).card ≤ A.card) :
    d ≤ dim A + 1 := by
  by_contra! h
  obtain ⟨p,hp,hne⟩ : ∃ p ∈ S, p ∉ A := by
    by_contra! hu
    exact ha.not_ge (card_le_card (show S ⊆ A from fun x hx => hu x hx))
  obtain ⟨q,hq⟩ := card_pos.mp pos
  let C := insert p A
  have hq' : q ∈ C := mem_insert_of_mem hq
  have dl : dim C ≤ dim A + 1 := by
    refine dim_extra hq' p ?_
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (vsub_mem_vectorSpan K (s := (A : Set (Board d))) hx hq)
  let U := vectorSpan K (C : Set (Board d))
  have proper : U < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    have l : dim C = d := by change finrank K U = d; rw [e,finrank_top,dim_board]
    omega
  obtain ⟨φ,hφ,hker⟩ := U.exists_le_ker_of_lt_top proper
  have le : C ⊆ level S φ (φ q) := by
    intro x hx
    refine mem_filter.mpr ⟨insert_subset hp sub hx,?_⟩
    have z : x-q ∈ U := vsub_mem_vectorSpan K (s := (C : Set (Board d))) hx hq'
    have e := LinearMap.mem_ker.mp (hker z)
    rwa [map_sub,sub_eq_zero] at e
  have bad := (card_le_card le).trans (hm φ hφ _)
  rw [show C = insert p A from rfl,card_insert_of_notMem hne] at bad
  omega

def Sharp (n : ℕ) : Prop :=
  ∀ (d k : ℕ), 1 ≤ n → n ≤ 3^k → ∀ S : Finset (Board d), S.card = n →
    k < dim S → T S ≤ F k (n-1) + 1

lemma sharp_reduce {d j u : ℕ} {S : Finset (Board d)}
    (hd : j+1 < d) (hs : d ≤ dim S) (hu : 0 < u) (hu' : u ≤ 2*3^j)
    (hn : S.card = 3^j+u) (hopt : F (j+1) (3^j+(u-1)) + 7 ≤ T S)
    (ih : ∀ m < S.card, Sharp m) : False := by
  obtain ⟨g,v,hg,hmax,hm⟩ := global_cut (by omega) S
  let A := level S g v
  let B := level S g (v+1)
  let D := level S g (v-1)
  let t := B.card + D.card
  have hc : S.card = A.card + t := ((cut S g v).1).trans (Nat.add_assoc _ _ _)
  have he : T S = T A + T B + T D + 6 * M B D A := (cut S g v).2
  have ha : A.card < S.card := by
    by_contra! h
    have eq : A = S := eq_of_subset_of_card_le (filter_subset _ _) h
    have e := dim_level (j := d-1) (by rw [dim_board]; omega) g hg v A (fun _ => on_level)
    rw [eq] at e
    omega
  have ht : 0 < t := by omega
  have hb : B.card ≤ A.card := hmax g hg _
  have hd' : D.card ≤ A.card := hmax g hg _
  have ap : 0 < A.card := by unfold t at ht; omega
  obtain ⟨hsize,hgrow,hneg⟩ := sharp_localization S hd hu hu' ht hn hc hopt hm
  have hbt : B.card ≤ 3^j := by unfold t at hsize; omega
  have hdt : D.card ≤ 3^j := by unfold t at hsize; omega
  have hB := (optimal_all _ d B rfl j hbt).1
  have hD := (optimal_all _ d D rfl j hdt).1
  have hsplit := split_bound he hB hD
  have cap : u-1 ≤ 2*3^j := by omega
  rcases le_or_gt A.card (3^j) with l|l
  · have dimA := largest_dim (S := S) (A := A) (filter_subset _ _) ha ap hmax
    have pred := ih A.card ha d j ap l A rfl (by omega)
    have hf := fill cap (show A.card-1 < 3^j by omega) hbt hdt
      (by unfold t at hc; omega) (by have := hneg l; omega)
    linarith only [hopt,hsplit,pred,hf]
  · have hcap : A.card+t ≤ 3^(j+1) := by rw [pow_succ]; omega
    have hA := (optimal_all _ d A rfl (j+1) (by omega)).1
    by_cases big : 4*3^j < 3*A.card
    · have growth' := sharp_growth big ht hgrow hcap
      have hbnd : T S ≤ T A + 2 * (t:ℤ)^2 := outside_bound he
      rw [show A.card+t-1 = 3^j+(u-1) by omega] at growth'
      linarith only [growth',hopt,hbnd,hA]
    let s := A.card-3^j
    have hsa : A.card = 3^j+s := by unfold s; omega
    have hs' : 3*s ≤ 3^j := by omega
    have hst : s+t = u := by omega
    have g₂ := le_G hbt hdt (show B.card+D.card = t from rfl)
    have hsmall := F_small hs'
    rw [← hsa] at hsmall
    have gj := sharp_merge (show 0 < s by omega) ht hs' hsize
    rw [hst] at gj
    linarith only [F_construct cap,hopt,hsplit,hA,hsmall,g₂,gj]

lemma sharp_all (n : ℕ) : Sharp n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d k hn hk S hc hd
    obtain ⟨i,hi⟩ := least_dimension hk
    have hin : n ≤ 3^i := hi.1
    have hik : i ≤ k := hi.2 hk
    have hil : i < dim S := hik.trans_lt hd
    have growth' := F_dim (show n-1 ≤ 3^i by omega) hik
    by_contra! bad
    have hopt : F i (n-1) + 7 ≤ T S := by
      rw [T_count,hc,F] at bad ⊢
      unfold F at growth'
      omega
    cases i with
    | zero =>
      have he : S.card ≤ 1 := by simpa [hc] using hin
      rw [dim,vectorSpan_of_subsingleton K (card_le_one_iff_subsingleton.mp he),finrank_bot] at hil
      omega
    | succ j =>
      have hl : 3^j < n := by
        by_contra! h
        exact Nat.not_succ_le_self j (hi.2 h)
      rw [pow_succ] at hin
      obtain ⟨A,ha,e,full⟩ := realize (S := S) (card_pos.mp (by omega))
      let u := n-3^j
      have hu : 0 < u := by unfold u; omega
      have eq : n = 3^j+u := by unfold u; omega
      exact sharp_reduce hil full hu (by omega) (ha.trans (hc.trans eq))
        (by rw [e,show 3^j+(u-1) = n-1 by omega]; exact hopt)
        (by rw [ha,hc]; exact ih)

/-- Beyond the least feasible dimension, even the maximum on one fewer
card is an upper bound for the number of SET lines. -/
theorem sharp_loss {d n k : ℕ} (hn : 1 ≤ n)
    (hk : IsLeast {i : ℕ | n ≤ 3^i} k) (S : Finset (Board d)) (hs : S.card = n)
    (hd : k < Module.finrank (ZMod 3) (vectorSpan (ZMod 3) (S : Set (Board d)))) :
    L S ≤ f d (n-1) := by
  have hkn : n ≤ 3^k := hk.1
  have hkd : k ≤ d := hk.2 (show n ≤ 3^d by simpa [hs] using card_le_univ S)
  have e := sharp_all n d k hn hkn S hs hd
  rw [← F_stable hkd (show n-1 ≤ 3^k by omega),T_count,hs,F] at e
  omega

#print axioms sharp_loss
end SetMaximum
