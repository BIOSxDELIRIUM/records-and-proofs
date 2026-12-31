import RigidMoments

/-! A matching with no vertex adjacent to three selected points. -/
open Finset LocalCount K4 Km OddStep
namespace ThirteenAudit
variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]

structure Pack (g : V → V → Prop) [DecidableRel g] (S : Finset V) : Prop where
  one : ∀ x ∈ S, degIn g S x = 1
  two : ∀ x, degIn g S x ≤ 2

def doubles (g : V → V → Prop) [DecidableRel g] (S : Finset V) :=
  univ.filter (fun x => degIn g S x = 2)

def touch (g : V → V → Prop) [DecidableRel g] (S : Finset V) :=
  univ.filter (fun x => 0 < degIn g S x)

variable {S : Finset V} {x : V}
lemma memD : x ∈ doubles g S ↔ degIn g S x = 2 := by simp [doubles]
lemma memT : x ∈ touch g S ↔ 0 < degIn g S x := by simp [touch]
lemma avoidT : x ∉ touch g S ↔ ∀ y ∈ S, ¬g x y := by
  rw [←degZero,memT]; omega

variable (H : Model g)
include H

lemma coverTouch (p : Pack g S) : cov g S = touch g S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := mem_biUnion.mp hx
    rcases mem_cl.mp e with rfl|a
    · exact memT.mpr (by rw [p.one _ hy]; decide)
    by_contra h
    exact avoidT.mp h y hy (H.symm _ _ a)
  · intro h
    by_contra q
    apply (not_not.mpr h)
    rw [avoidT]
    intro y hy a
    exact q (mem_biUnion.mpr ⟨y,hy,mem_cl.mpr (Or.inr (H.symm _ _ a))⟩)

lemma counts (p : Pack g S) :
    2*(doubles g S).card + 2*S.card = S.card*S.card ∧
    (cov g S).card+(doubles g S).card = 57*S.card := by
  have sq : ∀ x, degIn g S x * degIn g S x = degIn g S x +
      2*(if x ∈ doubles g S then 1 else 0) := by
    intro x
    have q := p.two x
    by_cases e : x ∈ doubles g S
    · rw [ite_eq_left e,memD.mp e]
    rw [ite_eq_right e]
    rw [memD] at e
    have z : degIn g S x = 0 ∨ degIn g S x = 1 := by omega
    rcases z with z|z <;> rw [z]
  have matchSum : (∑ x ∈ S, degIn g S x) = S.card := by
    calc
      _ = ∑ _x ∈ S, (1:ℕ) := sum_congr rfl p.one
      _ = _ := by simp
  have q := second H S
  simp_rw [sq] at q
  rw [sum_add_distrib,←mul_sum,indAll,first H,matchSum,mul_add] at q
  have dec : ∀ x, degIn g S x = (if x ∈ touch g S then 1 else 0) +
      (if x ∈ doubles g S then 1 else 0) := by
    intro x
    have q := p.two x
    split_ifs with a b b
    all_goals simp only [memT,memD] at *; omega
  have z := first H S
  simp_rw [dec] at z
  rw [sum_add_distrib,indAll,indAll] at z
  rw [coverTouch H p]
  omega

lemma r_limits (p : Pack g S) (x : V) :
    (x ∉ S → 2*degIn g (doubles g S) x + degIn g S x ≤ S.card) ∧
    (x ∈ S → degIn g (doubles g S) x + 2 = S.card) := by
  have q := localCount H S x
  by_cases mem : x ∈ S
  · rw [ite_eq_left mem,p.one _ mem] at q
    have h : ∀ y ∈ nb g x, 1+(if y ∈ doubles g S then 1 else 0) = degIn g S y := by
      intro y hy
      by_cases b : y ∈ doubles g S
      · rw [ite_eq_left b,memD.mp b]
      have r : 0 < degIn g S y := by
        by_contra! z
        have e := degZero.mp (Nat.eq_zero_of_le_zero z)
        exact e x mem (H.symm _ _ (mem_nb.mp hy))
      have u := p.two y
      have e : degIn g S y ≠ 2 := fun h => b (memD.mpr h)
      rw [ite_eq_right b]
      omega
    have t := sum_congr rfl h
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,H.reg,indSum] at t
    rw [←t] at q
    refine ⟨fun n => (n mem).elim,fun _ => ?_⟩
    unfold degIn
    omega
  rw [ite_eq_right mem] at q
  have h : ∀ y ∈ nb g x, 2*(if y ∈ doubles g S then 1 else 0) ≤ degIn g S y := by
    intro y _
    by_cases b : y ∈ doubles g S
    · rw [ite_eq_left b,memD.mp b]
    rw [ite_eq_right b,mul_zero]
    exact Nat.zero_le _
  have t := sum_le_sum h
  rw [←mul_sum,indSum] at t
  refine ⟨fun _ => ?_,fun y => (mem y).elim⟩
  unfold degIn at *
  omega

/-- A uniform bound works both in the greedy step and when adding the thirteenth point. -/
lemma excluded (p : Pack g S) (s : S.card ≤ 12) :
    let B := doubles g S
    6*(touch g B).card + B.card*B.card ≤ 348*B.card + 36*S.card := by
  intro B
  have cost : ∀ x, degIn g B x * degIn g B x + 6*(if x ∈ touch g B then 1 else 0)
      ≤ 7*degIn g B x + 36*(if x ∈ S then 1 else 0) := by
    intro x
    obtain ⟨h,q⟩ := r_limits H p x
    change (x ∉ S → 2*degIn g B x + degIn g S x ≤ S.card) at h
    change (x ∈ S → degIn g B x + 2 = S.card) at q
    by_cases m : x ∈ touch g B
    · have z := memT.mp m
      rw [ite_eq_left m]
      by_cases a : x ∈ S
      · rw [ite_eq_left a]
        nlinarith only [show degIn g B x ≤ 10 from by have := q a; omega]
      rw [ite_eq_right a]
      nlinarith only [show degIn g B x ≤ 6 from by have := h a; omega,z]
    have z : degIn g B x = 0 := degZero.mpr (avoidT.mp m)
    rw [ite_eq_right m,z]
    omega
  have h := sum_le_sum (s:=(univ : Finset V)) (fun x _ => cost x)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,indAll,indAll,first H] at h
  have z : ∀ x ∈ B, degIn g B x ≤ 5 := by
    intro x hx
    have b := memD.mp hx
    have t := (r_limits H p x).1 (by intro e; have := p.one x e; omega)
    change 2*degIn g B x + degIn g S x ≤ S.card at t
    omega
  have u := sum_le_sum z
  rw [sum_const,smul_eq_mul] at u
  have q := second H B
  rw [mul_add] at q
  omega

end ThirteenAudit
