import Thirteen

/-! Exact first and second moments for a putative Moore graph of degree 57. -/
open Finset LocalCount K4 Km OddStep
namespace ThirteenAudit
variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]

structure Model (g : V → V → Prop) [DecidableRel g] extends C4Free g where
  size : Fintype.card V = 3250
  reg : ∀ x, (nb g x).card = 57
  tri : ∀ x y z, g x y → g y z → ¬ g z x

lemma asSum (x : V) (T : Finset V) :
    degIn g T x = ∑ y ∈ T, if g x y then 1 else 0 := by
  rw [←card_filter,degIn]
  congr 1
  ext; simp [and_comm]

lemma degAdd {y : V} {S : Finset V} (hy : y ∉ S) (x : V) :
    degIn g (insert y S) x = degIn g S x + if g x y then 1 else 0 := by
  rw [asSum,asSum,sum_insert hy,add_comm]

lemma degZero {x : V} {S : Finset V} :
    degIn g S x = 0 ↔ ∀ y ∈ S, ¬g x y := by
  unfold degIn
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_inter,mem_nb]
  tauto

omit [Fintype V] in
lemma indSum (T S : Finset V) : (∑ y ∈ T, if y ∈ S then 1 else 0 : ℕ) = (T ∩ S).card := by
  rw [←card_filter,filter_mem_eq_inter]

lemma indAll (S : Finset V) : (∑ y, if y ∈ S then 1 else 0 : ℕ) = S.card := by
  rw [indSum,univ_inter]

variable (H : Model g)
include H

lemma first (S : Finset V) : ∑ x, degIn g S x = S.card*57 := by
  rw [turn H.toC4Free]
  simp only [degIn,inter_univ,H.reg,sum_const,smul_eq_mul]

lemma entry (x y : V) :
    degIn g (nb g x) y + (if g x y then 1 else 0) =
      1 + if y=x then 56 else 0 := by
  have small : ∀ z ∈ (univ : Finset V), degIn g (nb g x) z + (if g x z then 1 else 0)
      ≤ 1 + if z=x then 56 else 0 := by
    intro z _
    by_cases e : z=x
    · subst z; simp [degIn,H.irr,H.reg]
    rw [ite_eq_right e]
    by_cases a : g x z
    · have q : degIn g (nb g x) z = 0 := by
        apply degZero.mpr
        exact fun w hw zw => H.tri x z w a zw (H.symm _ _ (mem_nb.mp hw))
      simp [q,a]
    rw [ite_eq_right a,add_zero,add_zero]
    exact oneCommon H.toC4Free e
  apply (sum_eq_sum_iff_of_le small).mp _ y (mem_univ _)
  rw [sum_add_distrib,sum_add_distrib,first H,←card_filter,sum_const,smul_eq_mul,
      sum_ite_eq',ite_eq_left (mem_univ _),card_univ,H.size,H.reg]
  change 57 * 57 + (nb g x).card = 3250 * 1 + 56
  rw [H.reg]

lemma localCount (S : Finset V) (x : V) :
    (∑ z ∈ nb g x, degIn g S z) + degIn g S x = S.card + if x ∈ S then 56 else 0 := by
  rw [turn H.toC4Free,asSum x S,←sum_add_distrib]
  simp_rw [entry H x]
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq']

lemma second (S : Finset V) :
    (∑ z, degIn g S z * degIn g S z) + (∑ x ∈ S, degIn g S x) = S.card*(S.card+56) := by
  have aux : (∑ z, degIn g S z * degIn g S z) =
      ∑ x ∈ S, ∑ z ∈ nb g x, degIn g S z := by
    have q : ∀ z, degIn g S z = MooreBand.hits g S z := by
      intro z
      unfold degIn MooreBand.hits
      congr 1
      ext x
      simp only [mem_inter,mem_filter,mem_nb]
      exact ⟨fun h => ⟨h.2,H.symm _ _ h.1⟩,fun h => ⟨H.symm _ _ h.2,h.1⟩⟩
    calc
      _ = ∑ z, MooreBand.hits g S z * degIn g S z :=
        sum_congr rfl (fun x _ => congrArg (· * degIn g S x) (q x))
      _ = _ := by
        rw [MooreBand.incidence]
        apply sum_congr rfl
        intro x _
        rw [←sum_filter]; rfl
  rw [aux,←sum_add_distrib]
  calc
    _ = ∑ _x ∈ S, (S.card+56) := sum_congr rfl (fun x hx => by rw [localCount H,ite_eq_left hx])
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma edge {T : Finset V} (large : 401 ≤ T.card) : ∃ x ∈ T, ∃ y ∈ T, g x y := by
  by_contra! avoid
  obtain ⟨D,sub,cD⟩ := exists_subset_card_eq large
  have zero : (∑ x ∈ D, degIn g D x) = 0 := sum_eq_zero (fun x hx =>
    degZero.mpr (fun y hy => avoid x (sub hx) y (sub hy)))
  have cap := moment H.toC4Free D
  have lo := line Dᶜ (degIn g D) 8
  have high := sum_add_sum_compl D (fun x => fare (degIn g D x))
  have low := sum_add_sum_compl D (degIn g D)
  have tot := card_compl_add_card D
  rw [first H,zero,cD] at low
  rw [cD,show fare 401=160400 from rfl] at cap
  rw [cD,H.size] at tot
  omega

end ThirteenAudit
