import RamseyC4K3_KmnBase
import BaerUpper

/-! A band below the square. Only the local counting notation and the generic line-cover
lemmas from the previous project are needed. Here M = q²+1-r is the graph order. -/
open Finset LocalCount K4 Km
namespace Band

variable {V : Type*} [Fintype V] [DecidableEq V]

def Cheap (g : V → V → Prop) [DecidableRel g] (q : ℕ) (S : Finset V) :=
  (cov g S).card + S.card.choose 2 ≤ S.card*q

def low (g : V → V → Prop) [DecidableRel g] (q m : ℕ) : Finset V :=
  univ.filter (fun x => 2*(nb g x).card + m < 2*q)

structure Hyp (g : V → V → Prop) [DecidableRel g] (m q r : ℕ) : Prop extends C4Free g where
  hm : 2 ≤ m
  hr : 2*m^2 ≤ r+1
  hq : r ≤ 2*q
  hsize : 2*m^2 ≤ q+1
  order : Fintype.card V + r = q*q + 1
  bad : ∀ S : Finset V, S.card = m → ¬ Cheap g q S

variable {g : V → V → Prop} [DecidableRel g] {q m r : ℕ}

lemma choose_le (s : ℕ) : s.choose 2 ≤ s*s := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left s (by omega))

lemma choose_step (s : ℕ) : (s+2).choose 2 = s.choose 2+2*s+1 := by
  rw [Nat.choose_succ_succ' (s+1) 1,Nat.choose_succ_succ' s 1,Nat.choose_one_right,
    Nat.choose_one_right]
  norm_num
  omega

omit [DecidableEq V] in
lemma mem_low {x : V} : x ∈ low g q m ↔ 2*(nb g x).card + m < 2*q := by simp [low]

lemma twice_choose (s : ℕ) : 2*s.choose 2+s=s*s := by
  rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
  cases s with
  | zero => simp
  | succ t => rw [Nat.add_sub_cancel]; ring

namespace Hyp
variable (H : Hyp g m q r)
include H

lemma size : 2*m^2 ≤ q+1 ∧ 2*m+2 ≤ q ∧ m ≤ Fintype.card V ∧ Fintype.card V < q*q := by
  have h := H.hr
  have a := H.hq
  have := H.hsize
  have b := H.order
  have c := H.hm
  have d : 2*m+2 ≤ q := by nlinarith
  exact ⟨by omega,d,by nlinarith,by nlinarith⟩

/-- The total degree of any m-set is large, by the union bound. -/
lemma weight (T : Finset V) (cT : T.card = m) :
    m*(2*q) + 2 ≤ 2*(∑ x ∈ T, (nb g x).card) + m*(m+1) := by
  have bad := H.bad T cT
  unfold Cheap cov at bad
  have b := card_biUnion_le (s:=T) (t:=cl g)
  simp_rw [card_cl H.toC4Free] at b
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,cT] at b
  rw [cT] at bad
  have := twice_choose m
  rw [Nat.mul_add m m 1,Nat.mul_one]
  rw [show m*(2*q) = 2*(m*q) by ring]
  omega

lemma sparse : (low g q m).card < m := by
  by_contra! hs
  obtain ⟨T,hT,cT⟩ := exists_subset_card_eq hs
  have h := H.weight T cT
  have b : ∑ x ∈ T, (2*(nb g x).card+(m+1)) ≤ ∑ _x ∈ T, 2*q :=
    sum_le_sum (fun x hx => by have := mem_low.mp (hT hx);omega)
  rw [sum_add_distrib,←mul_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul,cT] at b
  omega

lemma walk_count (v : V) :
    (∑ x ∈ nb g v, (nb g x).card) + (nc g v).card + 1 =
      Fintype.card V + (nb g v).card := by
  have p := Km.sum_deg_nb H.toC4Free v
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←Nat.cast_sum] at p
  omega

/-- Averaging the m-set lower bound over neighbours gives a sharp maximum degree. -/
lemma two_steps (v : V) (hd : m ≤ (nb g v).card) :
    (nb g v).card*(2*q-m-3)+2*(nc g v).card+2*r ≤ 2*(q*q) := by
  let D := nb g v
  have a := H.size
  have t : (nb g v).card * (2*q-m-1) ≤ 2*(∑ x ∈ nb g v, (nb g x).card) := by
    have b := K4.avg (fun x => 2*(nb g x).card) D m (m*(2*q-m-1)) hd (by
      intro T _ ct
      have h := H.weight T ct
      rw [←mul_sum]
      have e : m*(2*q-m-1)+m*(m+1)=m*(2*q) := by
        rw [←Nat.mul_add,show 2*q-m-1+(m+1)=2*q by omega]
      omega)
    unfold D at b
    rw [←mul_sum,mul_left_comm] at b
    exact Nat.le_of_mul_le_mul_left b (by have := H.hm;omega)
  have w := H.walk_count v
  have e : (nb g v).card*(2*q-m-3) + (nb g v).card*2 =
      (nb g v).card*(2*q-m-1) := by
    rw [←Nat.mul_add,show 2*q-m-3+2=2*q-m-1 by omega]
  have := H.order
  omega

lemma maximum_twice (v : V) : 2*(nb g v).card ≤ 2*q+m+2 := by
  by_contra! h
  have a := H.size
  have c := H.hr
  have e := H.hm
  have p := H.two_steps v (by omega)
  have b := Nat.mul_le_mul_right (2*q-m-3) (show 2*q+m+3 ≤ 2*(nb g v).card by omega)
  have eq : (2*q+m+3)*(2*q-m-3)+(m+3)^2=4*(q*q) := by
    nlinarith [show 2*q-m-3+m+3=2*q by omega]
  nlinarith only [p,b,eq,c,e,Nat.zero_le (nc g v).card]

lemma maximum (v : V) : (nb g v).card ≤ q+m := by
  have := H.maximum_twice v
  have := H.hm
  omega

/-- If fewer than m vertices have degree at most q, their closed neighbourhoods cannot
cover the graph. A vertex missed by all would have too many nonreturning 2-walks. -/
lemma many_small :
    m ≤ (univ.filter (fun x => (nb g x).card ≤ q)).card := by
  by_contra! h
  let T := univ.filter (fun x => (nb g x).card ≤ q)
  have ts : T.card < m := h
  have t : (cov g T).card ≤ m*(q+1) :=
    (card_biUnion_le_card_mul T (cl g) (q+1) (by
      intro x hx
      rw [card_cl H.toC4Free]
      exact Nat.add_le_add_right (mem_filter.mp hx).2 1)).trans
        (Nat.mul_le_mul_right _ ts.le)
  have sz := H.size
  have a := H.order
  have b := H.hq
  have p : m*(q+1) < Fintype.card V := by nlinarith [sz.2.1]
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (cov g T).card < (univ : Finset V).card by rw [card_univ];omega)
  have nx : x ∉ T := fun h => hx (subset_cov T h)
  have high : q+1 ≤ (nb g x).card := by
    simp only [T,mem_filter,mem_univ,true_and] at nx
    omega
  have deg : ∀ y ∈ nb g x, q+1 ≤ (nb g y).card := by
    intro y hy
    by_contra! lo
    have yt : y ∈ T := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact hx (mem_biUnion.mpr ⟨y,yt,mem_cl.mpr (Or.inr (H.symm _ _ (mem_nb.mp hy)))⟩)
  have sum := card_nsmul_le_sum (nb g x) (fun z => (nb g z).card) (q+1) deg
  rw [smul_eq_mul] at sum
  have c := H.walk_count x
  nlinarith only [c,sum,high,sz.2.2.2,Nat.zero_le (nc g x).card]

lemma minimum (v : V) : 2*q+2 ≤ 2*(nb g v).card+m*(m+1) := by
  let T := univ.filter (fun x => (nb g x).card ≤ q)
  have many : m ≤ T.card := H.many_small
  have me : m-1 ≤ (T.erase v).card := (Nat.sub_le_sub_right many 1).trans pred_card_le_card_erase
  obtain ⟨S,hS,cS⟩ := exists_subset_card_eq me
  have vs : v ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
  have hm := H.hm
  have t := H.weight (insert v S) (by rw [card_insert_of_notMem vs,cS];omega)
  rw [sum_insert vs] at t
  have b := sum_le_card_nsmul S (fun x => (nb g x).card) q
    (fun x hx => (mem_filter.mp (mem_erase.mp (hS hx)).2).2)
  rw [smul_eq_mul,cS] at b
  have e : (m-1)*q+q=m*q := LocalCount.mul_pred (by omega)
  nlinarith only [b,e,t]

lemma few_misses (v : V) (b : ℕ) (h : 2*q ≤ 2*(nb g v).card+b) :
    2*(nc g v).card ≤ (b+m+3)*q := by
  have a := H.size
  have lb := H.minimum v
  have hm := H.hm
  have hd : m ≤ (nb g v).card := by nlinarith [a.1]
  have t := H.two_steps v hd
  have c := Nat.mul_le_mul_right (2*q-m-3) h
  have e : 2*q-m-3+m+3=2*q := by omega
  have decrease := Nat.mul_le_mul_left b (show 2*q-m-3≤2*q by omega)
  nlinarith only [t,c,e,decrease,Nat.zero_le r]

lemma few_regular (v : V) (h : v ∉ low g q m) :
    2*(nc g v).card ≤ (2*m+3)*q := by
  rw [mem_low] at h
  simpa only [show m+m+3=2*m+3 by omega] using H.few_misses v m (by omega)

end Hyp
end Band
