import SharpStep
import BaerPair

/-! A singleton or triangle starts the odd case. The graph theorem is uniform in N,
and the exterior of a Baer subplane gives a matching lower bound at N=q²−√q+1. -/
open Finset LocalCount K4 Km SimpleGraph
namespace Band
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g] {q m r : ℕ}

namespace Hyp
variable (H : Hyp g m q r)
include H

lemma triangle (full : ∀ v, q ≤ (nb g v).card) :
    (∀ v, (nb g v).card=q) ∧ ∃ x y z, g x y ∧ g x z ∧ g y z := by
  have a := H.size
  have hm := H.hm
  have reg : ∀ v, (nb g v).card=q := by
    intro v
    have b := H.budget v (nb g v) (Finset.Subset.refl _) (q-2) (by
      intro u hu
      have := H.deg_eq (mem_nb.mp hu)
      have := H.Mof_card_le (mem_nb.mp hu)
      have := full u
      omega)
    by_contra n
    have := full v
    have d := Nat.mul_le_mul_left (q-2) (show q+1 ≤ (nb g v).card by omega)
    have e : (q-2)*(q+1)+q+2=q*q := by nlinarith [show q-2+2=q by omega]
    omega
  refine ⟨reg,?_⟩
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < (univ : Finset V).card by rw [card_univ];omega)
  by_contra! no
  have b := H.budget x (nb g x) (Finset.Subset.refl _) (q-1) (by
    intro u hu
    have e : Mof g x u = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      exact no x u z (mem_nb.mp hu) (mem_Mof.mp hz).2 (mem_Mof.mp hz).1
    have t := H.deg_eq (mem_nb.mp hu)
    rw [e,card_empty,reg] at t
    omega)
  rw [reg] at b
  nlinarith only [a.2.2.2,b,show q-1+1=q by omega]

lemma odd_start : ∃ T : Finset V, Ready g q m T ∧ (T.card=1 ∨ T.card=3) := by
  by_cases hv : ∃ v, (nb g v).card < q
  · obtain ⟨v,hv⟩ := hv
    refine ⟨{v},⟨?_,?_⟩,Or.inl (card_singleton v)⟩
    · unfold Cheap cov
      rw [singleton_biUnion,card_cl H.toC4Free v,card_singleton]
      norm_num
      omega
    · rw [singleton_biUnion,card_singleton,one_mul]
      have b := H.few_misses v (m*(m+1)) (by have := H.minimum v; omega)
      nlinarith only [b]
  push Not at hv
  obtain ⟨reg,x,y,z,hxy,hxz,hyz⟩ := H.triangle hv
  have card : ({x,y,z} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨x,y,z,H.ne_of_adj hxy,H.ne_of_adj hxz,H.ne_of_adj hyz,rfl⟩
  refine ⟨{x,y,z},⟨?_,?_⟩,Or.inr card⟩
  · have sub : cov g {x,y,z} ⊆ cl g x ∪ Rof g x y ∪ Rof g x z := by
      unfold cov
      rw [biUnion_insert,biUnion_insert,singleton_biUnion]
      intro t ht
      rcases mem_union.mp ht with h|h
      · exact mem_union_left _ (mem_union_left _ h)
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ (cl_sub hxy h)
      rcases mem_union.mp (cl_sub hxz h) with h|h
      · exact mem_union_left _ (mem_union_left _ h)
      · exact mem_union_right _ h
    have b := H.deg_eq hxy
    rw [reg,H.Mof_card_eq hxy hxz hyz] at b
    have c := H.deg_eq hxz
    rw [reg,H.Mof_card_eq hxz hxy (H.symm _ _ hyz)] at c
    have := card_le_card sub
    have := card_union_le (cl g x ∪ Rof g x y) (Rof g x z)
    have := card_union_le (cl g x) (Rof g x y)
    have := card_cl H.toC4Free x
    have := reg x
    unfold Cheap
    rw [card,show (3:ℕ).choose 2=3 by decide]
    omega
  · have e : ∀ v, 2*(nc g v).card ≤ (2*m+3)*q :=
      fun v => H.few_regular v (by rw [mem_low,reg];omega)
    rw [card,biUnion_insert,biUnion_insert,singleton_biUnion]
    have := card_union_le (nc g x) (nc g y ∪ nc g z)
    have := card_union_le (nc g y) (nc g z)
    have := e x
    have := e y
    have := e z
    omega

lemma iterate {S : Finset V} (h : Ready g q m S) (j : ℕ) (hj : S.card+2*j ≤ m) :
    ∃ T : Finset V, Ready g q m T ∧ T.card=S.card+2*j := by
  induction j with
  | zero => exact ⟨S,h,by omega⟩
  | succ j ih =>
    obtain ⟨A,a,c⟩ := ih (by omega)
    obtain ⟨B,b,d⟩ := H.extend a (by omega)
    exact ⟨B,b,by omega⟩

theorem impossible : False := by
  have hm := H.hm
  have start : ∃ S : Finset V, Ready g q m S ∧ S.card ≤ m ∧ (m-S.card)%2=0 := by
    by_cases even : m%2=0
    · exact ⟨∅,by simp [Ready,Cheap,cov],by simp,by simpa⟩
    obtain ⟨T,h,c⟩ := H.odd_start
    exact ⟨T,h,by omega,by omega⟩
  obtain ⟨S,hs,sm,even⟩ := start
  obtain ⟨T,ht,c⟩ := H.iterate hs ((m-S.card)/2) (by omega)
  exact H.bad T (by omega) ht.1

end Hyp

/-- Every integer pair q,r in the indicated range gives an upper bound.
The finite field hypothesis is absent here. -/
theorem band_upper (m q r N n : ℕ) (hm : 2 ≤ m) (hr : 2*m^2 ≤ r+1)
    (hq : r ≤ 2*q) (hsize : 2*m^2 ≤ q+1) (hN : N+r = q*q+1) (hn : n+m*q=N+m.choose 2) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) N := by
  classical
  intro G
  by_contra h
  rw [not_or,contains_C4_iff,contains_Kmn_compl_iff] at h
  have H := c4Free_of_noC4 (adj:=G.Adj) (fun _ _ e => e.symm) (fun _ => G.irrefl) h.1
  refine Hyp.impossible (g:=G.Adj) (m:=m) (q:=q) (r:=r)
    ⟨H,hm,hr,hq,hsize,by rwa [Fintype.card_fin],?_⟩
  intro T cT good
  unfold Cheap at good
  rw [cT] at good
  have cap := card_compl_add_card (cov G.Adj T)
  rw [Fintype.card_fin] at cap
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show n ≤ (cov G.Adj T)ᶜ.card by omega)
  refine h.2 ⟨T,S,cT,card,?_⟩
  intro t ht x hx
  have free : x ∉ cl G.Adj t :=
    fun e => mem_compl.mp (sub hx) (mem_biUnion.mpr ⟨t,ht,e⟩)
  rwa [mem_cl,not_or] at free

theorem graphRamsey_baer_all (r m : ℕ) (hp : IsPrimePow r)
    (hm : 2 ≤ m) (hr : 2*m^2 ≤ r+1) :
    let q := r^2
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin m) (Fin (q^2-r-m*q+m.choose 2+1))) = q^2-r+1 := by
  let q := r^2
  have hq : r ≤ q := Nat.le_self_pow (by decide) r
  have hmq : m+1 ≤ q := by nlinarith
  have enough : r+m*q ≤ q^2 := by nlinarith
  have eq : q^2-r-m*q+m.choose 2+1+m*q = q^2-r+1+m.choose 2 := by omega
  refine graphRamsey_eq_succ (band_upper m q r _ _ hm hr (by omega) (by omega) ?_ eq)
    (Baer.lower_for_all r m _ hp ?_)
  · change q^2-r+1+r=q*q+1
    rw [←sq]
    omega
  · change q^2-r+m.choose 2 < q^2-r-m*q+m.choose 2+1+m*q
    omega

#print axioms band_upper
#print axioms graphRamsey_baer_all
end Band
