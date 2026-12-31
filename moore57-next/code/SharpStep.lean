import SharpBasics
import Mathlib.Data.Finset.Powerset
import RamseyC4K3_KmnUpper

/-! Extend by choosing just one vertex in general position, then averaging over its
neighbours. The branches disjoint from the old cover are still pairwise disjoint. -/
open Finset LocalCount K4 Km
namespace Band
variable {V : Type*} [Fintype V] [DecidableEq V]

def Ready (g : V → V → Prop) [DecidableRel g] (q m : ℕ) (S : Finset V) :=
  Cheap g q S ∧ 2*(S.biUnion (nc g)).card ≤ S.card*((2*m+3)*q)+m^2*q

lemma room {m q r N s : ℕ} (hm : 2 ≤ m) (hr : 2*m^2 ≤ q+1)
    (hq : r ≤ 2*q) (hN : N+r=q*q+1) (hs : s+2 ≤ m) :
    2*(m*q)+2*(s*q)+s*((2*m+3)*q)+m^2*q+2*(s.choose 2*(q+m)) < 2*N := by
  have e : 2*m+2*s+s*(2*m+3)+m^2+2*s.choose 2 + m + 4 ≤ 2*q := by
    have a := Nat.mul_le_mul_right (2*m+4) hs
    have b := Nat.mul_le_mul hs hs
    nlinarith only [hm,hr,hq,a,b,twice_choose s]
  have c : 2*s.choose 2 ≤ q := by
    nlinarith [twice_choose s, Nat.mul_le_mul hs hs]
  have u := Nat.mul_le_mul_right m c
  have v := Nat.mul_le_mul_right q e
  nlinarith only [hN,hq,u,v]

set_option maxHeartbeats 900000 in
lemma overrun {m q r N s d c w D : ℕ} (hm : 2 ≤ m) (hr : 2*m^2 ≤ r+1)
    (hq : 2*m^2 ≤ q+1) (hN : N+r=q*q+1) (hs : s+2 ≤ m)
    (hd : 2*q ≤ 2*d+m) (hd' : 2*d ≤ 2*q+m+2) (hc : c+s ≤ d+1)
    (hw : w+s.choose 2+D=s*q)
    (hb : d*(2*q+D)+c+w ≤ d*(c+2*s)+N) : False := by
  have hd1 : 1 ≤ d := by nlinarith only [hm,hr,hq,hd]
  have h1 : d*(c+s)+d+1 ≤ d*(d+1)+c+s := by nlinarith only [hc,hd1]
  have h2 : D ≤ d*D := Nat.le_mul_of_pos_left _ hd1
  have h3 : 4*(d*d+q*q) ≤ 8*q*d+(m+2)^2 := by
    have : 2*q ≤ 2*d+m+2 := by omega
    nlinarith only [this,hd']
  have h4 := Nat.mul_le_mul_right s hd'
  have h5 := Nat.mul_le_mul_right (4*m+2) hs
  have h6 := Nat.mul_le_mul_right s hs
  have h7 : 5*m^2 < 4*r+2*m := by nlinarith only [hm,hr]
  linarith only [h1,h2,h3,h4,h5,h6,h7,twice_choose s,hN,hw,hb]

/-- Count the possible common neighbours by unordered pairs. -/
lemma centres {g : V → V → Prop} [DecidableRel g] (H : C4Free g) (S : Finset V) :
    (S.offDiag.biUnion (fun p => nb g p.1 ∩ nb g p.2)).card ≤ S.card.choose 2 := by
  let C := S.offDiag.biUnion (fun p => nb g p.1 ∩ nb g p.2)
  have tr : ∀ z, ∃ A : Finset V, z ∈ C → A ∈ S.powersetCard 2 ∧ ∀ u ∈ A, g u z := by
    intro z
    by_cases hz : z ∈ C
    · obtain ⟨⟨a,b⟩,hp,hz'⟩ := mem_biUnion.mp hz
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hp
      refine ⟨{a,b},fun _ => ⟨mem_powersetCard.mpr ⟨?_,by simp [ne]⟩,?_⟩⟩
      · exact insert_subset ha (singleton_subset_iff.mpr hb)
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact mem_nb.mp (mem_inter.mp hz').1
      · rw [mem_singleton.mp hu]
        exact mem_nb.mp (mem_inter.mp hz').2
    · exact ⟨∅,fun h => (hz h).elim⟩
  choose f hf using tr
  rw [←card_powersetCard]
  refine card_le_card_of_injOn f (fun z hz => mem_coe.mpr (hf z (mem_coe.mp hz)).1) ?_
  intro x hx y hy he
  obtain ⟨A,B⟩ := hf x (mem_coe.mp hx)
  have E := (hf y (mem_coe.mp hy)).2
  rw [←he] at E
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp
    (show 1 < (f x).card by rw [(mem_powersetCard.mp A).2];decide)
  exact H.common_uniq ne (B u hu) (B v hv) (E u hu) (E v hv)

namespace Hyp
variable {g : V → V → Prop} [DecidableRel g] {q m r : ℕ} (H : Hyp g m q r)
include H

lemma general_position {S : Finset V} (hs : Ready g q m S) (hsm : S.card+2 ≤ m) :
    ∃ x, x ∉ cov g S ∧ x ∉ low g q m ∧
      (∀ y, g x y → y ∉ low g q m) ∧
      (cl g x \ cov g S).card + S.card ≤ (nb g x).card + 1 := by
  let W := cov g S
  let C := S.offDiag.biUnion (fun p => nb g p.1 ∩ nb g p.2)
  let B := cov g (low g q m) ∪ (W ∪ (S.biUnion (nc g) ∪ C.biUnion (nb g)))
  have cL : (cov g (low g q m)).card ≤ m*q :=
    (card_biUnion_le_card_mul (low g q m) (cl g) q
      (fun x hx => by rw [card_cl H.toC4Free x]; have := mem_low.mp hx;omega)).trans
        (Nat.mul_le_mul_right _ H.sparse.le)
  have cW : W.card ≤ S.card*q := by
    have a := hs.1
    unfold Cheap at a
    unfold W
    omega
  have cCn : (C.biUnion (nb g)).card ≤ S.card.choose 2*(q+m) :=
    (card_biUnion_le_card_mul _ _ (q+m) (fun t _ => H.maximum t)).trans
      (Nat.mul_le_mul_right _ (centres H.toC4Free S))
  have cB : B.card < Fintype.card V := by
    have h1 := card_union_le (cov g (low g q m)) (W ∪ (S.biUnion (nc g) ∪ C.biUnion (nb g)))
    have h2 := card_union_le W (S.biUnion (nc g) ∪ C.biUnion (nb g))
    have h3 := card_union_le (S.biUnion (nc g)) (C.biUnion (nb g))
    have := room H.hm H.hsize H.hq H.order hsm
    have := hs.2
    unfold B
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (univ : Finset V).card by rw [card_univ];exact cB)
  simp only [B,mem_union,not_or] at hx
  obtain ⟨xl,xw,xn,xc⟩ := hx
  have nx : x ∉ low g q m := fun hx => xl (subset_cov _ hx)
  have ny : ∀ y, g x y → y ∉ low g q m := fun y h hy =>
    xl (mem_biUnion.mpr ⟨y,hy,mem_cl.mpr (Or.inr (H.symm _ _ h))⟩)
  obtain ⟨F,hF,sub,adj⟩ := Km.lists H.toC4Free xw xn xc
  have z : F ⊆ cl g x ∩ cov g S :=
    fun z hz => mem_inter.mpr ⟨mem_cl.mpr (Or.inr (adj z hz)),sub hz⟩
  refine ⟨x,xw,nx,ny,?_⟩
  have := card_le_card z
  have := card_sdiff_add_card_inter (cl g x) (cov g S)
  have := card_cl H.toC4Free x
  omega

/-- After choosing x, only one new branch is needed. A tight average uses all
d(x) branches, including those meeting the old covered set. -/
lemma extend {S : Finset V} (hs : Ready g q m S) (hsm : S.card+2 ≤ m) :
    ∃ T : Finset V, Ready g q m T ∧ T.card=S.card+2 := by
  obtain ⟨x,xw,xl,yl,hc⟩ := H.general_position hs hsm
  have nx : x ∉ S := fun h => xw (subset_cov _ h)
  have ny : ∀ y, g x y → y ∉ S := fun y h hy =>
    xw (mem_biUnion.mpr ⟨y,hy,mem_cl.mpr (Or.inr (H.symm _ _ h))⟩)
  have card : ∀ y, g x y → (insert x (insert y S)).card=S.card+2 := by
    intro y h
    rw [card_insert_of_notMem (by simp [H.ne_of_adj h,nx] : x ∉ insert y S),
      card_insert_of_notMem (ny y h)]
  have good : ∃ y, g x y ∧ Cheap g q (insert x (insert y S)) := by
    by_contra! all
    let W := cov g S
    let C := cl g x \ W
    let L := fun y => Rof g x y \ W
    let d := (nb g x).card
    obtain ⟨D,hD⟩ : ∃ D, W.card+S.card.choose 2+D=S.card*q :=
      Nat.exists_eq_add_of_le' hs.1 |>.imp (by intro i h; unfold W; omega)
    let b := 2*q+D-(C.card+2*S.card)
    have many : ∀ y ∈ nb g x, b ≤ (L y).card := by
      intro y hy
      have e := mem_nb.mp hy
      have bad := all y e
      unfold Cheap at bad
      rw [card y e,choose_step,Nat.add_mul] at bad
      have sub : cov g (insert x (insert y S)) ⊆ W ∪ C ∪ L y := by
        rw [cov_insert,cov_insert]
        intro u hu
        rcases mem_union.mp hu with h|h
        · by_cases uw : u ∈ W
          · exact mem_union_left _ (mem_union_left _ uw)
          exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h,uw⟩))
        rcases mem_union.mp h with h|h
        · by_cases uw : u ∈ W
          · exact mem_union_left _ (mem_union_left _ uw)
          rcases mem_union.mp (cl_sub e h) with h|h
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h,uw⟩))
          exact mem_union_right _ (mem_sdiff.mpr ⟨h,uw⟩)
        · exact mem_union_left _ (mem_union_left _ h)
      have := card_le_card sub
      have := card_union_le (W ∪ C) (L y)
      have := card_union_le W C
      unfold b
      omega
    have dis : ∀ a ∈ nb g x, ∀ b ∈ nb g x, a ≠ b → Disjoint (L a) (L b) :=
      fun a ha b hb ne => (H.Rof_disj (mem_nb.mp ha) (mem_nb.mp hb) ne).mono
          sdiff_subset sdiff_subset
    have bound := le_card_biUnion L b (nb g x) dis many
    have empty : Disjoint (W ∪ C) ((nb g x).biUnion L) := by
      rw [Finset.disjoint_left]
      intro u hu h
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp h
      obtain ⟨hr,hn⟩ := mem_sdiff.mp hy
      obtain ⟨_,ne,na⟩ := mem_Rof.mp hr
      have eq := mem_cl.mp (mem_sdiff.mp ((mem_union.mp hu).resolve_left hn)).1
      exact eq.elim ne na
    have cap := card_le_univ ((W ∪ C) ∪ (nb g x).biUnion L)
    rw [card_union_of_disjoint empty,card_union_of_disjoint
      (show Disjoint W C from disjoint_sdiff_self_right)] at cap
    have bt := Nat.mul_le_mul_left d (show 2*q+D ≤ b+(C.card+2*S.card) by unfold b;omega)
    rw [Nat.mul_add d b,Nat.mul_comm d b] at bt
    have lb : 2*q ≤ 2*d+m := by rw [mem_low] at xl;unfold d;omega
    refine overrun H.hm H.hr H.hsize H.order hsm lb (H.maximum_twice x) hc hD ?_
    change d*(2*q+D)+C.card+W.card ≤ d*(C.card+2*S.card)+Fintype.card V
    unfold d at *
    omega
  obtain ⟨y,e,ok⟩ := good
  refine ⟨insert x (insert y S),⟨ok,?_⟩,card y e⟩
  rw [biUnion_insert,biUnion_insert,card y e,Nat.add_mul]
  have := card_union_le (nc g x) (nc g y ∪ S.biUnion (nc g))
  have := card_union_le (nc g y) (S.biUnion (nc g))
  have := hs.2
  have := H.few_regular x xl
  have := H.few_regular y (yl y e)
  omega

end Hyp
end Band
