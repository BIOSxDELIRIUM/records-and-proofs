import RamseyC4K3_UpperRegular
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! One unit past the Moore threshold. Bounds on degrees and on distant vertices.
Here k is the prospective Moore degree. The good graph itself need not be regular. -/

namespace NearMoore

open Finset LocalCount

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Hyp (g : V → V → Prop) [DecidableRel g] (k : ℕ) : Prop extends C4Free g where
  big : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 3 * k ≤ (U3 g a b c).card + 5
  k5 : 5 ≤ k
  order : Fintype.card V = k * k + 1

abbrev deg (g : V → V → Prop) [DecidableRel g] (v : V) := (nb g v).card
abbrev r (g : V → V → Prop) [DecidableRel g] (v x : V) := (Rof g v x).card
def far (g : V → V → Prop) [DecidableRel g] (v : V) :=
  RR g v \ (nb g v).biUnion (Rof g v)

variable {g : V → V → Prop} [DecidableRel g] {k : ℕ}

lemma mem_far {v z : V} : z ∈ far g v ↔ z ≠ v ∧ ¬ g v z ∧ ∀ u, g v u → ¬ g u z := by
  rw [far, mem_sdiff, mem_RR]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h⟩
    exact ⟨h₁,h₂,fun u hu huz => h (mem_biUnion.mpr ⟨u,mem_nb.mpr hu,mem_Rof.mpr ⟨huz,h₁,h₂⟩⟩)⟩
  · rintro ⟨h₁,h₂,h⟩
    refine ⟨⟨h₁,h₂⟩, fun he => ?_⟩
    obtain ⟨u,hu,huz⟩ := mem_biUnion.mp he
    exact h u (mem_nb.mp hu) (mem_Rof.mp huz).1

namespace Hyp
open C4Free

variable (H : Hyp g k)
include H

lemma flip {x y : V} (e : g x y) : g y x := H.symm _ _ e

lemma far_symm {x y : V} (h : x ∈ far g y) : y ∈ far g x := by
  obtain ⟨hne,hn,hm⟩ := mem_far.mp h
  exact mem_far.mpr ⟨hne.symm, fun h => hn (H.flip h),fun u hu hv => hm u (H.flip hv) (H.flip hu)⟩

omit H in
lemma near {x y : V} (h : x ∉ far g y) (hne : x ≠ y) (hn : ¬ g y x) :
    ∃ u, g y u ∧ g u x := by
  by_contra! hh
  exact h (mem_far.mpr ⟨hne,hn,hh⟩)

lemma budget (v : V) :
    ((nb g v).biUnion (Rof g v)).card + (far g v).card + deg g v = k * k := by
  have := card_sdiff_add_card_eq_card (B_sub (adj:=g) v (nb g v))
  have := H.card_RR v
  have := H.order
  unfold far deg
  omega

lemma budget_sum (v : V) :
    ∑ u ∈ nb g v, r g v u + (far g v).card + deg g v = k * k := by
  have h := H.budget v
  rw [card_biUnion (H.Rdisj v _ (Finset.Subset.refl _))] at h
  exact h

lemma budget_one {v x : V} (hx : g v x) (m : ℕ)
    (hu : ∀ u, g v u → u ≠ x → m ≤ r g v u) :
    r g v x + m * (deg g v - 1) + (far g v).card + deg g v ≤ k * k := by
  have e := H.B_erase v (nb g v) (Finset.Subset.refl _) (mem_nb.mpr hx)
  have a := le_card_biUnion (Rof g v) m ((nb g v).erase x)
    (H.Rdisj v _ (erase_subset _ _)) (by
      intro u h
      rw [mem_erase,mem_nb] at h
      exact hu u h.2 h.1)
  rw [card_erase_of_mem (mem_nb.mpr hx)] at a
  have := H.budget v
  unfold r deg at *
  omega

lemma pair {v u w : V} (hu : g v u) (hw : g v w) (hne : u ≠ w) :
    3*k ≤ deg g v + r g v u + r g v w + 3 := by
  have := P2 hu hw hne
  have := H.big v u w (H.ne_of_adj hu) (H.ne_of_adj hw) hne
  unfold deg r
  omega

/-- (P3) for a triple containing two adjacent neighbours `a`, `b` of `v` -/
lemma P3pair {v a b c : V} (ha : g v a) (hb : g v b) (hab : g a b) :
    (U3 g a b c).card ≤ 1 + (Mof g v c).card +
      ((Rof g v a).card + (Rof g v b).card + (Rof g v c).card) := by
  have hsub : U3 g a b c ⊆
      ({v} ∪ Mof g v c) ∪ ((Rof g v a ∪ Rof g v b) ∪ Rof g v c) := by
    intro x hx
    rw [mem_U3] at hx
    obtain ⟨hxa, hxb, -, hg⟩ := hx
    simp only [mem_union, mem_singleton, mem_Mof, mem_Rof]
    by_cases hxv : x = v
    · exact Or.inl (Or.inl hxv)
    · by_cases hvx : g v x
      · rcases hg with h | h | h
        · exact absurd (H.common_uniq (H.ne_of_adj ha) hvx h hb hab) hxb
        · exact absurd (H.common_uniq (H.ne_of_adj hb) hvx h ha (H.symm _ _ hab)) hxa
        · exact Or.inl (Or.inr ⟨h, hvx⟩)
      · rcases hg with h | h | h
        · exact Or.inr (Or.inl (Or.inl ⟨h, hxv, hvx⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨h, hxv, hvx⟩))
        · exact Or.inr (Or.inr ⟨h, hxv, hvx⟩)
  have h0 := card_le_card hsub
  have h1 := card_union_le ({v} ∪ Mof g v c) ((Rof g v a ∪ Rof g v b) ∪ Rof g v c)
  have h2 := card_union_le ({v} : Finset V) (Mof g v c)
  have h3 := card_union_le (Rof g v a ∪ Rof g v b) (Rof g v c)
  have h4 := card_union_le (Rof g v a) (Rof g v b)
  rw [card_singleton] at h2
  omega

/-- The endpoint in the degree estimate for k=5,6.
With k+3 neighbours, all but at most one branch have size k−3.
Each such branch needs a partner on a strictly larger branch. -/
lemma no_high_three (v : V) (hd : deg g v = k+3) : False := by
  have hk := H.k5
  have lb : ∀ x, g v x → k-3 ≤ r g v x := by
    intro x hx
    by_contra! hl
    have b := H.budget_one hx (k-2) (fun u hu hu' => by have := H.pair hu hx hu'; omega)
    rw [hd, show k+3-1=k+2 by omega] at b
    have e : (k-2)*(k+2)+4=k*k := by nlinarith [show k-2+2=k by omega]
    omega
  have uniq : ∀ x y, g v x → g v y → k-2 ≤ r g v x → k-2 ≤ r g v y → x = y := by
    intro x y hx hy rx ry
    by_contra hn
    have h₁ := mem_nb.mpr hx
    have h₂ : y ∈ (nb g v).erase x := mem_erase.mpr ⟨Ne.symm hn,mem_nb.mpr hy⟩
    have b := H.budget v
    rw [H.B_erase v _ (Finset.Subset.refl _) h₁,H.B_erase v _ (erase_subset _ _) h₂] at b
    have t := le_card_biUnion (Rof g v) (k-3) (((nb g v).erase x).erase y)
      (H.Rdisj v _ ((erase_subset _ _).trans (erase_subset _ _))) (by
        intro u hu
        rw [mem_erase,mem_erase,mem_nb] at hu
        exact lb u hu.2.2)
    rw [card_erase_of_mem h₂,card_erase_of_mem h₁,
      show (nb g v).card-1-1=k+1 by unfold deg at hd; omega] at t
    have e : (k-3)*(k+1)+2*k+3=k*k := by nlinarith [show k-3+3=k by omega]
    unfold deg r at *
    omega
  let L := (nb g v).filter (fun x => r g v x < k-2)
  have many : 3 ≤ L.card := by
    have e : ((nb g v).filter (fun x => ¬ r g v x < k-2)).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      rw [mem_filter,mem_nb] at hx hy
      exact uniq x y hx.1 hy.1 (le_of_not_gt hx.2) (le_of_not_gt hy.2)
    have := card_filter_add_card_filter_not (s:=nb g v) (fun x => r g v x < k-2)
    unfold L
    unfold deg at hd
    omega
  have few : ∀ x ∈ L, g v x ∧ r g v x < k-2 := by
    intro x hx
    simp only [L,mem_filter,mem_nb] at hx
    exact hx
  have partner : ∀ x ∈ L, ∃ w, g v w ∧ g x w ∧ k-2 ≤ r g v w := by
    intro x hx
    have hx' := few x hx
    obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp
      (show 1 < (L.erase x).card by rw [card_erase_of_mem hx]; omega)
    rw [mem_erase] at hy hz
    have hy' := few y hy.2
    have hz' := few z hz.2
    have hpos : 0 < (Mof g v x).card := by
      have := H.big x y z hy.1.symm hz.1.symm hyz
      have := P3 (adj:=g) v x y z
      have := H.Mof_card_le hy'.1
      have := H.Mof_card_le hz'.1
      unfold r at *
      omega
    obtain ⟨w,hw⟩ := card_pos.mp hpos
    rw [mem_Mof] at hw
    refine ⟨w,hw.2,hw.1,?_⟩
    obtain ⟨u,hu,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,w} : Finset V).card < L.card by have := card_le_two (a:=x) (b:=w); omega)
    simp only [mem_insert,mem_singleton,not_or] at ne
    have hu' := few u hu
    have b := H.P3pair (c:=u) hx'.1 hw.2 hw.1
    have := H.big x w u (H.ne_of_adj hw.1) (Ne.symm ne.1) (Ne.symm ne.2)
    have := H.Mof_card_le hu'.1
    unfold r at *
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < L.card by omega)
  obtain ⟨w,hw,hxw,rw⟩ := partner x hx
  obtain ⟨u,hu,hyu,ru⟩ := partner y hy
  have he := uniq w u hw hu rw ru
  subst u
  exact hxy (H.common_uniq (H.ne_of_adj hw) (few x hx).1 (H.flip hxw)
    (few y hy).1 (H.flip hyu))

lemma maxD (v : V) : deg g v ≤ k + 1 := by
  have hk := H.k5
  have hn := H.order
  by_contra! h
  by_cases high : k + 4 ≤ deg g v
  · have b := H.budget_triple v (p:=k-2) (m:=3*k-9) (by unfold deg at high; omega)
      (fun a b c ha hb hc hab hac hbc => by
        have := P3 (adj:=g) v a b c
        have := H.big a b c hab hac hbc
        have := H.Mof_card_le ha
        have := H.Mof_card_le hb
        have := H.Mof_card_le hc
        omega) (by omega) (by omega)
    have h1 : k - 2 - 1 + 3 = k := by omega
    have h2 : deg g v - 3 + 3 = deg g v := by omega
    have h3 := Nat.mul_le_mul_right (k-2-1) (show k+1 ≤ deg g v - 3 by omega)
    unfold deg at *
    nlinarith only [hk, hn, b, high, h1, h2, h3, show 3*k-9+9=3*k by omega]
  have ne : deg g v ≠ k+3 := H.no_high_three v
  have hd : deg g v = k+2 := by omega
  have f : ∀ x, g v x → k-2 ≤ r g v x := by
    intro x hx
    by_contra! hlow
    have b := H.budget_one hx (k - 2) (fun u hu hux => by
      have := H.pair hu hx hux
      omega)
    rw [hd, show k + 2 - 1 = k + 1 by omega] at b
    have e : (k-2) * (k+1) + k+2 = k*k := by nlinarith [show k-2+2=k by omega]
    have hx0 : r g v x = 0 := by omega
    have c := H.budget_one hx k (fun u hu hux => by
      have := H.pair hu hx hux
      omega)
    rw [hd, show k + 2 - 1 = k + 1 by omega, Nat.mul_add, Nat.mul_one] at c
    omega
  have b := C4Free.budget H.toC4Free v (nb g v) (Finset.Subset.refl _) (k-2)
    (fun u hu => f u (mem_nb.mp hu))
  unfold deg at hd
  rw [hd] at b
  nlinarith only [hk, hn, b, show k-2+2=k by omega]

lemma lowerC {c x : V} (hc : deg g c = k+1) (hx : g c x) : k-2 ≤ r g c x := by
  by_contra! hl
  have hk := H.k5
  have b := H.budget_one hx (k-1) (fun u hu hn => by
    have := H.pair hu hx hn
    omega)
  rw [hc, Nat.add_sub_cancel] at b
  nlinarith [show k-1+1=k by omega]

lemma upperC {c x : V} (hc : deg g c = k+1) (hx : g c x) :
    r g c x + (far g c).card ≤ k-1 := by
  have hk := H.k5
  have b := H.budget_one hx (k-2) (fun u hu _ => H.lowerC hc hu)
  rw [hc,Nat.add_sub_cancel] at b
  have e : (k-2)*k + 2*k = k*k := by nlinarith [show k-2+2=k by omega]
  omega

lemma oneC {c x y : V} (hc : deg g c = k+1) (hx : g c x) (hy : g c y)
    (ex : k-1 ≤ r g c x) (ey : k-1 ≤ r g c y) : x = y := by
  by_contra hxy
  have hk := H.k5
  have hxc : x ∈ nb g c := mem_nb.mpr hx
  have hyc : y ∈ (nb g c).erase x := mem_erase.mpr ⟨Ne.symm hxy,mem_nb.mpr hy⟩
  have b := H.budget c
  rw [H.B_erase c _ (Finset.Subset.refl _) hxc,H.B_erase c _ (erase_subset _ _) hyc] at b
  have e := le_card_biUnion (Rof g c) (k-2) (((nb g c).erase x).erase y)
    (H.Rdisj c _ ((erase_subset _ _).trans (erase_subset _ _))) (by
      intro u hu
      rw [mem_erase,mem_erase,mem_nb] at hu
      exact H.lowerC hc hu.2.2)
  rw [card_erase_of_mem hyc,card_erase_of_mem hxc,
    show (nb g c).card - 1 - 1 = k-1 by unfold deg at hc; omega] at e
  have ee : (k-2)*(k-1) + 3*k = k*k+2 := by nlinarith [show k-2+2=k by omega,show k-1+1=k by omega]
  unfold r deg at *
  omega

lemma lowerB {v x : V} (hv : deg g v = k) (hx : g v x) : k-2 ≤ r g v x := by
  by_contra! hl
  have hk := H.k5
  have b := H.budget_one hx k (fun u hu hn => by
    have := H.pair hu hx hn
    omega)
  rw [hv] at b
  have e : k*(k-1)+k=k*k := by nlinarith [show k-1+1=k by omega]
  have hx0 : r g v x = 0 := by omega
  have a := H.budget_one hx (k+1) (fun u hu hn => by
    have := H.pair hu hx hn
    omega)
  rw [hv,Nat.add_mul,Nat.one_mul] at a
  omega

lemma farB {v : V} (hv : deg g v = k) : (far g v).card ≤ 1 := by
  have hk := H.k5
  have e : (k-1)*(k-1)+2*k=k*k+1 := by nlinarith [show k-1+1=k by omega]
  by_cases hl : ∃ x, g v x ∧ r g v x < k-1
  · obtain ⟨x,hx,hl⟩ := hl
    have b := H.budget_one hx (k-1) (fun u hu hn => by
      have := H.pair hu hx hn
      omega)
    have := H.lowerB hv hx
    rw [hv] at b
    omega
  · push Not at hl
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb g v).card by unfold deg at hv; omega)
    have b := H.budget_one (mem_nb.mp hx) (k-1) (fun u hu _ => hl u hu)
    have := hl x (mem_nb.mp hx)
    rw [hv] at b
    omega

lemma very_low (v : V) (hl : deg g v ≤ 1) : False := by
  have hk := H.k5
  have hn := H.order
  have hbig : 2 < Fintype.card V := by nlinarith
  have pick (x : V) : ∃ y, y ≠ v ∧ y ≠ x := by
    obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v,x} : Finset V).card < (univ : Finset V).card by
        rw [card_univ]; have := card_le_two (a:=v) (b:=x); omega)
    simp only [mem_insert,mem_singleton,not_or] at hy
    exact ⟨y,hy⟩
  have he : ∃ x y, x ≠ v ∧ y ≠ v ∧ g x y ∧ (∀ w, g v w → w = x) := by
    by_cases ha : ∃ x, g v x
    · obtain ⟨x,hx⟩ := ha
      have hxv := (H.ne_of_adj hx).symm
      have one : ∀ w, g v w → w = x :=
        fun w hw => card_le_one.mp hl w (mem_nb.mpr hw) x (mem_nb.mpr hx)
      by_cases hy : ∃ y, y ≠ v ∧ g x y
      · obtain ⟨y,hy,e⟩ := hy
        exact ⟨x,y,hxv,hy,e,one⟩
      · push Not at hy
        obtain ⟨y,hyv,hyx⟩ := pick x
        have b := H.big v x y hxv.symm hyv.symm hyx.symm
        have sub : U3 g v x y ⊆ nb g y := by
          intro z hz
          obtain ⟨hzv,hzx,-,h⟩ := mem_U3.mp hz
          rcases h with h|h|h
          · exact (hzx (one z h)).elim
          · exact (hy z hzv h).elim
          · exact mem_nb.mpr h
        have := card_le_card sub
        have := H.maxD y
        unfold deg at *
        omega
    · push Not at ha
      obtain ⟨x,hx⟩ := card_pos.mp
        (show 0 < ((univ : Finset V).erase v).card by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
      have hxv := (mem_erase.mp hx).1
      obtain ⟨y,hyv,hyx⟩ := pick x
      have b := H.big v x y hxv.symm hyv.symm hyx.symm
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (U3 g v x y).card by omega)
      obtain ⟨hzv,-,-,h⟩ := mem_U3.mp hz
      rcases h with h|h|h
      · exact (ha z h).elim
      · exact ⟨x,z,hxv,hzv,h,fun w e => (ha w e).elim⟩
      · exact ⟨y,z,hyv,hzv,h,fun w e => (ha w e).elim⟩
  obtain ⟨x,y,hx,hy,exy,hv⟩ := he
  have b := H.big v x y hx.symm hy.symm (H.ne_of_adj exy)
  have sub : U3 g v x y ⊆ (nb g x).erase y ∪ Rof g x y := by
    intro z hz
    obtain ⟨-,hzx,hzy,h⟩ := mem_U3.mp hz
    simp only [mem_union,mem_erase,mem_nb,mem_Rof]
    by_cases e : g x z
    · exact Or.inl ⟨hzy,e⟩
    · rcases h with h|h|h
      · exact (hzx (hv z h)).elim
      · exact (e h).elim
      · exact Or.inr ⟨h,hzx,e⟩
  have := card_le_card sub
  have := card_union_le ((nb g x).erase y) (Rof g x y)
  have := card_erase_add_one (mem_nb.mpr exy)
  have := H.maxD x
  have := H.maxD y
  have := H.r_succ_le exy
  by_cases hd : deg g x = k+1
  · have := H.upperC hd exy
    unfold deg r at *
    omega
  · unfold deg at *
    omega

lemma minD (v : V) : k-1 ≤ deg g v := by
  by_contra! h
  have h2 : 1 < deg g v := by
    by_contra! a
    exact H.very_low v a
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h2
  rw [mem_nb] at hx hy
  have b := H.pair hx hy hxy
  have f : ∀ u, g v u → r g v u < k := by
    intro u hu
    by_contra! hr
    have hm := H.maxD u
    have hl := H.r_succ_le hu
    have hc : deg g u = k+1 := by unfold deg r at *; omega
    have := H.lowerC hc (H.flip hu)
    have := H.r_succ_le (H.flip hu)
    unfold deg r at *
    omega
  have := f x hx
  have := f y hy
  omega

lemma lower {v x : V} (hx : g v x) : k-2 ≤ r g v x := by
  have hu := H.maxD v
  have hl := H.minD v
  by_cases hc : deg g v = k+1
  · exact H.lowerC hc hx
  by_cases hb : deg g v = k
  · exact H.lowerB hb hx
  have hk := H.k5
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((nb g v).erase x).card by
    rw [card_erase_of_mem (mem_nb.mpr hx)]; unfold deg at *; omega)
  rw [mem_erase,mem_nb] at hy
  have := H.pair hy.2 hx hy.1
  have := H.maxD y
  have := H.r_succ_le hy.2
  unfold deg r at *
  omega

lemma farC {v : V} (hv : deg g v = k+1) : (far g v).card ≤ 1 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb g v).card by unfold deg at hv; omega)
  have := H.upperC hv (mem_nb.mp hx)
  have := H.lowerC hv (mem_nb.mp hx)
  have := H.k5
  omega

lemma r_tri {v x z : V} (hx : g v x) (hz : g v z) (hxz : g x z) :
    deg g x = r g v x + 2 := by
  have := H.Mof_card_eq hx hz hxz
  have := H.deg_eq hx
  unfold deg r
  omega

lemma r_free {v x : V} (hx : g v x) (hf : ∀ z, g v z → ¬g x z) :
    deg g x = r g v x + 1 := by
  have h : Mof g v x = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    exact hf z (mem_Mof.mp hz).2 (mem_Mof.mp hz).1
  have := H.deg_eq hx
  rw [h,card_empty] at this
  unfold deg r
  omega

lemma noAtri {v x z : V} (hx : g v x) (hz : g v z) (hxz : g x z) :
    k ≤ deg g v := by
  have := H.r_tri (H.flip hx) hxz hz
  have := H.lower (H.flip hx)
  omega

lemma low_r {v a : V} (ha : deg g a = k-1) (e : g v a) : r g v a = k-2 := by
  have := H.r_succ_le e
  have := H.lower e
  unfold deg r at *
  omega

lemma oneA {v x y : V} (hv : deg g v ≤ k) (hx : g v x) (hy : g v y)
    (ax : deg g x = k-1) (ay : deg g y = k-1) : x = y := by
  by_contra hn
  have := H.pair hx hy hn
  have := H.low_r ax hx
  have := H.low_r ay hy
  have := H.k5
  omega

end Hyp
end NearMoore
