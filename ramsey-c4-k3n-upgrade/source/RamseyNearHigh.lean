import RamseyNearTriangles

/-! Exclude degree k+1. The argument does not require any automorphisms or degree parity. -/

namespace NearMoore
open Finset LocalCount

namespace Hyp
variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]
  {k : ℕ} (H : Hyp g k)
include H

lemma far_const {v : V} (m : ℕ) (h : ∀ w, g v w → r g v w = m) :
    m * deg g v + (far g v).card + deg g v = k*k := by
  have b := H.budget v
  rw [card_biUnion_eq_mul (Rof g v) m _ (H.Rdisj v _ (Finset.Subset.refl _))
    (fun w hw => h w (mem_nb.mp hw))] at b
  exact b

lemma fullB {v : V} (hv : deg g v = k) (h : ∀ w, g v w → deg g w = k) :
    far g v = ∅ := by
  have hk := H.k5
  have b := H.far_const (v:=v) (k-1) (fun w hw => by
    have := h w hw
    have := H.r_free hw (fun x hx hwx => H.noBBtri hv (h w hw) hx hw (H.flip hwx))
    omega)
  rw [hv] at b
  have e : (k-1)*k+k=k*k := by nlinarith [show k-1+1=k by omega]
  exact card_eq_zero.mp (by omega)

lemma cover_low {v : V} (hv : deg g v = k) (h : ∀ w, g v w → deg g w = k) :
    (low g k).card ≤ k := by
  have hk := H.k5
  suffices hcap : (low g k).card ≤ deg g v by rwa [hv] at hcap
  change (low g k).card ≤ (nb g v).card
  apply fit g
  · intro a ha
    rw [mem_low] at ha
    have hne : a ≠ v := by rintro rfl; omega
    have nh : ¬g v a := fun e => by have := h a e; omega
    obtain ⟨w,hw,ha'⟩ := near (show a ∉ far g v by rw [H.fullB hv h]; simp) hne nh
    exact ⟨w,mem_nb.mpr hw,H.flip ha'⟩
  · intro x hx y hy w hw ex ey
    exact H.oneA (h w (mem_nb.mp hw)).le (H.flip ex) (H.flip ey) (mem_low.mp hx) (mem_low.mp hy)

/-- Distinct high vertices are adjacent. A nonadjacent high vertex would have to reach
too many low vertices through too few branches. -/
lemma highs_adj {c d : V} (hc : deg g c = k+1) (hd : deg g d = k+1) (hne : c ≠ d) :
    g c d := by
  by_contra hn
  have hk := H.k5
  let S := nb g d ∩ low g k
  have small : (S ∩ nb g c).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    have hx' := mem_inter.mp hx
    have hy' := mem_inter.mp hy
    exact H.common_uniq hne (mem_nb.mp hx'.2) (mem_nb.mp (mem_inter.mp hx'.1).1)
      (mem_nb.mp hy'.2) (mem_nb.mp (mem_inter.mp hy'.1).1)
  have fit' : ((S \ nb g c) \ far g c).card ≤ (nb g c \ low g k).card := by
    apply fit g
    · intro a ha
      simp only [S,mem_sdiff,mem_inter,mem_nb,mem_low] at ha
      have hac : a ≠ c := by rintro rfl; omega
      obtain ⟨u,hu,eu⟩ := near ha.2 hac ha.1.2
      exact ⟨u,mem_sdiff.mpr ⟨mem_nb.mpr hu,fun ul => H.noAA (mem_low.mp ul) ha.1.1.2 eu⟩,H.flip eu⟩
    · intro x hx y hy z hz ex ey
      simp only [S,mem_sdiff,mem_inter,mem_nb,mem_low] at hx hy hz
      have hzd : z ≠ d := by rintro rfl; exact hn hz.1
      exact H.common_uniq hzd (H.flip ex) hx.1.1.1 (H.flip ey) hy.1.1.1
  have total : k-1 ≤ S.card := H.high_many d hd
  have := H.high_many c hc
  have := card_sdiff_add_card_inter S (nb g c)
  have := card_sdiff_add_card_inter (S \ nb g c) (far g c)
  have := card_sdiff_add_card_inter (nb g c) (low g k)
  have b : ((S \ nb g c) ∩ far g c).card ≤ 1 :=
    (card_le_card inter_subset_right).trans (H.farC hc)
  by_cases hf : far g c = ∅
  · have ee : ((S \ nb g c) ∩ far g c).card = 0 := by rw [hf,inter_empty,card_empty]
    unfold deg at hc
    omega
  · have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hf)
    have e : nb g c \ low g k = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro u hu
      simp only [mem_sdiff,mem_nb,mem_low] at hu
      have := H.upperC hc hu.1
      have := H.minD u
      have := H.deg_eq hu.1
      have he : (Mof g c u).card = 0 := by
        by_contra hn'
        obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero hn')
        rw [mem_Mof] at hz
        have hu' : deg g u = k := by have := H.Mof_card_le hu.1; unfold deg r at *; omega
        obtain ⟨w,hw,hwc,-⟩ := H.highB hc hu' hu.1 (by omega)
        have := H.upperC hc hwc
        have := (H.cc_info hc hw hwc).1
        omega
      unfold deg r at *
      omega
    rw [e,card_empty] at fit'
    omega

lemma noCC {c d : V} (hc : deg g c = k+1) (hd : deg g d = k+1) (e : g c d) : False := by
  have hk := H.k5
  have df := (H.cc_info hd hc (H.flip e)).2.1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb g c ∩ low g k).card by
    have := H.high_many c hc; omega)
  simp only [mem_inter,mem_nb,mem_low] at ha
  have had : ¬g d a := fun h => by
    have := H.noAtri (H.flip ha.1) (H.flip h) e
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((nb g a).erase c).card by
    rw [card_erase_of_mem (mem_nb.mpr (H.flip ha.1))]
    unfold deg at ha
    omega)
  rw [mem_erase,mem_nb] at hz
  have hzc : ¬g c z := fun h => by
    have := H.noAtri (H.flip ha.1) hz.2 h
    omega
  have hzd : z ≠ d := by rintro rfl; exact had (H.flip hz.2)
  have hdz : ¬g d z := fun h => H.noC4 c a z d hz.1.symm
    (show a ≠ d by rintro rfl; omega) ha.1 hz.2 (H.flip h) (H.flip e)
  have zB : deg g z ≤ k := by
    have := H.maxD z
    by_contra! h
    exact hzc (H.highs_adj hc (by omega : deg g z = k+1) hz.1.symm)
  obtain ⟨w,hdw,hwz⟩ := near (show z ∉ far g d by rw [df]; simp) hzd hdz
  have hwc : w ≠ c := by rintro rfl; exact hzc hwz
  have hcw : ¬g c w := fun h => H.noC4 c w z a hz.1.symm
    (show w ≠ a by rintro rfl; exact had hdw) h hwz (H.flip hz.2) (H.flip ha.1)
  have hw := H.high_rest hd hc (H.flip e) hdw hwc hcw
  have hwa := H.oneA zB (H.flip hwz) (H.flip hz.2) hw ha.2
  exact had (hwa ▸ hdw)

lemma onlyC {c d : V} (hc : deg g c = k+1) (hd : deg g d = k+1) : c = d := by
  by_contra h
  exact H.noCC hc hd (H.highs_adj hc hd h)

lemma noTri {a b c : V} (e : g a b) (f : g b c) (h : g c a) : False := by
  have aa := H.noAtri e (H.flip h) f
  have ab := H.noAtri f (H.flip e) h
  have ac := H.noAtri h (H.flip f) e
  have := H.maxD a
  have := H.maxD b
  have := H.maxD c
  by_cases ha : deg g a = k
  · by_cases hb : deg g b = k
    · exact H.noBBtri ha hb (H.flip h) e (H.flip f)
    · have hc : deg g c = k := by
        by_contra hn
        exact H.noCC (by omega : deg g b = k+1) (by omega : deg g c = k+1) f
      exact H.noBBtri ha hc e (H.flip h) f
  · have hb : deg g b = k := by
      by_contra hn
      exact H.noCC (by omega : deg g a = k+1) (by omega : deg g b = k+1) e
    have hc : deg g c = k := by
      by_contra hn
      exact H.noCC (by omega : deg g c = k+1) (by omega : deg g a = k+1) h
    exact H.noBBtri hb hc (H.flip e) f (H.flip h)

lemma r_plain {v w : V} (e : g v w) : deg g w = r g v w + 1 :=
  H.r_free e (fun _ h h' => H.noTri e h' (H.flip h))

lemma two_neighbours {v x y : V} (hv : deg g v = k+1) (ex : g v x) (ey : g v y)
    (ax : deg g x ≠ k-1) (ay : deg g y ≠ k-1) : x = y := by
  have := H.r_plain ex
  have := H.r_plain ey
  have := H.minD x
  have := H.minD y
  exact H.oneC hv ex ey (by omega) (by omega)

lemma allB_outside {v c : V} (hc : deg g c = k+1) (hn : ¬g v c)
    (h : ∀ x, g v x → deg g x ≠ k-1) : ∀ x, g v x → deg g x = k := by
  intro x ex
  have hx : deg g x ≠ k+1 := fun he => hn (H.onlyC he hc ▸ ex)
  have := h x ex
  have := H.minD x
  have := H.maxD x
  omega

lemma high_with_B {c b : V} (hc : deg g c = k+1) (hb : deg g b = k) (e : g c b) :
    False := by
  have hk := H.k5
  have hrc := H.r_plain e
  have fc : far g c = ∅ := by
    have := H.upperC hc e
    exact card_eq_zero.mp (by omega)
  have rest : ∀ u ∈ (nb g c).erase b, u ∈ low g k := by
    intro u hu
    rw [mem_erase,mem_nb] at hu
    rw [mem_low]
    by_contra h
    exact hu.1 (H.two_neighbours hc hu.2 e h (by omega))
  have ec := H.flip e
  obtain ⟨a,ea,ha⟩ : ∃ a, g b a ∧ deg g a = k-1 := by
    by_contra! hall
    have up := H.budget_one ec (k-1) (fun u hu _ => by
      have := H.r_plain hu
      have := hall u hu
      have := H.minD u
      omega)
    have := H.r_plain ec
    rw [hb] at up
    have e1 : (k-1)*(k-1)+2*k=k*k+1 := by nlinarith [show k-1+1=k by omega]
    omega
  have hca : ¬g c a := fun h => H.noTri e ea (H.flip h)
  have large : k+1 ≤ (low g k).card := by
    have hsub : insert a ((nb g c).erase b) ⊆ low g k :=
      insert_subset (mem_low.mpr ha) rest
    have t := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hca]),card_erase_of_mem (mem_nb.mpr e)] at t
    unfold deg at hc
    omega
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,c} : Finset V).card < (nb g b).card by
      have := card_le_two (a:=a) (b:=c)
      unfold deg at hb
      omega)
  rw [mem_nb] at hz
  simp only [mem_insert,mem_singleton,not_or] at hz'
  have zB : deg g z = k := by
    have hl : deg g z ≠ k-1 := fun h => hz'.1 (H.oneA hb.le hz ea h ha)
    have hu : deg g z ≠ k+1 := fun h => hz'.2 (H.onlyC h hc)
    have := H.minD z
    have := H.maxD z
    omega
  have zn : ¬g z c := fun h => H.noTri e hz h
  have allB := H.allB_outside hc zn (fun x ex ax => by
    have hxc : x ≠ c := by rintro rfl; omega
    have hcx : ¬g c x := fun h => H.noC4 c b z x (Ne.symm hz'.2)
      (show b ≠ x by rintro rfl; omega) e hz ex (H.flip h)
    obtain ⟨u,hu,hux⟩ := near (show x ∉ far g c by rw [fc]; simp) hxc hcx
    have eq : u = b := by
      by_contra h
      exact H.noAA (mem_low.mp (rest u (mem_erase.mpr ⟨h,mem_nb.mpr hu⟩))) ax hux
    subst u
    exact H.noTri hz ex (H.flip hux))
  have := H.cover_low zB allB
  omega

lemma noC (c : V) (hc : deg g c = k+1) : False := by
  have hk := H.k5
  have allA : ∀ u, g c u → deg g u = k-1 := by
    intro u hu
    have := H.minD u
    have := H.maxD u
    have h : deg g u ≠ k+1 := fun h => H.noCC hc h hu
    by_contra hn
    exact H.high_with_B hc (by omega : deg g u = k) hu
  have enough : k+1 ≤ (low g k).card := by
    rw [← hc]
    exact card_le_card (show nb g c ⊆ low g k from fun u hu => mem_low.mpr (allA u (mem_nb.mp hu)))
  have everyB : ∀ z, deg g z = k → ∃ x, g z x ∧ deg g x = k-1 := by
    intro z hz
    have nz : ¬g z c := fun e => by have := allA z (H.flip e); omega
    by_contra! h
    have := H.cover_low hz (H.allB_outside hc nz h)
    omega
  have ff : (far g c).card = 1 := by
    have b := H.far_const (v:=c) (k-2) (fun u hu => H.low_r (allA u hu) hu)
    rw [hc] at b
    have e : (k-2)*(k+1)+k+2=k*k := by nlinarith [show k-2+2=k by omega]
    omega
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (far g c).card by omega)
  obtain ⟨hfc,hn,hfar⟩ := mem_far.mp hf
  have near_f : ∀ z, g f z → ∃ u, g c u ∧ g u z := by
    intro z ez
    have hz : z ∉ far g c := fun h =>
      H.ne_of_adj ez (card_le_one.mp ff.le f hf z h)
    have hzc : z ≠ c := by rintro rfl; exact hn (H.flip ez)
    exact near hz hzc (fun h => hfar z h (H.flip ez))
  have af : deg g f = k-1 := by
    have h : deg g f ≠ k+1 := fun h => hfc (H.onlyC h hc)
    have := H.minD f
    have := H.maxD f
    by_contra h'
    obtain ⟨z,ez,az⟩ := everyB f (by omega)
    obtain ⟨u,hu,eu⟩ := near_f z ez
    exact H.noAA (allA u hu) az eu
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nb g f).card by unfold deg at af; omega)
  rw [mem_nb] at hz
  obtain ⟨u,hu,eu⟩ := near_f z hz
  have bz : deg g z ≤ k := by
    have h : deg g z ≠ k+1 := fun h => hn (H.onlyC h hc ▸ H.flip hz)
    have := H.maxD z
    omega
  exact hn ((H.oneA bz (H.flip eu) (H.flip hz) (allA u hu) af) ▸ hu)

lemma casesD (x : V) : deg g x = k-1 ∨ deg g x = k := by
  have := H.maxD x
  have := H.minD x
  have ne : deg g x ≠ k+1 := H.noC x
  have := H.k5
  omega

end Hyp
end NearMoore
