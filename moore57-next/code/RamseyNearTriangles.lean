import RamseyNearBounds

/-! Branch matchings exclude triangles with two middle-degree vertices.
A high vertex has at least k−1 low neighbours. -/

namespace NearMoore

open Finset LocalCount

variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g] {k : ℕ}

def low (g : V → V → Prop) [DecidableRel g] (k : ℕ) : Finset V :=
  univ.filter (fun x => deg g x = k-1)

omit [DecidableEq V] in
@[simp] lemma mem_low {x : V} : x ∈ low g k ↔ deg g x = k-1 := by simp [low]

/-- A finite relation with at least one image per element and at most one preimage. -/
lemma fit {α β : Type*} {s : Finset α} {t : Finset β} (p : α → β → Prop)
    (total : ∀ x ∈ s, ∃ y ∈ t, p x y)
    (inj : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ t, p x z → p y z → x = y) :
    s.card ≤ t.card := by
  have hf : ∀ x : s, ∃ y : t, p x y := by
    intro x
    obtain ⟨y,hy,h⟩ := total x x.property
    exact ⟨⟨y,hy⟩,h⟩
  choose f h using hf
  apply card_le_card_of_injective (f:=f)
  intro x y eq
  apply Subtype.ext
  have h' := h x
  rw [eq] at h'
  exact inj x x.property y y.property (f y) (f y).property h' (h y)

namespace Hyp
variable (H : Hyp g k)
include H

/-- If the x-branch has no vertex far from y, it injects into the portion of the
y-branch which is not far from x. -/
lemma branch_match {u x y : V} (hx : g u x) (hy : g u y) (hne : x ≠ y)
    (hn : ¬ g x y) (h : ∀ w ∈ Rof g u x, w ∉ far g y) :
    r g u x ≤ (Rof g u y \ far g x).card := by
  apply fit g
  · intro w hw
    obtain ⟨hxw,hwu,huw⟩ := mem_Rof.mp hw
    have hwy : w ≠ y := fun e => hn (e ▸ hxw)
    have hyw : ¬g y w := fun e =>
      hne (H.common_uniq hwu (H.flip hxw) hx (H.flip e) hy)
    obtain ⟨z,hyz,hzw⟩ := near (h w hw) hwy hyw
    have hz : z ≠ u := by rintro rfl; exact huw hzw
    have huz : ¬g u z := by
      intro e
      have ex := H.common_uniq hwu (H.flip hxw) hx (H.flip hzw) e
      exact hn (ex.symm ▸ H.flip hyz)
    exact ⟨z,mem_sdiff.mpr ⟨mem_Rof.mpr ⟨hyz,hz,huz⟩,fun hf =>
      (mem_far.mp hf).2.2 w hxw (H.flip hzw)⟩, H.flip hzw⟩
  · intro a ha b hb z hz haz hbz
    have hzx : x ≠ z := by
      rintro rfl
      exact hn (H.flip (mem_Rof.mp (mem_sdiff.mp hz).1).1)
    exact H.common_uniq hzx (mem_Rof.mp ha).1 (H.flip haz) (mem_Rof.mp hb).1 (H.flip hbz)

lemma branch_far {u x y : V} (hx : g u x) (hy : g u y) (hne : x ≠ y)
    (hn : ¬g x y) (h : r g u y < r g u x) : ∃ w ∈ Rof g u x, w ∈ far g y := by
  by_contra! hf
  exact h.not_ge ((H.branch_match hx hy hne hn hf).trans (card_le_card sdiff_subset))

/-- At a triangle ucy, u and y cannot both have degree k, regardless of d(c). -/
lemma noBBtri {u c y : V} (hu : deg g u = k) (hy : deg g y = k)
    (hc : g u c) (hey : g u y) (hcy : g c y) : False := by
  have hr := H.r_tri hey hc (H.flip hcy)
  have hk := H.k5
  have f : ∀ x ∈ nb g u \ {c,y}, ∃ w ∈ Rof g u x, w ∈ far g y := by
    intro x hx
    simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,not_or] at hx
    have hn : ¬g x y := fun h =>
      hx.2.1 (H.common_uniq (H.ne_of_adj hey) hx.1 (H.flip h) hc (H.flip hcy))
    exact H.branch_far hx.1 hey hx.2.2 hn (by have := H.pair hx.1 hey hx.2.2; omega)
  have e : (nb g u \ {c,y}).card ≤ (far g y).card := by
    apply fit (fun x w => w ∈ Rof g u x)
    · intro x hx
      obtain ⟨w,hw,h⟩ := f x hx
      exact ⟨w,h,hw⟩
    · intro x hx z hz w _ h₁ h₂
      exact H.common_uniq (mem_Rof.mp h₁).2.1 (H.flip (mem_Rof.mp h₁).1)
        (mem_nb.mp (mem_sdiff.mp hx).1) (H.flip (mem_Rof.mp h₂).1) (mem_nb.mp (mem_sdiff.mp hz).1)
  have := H.farB hy
  have := card_sdiff_add_card_inter (nb g u) {c,y}
  have l := (card_le_card (inter_subset_right (s₁:=nb g u) (s₂:=({c,y} : Finset V)))).trans card_le_two
  unfold deg at hu
  omega

lemma cc_info {c d : V} (hc : deg g c = k+1) (hd : deg g d = k+1) (e : g c d) :
    r g c d = k-1 ∧ far g c = ∅ ∧ ∃ b, g c b ∧ g d b ∧ deg g b = k := by
  have hk := H.k5
  have he := H.upperC hc e
  have he' : k-1 ≤ r g c d := by
    have := H.Mof_card_le e
    have := H.deg_eq e
    unfold deg r at *
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (Mof g c d).card by
    have := H.deg_eq e
    unfold deg r at *
    omega)
  rw [mem_Mof] at hb
  have lo := H.noAtri (H.flip hb.2) (H.flip hb.1) e
  have up := H.maxD b
  have rb := H.r_tri hb.2 e (H.flip hb.1)
  refine ⟨by omega,card_eq_zero.mp (by omega),b,hb.2,hb.1,?_⟩
  by_contra h
  exact H.ne_of_adj hb.1 (H.oneC hc e hb.2 he' (by omega))

lemma highB {c b : V} (_hc : deg g c = k+1) (hb : deg g b = k)
    (e : g c b) (lowr : r g c b < k-1) :
    ∃ d, deg g d = k+1 ∧ g c d ∧ g b d := by
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (Mof g c b).card by
    have := H.deg_eq e
    unfold deg r at *
    omega)
  rw [mem_Mof] at hd
  have hi := H.maxD d
  have lo := H.noAtri (H.flip hd.1) (H.flip hd.2) (H.flip e)
  have ne : deg g d ≠ k := fun h => H.noBBtri hb h (H.flip e) hd.1 hd.2
  exact ⟨d,by omega,hd.2,hd.1⟩

lemma high_rest {c d x : V} (hc : deg g c = k+1) (hd : deg g d = k+1)
    (e : g c d) (hx : g c x) (hxd : x ≠ d) (hn : ¬g d x) : deg g x = k-1 := by
  have hk := H.k5
  have hr : r g c x < k-1 :=
    lt_of_not_ge fun h => hxd (H.oneC hc hx e h (H.cc_info hc hd e).1.ge)
  have hmin := H.minD x
  have hmax := H.maxD x
  by_contra h
  by_cases hcx : deg g x = k+1
  · have := (H.cc_info hc hcx hx).1
    omega
  obtain ⟨z,hz,hcz,hxz⟩ := H.highB hc (by omega : deg g x = k) hx hr
  have he := H.oneC hc hcz e (H.cc_info hc hz hcz).1.ge (H.cc_info hc hd e).1.ge
  exact hn (he ▸ H.flip hxz)

lemma high_many (c : V) (hc : deg g c = k+1) :
    k-1 ≤ (nb g c ∩ low g k).card := by
  have hk := H.k5
  have total := card_sdiff_add_card_inter (nb g c) (low g k)
  unfold deg at hc
  suffices h : (nb g c \ low g k).card ≤ 2 by omega
  by_cases he : ∃ d, g c d ∧ deg g d = k+1
  · obtain ⟨d,e,hd⟩ := he
    obtain ⟨-, -, b,hb,hdb,-⟩ := H.cc_info hc hd e
    refine le_trans (card_le_card (t:=({d,b} : Finset V)) ?_) card_le_two
    intro x hx
    simp only [mem_sdiff,mem_nb,mem_low] at hx
    rw [mem_insert,mem_singleton]
    by_cases eq : x = d
    · exact Or.inl eq
    have ex : g d x := by
      by_contra h
      exact hx.2 (H.high_rest hc hd e hx.1 eq h)
    exact Or.inr (H.common_uniq (H.ne_of_adj e) hx.1 ex hb hdb)
  · push Not at he
    have f : ∀ x ∈ nb g c \ low g k, k-1 ≤ r g c x := by
      intro x hx
      simp only [mem_sdiff,mem_nb,mem_low] at hx
      have := he x hx.1
      have := H.minD x
      have := H.maxD x
      by_contra! h
      obtain ⟨z,hz,hcz,-⟩ := H.highB hc (by omega : deg g x = k) hx.1 h
      exact he z hcz hz
    suffices h : (nb g c \ low g k).card ≤ 1 by omega
    rw [card_le_one]
    intro x hx y hy
    exact H.oneC hc (mem_nb.mp (mem_sdiff.mp hx).1) (mem_nb.mp (mem_sdiff.mp hy).1)
      (f x hx) (f y hy)

lemma noAA {x y : V} (ax : deg g x = k-1) (ay : deg g y = k-1) (e : g x y) : False := by
  have hk := H.k5
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((nb g x).erase y).card by
    rw [card_erase_of_mem (mem_nb.mpr e)]
    unfold deg at ax
    omega)
  rw [mem_erase,mem_nb] at hc
  have he : deg g c = k+1 := by
    have := H.pair hc.2 e hc.1
    have := H.low_r ay e
    have := H.r_succ_le hc.2
    have := H.maxD c
    unfold deg r at *
    omega
  have hmany := H.high_many c he
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (nb g c ∩ low g k).card by
      have := card_le_two (a:=x) (b:=y)
      omega)
  simp only [mem_inter,mem_nb,mem_low] at hz
  simp only [mem_insert,mem_singleton,not_or] at hz'
  have sub : U3 g x y z ⊆ (nb g x).erase y ∪ (nb g y).erase x ∪ (nb g z).erase c := by
    intro u hu
    obtain ⟨hux,huy,-,h⟩ := mem_U3.mp hu
    simp only [mem_union,mem_erase,mem_nb]
    rcases h with h|h|h
    · exact Or.inl (Or.inl ⟨huy,h⟩)
    · exact Or.inl (Or.inr ⟨hux,h⟩)
    · by_cases eq : u = c
      · subst u
        exact Or.inl (Or.inl hc)
      · exact Or.inr ⟨eq,h⟩
  have := card_le_card sub
  have := card_union_le ((nb g x).erase y ∪ (nb g y).erase x) ((nb g z).erase c)
  have := card_union_le ((nb g x).erase y) ((nb g y).erase x)
  have := H.big x y z (H.ne_of_adj e) (Ne.symm hz'.1) (Ne.symm hz'.2)
  have := card_erase_add_one (mem_nb.mpr e)
  have := card_erase_add_one (mem_nb.mpr (H.flip e))
  have := card_erase_add_one (mem_nb.mpr (H.flip hz.1))
  unfold deg at *
  omega

end Hyp
end NearMoore
