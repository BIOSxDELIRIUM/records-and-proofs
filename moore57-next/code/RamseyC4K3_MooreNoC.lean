import RamseyC4K3_MooreTypes
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Theorem C, part 4: there are no vertices of degree `q+2`

* `lemma2`: `B`-vertices with different `C`-neighbours are not adjacent (the combinatorial form of
  the matrix argument: an injection from a `(q-1)`-set into a `(q-2)`-set);
* hence there is no edge between `B` and `C`, and then no `C`-vertex at all.
-/

open Finset

namespace MooreC

open LocalCount

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {q : ℕ} (H : Hyp adj q)
include H

/-- Lemma 2. If `x ~ z` are `B`-vertices with `C`-neighbours `ci`, `cj`, then `ci = cj`. -/
lemma lemma2 {x z ci cj : V} (hx : (nb adj x).card = q + 1) (hz : (nb adj z).card = q + 1)
    (hci : (nb adj ci).card = q + 2) (hcj : (nb adj cj).card = q + 2) (hxz : adj x z)
    (hxc : adj x ci) (hzc : adj z cj) (hne : ci ≠ cj) : False := by
  have hq3 := H.q3
  -- the partner `w` of `z` in the triangle `z w cj`
  obtain ⟨w, hcw, hzw, hw⟩ := H.C_partner hcj (H.symm _ _ hzc) hz
  have hwc := H.symm _ _ hcw
  have hwz := H.symm _ _ hzw
  have hzx := H.symm _ _ hxz
  have hxcj : x ≠ cj := by
    intro h
    rw [h] at hx
    omega
  have hxw : ¬ adj x w := by
    intro h
    exact H.ne_of_adj hzw (H.common_uniq hxcj hxz (H.symm _ _ hzc) h hcw)
  have hxnew : x ≠ w := by
    intro h
    rw [← h] at hwc
    exact hne (H.B_uniq hx hxc hwc (by omega) (by omega))
  -- the common neighbour `ui` of `w` and `ci`
  have hciw : ¬ adj ci w := by
    intro h
    exact hne (H.B_uniq hw (H.symm _ _ h) hwc (by omega) (by omega))
  have hwci : w ≠ ci := by
    intro h
    rw [h] at hw
    omega
  obtain ⟨ui, hcui, huiw⟩ := H.near (by omega) hwci hciw
  have hwui := H.symm _ _ huiw
  have huicj : ui ≠ cj := by
    intro h
    rw [h] at hcui
    have := H.C_nb hci hcui
    omega
  have huiz : ui ≠ z := by
    intro h
    rw [h] at hcui
    exact hne (H.B_uniq hz (H.symm _ _ hcui) hzc (by omega) (by omega))
  have hzcj : z ≠ cj := H.ne_of_adj hzc
  have hzci : z ≠ ci := by
    intro h
    rw [h] at hz
    omega
  -- the injection
  have hinj : (((nb adj x).erase ci).erase z).card ≤
      ((((nb adj w).erase cj).erase z).erase ui).card := by
    apply card_le_card_of_forall_subsingleton adj
    · intro y hy
      rw [mem_erase, mem_erase, mem_nb] at hy
      obtain ⟨hyz, hyci, hxy⟩ := hy
      have hyx := H.symm _ _ hxy
      have hyB : (nb adj y).card = q + 1 := by
        by_contra hyB
        exact hyci (H.B_uniq hx hxy hxc hyB (by omega))
      have hyw : y ≠ w := by
        intro h
        rw [h] at hxy
        exact hxw hxy
      have hyw' : ¬ adj y w := by
        intro h
        exact hyz (H.common_uniq hxnew hxy (H.symm _ _ h) hxz hwz)
      obtain ⟨u, hyu, huw⟩ := H.near (v := y) (by omega) (Ne.symm hyw) hyw'
      refine ⟨u, ?_, hyu⟩
      rw [mem_erase, mem_erase, mem_erase, mem_nb]
      refine ⟨?_, ?_, ?_, H.symm _ _ huw⟩
      · intro h
        rw [h] at hyu
        have hxui : x ≠ ui := by
          intro h'
          rw [← h'] at huiw
          exact hxw huiw
        exact hyci (H.common_uniq hxui hxy (H.symm _ _ hyu) hxc (H.symm _ _ hcui))
      · intro h
        rw [h] at hyu
        exact H.noTri_B hx hyB hz hxy hxz hyu
      · intro h
        rw [h] at hyu
        exact hyz (H.common_uniq hxcj hxy (H.symm _ _ hyu) hxz (H.symm _ _ hzc))
    · intro u hu y₁ hy₁ y₂ hy₂
      rw [mem_erase, mem_erase, mem_erase, mem_nb] at hu
      obtain ⟨hy₁, hy₁u⟩ := hy₁
      obtain ⟨hy₂, hy₂u⟩ := hy₂
      rw [mem_erase, mem_erase, mem_nb] at hy₁ hy₂
      have hxu : x ≠ u := by
        intro h
        rw [← h] at hu
        exact hxw (H.symm _ _ hu.2.2.2)
      exact H.common_uniq hxu hy₁.2.2 (H.symm _ _ hy₁u) hy₂.2.2 (H.symm _ _ hy₂u)
  have e1 := card_erase_add_one (show ci ∈ nb adj x from mem_nb.mpr hxc)
  have e2 := card_erase_add_one (show z ∈ (nb adj x).erase ci from
    mem_erase.mpr ⟨hzci, mem_nb.mpr hxz⟩)
  have e3 := card_erase_add_one (show cj ∈ nb adj w from mem_nb.mpr hwc)
  have e4 := card_erase_add_one (show z ∈ (nb adj w).erase cj from
    mem_erase.mpr ⟨hzcj, mem_nb.mpr hwz⟩)
  have e5 := card_erase_add_one (show ui ∈ ((nb adj w).erase cj).erase z from
    mem_erase.mpr ⟨huiz, mem_erase.mpr ⟨huicj, mem_nb.mpr hwui⟩⟩)
  omega

/-- there is no edge between a `B`-vertex and a `C`-vertex -/
lemma noBC {x c : V} (hx : (nb adj x).card = q + 1) (hc : (nb adj c).card = q + 2)
    (h : adj x c) : False := by
  have hq3 := H.q3
  have hxc : x ≠ c := H.ne_of_adj h
  obtain ⟨x', hcx', hxx', hx'⟩ := H.C_partner hc (H.symm _ _ h) hx
  have hx'c : x' ≠ c := (H.ne_of_adj hcx').symm
  -- a third neighbour `y` of `x`
  have e1 := card_erase_add_one (show c ∈ nb adj x from mem_nb.mpr h)
  have e2 := card_erase_add_one (show x' ∈ (nb adj x).erase c from
    mem_erase.mpr ⟨hx'c, mem_nb.mpr hxx'⟩)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (((nb adj x).erase c).erase x').card by omega)
  rw [mem_erase, mem_erase, mem_nb] at hy
  obtain ⟨hyx', hyc, hxy⟩ := hy
  have hyB : (nb adj y).card = q + 1 := by
    by_contra hyB
    exact hyc (H.B_uniq hx hxy h hyB (by omega))
  obtain ⟨z, hyz, hz⟩ := H.B_ex hyB
  have hzc : z ≠ c := by
    intro he
    rw [he] at hyz
    exact hyx' (H.common_uniq hxc hxy (H.symm _ _ hyz) hxx' hcx')
  have h1 := H.deg_ge z
  have h2 := H.deg_le z
  rcases (show (nb adj z).card = q ∨ (nb adj z).card = q + 2 by omega) with h3 | h3
  · -- `z` is an `A`-vertex, so `z ~ c` and `x y z c` is a 4-cycle
    have h4 := H.CA hc h3
    have hxz : x ≠ z := by
      intro he
      rw [he] at hx
      omega
    exact H.noC4 x y z c hxz hyc hxy hyz (H.symm _ _ h4) (H.symm _ _ h)
  · exact H.lemma2 hx hyB hc h3 hxy h hyz (Ne.symm hzc)

/-- there is no vertex of degree `q+2` -/
lemma noC (c : V) (hc : (nb adj c).card = q + 2) : False := by
  have hq3 := H.q3
  -- all neighbours of `c` are `A`-vertices
  have hN : ∀ a, adj c a → (nb adj a).card = q := by
    intro a ha
    have h1 := H.C_nb hc ha
    have h2 := H.deg_ge a
    have h3 : (nb adj a).card ≠ q + 1 := fun h => H.noBC h hc (H.symm _ _ ha)
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (nb adj c).card by omega)
  rw [mem_nb] at ha
  have haA := hN a ha
  have hac := H.symm _ _ ha
  -- another neighbour `b` of `a`
  have e1 := card_erase_add_one (show c ∈ nb adj a from mem_nb.mpr hac)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < ((nb adj a).erase c).card by omega)
  rw [mem_erase, mem_nb] at hb
  obtain ⟨hbc, hab⟩ := hb
  have hba := H.symm _ _ hab
  have e2 := card_erase_add_one (show a ∈ nb adj c from mem_nb.mpr ha)
  have h1 := H.deg_ge b
  have h2 := H.deg_le b
  have hbA : (nb adj b).card ≠ q := fun h => H.noAA haA h hab
  have hbC : (nb adj b).card ≠ q + 2 := by
    intro h
    obtain ⟨a', ha'⟩ := card_pos.mp (show 0 < ((nb adj c).erase a).card by omega)
    rw [mem_erase, mem_nb] at ha'
    have h3 := H.CA h (hN a' ha'.2)
    exact ha'.1 (H.common_uniq hbc h3 ha'.2 hba ha)
  have hbB : (nb adj b).card = q + 1 := by omega
  have e3 := card_erase_add_one (show a ∈ nb adj b from mem_nb.mpr hba)
  have hinj : ((nb adj c).erase a).card ≤ ((nb adj b).erase a).card := by
    apply card_le_card_of_forall_subsingleton adj
    · intro a₁ ha₁
      rw [mem_erase, mem_nb] at ha₁
      have ha₁A := hN a₁ ha₁.2
      have h3 : a₁ ≠ b := by
        intro h
        rw [h] at ha₁A
        exact hbA ha₁A
      have h4 : ¬ adj b a₁ := by
        intro h
        exact ha₁.1 (H.B_uniq hbB h hba (by omega) (by omega))
      obtain ⟨u, hbu, hua₁⟩ := H.near (v := b) (by omega) h3 h4
      refine ⟨u, ?_, H.symm _ _ hua₁⟩
      rw [mem_erase, mem_nb]
      refine ⟨?_, hbu⟩
      intro h
      rw [h] at hua₁
      exact H.noAA haA ha₁A hua₁
    · intro u hu a₁ ha₁ a₂ ha₂
      rw [mem_erase, mem_nb] at hu
      obtain ⟨ha₁, ha₁u⟩ := ha₁
      obtain ⟨ha₂, ha₂u⟩ := ha₂
      rw [mem_erase, mem_nb] at ha₁ ha₂
      have huB : (nb adj u).card = q + 1 := by
        by_contra huB
        exact hu.1 (H.B_uniq hbB hu.2 hba huB (by omega))
      have h3 := hN a₁ ha₁.2
      have h4 := hN a₂ ha₂.2
      exact H.B_uniq huB (H.symm _ _ ha₁u) (H.symm _ _ ha₂u) (by omega) (by omega)
  omega

end Hyp

end MooreC
