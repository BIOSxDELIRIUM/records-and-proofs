import RamseyC4K3_Local

/-!
# When is the bound of Harborth and Mengersen attained?

Let `p ≥ 2`, `s ≤ 2p - 1`, and put `n = (p-1)² + s` and
`N = n + 3p + 1 = p² + p + 2 + s`.  A graph on `N` vertices without `C₄` and without `K_{3,n}` in the
complement satisfies `|U(T)| ≥ 3p - 1` for all triples `T`.  We show that it is `(p+1)`-regular and
has no triangle.

Steps: no degree `≥ p+5`, `p+4`, `p+2`, `p+3`; then `r_u ≤ p`
and `r_u + r_w ≥ 2p` force every degree to be `p+1`.
-/

open Finset

namespace LocalCount

open C4Free (B_sub P2 P3 P3zero)

/-- Standing hypotheses: no `C4`, `|U(T)| ≥ 3p-1` for all triples `T`, `|V| = p²+p+2+s`,
`p ≥ 2`, `s ≤ 2p-1`. -/
structure HypS {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (p s : ℕ) : Prop extends C4Free adj where
  bigU : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 3 * p ≤ (U3 adj a b c).card + 1
  p2 : 2 ≤ p
  s_le : s + 1 ≤ 2 * p
  card : Fintype.card V = p * p + p + 2 + s

/-- the budget in a form that is used several times: `m` neighbours with `r ≥ k` -/
lemma C4Free.budget {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop}
    [DecidableRel adj] (H : C4Free adj) (v : V) (X : Finset V) (hX : X ⊆ nb adj v) (k : ℕ)
    (hk : ∀ u ∈ X, k ≤ (Rof adj v u).card) :
    k * X.card + (nb adj v).card + 1 ≤ Fintype.card V := by
  have hlb := le_card_biUnion (Rof adj v) k X (H.Rdisj v X hX) hk
  have hmono := card_le_card (biUnion_subset_biUnion_of_subset_left (Rof adj v) hX)
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  have hR := H.card_RR v
  omega

/-- If among any three neighbours of `v` with small `r` ... : a vertex of degree `d ≥ 3` such that
at most two neighbours have `r + 2 ≤ p`, and every triple of neighbours has `r`-sum `≥ m`,
satisfies `m + (p-1)(d-3) + d + 1 ≤ |V|`. -/
lemma C4Free.budget_triple {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop}
    [DecidableRel adj] (H : C4Free adj) (v : V) {p m : ℕ} (hd : 3 ≤ (nb adj v).card)
    (hT : ∀ a b c, adj v a → adj v b → adj v c → a ≠ b → a ≠ c → b ≠ c →
      m ≤ (Rof adj v a).card + (Rof adj v b).card + (Rof adj v c).card)
    (hm : 3 * p ≤ m + 5) (hp : 2 ≤ p) :
    m + (p - 1) * ((nb adj v).card - 3) + (nb adj v).card + 1 ≤ Fintype.card V := by
  have hLD : (nb adj v).filter (fun u => (Rof adj v u).card + 2 ≤ p) ⊆ nb adj v :=
    filter_subset _ _
  have hL2 : ((nb adj v).filter (fun u => (Rof adj v u).card + 2 ≤ p)).card ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h
    rw [mem_filter, mem_nb] at ha hb hc
    have := hT a b c ha.1 hb.1 hc.1 hab hac hbc
    omega
  obtain ⟨T, hLT, hTD, hT3⟩ := exists_subsuperset_card_eq hLD (show _ ≤ 3 by omega) hd
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT3
  have haD : adj v a := mem_nb.mp (hTD (by simp))
  have hbD : adj v b := mem_nb.mp (hTD (by simp))
  have hcD : adj v c := mem_nb.mp (hTD (by simp))
  have hsplit := H.B_split v (nb adj v) {a, b, c} (Finset.Subset.refl _) hTD
  have hthree := H.B_three haD hbD hcD hab hac hbc
  have hrest := le_card_biUnion (Rof adj v) (p - 1) ((nb adj v) \ {a, b, c})
    (H.Rdisj v _ Finset.sdiff_subset) (fun u hu => by
      rw [mem_sdiff] at hu
      have hxL : u ∉ (nb adj v).filter (fun u => (Rof adj v u).card + 2 ≤ p) :=
        fun h => hu.2 (hLT h)
      rw [mem_filter] at hxL
      have : ¬ ((Rof adj v u).card + 2 ≤ p) := fun h => hxL ⟨hu.1, h⟩
      omega)
  have hcard := card_sdiff_add_card_eq_card hTD
  rw [hT3] at hcard
  rw [show ((nb adj v) \ {a, b, c}).card = (nb adj v).card - 3 by omega] at hrest
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  have hR := H.card_RR v
  have := hT a b c haD hbD hcD hab hac hbc
  omega

lemma mul_pred {p m : ℕ} (hp : 1 ≤ p) : (p - 1) * m + m = p * m := by
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]

namespace HypS

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {p s : ℕ} (H : HypS adj p s)
include H

lemma pair {v u u' : V} (hu : adj v u) (hu' : adj v u') (hne : u ≠ u') :
    3 * p + 1 ≤ (nb adj v).card + ((Rof adj v u).card + (Rof adj v u').card) := by
  have h1 := P2 hu hu' hne
  have h2 := H.bigU v u u' (H.ne_of_adj hu) (H.ne_of_adj hu') hne
  omega

/-- no degree `≥ p+5` -/
lemma step1 (v : V) : (nb adj v).card < p + 5 := by
  by_contra hd
  push Not at hd
  have hp2 := H.p2
  have h := H.budget_triple v (p := p) (m := 3 * p - 5) (by omega)
    (fun a b c ha hb hc hab hac hbc => by
      have h1 := P3 (adj := adj) v a b c
      have h2 := H.bigU a b c hab hac hbc
      have h3 := H.Mof_card_le ha
      have h4 := H.Mof_card_le hb
      have h5 := H.Mof_card_le hc
      omega) (by omega) hp2
  have hN := H.card
  have hs := H.s_le
  have k1 := mul_pred (p := p) (m := (nb adj v).card - 3) (by omega)
  have k2 : p * (p + 2) ≤ p * ((nb adj v).card - 3) := Nat.mul_le_mul_left p (by omega)
  rw [Nat.mul_add] at k2
  omega

/-- no degree `p+4` -/
lemma step2 (v : V) : (nb adj v).card ≠ p + 4 := by
  intro hd
  have hp2 := H.p2
  obtain ⟨X, hX, hXc, hXr⟩ : ∃ X ⊆ nb adj v, X.card = p + 3 ∧
      ∀ u ∈ X, p - 1 ≤ (Rof adj v u).card := by
    by_cases hlow : ∃ x, adj v x ∧ (Rof adj v x).card + 2 ≤ p
    · obtain ⟨x, hx, hxl⟩ := hlow
      have hcard := card_erase_add_one (show x ∈ nb adj v from mem_nb.mpr hx)
      refine ⟨(nb adj v).erase x, erase_subset _ _, by omega, fun u hu => ?_⟩
      rw [mem_erase, mem_nb] at hu
      have := H.pair hx hu.2 (Ne.symm hu.1)
      omega
    · push Not at hlow
      obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq (show p + 3 ≤ (nb adj v).card by omega)
      refine ⟨X, hX, hXc, fun u hu => ?_⟩
      have := hlow u (mem_nb.mp (hX hu))
      omega
  have h := H.budget v X hX (p - 1) hXr
  have hN := H.card
  have hs := H.s_le
  have k1 := mul_pred (p := p) (m := p + 3) (by omega)
  have k2 : p * (p + 3) = p * p + p * 3 := Nat.mul_add p p 3
  rw [hXc] at h
  omega

/-- a vertex of degree `p+3` has all `r = p-1`, and `s = 2p-1` -/
lemma step3_eq {v : V} (hd : (nb adj v).card = p + 3) :
    s + 1 = 2 * p ∧ ∀ x, adj v x → (Rof adj v x).card + 1 = p := by
  have hp2 := H.p2
  have hN := H.card
  have hs := H.s_le
  have hall : ∀ x, adj v x → p ≤ (Rof adj v x).card + 1 := by
    intro x hx
    by_contra hxl
    have hcard := card_erase_add_one (show x ∈ nb adj v from mem_nb.mpr hx)
    have h := H.budget v ((nb adj v).erase x) (erase_subset _ _) p (fun u hu => by
      rw [mem_erase, mem_nb] at hu
      have := H.pair hx hu.2 (Ne.symm hu.1)
      omega)
    have k0 : p * (p + 2) = p * p + p * 2 := Nat.mul_add p p 2
    rw [show ((nb adj v).erase x).card = p + 2 by omega] at h
    omega
  have h := H.budget v (nb adj v) (Finset.Subset.refl _) (p - 1) (fun u hu => by
    have := hall u (mem_nb.mp hu)
    omega)
  have k1 := mul_pred (p := p) (m := p + 3) (by omega)
  have k3 : p * (p + 3) = p * p + p * 3 := Nat.mul_add p p 3
  rw [hd] at h
  refine ⟨by omega, fun x hx => ?_⟩
  -- the budget is used up
  have hxD : x ∈ nb adj v := mem_nb.mpr hx
  have hsplit := H.B_erase v (nb adj v) (Finset.Subset.refl _) hxD
  have hcard := card_erase_add_one hxD
  have hlb := le_card_biUnion (Rof adj v) (p - 1) ((nb adj v).erase x)
    (H.Rdisj v _ (erase_subset _ _)) (fun u hu => by
      rw [mem_erase, mem_nb] at hu
      have := hall u hu.2
      omega)
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  have hR := H.card_RR v
  have k2 := mul_pred (p := p) (m := p + 2) (by omega)
  have k4 : p * (p + 2) = p * p + p * 2 := Nat.mul_add p p 2
  rw [show ((nb adj v).erase x).card = p + 2 by omega] at hlb
  have := hall x hx
  omega

/-- no degree `p+2` -/
lemma step4 (v : V) : (nb adj v).card ≠ p + 2 := by
  intro hd
  have hp2 := H.p2
  have hN := H.card
  have hs := H.s_le
  by_cases hlow : ∃ x, adj v x ∧ (Rof adj v x).card < p
  · obtain ⟨x, hx, hxl⟩ := hlow
    have hxD : x ∈ nb adj v := mem_nb.mpr hx
    have hsplit := H.B_erase v (nb adj v) (Finset.Subset.refl _) hxD
    have hcard := card_erase_add_one hxD
    have hE : ((nb adj v).erase x).card = p + 1 := by omega
    have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
    have hR := H.card_RR v
    have hlb : ∀ k, (∀ u ∈ (nb adj v).erase x, k ≤ (Rof adj v u).card) →
        k * (p + 1) ≤ (((nb adj v).erase x).biUnion (Rof adj v)).card := by
      intro k hk
      rw [← hE]
      exact le_card_biUnion (Rof adj v) k _ (H.Rdisj v _ (erase_subset _ _)) hk
    have hpr : ∀ u ∈ (nb adj v).erase x, 2 * p ≤ (Rof adj v x).card + (Rof adj v u).card + 1 := by
      intro u hu
      rw [mem_erase, mem_nb] at hu
      have := H.pair hx hu.2 (Ne.symm hu.1)
      omega
    rcases (show (Rof adj v x).card + 1 = p ∨ (Rof adj v x).card + 2 ≤ p by omega) with h | h
    · have h1 := hlb p (fun u hu => by have := hpr u hu; omega)
      rw [Nat.mul_add] at h1
      omega
    · have h1 := hlb (p + 1) (fun u hu => by have := hpr u hu; omega)
      rw [Nat.add_mul, Nat.mul_add] at h1
      omega
  · push Not at hlow
    have h := H.budget v (nb adj v) (Finset.Subset.refl _) p (fun u hu => hlow u (mem_nb.mp hu))
    rw [hd, Nat.mul_add] at h
    omega

/-- A vertex of degree `p+3` cannot belong to a triangle.
If `vxy` is a triangle, `x,y` each have degree `p+1`. The pair inequality at `x`
makes every neighbour of `x` except `y` have degree at least `p+2`, hence `p+3`.
A second such neighbour `z ≠ v` forces a new triangle `zxw`, whose third vertex
has degree at most `p+1` and cannot be `y` by the four-cycle condition. -/
lemma high_no_triangle {v x y : V} (hd : (nb adj v).card = p + 3)
    (hvx : adj v x) (hvy : adj v y) (hxy : adj x y) : False := by
  have hp := H.p2
  have hr := (H.step3_eq hd).2
  have hx : (nb adj x).card = p + 1 := by
    have := H.deg_eq hvx
    have := H.Mof_card_eq hvx hvy hxy
    have := hr x hvx
    omega
  have hy : (Rof adj x y).card + 1 = p := by
    have := H.deg_eq hvy
    have := H.Mof_card_eq hvy hvx (H.symm _ _ hxy)
    have := hr y hvy
    have := H.deg_eq hxy
    have := H.Mof_card_eq hxy (H.symm _ _ hvx) (H.symm _ _ hvy)
    omega
  have high : ∀ t, adj x t → t ≠ y → (nb adj t).card = p + 3 := by
    intro t hxt hty
    have := H.pair hxt hxy hty
    have := H.r_succ_le hxt
    have := H.step1 t
    have := H.step2 t
    have := H.step4 t
    omega
  obtain ⟨z, hxz, hzv, hzy⟩ : ∃ z, adj x z ∧ z ≠ v ∧ z ≠ y := by
    by_contra! h
    have hsub : nb adj x ⊆ ({v, y} : Finset V) := by
      intro a ha
      rw [mem_insert, mem_singleton]
      exact or_iff_not_imp_left.mpr (h a (mem_nb.mp ha))
    have hcard := card_le_card hsub
    have := card_le_two (a := v) (b := y)
    omega
  have hz := (H.step3_eq (high z hxz hzy)).2
  have hzx := H.symm _ _ hxz
  have hpz : 0 < (Mof adj z x).card := by
    have := hz x hzx
    have := H.deg_eq hzx
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hpz
  obtain ⟨hxw, hzw⟩ := mem_Mof.mp hw
  have hwy : w ≠ y := by
    rintro rfl
    exact hzv (H.common_uniq (H.ne_of_adj hxw) hxz (H.symm _ _ hzw)
      (H.symm _ _ hvx) (H.symm _ _ hvy))
  have := high w hxw hwy
  have := H.deg_eq hzw
  have := H.Mof_card_le hzw
  have := hz w hzw
  omega

/-- No degree `p+3`, including at the endpoint `s = 2p-1` for odd `p`. -/
lemma step3 (v : V) : (nb adj v).card ≠ p + 3 := by
  intro hd
  have hr := (H.step3_eq hd).2
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    two_lt_card.mp (show 2 < (nb adj v).card by omega)
  rw [mem_nb] at ha hb hc
  have h1 := P3zero (v := v) (a := a) (b := b) (c := c)
    (fun _ hax hvx => (H.high_no_triangle hd ha hvx hax).elim)
    (fun _ hbx hvx => (H.high_no_triangle hd hb hvx hbx).elim)
    (fun _ hcx hvx => (H.high_no_triangle hd hc hvx hcx).elim)
  have := H.bigU a b c hab hac hbc
  have := hr a ha
  have := hr b hb
  have := hr c hc
  omega

lemma deg_le (v : V) : (nb adj v).card ≤ p + 1 := by
  have h1 := H.step1 v
  have h2 := H.step2 v
  have h3 := H.step3 v
  have h4 := H.step4 v
  omega

/-- every degree is `p+1`, and every `r` is `p` -/
theorem regular (v : V) : (nb adj v).card = p + 1 ∧ ∀ u, adj v u → (Rof adj v u).card = p := by
  have hp2 := H.p2
  have hN := H.card
  have h2 := H.two_le_deg (q := p + 1) (by omega) (by omega)
    (fun a b c hab hac hbc => by have := H.bigU a b c hab hac hbc; omega) H.deg_le v
  have hr : ∀ u, adj v u → (Rof adj v u).card ≤ p := by
    intro u hu
    have h3 := H.r_succ_le hu
    have h4 := H.deg_le u
    omega
  have hex : ∀ u, adj v u → ∃ u', adj v u' ∧ u ≠ u' := by
    intro u hu
    obtain ⟨w, hw, w', hw', hne⟩ := one_lt_card.mp h2
    rw [mem_nb] at hw hw'
    by_cases h : u = w
    · exact ⟨w', hw', by rw [h]; exact hne⟩
    · exact ⟨w, hw, h⟩
  have hdeg : (nb adj v).card = p + 1 := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (nb adj v).card by omega)
    rw [mem_nb] at hu
    obtain ⟨u', hu', hne⟩ := hex u hu
    have h3 := H.pair hu hu' hne
    have h4 := hr u hu
    have h5 := hr u' hu'
    have h6 := H.deg_le v
    omega
  refine ⟨hdeg, fun u hu => ?_⟩
  obtain ⟨u', hu', hne⟩ := hex u hu
  have h3 := H.pair hu hu' hne
  have h4 := hr u hu
  have h5 := hr u' hu'
  omega

/-- there is no triangle -/
theorem noTri {a b c : V} (h1 : adj a b) (h2 : adj b c) (h3 : adj c a) : False := by
  have h4 := H.deg_eq h1
  have h5 := (H.regular b).1
  have h6 := (H.regular a).2 b h1
  have h7 := H.Mof_card_eq h1 (H.symm _ _ h3) h2
  omega

end HypS

end LocalCount
