import RamseyC4K3_MooreHyp

/-!
# Theorem C, part 2: degrees (step 1)

Under `Hyp adj q` every degree is `q`, `q+1` or `q+2`; around a vertex of degree `q+1` or `q+2`
every vertex is at distance at most 2, and the numbers `r_u` are known.
-/

open Finset

namespace MooreC

open LocalCount

/-! ## Arithmetic -/

lemma arith1 (q e S1 S2 BD Rc N d M3 Uc : ℕ) (hq : 3 ≤ q) (h1 : 3 * q ≤ Uc + 2)
    (h2 : Uc ≤ 1 + M3 + S1) (hM : M3 ≤ 3) (h3 : (q - 2) * e ≤ S2) (h4 : BD = S1 + S2)
    (h5 : BD ≤ Rc) (h6 : Rc + d + 1 = N) (h7 : N = q * q + 2 * q + 1) (h8 : e + 3 = d)
    (h9 : q + 4 ≤ d) : d = q + 4 ∧ q ≤ 4 := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  rw [Nat.add_sub_cancel] at h3
  have k1 : (p + 2) * (p + 2) = p * p + 4 * p + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have k2 : p * (p + 3) ≤ p * e := Nat.mul_le_mul_left p (by omega)
  rw [Nat.mul_add] at k2
  by_cases he : p + 4 ≤ e
  · have k3 : p * (p + 4) ≤ p * e := Nat.mul_le_mul_left p he
    rw [Nat.mul_add] at k3
    omega
  · omega

lemma arith1b (q BX BD Rc N : ℕ) (hq : 3 ≤ q) (h1 : (q - 1) * (q + 2) ≤ BX) (h2 : BX ≤ BD)
    (h3 : BD ≤ Rc) (h4 : Rc + (q + 3) + 1 = N) (h5 : N = q * q + 2 * q + 1) : False := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  have k1 : p * (p + 1 + 2) = p * p + 3 * p := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have k2 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  omega

/-- `(q-1)(q+1) = q² - 1` -/
lemma mul_pred_succ (q : ℕ) (hq : 3 ≤ q) : (q - 1) * (q + 1) + 1 = q * q := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have k1 : p * (p + 1 + 1) = p * p + 2 * p := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have k2 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  omega

/-- `q(q-1) = q² - q` -/
lemma mul_pred_self (q : ℕ) (hq : 3 ≤ q) : q * (q - 1) + q = q * q := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have k1 : (p + 1) * p = p * p + p := by
    rw [Nat.add_mul]
    omega
  have k2 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  omega

namespace Hyp

open C4Free

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {q : ℕ} (H : Hyp adj q)
include H

/-- (P2) as an inequality for the numbers `r` -/
lemma pair {v u u' : V} (hu : adj v u) (hu' : adj v u') (hne : u ≠ u') :
    3 * q ≤ (nb adj v).card + ((Rof adj v u).card + (Rof adj v u').card) := by
  have h1 := P2 hu hu' hne
  have h2 := H.bigU v u u' (H.ne_of_adj hu) (H.ne_of_adj hu') hne
  omega

/-- (P3) for a triple containing two adjacent neighbours `a`, `b` of `v` -/
lemma P3pair {v a b c : V} (ha : adj v a) (hb : adj v b) (hab : adj a b) :
    (U3 adj a b c).card ≤ 1 + (Mof adj v c).card +
      ((Rof adj v a).card + (Rof adj v b).card + (Rof adj v c).card) := by
  have hsub : U3 adj a b c ⊆
      ({v} ∪ Mof adj v c) ∪ ((Rof adj v a ∪ Rof adj v b) ∪ Rof adj v c) := by
    intro x hx
    rw [mem_U3] at hx
    obtain ⟨hxa, hxb, -, hadj⟩ := hx
    simp only [mem_union, mem_singleton, mem_Mof, mem_Rof]
    by_cases hxv : x = v
    · exact Or.inl (Or.inl hxv)
    · by_cases hvx : adj v x
      · rcases hadj with h | h | h
        · exact absurd (H.common_uniq (H.ne_of_adj ha) hvx h hb hab) hxb
        · exact absurd (H.common_uniq (H.ne_of_adj hb) hvx h ha (H.symm _ _ hab)) hxa
        · exact Or.inl (Or.inr ⟨h, hvx⟩)
      · rcases hadj with h | h | h
        · exact Or.inr (Or.inl (Or.inl ⟨h, hxv, hvx⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨h, hxv, hvx⟩))
        · exact Or.inr (Or.inr ⟨h, hxv, hvx⟩)
  have h0 := card_le_card hsub
  have h1 := card_union_le ({v} ∪ Mof adj v c) ((Rof adj v a ∪ Rof adj v b) ∪ Rof adj v c)
  have h2 := card_union_le ({v} : Finset V) (Mof adj v c)
  have h3 := card_union_le (Rof adj v a ∪ Rof adj v b) (Rof adj v c)
  have h4 := card_union_le (Rof adj v a) (Rof adj v b)
  rw [card_singleton] at h2
  omega

/-- no vertex of degree `q+4` (this is only needed for `q = 3` and `q = 4`) -/
lemma deg_ne_four (v : V) : (nb adj v).card ≠ q + 4 := by
  intro hd
  have hq3 := H.q3
  have hN := H.card
  have hR := H.card_RR v
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  obtain ⟨p, hp⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  have k0 : q * q = p * p + 4 * p + 4 := by
    rw [hp, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  -- all `r ≥ q-2`
  have hge : ∀ x, adj v x → p ≤ (Rof adj v x).card := by
    intro x hx
    by_contra hlow
    push Not at hlow
    have hxD : x ∈ nb adj v := mem_nb.mpr hx
    have hsplit := H.B_erase v (nb adj v) (Finset.Subset.refl _) hxD
    have hcard := card_erase_add_one hxD
    have hlb := le_card_biUnion (Rof adj v) (p + 1) ((nb adj v).erase x)
      (H.Rdisj v _ (erase_subset _ _)) (fun u hu => by
        rw [mem_erase, mem_nb] at hu
        have := H.pair hx hu.2 (Ne.symm hu.1)
        omega)
    have hE : ((nb adj v).erase x).card = p + 5 := by omega
    have k1 : (p + 1) * (p + 5) = p * p + 6 * p + 5 := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    rw [hE, k1] at hlb
    omega
  -- at most one `r` is larger than `q-2`
  have hone : ∀ s s', adj v s → adj v s' → p + 1 ≤ (Rof adj v s).card →
      p + 1 ≤ (Rof adj v s').card → s = s' := by
    intro s s' hs hs' h1 h2
    by_contra hne
    have hsD : s ∈ nb adj v := mem_nb.mpr hs
    have hsD' : s' ∈ (nb adj v).erase s := mem_erase.mpr ⟨Ne.symm hne, mem_nb.mpr hs'⟩
    have e1 := H.B_erase v (nb adj v) (Finset.Subset.refl _) hsD
    have e2 := H.B_erase v ((nb adj v).erase s) (erase_subset _ _) hsD'
    have c1 := card_erase_add_one hsD
    have c2 := card_erase_add_one hsD'
    have hlb := le_card_biUnion (Rof adj v) p (((nb adj v).erase s).erase s')
      (H.Rdisj v _ ((erase_subset _ _).trans (erase_subset _ _))) (fun u hu => by
        rw [mem_erase, mem_erase, mem_nb] at hu
        exact hge u hu.2.2)
    have hE : (((nb adj v).erase s).erase s').card = p + 4 := by omega
    rw [hE, Nat.mul_add] at hlb
    omega
  -- no triple of neighbours with `r = q-2` and `p(T) ≤ 2`
  have hT : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (Rof adj v a).card ≤ p → (Rof adj v b).card ≤ p →
      (Rof adj v c).card ≤ p → (U3 adj a b c).card ≤
        3 + ((Rof adj v a).card + (Rof adj v b).card + (Rof adj v c).card) → False := by
    intro a b c hab hac hbc ha hb hc hU
    have := H.bigU a b c hab hac hbc
    omega
  -- every neighbour with `r = q-2` is matched to a neighbour with a larger `r`
  have hpart : ∀ a, adj v a → (Rof adj v a).card ≤ p →
      ∃ s, adj v s ∧ adj a s ∧ p + 1 ≤ (Rof adj v s).card := by
    intro a ha har
    by_contra hno
    push Not at hno
    -- two further neighbours with `r = q-2`
    have hcard := card_erase_add_one (show a ∈ nb adj v from mem_nb.mpr ha)
    have hpick : ∀ Y : Finset V, Y ⊆ nb adj v → 2 ≤ Y.card →
        ∃ y ∈ Y, (Rof adj v y).card ≤ p := by
      intro Y hY hYc
      obtain ⟨y, hy, y', hy', hyy⟩ := one_lt_card.mp hYc
      by_cases h1 : (Rof adj v y).card ≤ p
      · exact ⟨y, hy, h1⟩
      · refine ⟨y', hy', ?_⟩
        by_contra h2
        exact hyy (hone y y' (mem_nb.mp (hY hy)) (mem_nb.mp (hY hy')) (by omega) (by omega))
    by_cases hm : ∃ b, adj v b ∧ adj a b
    · obtain ⟨b, hb, hab⟩ := hm
      have hbr : (Rof adj v b).card ≤ p := by
        have := hno b hb hab
        omega
      have hba : b ≠ a := (H.ne_of_adj hab).symm
      have hcard' := card_erase_add_one (show b ∈ (nb adj v).erase a from
        mem_erase.mpr ⟨hba, mem_nb.mpr hb⟩)
      obtain ⟨c, hc, hcr⟩ := hpick (((nb adj v).erase a).erase b)
        ((erase_subset _ _).trans (erase_subset _ _)) (by omega)
      rw [mem_erase, mem_erase, mem_nb] at hc
      have h1 := H.P3pair (c := c) ha hb hab
      have h2 := H.Mof_card_le hc.2.2
      exact hT a b c hba.symm (Ne.symm hc.2.1) (Ne.symm hc.1) har hbr hcr (by omega)
    · push Not at hm
      obtain ⟨b, hb, hbr⟩ := hpick ((nb adj v).erase a) (erase_subset _ _) (by omega)
      have hcard' := card_erase_add_one hb
      obtain ⟨c, hc, hcr⟩ := hpick (((nb adj v).erase a).erase b)
        ((erase_subset _ _).trans (erase_subset _ _)) (by omega)
      rw [mem_erase, mem_nb] at hb
      rw [mem_erase, mem_erase, mem_nb] at hc
      have h1 := P3 (adj := adj) v a b c
      have h2 := H.Mof_card_le hb.2
      have h3 := H.Mof_card_le hc.2.2
      have h4 : (Mof adj v a).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_Mof] at hx
        exact hm x hx.2 hx.1
      exact hT a b c (Ne.symm hb.1) (Ne.symm hc.2.1) (Ne.symm hc.1) har hbr hcr (by omega)
  -- two such neighbours are matched to the same vertex: a 4-cycle
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp
    (show 2 < (nb adj v).card by omega)
  rw [mem_nb] at ha hb hc
  have hfin : ∀ x y, adj v x → adj v y → x ≠ y → (Rof adj v x).card ≤ p →
      (Rof adj v y).card ≤ p → False := by
    intro x y hx hy hxy hxr hyr
    obtain ⟨s, hs, hxs, hsr⟩ := hpart x hx hxr
    obtain ⟨s', hs', hys, hsr'⟩ := hpart y hy hyr
    rw [← hone s s' hs hs' hsr hsr'] at hys
    exact hxy (H.common_uniq (H.ne_of_adj hs) hx (H.symm _ _ hxs) hy (H.symm _ _ hys))
  by_cases h1 : (Rof adj v a).card ≤ p
  · by_cases h2 : (Rof adj v b).card ≤ p
    · exact hfin a b ha hb hab h1 h2
    · by_cases h3 : (Rof adj v c).card ≤ p
      · exact hfin a c ha hc hac h1 h3
      · exact hbc (hone b c hb hc (by omega) (by omega))
  · by_cases h2 : (Rof adj v b).card ≤ p
    · by_cases h3 : (Rof adj v c).card ≤ p
      · exact hfin b c hb hc hbc h2 h3
      · exact hac (hone a c ha hc (by omega) (by omega))
    · exact hab (hone a b ha hb (by omega) (by omega))

/-- no vertex of degree `≥ q+4` -/
lemma deg_lt (v : V) : (nb adj v).card < q + 4 := by
  by_contra hd
  push Not at hd
  suffices h : (nb adj v).card = q + 4 ∧ q ≤ 4 from H.deg_ne_four v h.1
  have hq3 := H.q3
  have hLD : (nb adj v).filter (fun u => (Rof adj v u).card + 3 ≤ q) ⊆ nb adj v :=
    filter_subset _ _
  have hL2 : ((nb adj v).filter (fun u => (Rof adj v u).card + 3 ≤ q)).card ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h
    rw [mem_filter, mem_nb] at ha hb hc
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨hc1, hc2⟩ := hc
    have h1 := P3 (adj := adj) v a b c
    have h2 := H.bigU a b c hab hac hbc
    have h3 := H.Mof_card_le ha1
    have h4 := H.Mof_card_le hb1
    have h5 := H.Mof_card_le hc1
    omega
  obtain ⟨T, hLT, hTD, hT3⟩ :=
    exists_subsuperset_card_eq hLD (show _ ≤ 3 by omega) (show 3 ≤ (nb adj v).card by omega)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT3
  have haD : adj v a := mem_nb.mp (hTD (by simp))
  have hbD : adj v b := mem_nb.mp (hTD (by simp))
  have hcD : adj v c := mem_nb.mp (hTD (by simp))
  have hsplit := H.B_split v (nb adj v) {a, b, c} (Finset.Subset.refl _) hTD
  have hthree := H.B_three haD hbD hcD hab hac hbc
  have hrest := le_card_biUnion (Rof adj v) (q - 2) ((nb adj v) \ {a, b, c})
    (H.Rdisj v _ Finset.sdiff_subset) (fun u hu => by
      rw [mem_sdiff] at hu
      have hxL : u ∉ (nb adj v).filter (fun u => (Rof adj v u).card + 3 ≤ q) :=
        fun h => hu.2 (hLT h)
      rw [mem_filter] at hxL
      have : ¬ ((Rof adj v u).card + 3 ≤ q) := fun h => hxL ⟨hu.1, h⟩
      omega)
  have hcard := card_sdiff_add_card_eq_card hTD
  rw [hT3] at hcard
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  have hR := H.card_RR v
  have hP3 := P3 (adj := adj) v a b c
  have hU := H.bigU a b c hab hac hbc
  have h3 := H.Mof_card_le haD
  have h4 := H.Mof_card_le hbD
  have h5 := H.Mof_card_le hcD
  have hN := H.card
  exact arith1 q ((nb adj v) \ {a, b, c}).card
    ((Rof adj v a).card + ((Rof adj v b).card + (Rof adj v c).card))
    ((((nb adj v) \ {a, b, c})).biUnion (Rof adj v)).card
    ((nb adj v).biUnion (Rof adj v)).card (RR adj v).card (Fintype.card V) (nb adj v).card
    ((Mof adj v a).card + (Mof adj v b).card + (Mof adj v c).card) (U3 adj a b c).card
    hq3 hU (by omega) (by omega) hrest (by omega) hbud hR hN hcard hd

/-- no vertex of degree `q+3` -/
lemma deg_ne (v : V) : (nb adj v).card ≠ q + 3 := by
  intro hd
  have hq3 := H.q3
  have hN := H.card
  have hR := H.card_RR v
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  -- at least `q+2` of the `q+3` neighbours have `r ≥ q-1`
  have hbig : ∃ X ⊆ nb adj v, X.card = q + 2 ∧ ∀ u ∈ X, q - 1 ≤ (Rof adj v u).card := by
    by_cases hlow : ∃ x, adj v x ∧ (Rof adj v x).card + 2 ≤ q
    · obtain ⟨x, hx, hxl⟩ := hlow
      have hcard := card_erase_add_one (show x ∈ nb adj v from mem_nb.mpr hx)
      refine ⟨(nb adj v).erase x, erase_subset _ _, by omega, fun u hu => ?_⟩
      rw [mem_erase, mem_nb] at hu
      have := H.pair hx hu.2 (Ne.symm hu.1)
      omega
    · push Not at hlow
      obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq (show q + 2 ≤ (nb adj v).card by omega)
      refine ⟨X, hX, hXc, fun u hu => ?_⟩
      have := hlow u (mem_nb.mp (hX hu))
      omega
  obtain ⟨X, hX, hXc, hXr⟩ := hbig
  have hlb := le_card_biUnion (Rof adj v) (q - 1) X (H.Rdisj v X hX) hXr
  have hmono := card_le_card (biUnion_subset_biUnion_of_subset_left (Rof adj v) hX)
  rw [hXc] at hlb
  exact arith1b q _ _ _ _ hq3 hlb hmono hbud (by omega) hN

lemma deg_le (v : V) : (nb adj v).card ≤ q + 2 := by
  have h1 := H.deg_lt v
  have h2 := H.deg_ne v
  omega

omit H in
/-- if the sets `R_u` exhaust the budget, every vertex is at distance `≤ 2` from `v` -/
lemma near_of_full {v : V} (h : (RR adj v).card ≤ ((nb adj v).biUnion (Rof adj v)).card)
    {x : V} (hx : x ≠ v) (hvx : ¬ adj v x) : ∃ u, adj v u ∧ adj u x := by
  have heq := eq_of_subset_of_card_le (B_sub (adj := adj) v (nb adj v)) h
  have hxR : x ∈ RR adj v := mem_RR.mpr ⟨hx, hvx⟩
  rw [← heq, mem_biUnion] at hxR
  obtain ⟨u, hu, hux⟩ := hxR
  exact ⟨u, mem_nb.mp hu, (mem_Rof.mp hux).1⟩

/-- Degree `q+2`: every `r_u` equals `q-1`, and the budget is exhausted. -/
lemma degC {v : V} (hd : (nb adj v).card = q + 2) :
    (∀ u, adj v u → (Rof adj v u).card + 1 = q) ∧
      (RR adj v).card ≤ ((nb adj v).biUnion (Rof adj v)).card := by
  have hq3 := H.q3
  have hN := H.card
  have hR := H.card_RR v
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  have hge : ∀ x, adj v x → q ≤ (Rof adj v x).card + 1 := by
    intro x hx
    by_contra hlow
    push Not at hlow
    have hxD : x ∈ nb adj v := mem_nb.mpr hx
    have hsplit := H.B_erase v (nb adj v) (Finset.Subset.refl _) hxD
    have hcard := card_erase_add_one hxD
    have hlb := le_card_biUnion (Rof adj v) q ((nb adj v).erase x)
      (H.Rdisj v _ (erase_subset _ _)) (fun u hu => by
        rw [mem_erase, mem_nb] at hu
        have := H.pair hx hu.2 (Ne.symm hu.1)
        omega)
    have hE : ((nb adj v).erase x).card = q + 1 := by omega
    rw [hE, Nat.mul_add, Nat.mul_one] at hlb
    omega
  have hlb : ∀ x, adj v x → (Rof adj v x).card + (q - 1) * (q + 1) ≤
      ((nb adj v).biUnion (Rof adj v)).card := by
    intro x hx
    have hxD : x ∈ nb adj v := mem_nb.mpr hx
    have hsplit := H.B_erase v (nb adj v) (Finset.Subset.refl _) hxD
    have hcard := card_erase_add_one hxD
    have hlb := le_card_biUnion (Rof adj v) (q - 1) ((nb adj v).erase x)
      (H.Rdisj v _ (erase_subset _ _)) (fun u hu => by
        rw [mem_erase, mem_nb] at hu
        have := hge u hu.2
        omega)
    have hE : ((nb adj v).erase x).card = q + 1 := by omega
    rw [hE] at hlb
    omega
  have hm := mul_pred_succ q hq3
  constructor
  · intro u hu
    have h1 := hge u hu
    have h2 := hlb u hu
    omega
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (nb adj v).card by omega)
    have h1 := hge x (mem_nb.mp hx)
    have h2 := hlb x (mem_nb.mp hx)
    omega

/-- Degree `q+1`: exactly one `r_u` equals `q-1`, the others equal `q`, and the budget is
exhausted. -/
lemma degB {v : V} (hd : (nb adj v).card = q + 1) :
    (∃ u₀, adj v u₀ ∧ (Rof adj v u₀).card + 1 = q ∧
        ∀ u, adj v u → u ≠ u₀ → (Rof adj v u).card = q) ∧
      (RR adj v).card ≤ ((nb adj v).biUnion (Rof adj v)).card := by
  have hq3 := H.q3
  have hN := H.card
  have hR := H.card_RR v
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  have hge : ∀ x, adj v x → q ≤ (Rof adj v x).card + 1 := by
    intro x hx
    by_contra hlow
    push Not at hlow
    have hxD : x ∈ nb adj v := mem_nb.mpr hx
    have hsplit := H.B_erase v (nb adj v) (Finset.Subset.refl _) hxD
    have hcard := card_erase_add_one hxD
    have hlb := le_card_biUnion (Rof adj v) (q + 1) ((nb adj v).erase x)
      (H.Rdisj v _ (erase_subset _ _)) (fun u hu => by
        rw [mem_erase, mem_nb] at hu
        have := H.pair hx hu.2 (Ne.symm hu.1)
        omega)
    have hE : ((nb adj v).erase x).card = q := by omega
    rw [hE, Nat.add_mul, Nat.one_mul] at hlb
    omega
  -- some `r` is `≤ q-1`
  obtain ⟨u₀, hu₀, hu₀r⟩ : ∃ u₀, adj v u₀ ∧ (Rof adj v u₀).card + 1 ≤ q := by
    by_contra hno
    push Not at hno
    have hlb := le_card_biUnion (Rof adj v) q (nb adj v)
      (H.Rdisj v _ (Finset.Subset.refl _)) (fun u hu => by
        have := hno u (mem_nb.mp hu)
        omega)
    rw [hd, Nat.mul_add, Nat.mul_one] at hlb
    omega
  have hu₀e : (Rof adj v u₀).card + 1 = q := by
    have := hge u₀ hu₀
    omega
  have hge' : ∀ u, adj v u → u ≠ u₀ → q ≤ (Rof adj v u).card := by
    intro u hu hne
    have := H.pair hu₀ hu (Ne.symm hne)
    omega
  have hu₀D : u₀ ∈ nb adj v := mem_nb.mpr hu₀
  have hsplit := H.B_erase v (nb adj v) (Finset.Subset.refl _) hu₀D
  have hcard := card_erase_add_one hu₀D
  have hm := mul_pred_self q hq3
  have hlb : ∀ x, adj v x → x ≠ u₀ → (Rof adj v x).card + q * (q - 1) ≤
      (((nb adj v).erase u₀).biUnion (Rof adj v)).card := by
    intro x hx hne
    have hxD : x ∈ (nb adj v).erase u₀ := mem_erase.mpr ⟨hne, mem_nb.mpr hx⟩
    have hsplit' := H.B_erase v ((nb adj v).erase u₀) (erase_subset _ _) hxD
    have hcard' := card_erase_add_one hxD
    have hlb' := le_card_biUnion (Rof adj v) q (((nb adj v).erase u₀).erase x)
      (H.Rdisj v _ ((erase_subset _ _).trans (erase_subset _ _))) (fun u hu => by
        rw [mem_erase, mem_erase, mem_nb] at hu
        exact hge' u hu.2.2 hu.2.1)
    have hE : (((nb adj v).erase u₀).erase x).card = q - 1 := by omega
    rw [hE] at hlb'
    omega
  refine ⟨⟨u₀, hu₀, hu₀e, fun u hu hne => ?_⟩, ?_⟩
  · have h1 := hge' u hu hne
    have h2 := hlb u hu hne
    omega
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((nb adj v).erase u₀).card by omega)
    rw [mem_erase, mem_nb] at hx
    have h1 := hge' x hx.2 hx.1
    have h2 := hlb x hx.2 hx.1
    omega

/-- every vertex is at distance `≤ 2` from a vertex of degree `≥ q+1` -/
lemma near {v : V} (hd : q + 1 ≤ (nb adj v).card) {x : V} (hx : x ≠ v) (hvx : ¬ adj v x) :
    ∃ u, adj v u ∧ adj u x := by
  have h1 := H.deg_le v
  rcases (show (nb adj v).card = q + 1 ∨ (nb adj v).card = q + 2 by omega) with h | h
  · exact near_of_full (H.degB h).2 hx hvx
  · exact near_of_full (H.degC h).2 hx hvx

/-- no vertex of degree in `[2, q-1]` -/
lemma deg_mid (v : V) (h2 : 2 ≤ (nb adj v).card) (hlt : (nb adj v).card < q) : False := by
  obtain ⟨u, hu, u', hu', hne⟩ := one_lt_card.mp h2
  rw [mem_nb] at hu hu'
  have h1 := H.pair hu hu' hne
  -- a neighbour with `r ≥ q+1` has degree `q+2`, and all its neighbours have degree `≥ q`
  have key : ∀ w, adj v w → q + 1 ≤ (Rof adj v w).card → False := by
    intro w hw hr
    have h3 := H.deg_eq hw
    have h4 := H.deg_le w
    have h5 : (nb adj w).card = q + 2 := by omega
    have h6 := (H.degC h5).1 v (H.symm _ _ hw)
    have h7 := H.deg_eq (H.symm _ _ hw)
    omega
  by_cases h3 : q + 1 ≤ (Rof adj v u).card
  · exact key u hu h3
  · exact key u' hu' (by omega)

lemma card_ge_16 : 16 ≤ Fintype.card V := by
  have hq3 := H.q3
  have hN := H.card
  have := Nat.mul_le_mul hq3 hq3
  omega

/-- two adjacent vertices `a, b` cover at most `2q` further vertices -/
lemma edge_cover {v a b : V} (hab : adj a b) (hv : ∀ x, x ≠ a → x ≠ b → ¬ adj v x) :
    (U3 adj v a b).card ≤ 2 * q := by
  have hba := H.symm _ _ hab
  have hone : ∀ c d, adj c d →
      (∀ x, x ∈ U3 adj v a b → x ≠ c ∧ x ≠ d ∧ (adj c x ∨ adj d x)) →
      (U3 adj v a b).card + 1 ≤ (nb adj c).card + (Rof adj c d).card := by
    intro c d hcd hU
    have hsub : U3 adj v a b ⊆ (nb adj c).erase d ∪ Rof adj c d := by
      intro x hx
      obtain ⟨hxc, hxd, hadj⟩ := hU x hx
      rw [mem_union, mem_erase, mem_nb, mem_Rof]
      by_cases hcx : adj c x
      · exact Or.inl ⟨hxd, hcx⟩
      · rcases hadj with h | h
        · exact absurd h hcx
        · exact Or.inr ⟨h, hxc, hcx⟩
    have h1 := card_le_card hsub
    have h2 := card_union_le ((nb adj c).erase d) (Rof adj c d)
    have h3 := card_erase_add_one (show d ∈ nb adj c from mem_nb.mpr hcd)
    omega
  have hUa : ∀ x, x ∈ U3 adj v a b → x ≠ a ∧ x ≠ b ∧ (adj a x ∨ adj b x) := by
    intro x hx
    rw [mem_U3] at hx
    obtain ⟨-, hxa, hxb, hadj⟩ := hx
    refine ⟨hxa, hxb, ?_⟩
    rcases hadj with h | h
    · exact absurd h (hv x hxa hxb)
    · exact h
  have key : ∀ c d, adj c d → q + 1 ≤ (nb adj c).card →
      (nb adj c).card + (Rof adj c d).card ≤ 2 * q + 1 := by
    intro c d hcd hc
    have h1 := H.deg_le c
    rcases (show (nb adj c).card = q + 1 ∨ (nb adj c).card = q + 2 by omega) with h | h
    · obtain ⟨⟨u₀, hu₀, h3, h4⟩, -⟩ := H.degB h
      by_cases hd : d = u₀
      · rw [hd]
        omega
      · have := h4 d hcd hd
        omega
    · have := (H.degC h).1 d hcd
      omega
  by_cases ha : q + 1 ≤ (nb adj a).card
  · have h1 := hone a b hab hUa
    have h2 := key a b hab ha
    omega
  · by_cases hb : q + 1 ≤ (nb adj b).card
    · have h1 := hone b a hba
        (fun x hx => ⟨(hUa x hx).2.1, (hUa x hx).1, (hUa x hx).2.2.symm⟩)
      have h2 := key b a hba hb
      omega
    · have h1 := hone a b hab hUa
      have h2 := H.deg_eq hab
      omega

/-- no isolated vertex -/
lemma deg0 (v : V) (hd : (nb adj v).card = 0) : False := by
  have hq3 := H.q3
  have h16 := H.card_ge_16
  have hiso : ∀ x, ¬ adj v x := by
    intro x hx
    have : x ∈ nb adj v := mem_nb.mpr hx
    rw [card_eq_zero.mp hd] at this
    exact absurd this (notMem_empty x)
  have hcard : 1 < ((univ : Finset V).erase v).card := by
    have := card_erase_add_one (mem_univ v)
    rw [card_univ] at this
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hcard
  rw [mem_erase] at ha hb
  -- some edge `cx` exists, because `U(v,a,b)` is not empty
  have h3 := H.bigU v a b (Ne.symm ha.1) (Ne.symm hb.1) hab
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (U3 adj v a b).card by omega)
  rw [mem_U3] at hx
  obtain ⟨hxv, -, -, hadj⟩ := hx
  obtain ⟨c, hcv, hcx⟩ : ∃ c, c ≠ v ∧ adj c x := by
    rcases hadj with h | h | h
    · exact absurd h (hiso x)
    · exact ⟨a, ha.1, h⟩
    · exact ⟨b, hb.1, h⟩
  have h1 := H.edge_cover (v := v) hcx (fun y _ _ => hiso y)
  have h2 := H.bigU v c x (Ne.symm hcv) (Ne.symm hxv) (H.ne_of_adj hcx)
  omega

/-- no vertex of degree 1 -/
lemma deg1 (v : V) (hd : (nb adj v).card = 1) : False := by
  have hq3 := H.q3
  have h16 := H.card_ge_16
  obtain ⟨u, hu⟩ := card_eq_one.mp hd
  have hvu : adj v u := by
    have : u ∈ nb adj v := by
      rw [hu]
      exact mem_singleton_self u
    exact mem_nb.mp this
  have honly : ∀ x, adj v x → x = u := by
    intro x hx
    have : x ∈ nb adj v := mem_nb.mpr hx
    rw [hu, mem_singleton] at this
    exact this
  by_cases hw : ∃ w, w ≠ v ∧ adj u w
  · obtain ⟨w, hwv, huw⟩ := hw
    have h1 := H.edge_cover (v := v) huw (fun x hxu _ h => hxu (honly x h))
    have h2 := H.bigU v u w (H.ne_of_adj hvu) (Ne.symm hwv) (H.ne_of_adj huw)
    omega
  · push Not at hw
    have huv : u ∈ (univ : Finset V).erase v :=
      mem_erase.mpr ⟨(H.ne_of_adj hvu).symm, mem_univ u⟩
    have hcard : 0 < (((univ : Finset V).erase v).erase u).card := by
      have e1 := card_erase_add_one (mem_univ v)
      have e2 := card_erase_add_one huv
      rw [card_univ] at e1
      omega
    obtain ⟨w, hw'⟩ := card_pos.mp hcard
    rw [mem_erase, mem_erase] at hw'
    have hsub : U3 adj v u w ⊆ nb adj w := by
      intro x hx
      rw [mem_U3] at hx
      obtain ⟨hxv, hxu, hxw, hadj⟩ := hx
      rw [mem_nb]
      rcases hadj with h | h | h
      · exact absurd (honly x h) hxu
      · exact absurd h (hw x hxv)
      · exact h
    have h1 := card_le_card hsub
    have h4 := H.bigU v u w (H.ne_of_adj hvu) (Ne.symm hw'.2.1) (Ne.symm hw'.1)
    have h6 := H.deg_le w
    omega

/-- every degree is at least `q` -/
lemma deg_ge (v : V) : q ≤ (nb adj v).card := by
  by_contra hlt
  push Not at hlt
  rcases (show (nb adj v).card = 0 ∨ (nb adj v).card = 1 ∨ 2 ≤ (nb adj v).card by omega)
    with h | h | h
  · exact H.deg0 v h
  · exact H.deg1 v h
  · exact H.deg_mid v h hlt

/-- `r_v(u) ≥ q-1` for every edge `vu` -/
lemma r_ge {v u : V} (hu : adj v u) : q ≤ (Rof adj v u).card + 1 := by
  have hq3 := H.q3
  have h1 := H.deg_ge v
  have h2 := H.deg_le v
  rcases (show (nb adj v).card = q ∨ (nb adj v).card = q + 1 ∨ (nb adj v).card = q + 2 by omega)
    with h | h | h
  · -- there is another neighbour `u'`, and `r_{u'} ≤ q+1`
    have h3 := card_erase_add_one (show u ∈ nb adj v from mem_nb.mpr hu)
    obtain ⟨u', hu'⟩ := card_pos.mp (show 0 < ((nb adj v).erase u).card by omega)
    rw [mem_erase, mem_nb] at hu'
    have h4 := H.pair hu hu'.2 (Ne.symm hu'.1)
    have h5 := H.deg_eq hu'.2
    have h6 := H.deg_le u'
    omega
  · obtain ⟨⟨u₀, hu₀, h3, h4⟩, -⟩ := H.degB h
    by_cases hne : u = u₀
    · rw [hne]
      omega
    · have := h4 u hu hne
      omega
  · have := (H.degC h).1 u hu
    omega

end Hyp

end MooreC
