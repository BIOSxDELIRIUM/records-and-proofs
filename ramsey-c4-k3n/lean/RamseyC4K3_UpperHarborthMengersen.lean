import RamseyC4K3_UpperRegular

/-!
# The bound of Harborth and Mengersen

`R(C₄, K_{3,n}) ≤ n + 3p + 2` for `n = (p-1)² + s`, `p ≥ 2`, `s ≤ 2p - 1`: this is Theorem 3(i) of
Harborth and Mengersen (1996) for `p ≤ s ≤ 2p - 1` (for smaller `s` they have a better bound).
The proof is the same local count: `|U(T)| ≥ 3p` for all triples forces all degrees to be at most 1.
-/

open Finset

namespace LocalCount

open C4Free (B_sub P2 P3)

/-- Standing hypotheses: no `C4`, `|U(T)| ≥ 3p` for all triples `T`, `|V| = p²+p+3+s`,
`p ≥ 2`, `s ≤ 2p-1`. -/
structure HypH {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (p s : ℕ) : Prop extends C4Free adj where
  bigU : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 3 * p ≤ (U3 adj a b c).card
  p2 : 2 ≤ p
  s_le : s + 1 ≤ 2 * p
  card : Fintype.card V = p * p + p + 3 + s

namespace HypH

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {p s : ℕ} (H : HypH adj p s)
include H

lemma pair {v u u' : V} (hu : adj v u) (hu' : adj v u') (hne : u ≠ u') :
    3 * p + 2 ≤ (nb adj v).card + ((Rof adj v u).card + (Rof adj v u').card) := by
  have h1 := P2 hu hu' hne
  have h2 := H.bigU v u u' (H.ne_of_adj hu) (H.ne_of_adj hu') hne
  omega

/-- If the pair condition reads `r_u + r_w ≥ 2k - 1` or more, then either all `r ≥ k`, or all but
one are `≥ k`; in any case `k (deg v - 1) + deg v + 1 ≤ |V|`. -/
lemma most {v : V} {k : ℕ} (hd : 1 ≤ (nb adj v).card)
    (hk : (nb adj v).card + 2 * k ≤ 3 * p + 3) :
    k * ((nb adj v).card - 1) + (nb adj v).card + 1 ≤ Fintype.card V := by
  by_cases hlow : ∃ x, adj v x ∧ (Rof adj v x).card < k
  · obtain ⟨x, hx, hxl⟩ := hlow
    have hcard := card_erase_add_one (show x ∈ nb adj v from mem_nb.mpr hx)
    have h := H.budget v ((nb adj v).erase x) (erase_subset _ _) k (fun u hu => by
      rw [mem_erase, mem_nb] at hu
      have := H.pair hx hu.2 (Ne.symm hu.1)
      omega)
    rwa [show ((nb adj v).erase x).card = (nb adj v).card - 1 by omega] at h
  · push Not at hlow
    obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq
      (show (nb adj v).card - 1 ≤ (nb adj v).card by omega)
    have h := H.budget v X hX k (fun u hu => hlow u (mem_nb.mp (hX hu)))
    rwa [hXc] at h

lemma deg_le (v : V) : (nb adj v).card ≤ p + 1 := by
  have hp2 := H.p2
  have hN := H.card
  have hs := H.s_le
  by_contra hd
  push Not at hd
  rcases (show (nb adj v).card = p + 2 ∨ (nb adj v).card = p + 3 ∨ (nb adj v).card = p + 4 ∨
    p + 5 ≤ (nb adj v).card by omega) with h | h | h | h
  · -- degree `p+2`: `r_u + r_w ≥ 2p`
    have h1 := H.most (v := v) (k := p) (by omega) (by omega)
    have k0 : p * (p + 1) = p * p + p * 1 := Nat.mul_add p p 1
    rw [h, show p + 2 - 1 = p + 1 by omega] at h1
    by_cases hlow : ∃ x, adj v x ∧ (Rof adj v x).card < p
    · obtain ⟨x, hx, hxl⟩ := hlow
      have hcard := card_erase_add_one (show x ∈ nb adj v from mem_nb.mpr hx)
      have h2 := H.budget v ((nb adj v).erase x) (erase_subset _ _) (p + 1) (fun u hu => by
        rw [mem_erase, mem_nb] at hu
        have := H.pair hx hu.2 (Ne.symm hu.1)
        omega)
      rw [show ((nb adj v).erase x).card = p + 1 by omega] at h2
      have k1 : (p + 1) * (p + 1) = p * (p + 1) + 1 * (p + 1) := Nat.add_mul p 1 (p + 1)
      omega
    · push Not at hlow
      have h2 := H.budget v (nb adj v) (Finset.Subset.refl _) p (fun u hu => hlow u (mem_nb.mp hu))
      have k1 : p * (p + 2) = p * p + p * 2 := Nat.mul_add p p 2
      rw [h] at h2
      omega
  · -- degree `p+3`: `r_u + r_w ≥ 2p - 1`
    have h1 := H.most (v := v) (k := p) (by omega) (by omega)
    have k0 : p * (p + 2) = p * p + p * 2 := Nat.mul_add p p 2
    rw [h, show p + 3 - 1 = p + 2 by omega] at h1
    omega
  · -- degree `p+4`: `r_u + r_w ≥ 2p - 2`
    by_cases hlow : ∃ x, adj v x ∧ (Rof adj v x).card + 2 ≤ p
    · obtain ⟨x, hx, hxl⟩ := hlow
      have hcard := card_erase_add_one (show x ∈ nb adj v from mem_nb.mpr hx)
      have h2 := H.budget v ((nb adj v).erase x) (erase_subset _ _) p (fun u hu => by
        rw [mem_erase, mem_nb] at hu
        have := H.pair hx hu.2 (Ne.symm hu.1)
        omega)
      have k1 : p * (p + 3) = p * p + p * 3 := Nat.mul_add p p 3
      rw [show ((nb adj v).erase x).card = p + 3 by omega] at h2
      omega
    · push Not at hlow
      have h2 := H.budget v (nb adj v) (Finset.Subset.refl _) (p - 1) (fun u hu => by
        have := hlow u (mem_nb.mp hu)
        omega)
      have k1 := mul_pred (p := p) (m := p + 4) (by omega)
      have k2 : p * (p + 4) = p * p + p * 4 := Nat.mul_add p p 4
      rw [h] at h2
      omega
  · -- degree `≥ p+5`: triples
    have h1 := H.budget_triple v (p := p) (m := 3 * p - 4) (by omega)
      (fun a b c ha hb hc hab hac hbc => by
        have h1 := P3 (adj := adj) v a b c
        have h2 := H.bigU a b c hab hac hbc
        have h3 := H.Mof_card_le ha
        have h4 := H.Mof_card_le hb
        have h5 := H.Mof_card_le hc
        omega) (by omega) hp2
    have k1 := mul_pred (p := p) (m := (nb adj v).card - 3) (by omega)
    have k2 : p * (p + 2) ≤ p * ((nb adj v).card - 3) := Nat.mul_le_mul_left p (by omega)
    have k3 : p * (p + 2) = p * p + p * 2 := Nat.mul_add p p 2
    omega

theorem no_graph : False := by
  have hp2 := H.p2
  have hN := H.card
  obtain ⟨v, -⟩ := card_pos.mp (show 0 < (univ : Finset V).card by rw [card_univ]; omega)
  have h2 := H.two_le_deg (q := p + 1) (by omega) (by omega)
    (fun a b c hab hac hbc => by have := H.bigU a b c hab hac hbc; omega) H.deg_le v
  obtain ⟨u, hu, u', hu', hne⟩ := one_lt_card.mp h2
  rw [mem_nb] at hu hu'
  have h1 := H.pair hu hu' hne
  have h3 := H.r_succ_le hu
  have h4 := H.r_succ_le hu'
  have h5 := H.deg_le u
  have h6 := H.deg_le u'
  have h7 := H.deg_le v
  omega

end HypH

end LocalCount
