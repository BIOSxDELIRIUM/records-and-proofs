import RamseyC4K3_MooreHyp
import RamseyC4K3_Defs
import Mathlib.Tactic.Ring

/-!
# Theorem C, part 7: `R(C₄, K_{3,q²-q+1}) ≤ (q+1)²+2`

For `q ≥ 2` there is no graph on `(q+1)²+2` vertices without `C₄` and without `K_{3,q²-q+1}` in the
complement (Harborth–Mengersen 1996).  Proof by the local apparatus: `|U(T)| ≥ 3q` for all triples
forces all degrees to be `≤ 1`.
-/

open Finset

namespace MooreC

open LocalCount

/-- `|V| = (q+1)²+2`, no `C4`, `|U(T)| ≥ 3q` for all triples. -/
structure Hyp2 {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (q : ℕ) : Prop extends C4Free adj where
  bigU : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 3 * q ≤ (U3 adj a b c).card
  q2 : 2 ≤ q
  card : Fintype.card V = q * q + 2 * q + 3

lemma arith2 (q e S1 S2 BD Rc N d M3 Uc : ℕ) (hq : 2 ≤ q) (h1 : 3 * q ≤ Uc)
    (h2 : Uc ≤ 1 + M3 + S1) (hM : M3 ≤ 3) (h3 : (q - 1) * e ≤ S2) (h4 : BD = S1 + S2)
    (h5 : BD ≤ Rc) (h6 : Rc + d + 1 = N) (h7 : N = q * q + 2 * q + 3) (h8 : e + 3 = d)
    (h9 : q + 4 ≤ d) : False := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h3
  have k1 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by ring
  have k2 : p * (p + 2) ≤ p * e := Nat.mul_le_mul_left p (by omega)
  rw [Nat.mul_add] at k2
  omega

namespace Hyp2

open C4Free

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  {q : ℕ} (H : Hyp2 adj q)
include H

lemma pair {v u u' : V} (hu : adj v u) (hu' : adj v u') (hne : u ≠ u') :
    3 * q + 2 ≤ (nb adj v).card + ((Rof adj v u).card + (Rof adj v u').card) := by
  have h1 := P2 hu hu' hne
  have h2 := H.bigU v u u' (H.ne_of_adj hu) (H.ne_of_adj hu') hne
  omega

lemma deg_lt (v : V) : (nb adj v).card < q + 4 := by
  by_contra hd
  push Not at hd
  have hq2 := H.q2
  have hLD : (nb adj v).filter (fun u => (Rof adj v u).card + 2 ≤ q) ⊆ nb adj v :=
    filter_subset _ _
  have hL2 : ((nb adj v).filter (fun u => (Rof adj v u).card + 2 ≤ q)).card ≤ 2 := by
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
  have hrest := le_card_biUnion (Rof adj v) (q - 1) ((nb adj v) \ {a, b, c})
    (H.Rdisj v _ Finset.sdiff_subset) (fun u hu => by
      rw [mem_sdiff] at hu
      have hxL : u ∉ (nb adj v).filter (fun u => (Rof adj v u).card + 2 ≤ q) :=
        fun h => hu.2 (hLT h)
      rw [mem_filter] at hxL
      have : ¬ ((Rof adj v u).card + 2 ≤ q) := fun h => hxL ⟨hu.1, h⟩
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
  exact arith2 q ((nb adj v) \ {a, b, c}).card
    ((Rof adj v a).card + ((Rof adj v b).card + (Rof adj v c).card))
    ((((nb adj v) \ {a, b, c})).biUnion (Rof adj v)).card
    ((nb adj v).biUnion (Rof adj v)).card (RR adj v).card (Fintype.card V) (nb adj v).card
    ((Mof adj v a).card + (Mof adj v b).card + (Mof adj v c).card) (U3 adj a b c).card
    hq2 hU (by omega) (by omega) hrest (by omega) hbud hR hN hcard hd

lemma deg_ne_three (v : V) : (nb adj v).card ≠ q + 3 := by
  intro hd
  have hN := H.card
  have hR := H.card_RR v
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  -- at least `q+2` of the `q+3` neighbours have `r ≥ q`
  have hbig : ∃ X ⊆ nb adj v, X.card = q + 2 ∧ ∀ u ∈ X, q ≤ (Rof adj v u).card := by
    by_cases hlow : ∃ x, adj v x ∧ (Rof adj v x).card + 1 ≤ q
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
  have hlb := le_card_biUnion (Rof adj v) q X (H.Rdisj v X hX) hXr
  have hmono := card_le_card (biUnion_subset_biUnion_of_subset_left (Rof adj v) hX)
  rw [hXc, Nat.mul_add] at hlb
  omega

lemma deg_ne (v : V) : (nb adj v).card ≠ q + 2 := by
  intro hd
  have hq2 := H.q2
  have hN := H.card
  have hR := H.card_RR v
  have hbud := card_le_card (B_sub (adj := adj) v (nb adj v))
  by_cases hlow : ∃ x, adj v x ∧ (Rof adj v x).card + 1 ≤ q
  · obtain ⟨x, hx, hxl⟩ := hlow
    have hxD : x ∈ nb adj v := mem_nb.mpr hx
    have hsplit := H.B_erase v (nb adj v) (Finset.Subset.refl _) hxD
    have hcard := card_erase_add_one hxD
    have hlb := le_card_biUnion (Rof adj v) (q + 1) ((nb adj v).erase x)
      (H.Rdisj v _ (erase_subset _ _)) (fun u hu => by
        rw [mem_erase, mem_nb] at hu
        have := H.pair hx hu.2 (Ne.symm hu.1)
        omega)
    have hE : ((nb adj v).erase x).card = q + 1 := by omega
    have hm : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
    rw [hE, hm] at hlb
    omega
  · push Not at hlow
    have hlb := le_card_biUnion (Rof adj v) q (nb adj v)
      (H.Rdisj v _ (Finset.Subset.refl _)) (fun u hu => by
        have := hlow u (mem_nb.mp hu)
        omega)
    rw [hd, Nat.mul_add] at hlb
    omega

lemma deg_le_one (v : V) : (nb adj v).card ≤ 1 := by
  by_contra hd
  push Not at hd
  have hle : ∀ w, (nb adj w).card ≤ q + 1 := by
    intro w
    have h1 := H.deg_lt w
    have h2 := H.deg_ne w
    have h3 := H.deg_ne_three w
    omega
  obtain ⟨u, hu, u', hu', hne⟩ := one_lt_card.mp hd
  rw [mem_nb] at hu hu'
  have h1 := H.pair hu hu' hne
  have h2 := H.deg_eq hu
  have h3 := H.deg_eq hu'
  have h4 := hle v
  have h5 := hle u
  have h6 := hle u'
  omega

theorem no_graph : False := by
  have hq2 := H.q2
  have hN := H.card
  obtain ⟨a, -, b, -, c, -, hab, hac, hbc⟩ := two_lt_card.mp
    (show 2 < (univ : Finset V).card by rw [card_univ]; omega)
  have hU := H.bigU a b c hab hac hbc
  have hsub : U3 adj a b c ⊆ (nb adj a ∪ nb adj b) ∪ nb adj c := by
    intro x hx
    rw [mem_U3] at hx
    simp only [mem_union, mem_nb]
    tauto
  have h1 := card_le_card hsub
  have h2 := card_union_le (nb adj a ∪ nb adj b) (nb adj c)
  have h3 := card_union_le (nb adj a) (nb adj b)
  have h4 := H.deg_le_one a
  have h5 := H.deg_le_one b
  have h6 := H.deg_le_one c
  omega

end Hyp2

/-- If the complement of a graph on `N` vertices has no `K_{3,n}`, then `|U(T)| ≥ N - n - 2`. -/
lemma U3_large {N n : ℕ} {adj : Fin N → Fin N → Prop} [DecidableRel adj]
    (hK : ¬ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin N), S.card = n ∧
      ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ adj a x ∧ ¬ adj b x ∧ ¬ adj c x)
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    N ≤ (U3 adj a b c).card + n + 2 := by
  by_contra hU
  push Not at hU
  let W : Finset (Fin N) :=
    univ.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ adj a x ∧ ¬ adj b x ∧ ¬ adj c x)
  have hcov : (univ : Finset (Fin N)) ⊆ ({a, b, c} ∪ U3 adj a b c) ∪ W := by
    intro x _
    simp only [mem_union, mem_insert, mem_singleton, mem_U3, W, mem_filter, mem_univ, true_and]
    tauto
  have k1 := card_le_card hcov
  have k2 := card_union_le ({a, b, c} ∪ U3 adj a b c) W
  have k3 := card_union_le ({a, b, c} : Finset (Fin N)) (U3 adj a b c)
  have k4 : ({a, b, c} : Finset (Fin N)).card ≤ 3 := card_le_three
  rw [card_univ, Fintype.card_fin] at k1
  obtain ⟨S, hSW, hS⟩ := exists_subset_card_eq (show n ≤ W.card by omega)
  exact hK ⟨a, b, c, hab, hac, hbc, S, hS, fun x hx => (mem_filter.mp (hSW hx)).2⟩

/-- `C₄`-freeness in the form used by `C4Free`. -/
lemma base_of {N : ℕ} {adj : Fin N → Fin N → Prop} (hs : ∀ x y, adj x y → adj y x)
    (hi : ∀ x, ¬ adj x x)
    (hC : ¬ ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b ∧ adj b c ∧ adj c d ∧ adj d a) : C4Free adj := by
  have hne : ∀ x y, adj x y → x ≠ y := by
    rintro x y hxy rfl
    exact hi x hxy
  refine ⟨hs, hi, fun a b c d hac hbd hab hbc hcd hda => ?_⟩
  exact hC ⟨a, b, c, d, hne _ _ hab, hac, (hne _ _ hda).symm, hne _ _ hbc, hbd, hne _ _ hcd,
    hab, hbc, hcd, hda⟩

end MooreC

open MooreC LocalCount in
/-- `R(C₄, K_{3,q²-q+1}) ≤ (q+1)²+2` for `q ≥ 2`. -/
theorem arrows_add_two (q : ℕ) (hq : 2 ≤ q) : Arrows ((q + 1) ^ 2 + 2) (q ^ 2 - q + 1) := by
  classical
  intro adj hs hi
  by_contra h
  rw [not_or] at h
  have e1 : (q + 1) ^ 2 = q * q + 2 * q + 1 := by ring
  have e2 : q ^ 2 = q * q := by ring
  have e3 : q ≤ q * q := Nat.le_mul_of_pos_left q (by omega)
  refine Hyp2.no_graph (adj := adj) (q := q) ⟨base_of hs hi h.1, ?_, hq, ?_⟩
  · intro a b c hab hac hbc
    have := U3_large h.2 hab hac hbc
    omega
  · rw [Fintype.card_fin]
    omega
