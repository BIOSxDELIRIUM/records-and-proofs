import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-!
# Counting lemmas and the local structure of a graph without `C₄`

The graph is a symmetric irreflexive relation `adj` on a finite type `V`.
For a vertex `v` with neighbourhood `D = N(v)`, `R = V \ N[v]`, `R_u = N(u) ∩ R`:
(F1) `|N(u) ∩ N(v)| ≤ 1`, (F2) the `R_u` (`u ∈ D`) are pairwise disjoint (no `C4`),
(F3) `deg u = 1 + |N(u) ∩ N(v)| + r_u`, where `r_u = |R_u|`,
(P2) `|U(v,u,u')| ≤ |D| - 2 + r_u + r_{u'}`,
(P3) `|U(a,b,c)| ≤ 1 + Σ |N(·) ∩ D| + r_a + r_b + r_c`, where `U(T) = (N(a)∪N(b)∪N(c)) \ T`.
Sums `Σ_{u ∈ X} r_u` are represented by `|⋃_{u ∈ X} R_u|` (disjoint union).
Plus a handshake parity lemma.  Automation: `omega`, `simp` only (light imports, low memory).
-/

open Finset

namespace LocalCount

/-! ## General counting lemmas -/

lemma le_card_biUnion {ι α : Type*} [DecidableEq ι] [DecidableEq α] (t : ι → Finset α) (m : ℕ)
    (X : Finset ι) (hd : ∀ u ∈ X, ∀ w ∈ X, u ≠ w → Disjoint (t u) (t w))
    (hm : ∀ u ∈ X, m ≤ (t u).card) : m * X.card ≤ (X.biUnion t).card := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (t a) (s.biUnion t) := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hd a (mem_insert_self a s) i (mem_insert_of_mem hi)
        (fun h => ha (by rw [h]; exact hi))
    have h1 := ih (fun u hu w hw huw => hd u (mem_insert_of_mem hu) w (mem_insert_of_mem hw) huw)
      (fun u hu => hm u (mem_insert_of_mem hu))
    have h2 := hm a (mem_insert_self a s)
    rw [biUnion_insert, card_union_of_disjoint hdisj, card_insert_of_notMem ha, Nat.mul_add,
      Nat.mul_one]
    omega

lemma card_biUnion_eq_mul {ι α : Type*} [DecidableEq ι] [DecidableEq α] (t : ι → Finset α)
    (k : ℕ) (X : Finset ι) (hd : ∀ u ∈ X, ∀ w ∈ X, u ≠ w → Disjoint (t u) (t w))
    (hk : ∀ u ∈ X, (t u).card = k) : (X.biUnion t).card = k * X.card := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (t a) (s.biUnion t) := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hd a (mem_insert_self a s) i (mem_insert_of_mem hi)
        (fun h => ha (by rw [h]; exact hi))
    have h1 := ih (fun u hu w hw huw => hd u (mem_insert_of_mem hu) w (mem_insert_of_mem hw) huw)
      (fun u hu => hk u (mem_insert_of_mem hu))
    have h2 := hk a (mem_insert_self a s)
    rw [biUnion_insert, card_union_of_disjoint hdisj, card_insert_of_notMem ha, Nat.mul_add,
      Nat.mul_one]
    omega

/-- A finset closed under a fixed-point-free involution has even cardinality. -/
lemma even_card_of_invol {α : Type*} [DecidableEq α] (σ : α → α) (P : Finset α)
    (hmem : ∀ p ∈ P, σ p ∈ P) (hne : ∀ p ∈ P, σ p ≠ p) (hinv : ∀ p ∈ P, σ (σ p) = p) :
    P.card % 2 = 0 := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · rw [h, card_empty]
    · have hσp : σ p ∈ P.erase p := mem_erase.mpr ⟨hne p hp, hmem p hp⟩
      have h1 := card_erase_add_one hσp
      have h2 := card_erase_add_one hp
      have hss : (P.erase p).erase (σ p) ⊂ P :=
        (erase_subset _ _).trans_ssubset (erase_ssubset hp)
      have hmem' : ∀ x ∈ (P.erase p).erase (σ p), σ x ∈ (P.erase p).erase (σ p) := by
        intro x hx
        rw [mem_erase, mem_erase] at hx
        obtain ⟨hx1, hx2, hx3⟩ := hx
        rw [mem_erase, mem_erase]
        refine ⟨fun h => hx2 ?_, fun h => hx1 ?_, hmem x hx3⟩
        · calc x = σ (σ x) := (hinv x hx3).symm
            _ = σ (σ p) := by rw [h]
            _ = p := hinv p hp
        · calc x = σ (σ x) := (hinv x hx3).symm
            _ = σ p := by rw [h]
      have hne' : ∀ x ∈ (P.erase p).erase (σ p), σ x ≠ x := by
        intro x hx
        rw [mem_erase, mem_erase] at hx
        exact hne x hx.2.2
      have hinv' : ∀ x ∈ (P.erase p).erase (σ p), σ (σ x) = x := by
        intro x hx
        rw [mem_erase, mem_erase] at hx
        exact hinv x hx.2.2
      have key := ih _ hss hmem' hne' hinv'
      omega

/-- Handshake: if a symmetric irreflexive relation is `k`-regular on `S` with `k` odd,
then `|S|` is even. -/
lemma even_card_of_regular {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (S : Finset V) (k : ℕ) (hk : k % 2 = 1) (h : ∀ x ∈ S, (S.filter (adj x)).card = k) :
    S.card % 2 = 0 := by
  have hPeq : (S ×ˢ S).filter (fun p : V × V => adj p.1 p.2) =
      S.biUnion (fun x => ({x} : Finset V) ×ˢ S.filter (adj x)) := by
    ext p
    simp only [mem_filter, mem_product, mem_biUnion, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨p.1, h1, rfl, h2, h3⟩
    · rintro ⟨x, hx, hpx, h2, h3⟩
      rw [hpx]
      exact ⟨⟨hx, h2⟩, h3⟩
  have hP : ((S ×ˢ S).filter (fun p : V × V => adj p.1 p.2)).card = k * S.card := by
    rw [hPeq]
    apply card_biUnion_eq_mul
    · intro _ _ _ _ huw
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [mem_product, mem_singleton] at hp hp'
      exact huw (hp.1.symm.trans hp'.1)
    · intro u hu
      rw [card_product, card_singleton, Nat.one_mul]
      exact h u hu
  have hE := even_card_of_invol Prod.swap ((S ×ˢ S).filter (fun p : V × V => adj p.1 p.2))
    (fun p hp => by
      rw [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hsymm _ _ hp.2⟩)
    (fun p hp heq => by
      rw [mem_filter] at hp
      have h12 : p.1 = p.2 := by
        have := congrArg Prod.fst heq
        simpa using this.symm
      have h2 := hp.2
      rw [h12] at h2
      exact hirr _ h2)
    (fun p _ => Prod.swap_swap p)
  rw [hP] at hE
  have hm := Nat.mul_mod k S.card 2
  rw [hk, Nat.one_mul, Nat.mod_mod] at hm
  omega

/-! ## Definitions -/

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

/-- neighbourhood `N(x)` -/
def nb (x : V) : Finset V := univ.filter (adj x)

/-- `R = V \ N[v]` -/
def RR (v : V) : Finset V := univ.filter (fun x => x ≠ v ∧ ¬ adj v x)

/-- `R_u = N(u) ∩ R` -/
def Rof (v u : V) : Finset V := (nb adj u).filter (fun x => x ≠ v ∧ ¬ adj v x)

/-- `N(u) ∩ N(v)` -/
def Mof (v u : V) : Finset V := (nb adj u).filter (fun x => adj v x)

/-- `U(T) = (N(a) ∪ N(b) ∪ N(c)) \ {a,b,c}` -/
def U3 (a b c : V) : Finset V :=
  univ.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ (adj a x ∨ adj b x ∨ adj c x))

end Defs

section Mem

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

omit [DecidableEq V] in
@[simp] lemma mem_nb {x y : V} : y ∈ nb adj x ↔ adj x y := by simp [nb]

@[simp] lemma mem_RR {v x : V} : x ∈ RR adj v ↔ x ≠ v ∧ ¬ adj v x := by simp [RR]

@[simp] lemma mem_Rof {v u x : V} : x ∈ Rof adj v u ↔ adj u x ∧ x ≠ v ∧ ¬ adj v x := by
  simp [Rof]

omit [DecidableEq V] in
@[simp] lemma mem_Mof {v u x : V} : x ∈ Mof adj v u ↔ adj u x ∧ adj v x := by simp [Mof]

@[simp] lemma mem_U3 {a b c x : V} :
    x ∈ U3 adj a b c ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ (adj a x ∨ adj b x ∨ adj c x) := by
  simp [U3]

end Mem

/-- a graph without `C4`, as a symmetric irreflexive relation -/
structure C4Free {V : Type*} (adj : V → V → Prop) : Prop where
  symm : ∀ x y, adj x y → adj y x
  irr : ∀ x, ¬ adj x x
  noC4 : ∀ a b c d, a ≠ c → b ≠ d → adj a b → adj b c → adj c d → adj d a → False

namespace C4Free

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
  (H : C4Free adj)
include H

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
lemma ne_of_adj {x y : V} (h : adj x y) : x ≠ y := by
  rintro rfl
  exact H.irr x h

lemma card_RR (v : V) : (RR adj v).card + (nb adj v).card + 1 = Fintype.card V := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V)) (adj v)
  have h2 : (univ.filter fun x => ¬ adj v x) = insert v (RR adj v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_RR]
    constructor
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨hxv, hx⟩
    · rintro (rfl | ⟨_, hx⟩)
      · exact H.irr _
      · exact hx
  have h3 : v ∉ RR adj v := by simp
  rw [h2, card_insert_of_notMem h3, card_univ] at h1
  have h4 : (nb adj v).card = (univ.filter (adj v)).card := rfl
  omega

/-- (F2) the sets `R_u`, `u ∈ N(v)`, are pairwise disjoint -/
lemma Rof_disj {v u u' : V} (hu : adj v u) (hu' : adj v u') (hne : u ≠ u') :
    Disjoint (Rof adj v u) (Rof adj v u') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_Rof] at hx hx'
  obtain ⟨hux, hxv, hvx⟩ := hx
  obtain ⟨hu'x, -, -⟩ := hx'
  exact H.noC4 v u x u' (Ne.symm hxv) hne hu hux (H.symm _ _ hu'x) (H.symm _ _ hu')

lemma Rdisj (v : V) (X : Finset V) (hX : X ⊆ nb adj v) :
    ∀ u ∈ X, ∀ w ∈ X, u ≠ w → Disjoint (Rof adj v u) (Rof adj v w) := fun _ hu _ hw huw =>
  H.Rof_disj (mem_nb.mp (hX hu)) (mem_nb.mp (hX hw)) huw

omit H in
/-- budget: `⋃_{u ∈ X} R_u ⊆ R` -/
lemma B_sub (v : V) (X : Finset V) : X.biUnion (Rof adj v) ⊆ RR adj v := by
  intro x hx
  rw [mem_biUnion] at hx
  obtain ⟨u, -, hx⟩ := hx
  rw [mem_Rof] at hx
  rw [mem_RR]
  exact ⟨hx.2.1, hx.2.2⟩

/-- splitting one index off a disjoint union -/
lemma B_erase (v : V) (X : Finset V) (hX : X ⊆ nb adj v) {x : V} (hx : x ∈ X) :
    (X.biUnion (Rof adj v)).card =
      (Rof adj v x).card + ((X.erase x).biUnion (Rof adj v)).card := by
  have hdisj : Disjoint (Rof adj v x) ((X.erase x).biUnion (Rof adj v)) := by
    rw [disjoint_biUnion_right]
    intro i hi
    rw [mem_erase] at hi
    exact H.Rof_disj (mem_nb.mp (hX hx)) (mem_nb.mp (hX hi.2)) (Ne.symm hi.1)
  calc (X.biUnion (Rof adj v)).card
      = ((insert x (X.erase x)).biUnion (Rof adj v)).card := by rw [insert_erase hx]
    _ = (Rof adj v x ∪ (X.erase x).biUnion (Rof adj v)).card := by rw [biUnion_insert]
    _ = _ := card_union_of_disjoint hdisj

/-- splitting a disjoint union along `T ⊆ X` -/
lemma B_split (v : V) (X T : Finset V) (hX : X ⊆ nb adj v) (hT : T ⊆ X) :
    (X.biUnion (Rof adj v)).card =
      (T.biUnion (Rof adj v)).card + ((X \ T).biUnion (Rof adj v)).card := by
  have hdisj : Disjoint (T.biUnion (Rof adj v)) ((X \ T).biUnion (Rof adj v)) := by
    rw [disjoint_biUnion_left]
    intro i hi
    rw [disjoint_biUnion_right]
    intro j hj
    rw [mem_sdiff] at hj
    exact H.Rof_disj (mem_nb.mp (hX (hT hi))) (mem_nb.mp (hX hj.1))
      (fun h => hj.2 (by rw [← h]; exact hi))
  calc (X.biUnion (Rof adj v)).card
      = ((T ∪ X \ T).biUnion (Rof adj v)).card := by rw [union_sdiff_of_subset hT]
    _ = (T.biUnion (Rof adj v) ∪ (X \ T).biUnion (Rof adj v)).card := by rw [union_biUnion]
    _ = _ := card_union_of_disjoint hdisj

/-- the disjoint union over three distinct neighbours -/
lemma B_three {v a b c : V} (ha : adj v a) (hb : adj v b) (hc : adj v c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b, c} : Finset V).biUnion (Rof adj v)).card =
      (Rof adj v a).card + ((Rof adj v b).card + (Rof adj v c).card) := by
  rw [biUnion_insert, biUnion_insert, singleton_biUnion]
  have h1 : Disjoint (Rof adj v b) (Rof adj v c) := H.Rof_disj hb hc hbc
  have h2 : Disjoint (Rof adj v a) (Rof adj v b ∪ Rof adj v c) := by
    rw [disjoint_union_right]
    exact ⟨H.Rof_disj ha hb hab, H.Rof_disj ha hc hac⟩
  rw [card_union_of_disjoint h2, card_union_of_disjoint h1]

/-- (F1) `|N(u) ∩ N(v)| ≤ 1` -/
lemma Mof_card_le {v u : V} (hu : adj v u) : (Mof adj v u).card ≤ 1 := by
  rw [card_le_one]
  intro w hw w' hw'
  rw [mem_Mof] at hw hw'
  by_contra hne
  exact H.noC4 v w u w' (H.ne_of_adj hu) hne hw.2 (H.symm _ _ hw.1) hw'.1 (H.symm _ _ hw'.2)

/-- (F3) `deg u = 1 + |N(u) ∩ N(v)| + r_u` for a neighbour `u` of `v` -/
lemma deg_eq {v u : V} (hu : adj v u) :
    (nb adj u).card = 1 + (Mof adj v u).card + (Rof adj v u).card := by
  have h1 := card_filter_add_card_filter_not (s := nb adj u) (adj v)
  have h2 : ((nb adj u).filter fun x => ¬ adj v x) = insert v (Rof adj v u) := by
    ext x
    simp only [mem_filter, mem_insert, mem_nb, mem_Rof]
    constructor
    · rintro ⟨h3, h4⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨h3, hxv, h4⟩
    · rintro (rfl | ⟨h3, _, h4⟩)
      · exact ⟨H.symm _ _ hu, H.irr _⟩
      · exact ⟨h3, h4⟩
  have h3 : v ∉ Rof adj v u := by simp
  rw [h2, card_insert_of_notMem h3] at h1
  have h4 : (Mof adj v u).card = ((nb adj u).filter (adj v)).card := rfl
  omega

/-- a common neighbour `w` of the adjacent vertices `v`, `u` gives `|N(u) ∩ N(v)| = 1` -/
lemma Mof_card_eq {v u w : V} (hu : adj v u) (h1 : adj v w) (h2 : adj u w) :
    (Mof adj v u).card = 1 := by
  have h3 := H.Mof_card_le hu
  have h4 : 0 < (Mof adj v u).card := card_pos.mpr ⟨w, mem_Mof.mpr ⟨h2, h1⟩⟩
  omega

omit [Fintype V] [DecidableRel adj] in
/-- two common neighbours of two different vertices coincide -/
lemma common_uniq {x y u u' : V} (hxy : x ≠ y) (h1 : adj x u) (h2 : adj y u) (h3 : adj x u')
    (h4 : adj y u') : u = u' := by
  by_contra hne
  exact H.noC4 x u y u' hxy hne h1 (H.symm _ _ h2) h4 (H.symm _ _ h3)

/-- (F3, weak form) `r_u + 1 ≤ deg u` -/
lemma r_succ_le {v u : V} (hu : adj v u) : (Rof adj v u).card + 1 ≤ (nb adj u).card := by
  have hsub : insert v (Rof adj v u) ⊆ nb adj u := by
    intro x hx
    rw [mem_insert] at hx
    rcases hx with rfl | hx
    · rw [mem_nb]
      exact H.symm _ _ hu
    · rw [mem_Rof] at hx
      rw [mem_nb]
      exact hx.1
  have hv : v ∉ Rof adj v u := by simp
  have := card_le_card hsub
  rw [card_insert_of_notMem hv] at this
  exact this

omit H in
/-- (P2) -/
lemma P2 {v u u' : V} (hu : adj v u) (hu' : adj v u') (hne : u ≠ u') :
    (U3 adj v u u').card + 2 ≤ (nb adj v).card + ((Rof adj v u).card + (Rof adj v u').card) := by
  have hsub : U3 adj v u u' ⊆ (((nb adj v).erase u).erase u' ∪ Rof adj v u) ∪ Rof adj v u' := by
    intro x hx
    rw [mem_U3] at hx
    obtain ⟨hxv, hxu, hxu', hadj⟩ := hx
    simp only [mem_union, mem_erase, mem_nb, mem_Rof]
    by_cases hvx : adj v x
    · exact Or.inl (Or.inl ⟨hxu', hxu, hvx⟩)
    · rcases hadj with h | h | h
      · exact absurd h hvx
      · exact Or.inl (Or.inr ⟨h, hxv, hvx⟩)
      · exact Or.inr ⟨h, hxv, hvx⟩
  have h0 := card_le_card hsub
  have h1 := card_union_le (((nb adj v).erase u).erase u' ∪ Rof adj v u) (Rof adj v u')
  have h2 := card_union_le (((nb adj v).erase u).erase u') (Rof adj v u)
  have hu1 : u ∈ nb adj v := mem_nb.mpr hu
  have hu2 : u' ∈ (nb adj v).erase u := mem_erase.mpr ⟨hne.symm, mem_nb.mpr hu'⟩
  have h3 := card_erase_add_one hu1
  have h4 := card_erase_add_one hu2
  omega

omit H in
/-- (P3), general form -/
lemma P3 (v a b c : V) :
    (U3 adj a b c).card ≤ 1 + (Mof adj v a).card + (Mof adj v b).card + (Mof adj v c).card +
      ((Rof adj v a).card + (Rof adj v b).card + (Rof adj v c).card) := by
  have hsub : U3 adj a b c ⊆ ((({v} ∪ Mof adj v a) ∪ Mof adj v b) ∪ Mof adj v c) ∪
      ((Rof adj v a ∪ Rof adj v b) ∪ Rof adj v c) := by
    intro x hx
    rw [mem_U3] at hx
    obtain ⟨-, -, -, hadj⟩ := hx
    simp only [mem_union, mem_singleton, mem_Mof, mem_Rof]
    by_cases hxv : x = v
    · exact Or.inl (Or.inl (Or.inl (Or.inl hxv)))
    · by_cases hvx : adj v x
      · rcases hadj with h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hvx⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨h, hvx⟩))
        · exact Or.inl (Or.inr ⟨h, hvx⟩)
      · rcases hadj with h | h | h
        · exact Or.inr (Or.inl (Or.inl ⟨h, hxv, hvx⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨h, hxv, hvx⟩))
        · exact Or.inr (Or.inr ⟨h, hxv, hvx⟩)
  have h0 := card_le_card hsub
  have h1 := card_union_le ((({v} ∪ Mof adj v a) ∪ Mof adj v b) ∪ Mof adj v c)
    ((Rof adj v a ∪ Rof adj v b) ∪ Rof adj v c)
  have h2 := card_union_le (({v} ∪ Mof adj v a) ∪ Mof adj v b) (Mof adj v c)
  have h3 := card_union_le ({v} ∪ Mof adj v a) (Mof adj v b)
  have h4 := card_union_le ({v} : Finset V) (Mof adj v a)
  have h5 := card_union_le (Rof adj v a ∪ Rof adj v b) (Rof adj v c)
  have h6 := card_union_le (Rof adj v a) (Rof adj v b)
  rw [card_singleton] at h4
  omega

omit H in
/-- (P3) for a triple with `p(T) = 0` -/
lemma P3zero {v a b c : V}
    (hMa : ∀ x, adj a x → adj v x → x = a ∨ x = b ∨ x = c)
    (hMb : ∀ x, adj b x → adj v x → x = a ∨ x = b ∨ x = c)
    (hMc : ∀ x, adj c x → adj v x → x = a ∨ x = b ∨ x = c) :
    (U3 adj a b c).card ≤ 1 + ((Rof adj v a).card + (Rof adj v b).card + (Rof adj v c).card) := by
  have hsub : U3 adj a b c ⊆ {v} ∪ ((Rof adj v a ∪ Rof adj v b) ∪ Rof adj v c) := by
    intro x hx
    rw [mem_U3] at hx
    obtain ⟨hxa, hxb, hxc, hadj⟩ := hx
    simp only [mem_union, mem_singleton, mem_Rof]
    by_cases hxv : x = v
    · exact Or.inl hxv
    · by_cases hvx : adj v x
      · exfalso
        rcases hadj with h | h | h
        · rcases hMa x h hvx with h' | h' | h'
          · exact hxa h'
          · exact hxb h'
          · exact hxc h'
        · rcases hMb x h hvx with h' | h' | h'
          · exact hxa h'
          · exact hxb h'
          · exact hxc h'
        · rcases hMc x h hvx with h' | h' | h'
          · exact hxa h'
          · exact hxb h'
          · exact hxc h'
      · rcases hadj with h | h | h
        · exact Or.inr (Or.inl (Or.inl ⟨h, hxv, hvx⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨h, hxv, hvx⟩))
        · exact Or.inr (Or.inr ⟨h, hxv, hvx⟩)
  have h0 := card_le_card hsub
  have h1 := card_union_le ({v} : Finset V) ((Rof adj v a ∪ Rof adj v b) ∪ Rof adj v c)
  have h5 := card_union_le (Rof adj v a ∪ Rof adj v b) (Rof adj v c)
  have h6 := card_union_le (Rof adj v a) (Rof adj v b)
  rw [card_singleton] at h1
  omega

/-- two adjacent vertices `a, b` cover at most `deg a + deg b - 2` further vertices -/
lemma edge_cover {v a b : V} (hab : adj a b) (hv : ∀ x, x ≠ a → x ≠ b → ¬ adj v x) :
    (U3 adj v a b).card + 2 ≤ (nb adj a).card + (nb adj b).card := by
  have hsub : U3 adj v a b ⊆ (nb adj a).erase b ∪ (nb adj b).erase a := by
    intro x hx
    rw [mem_U3] at hx
    obtain ⟨-, hxa, hxb, hadj⟩ := hx
    rw [mem_union, mem_erase, mem_erase, mem_nb, mem_nb]
    rcases hadj with h | h | h
    · exact absurd h (hv x hxa hxb)
    · exact Or.inl ⟨hxb, h⟩
    · exact Or.inr ⟨hxa, h⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le ((nb adj a).erase b) ((nb adj b).erase a)
  have h3 := card_erase_add_one (show b ∈ nb adj a from mem_nb.mpr hab)
  have h4 := card_erase_add_one (show a ∈ nb adj b from mem_nb.mpr (H.symm _ _ hab))
  omega

/-- If all degrees are at most `q` and every triple covers at least `2q - 1` vertices, then there
is no vertex of degree 0 or 1. -/
lemma two_le_deg {q : ℕ} (hq : 2 ≤ q) (h3 : 3 ≤ Fintype.card V)
    (hU : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 2 * q ≤ (U3 adj a b c).card + 1)
    (hle : ∀ v, (nb adj v).card ≤ q) (v : V) : 2 ≤ (nb adj v).card := by
  by_contra hlt
  have hcard : 1 < ((univ : Finset V).erase v).card := by
    have := card_erase_add_one (mem_univ v)
    rw [card_univ] at this
    omega
  rcases (show (nb adj v).card = 0 ∨ (nb adj v).card = 1 by omega) with hd | hd
  · -- an isolated vertex `v`: take the triple `v, c, x` with an edge `cx`
    have hiso : ∀ x, ¬ adj v x := by
      intro x hx
      have : x ∈ nb adj v := mem_nb.mpr hx
      rw [card_eq_zero.mp hd] at this
      exact absurd this (notMem_empty x)
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hcard
    rw [mem_erase] at ha hb
    have h3 := hU v a b (Ne.symm ha.1) (Ne.symm hb.1) hab
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (U3 adj v a b).card by omega)
    rw [mem_U3] at hx
    obtain ⟨hxv, -, -, hadj⟩ := hx
    obtain ⟨c, hcv, hcx⟩ : ∃ c, c ≠ v ∧ adj c x := by
      rcases hadj with h | h | h
      · exact absurd h (hiso x)
      · exact ⟨a, ha.1, h⟩
      · exact ⟨b, hb.1, h⟩
    have h1 := H.edge_cover (v := v) hcx (fun y _ _ => hiso y)
    have h2 := hU v c x (Ne.symm hcv) (Ne.symm hxv) (H.ne_of_adj hcx)
    have h4 := hle c
    have h5 := hle x
    omega
  · -- `N(v) = {u}`: take `v, u` and a further neighbour of `u`, or any third vertex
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
      have h2 := hU v u w (H.ne_of_adj hvu) (Ne.symm hwv) (H.ne_of_adj huw)
      have h5 := hle u
      have h6 := hle w
      omega
    · push Not at hw
      have huv : u ∈ (univ : Finset V).erase v :=
        mem_erase.mpr ⟨(H.ne_of_adj hvu).symm, mem_univ u⟩
      have hcard' : 0 < (((univ : Finset V).erase v).erase u).card := by
        have e2 := card_erase_add_one huv
        omega
      obtain ⟨w, hw'⟩ := card_pos.mp hcard'
      rw [mem_erase, mem_erase] at hw'
      have hsub : U3 adj v u w ⊆ (nb adj w) := by
        intro x hx
        rw [mem_U3] at hx
        obtain ⟨hxv, hxu, hxw, hadj⟩ := hx
        rw [mem_nb]
        rcases hadj with h | h | h
        · exact absurd (honly x h) hxu
        · exact absurd h (hw x hxv)
        · exact h
      have h1 := card_le_card hsub
      have h4 := hU v u w (H.ne_of_adj hvu) (Ne.symm hw'.2.1) (Ne.symm hw'.1)
      have h6 := hle w
      omega

end C4Free

end LocalCount
