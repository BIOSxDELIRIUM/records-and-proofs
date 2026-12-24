import RamseyC4K3_KmnUpper
import RamseyC4K3_KmnMain

/-!
# Theorem H, part 1: `F ∨ n K₁`, the embedding, independent sets, very low vertices

`joinEmpty F n` is the graph `F` together with `n` independent vertices that are adjacent to all
vertices of `F`.  A good set `T` (`Km.Gd`) of `m` vertices whose inner edges fit into `Fᶜ` gives a copy of
`joinEmpty F n` in the complement.  `HypI` is a graph without `C₄` on `q² + q + 2` vertices without a good
set of `m` independent vertices; Step 1 bounds its very low vertices and its degrees.
-/

open Finset LocalCount K4 Km SimpleGraph

set_option linter.unusedSectionVars false

/-- `F ∨ n K₁`: inside the left part the edges of `F`, between the parts all edges, none on the right -/
def joinEmpty {W : Type*} (F : SimpleGraph W) (n : ℕ) : SimpleGraph (W ⊕ Fin n) where
  Adj a b := match a, b with
    | Sum.inl i, Sum.inl j => F.Adj i j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact F.adj_symm h
    · exact trivial
    · exact trivial
    · exact h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact F.irrefl h
    · exact h⟩

section JoinEmpty

variable {W : Type*} (F : SimpleGraph W) (n : ℕ)

@[simp] lemma joinEmpty_adj_inl_inl (i j : W) :
    (joinEmpty F n).Adj (Sum.inl i) (Sum.inl j) ↔ F.Adj i j := Iff.rfl

@[simp] lemma joinEmpty_adj_inl_inr (i : W) (k : Fin n) :
    (joinEmpty F n).Adj (Sum.inl i) (Sum.inr k) ↔ True := Iff.rfl

@[simp] lemma joinEmpty_adj_inr_inl (i : W) (k : Fin n) :
    (joinEmpty F n).Adj (Sum.inr k) (Sum.inl i) ↔ True := Iff.rfl

@[simp] lemma joinEmpty_adj_inr_inr (k l : Fin n) :
    (joinEmpty F n).Adj (Sum.inr k) (Sum.inr l) ↔ False := Iff.rfl

end JoinEmpty

/-- `K_{m,n} ⊆ F ∨ n K₁` -/
lemma completeBipartite_le_joinEmpty (m n : ℕ) (F : SimpleGraph (Fin m)) :
    completeBipartiteGraph (Fin m) (Fin n) ≤ joinEmpty F n := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · simp [completeBipartiteGraph] at h
  · exact trivial
  · exact trivial
  · simp [completeBipartiteGraph] at h

/-- the copy of `F ∨ n K₁` in the complement, from an injective map of `W` and `n` further vertices -/
theorem joinEmpty_le_compl {N n : ℕ} {W : Type*} (G : SimpleGraph (Fin N)) (F : SimpleGraph W)
    (g : W → Fin N) (hg : Function.Injective g) (S : Finset (Fin N)) (hS : S.card = n)
    (hgS : ∀ w, ∀ x ∈ S, x ≠ g w ∧ ¬ G.Adj (g w) x)
    (hF : ∀ i j, F.Adj i j → ¬ G.Adj (g i) (g j)) : joinEmpty F n ⊑ Gᶜ := by
  let s : Fin n ↪o Fin N := S.orderEmbOfFin hS
  have hs : ∀ k, s k ∈ S := fun k => S.orderEmbOfFin_mem hS k
  let f : W ⊕ Fin n → Fin N := Sum.elim g s
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hg h)
    · exact absurd h.symm (hgS a _ (hs b)).1
    · exact absurd h (hgS b _ (hs a)).1
    · exact congrArg Sum.inr (s.injective h)
  refine ⟨⟨⟨f, fun {a b} h => ?_⟩, hf⟩⟩
  rw [compl_adj]
  rcases a with a | a <;> rcases b with b | b
  · have h' : F.Adj a b := h
    exact ⟨fun e => (F.ne_of_adj h') (hg e), hF a b h'⟩
  · exact ⟨(hgS a _ (hs b)).1.symm, (hgS a _ (hs b)).2⟩
  · exact ⟨(hgS b _ (hs a)).1, fun h' => (hgS b _ (hs a)).2 (G.adj_symm h')⟩
  · exact (show False from h).elim

/-- a good set of `m` vertices leaves at least `n` vertices uncovered -/
lemma card_compl_cov {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    {m q n : ℕ} (hV : Fintype.card V = q ^ 2 + q + 2) (hm : 1 ≤ m)
    (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1)
    {T : Finset V} (hT : T.card = m) (hgood : Gd adj q T) : n ≤ (cov adj T)ᶜ.card := by
  have h3 := card_compl_add_card (cov adj T)
  rw [hV] at h3
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hn
  have e1 : 2 * p.choose 2 = p * (p - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
  have e2 : (2 : ℤ) * p.choose 2 = p * (p - 1) := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      simp
    · have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [← this]
      exact_mod_cast e1
  unfold Gd at hgood
  rw [hT] at hgood
  have e3 : (n : ℤ) + p * q = (q : ℤ) ^ 2 + p.choose 2 + 1 := by exact_mod_cast hn
  have e4 : ((cov adj T)ᶜ.card : ℤ) + (cov adj T).card = (q : ℤ) ^ 2 + q + 2 := by
    exact_mod_cast h3
  push_cast at hgood
  have e5 : (n : ℤ) ≤ (cov adj T)ᶜ.card := by linarith
  exact_mod_cast e5

/-- **The embedding.**  A good set `g(W)` of `m` vertices, whose inner edges are non-edges of `F`, gives
`F ∨ n K₁` in the complement. -/
theorem joinEmpty_of_good {N m q n : ℕ} {W : Type*} [Fintype W] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (F : SimpleGraph W) (hN : N = q ^ 2 + q + 2) (hm : 1 ≤ m)
    (hW : Fintype.card W = m) (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1)
    (g : W → Fin N) (hg : Function.Injective g) (hgood : Gd G.Adj q (univ.image g))
    (hF : ∀ i j, F.Adj i j → ¬ G.Adj (g i) (g j)) : joinEmpty F n ⊑ Gᶜ := by
  classical
  have hT : (univ.image g).card = m := by rw [card_image_of_injective _ hg, card_univ, hW]
  have h4 := card_compl_cov (adj := G.Adj) (by rw [Fintype.card_fin, hN]) hm hn hT hgood
  obtain ⟨S, hS, hS'⟩ := exists_subset_card_eq h4
  refine joinEmpty_le_compl G F g hg S hS' (fun w x hx => ?_) hF
  have h5 : x ∉ cl G.Adj (g w) := fun h =>
    mem_compl.mp (hS hx) (mem_biUnion.mpr ⟨g w, mem_image_of_mem g (mem_univ w), h⟩)
  rw [mem_cl] at h5
  push Not at h5
  exact h5

namespace Kh

/-- powers of `m ≥ 2` -/
lemma mpow {m : ℤ} (hm : 2 ≤ m) : 2 * m ≤ m ^ 2 ∧ 2 * m ^ 2 ≤ m ^ 3 ∧ 2 * m ^ 3 ≤ m ^ 4 := by
  have m0 : 0 ≤ m := by linarith
  refine ⟨by nlinarith [mul_nonneg m0 (sub_nonneg.mpr hm)],
    by nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)],
    by nlinarith [mul_nonneg (pow_nonneg m0 3) (sub_nonneg.mpr hm)]⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {m q : ℕ}

/-! ### Independent sets in graphs without `C₄` -/

/-- few pairs of neighbours inside a set `U` -/
lemma sum_deg_in_le (H : C4Free adj) (U : Finset V) :
    ∑ v ∈ U, ((nb adj v ∩ U).card : ℤ) * ((nb adj v ∩ U).card - 1) ≤ (U.card : ℤ) * (U.card - 1) := by
  have h1 : (U.biUnion (fun v => (nb adj v ∩ U).offDiag)).card =
      ∑ v ∈ U, (nb adj v ∩ U).offDiag.card := by
    refine card_biUnion (fun v _ w _ hvw => Finset.disjoint_left.mpr (fun p h h' => ?_))
    simp only [mem_offDiag, mem_inter, mem_nb] at h h'
    exact hvw (H.common_uniq h.2.2 (H.symm _ _ h.1.1) (H.symm _ _ h.2.1.1) (H.symm _ _ h'.1.1)
      (H.symm _ _ h'.2.1.1))
  have h2 : (U.biUnion (fun v => (nb adj v ∩ U).offDiag)).card ≤ U.offDiag.card := by
    refine card_le_card (fun p hp => ?_)
    obtain ⟨v, -, hp⟩ := mem_biUnion.mp hp
    simp only [mem_offDiag, mem_inter] at hp
    exact mem_offDiag.mpr ⟨hp.1.2, hp.2.1.2, hp.2.2⟩
  have h3 : ∀ s : Finset V, ((s.offDiag.card : ℕ) : ℤ) = (s.card : ℤ) * (s.card - 1) := by
    intro s
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [h1] at h2
  have h4 : ((∑ v ∈ U, (nb adj v ∩ U).offDiag.card : ℕ) : ℤ) ≤ (U.offDiag.card : ℤ) := by
    exact_mod_cast h2
  rw [Nat.cast_sum] at h4
  simp only [h3] at h4
  exact h4

/-- in a graph without `C₄`, every set of at least `4 k²` vertices contains `k` independent vertices -/
lemma exists_indep (H : C4Free adj) (k : ℕ) : ∀ U : Finset V, 4 * k ^ 2 ≤ U.card →
    ∃ I ⊆ U, I.card = k ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y := by
  induction k with
  | zero =>
    exact fun U _ => ⟨∅, empty_subset _, card_empty, fun x hx => absurd hx (notMem_empty x)⟩
  | succ k ih =>
    intro U hU
    have hU0 : 0 < U.card := by
      have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos k)
      linarith
    obtain ⟨v, hv, hdv⟩ : ∃ v ∈ U,
        ((nb adj v ∩ U).card : ℤ) * ((nb adj v ∩ U).card - 1) ≤ U.card - 1 := by
      by_contra hcon
      push Not at hcon
      have h1 := card_nsmul_le_sum U (fun v => ((nb adj v ∩ U).card : ℤ) * ((nb adj v ∩ U).card - 1))
        (U.card : ℤ) (fun v hv => by have := hcon v hv; linarith)
      rw [nsmul_eq_mul] at h1
      have h2 := sum_deg_in_le H U
      have h3 : (1 : ℤ) ≤ U.card := by exact_mod_cast hU0
      nlinarith
    have hsd : U.card ≤ (U \ cl adj v).card + (nb adj v ∩ U).card + 1 := by
      have h1 : U ⊆ (U \ cl adj v) ∪ insert v (nb adj v ∩ U) := by
        intro x hx
        by_cases h : x ∈ cl adj v
        · rw [mem_cl] at h
          rcases h with rfl | h
          · exact mem_union_right _ (mem_insert_self _ _)
          · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨mem_nb.mpr h, hx⟩))
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
      have h2 := card_le_card h1
      have h3 := card_union_le (U \ cl adj v) (insert v (nb adj v ∩ U))
      have h4 := card_insert_le v (nb adj v ∩ U)
      omega
    have hU' : 4 * k ^ 2 ≤ (U \ cl adj v).card := by
      by_contra hcon
      push Not at hcon
      have a1 : ((U \ cl adj v).card : ℤ) < 4 * (k : ℤ) ^ 2 := by exact_mod_cast hcon
      have a2 : 4 * ((k : ℤ) + 1) ^ 2 ≤ U.card := by exact_mod_cast hU
      have a3 : (U.card : ℤ) ≤ (U \ cl adj v).card + (nb adj v ∩ U).card + 1 := by
        exact_mod_cast hsd
      have k0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      have ha : 8 * (k : ℤ) + 4 ≤ (U.card : ℤ) - 4 * k ^ 2 := by nlinarith
      have hda : (U.card : ℤ) - 4 * k ^ 2 ≤ (nb adj v ∩ U).card := by linarith
      have b1 : ((U.card : ℤ) - 4 * k ^ 2) * ((U.card : ℤ) - 4 * k ^ 2 - 1) ≤
          ((nb adj v ∩ U).card : ℤ) * ((nb adj v ∩ U).card - 1) :=
        mul_le_mul hda (by linarith) (by linarith) (by linarith)
      have b2 : (8 * (k : ℤ) + 3) * (8 * (k : ℤ) + 3) ≤
          ((U.card : ℤ) - 4 * k ^ 2 - 1) * ((U.card : ℤ) - 4 * k ^ 2 - 1) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      nlinarith
    obtain ⟨I, hI, hIc, hIi⟩ := ih (U \ cl adj v) hU'
    have hvI : v ∉ I := fun h => (mem_sdiff.mp (hI h)).2 (mem_cl.mpr (Or.inl rfl))
    refine ⟨insert v I, insert_subset hv (hI.trans sdiff_subset),
      by rw [card_insert_of_notMem hvI, hIc], ?_⟩
    intro x hx y hy hxy
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact H.irr _ hxy
    · exact (mem_sdiff.mp (hI hy)).2 (mem_cl.mpr (Or.inr hxy))
    · exact (mem_sdiff.mp (hI hx)).2 (mem_cl.mpr (Or.inr (H.symm _ _ hxy)))
    · exact hIi x hx y hy hxy

/-! ### The hypothesis and Step 1 -/

/-- no `C₄`, `q² + q + 2` vertices, `q ≥ 1000 m⁴`, and no good set of `m` independent vertices -/
structure HypI (adj : V → V → Prop) [DecidableRel adj] (m q : ℕ) : Prop where
  c4 : C4Free adj
  card : Fintype.card V = q ^ 2 + q + 2
  hm : 2 ≤ m
  hq : 1000 * m ^ 4 ≤ q
  no : ∀ T : Finset V, T.card = m → (∀ x ∈ T, ∀ y ∈ T, ¬ adj x y) → ¬ Gd adj q T

/-- the very low vertices: excess at most `-m` -/
def V0 (adj : V → V → Prop) [DecidableRel adj] (m q : ℕ) : Finset V :=
  univ.filter (fun v => ex adj q v ≤ -(m : ℤ))

lemma mem_V0 {v : V} : v ∈ V0 adj m q ↔ ex adj q v ≤ -(m : ℤ) := by simp [V0]

namespace HypI

variable (H : HypI adj m q)
include H

lemma num : (2 : ℤ) ≤ m ∧ (1000 : ℤ) * m ^ 4 ≤ q := ⟨by exact_mod_cast H.hm, by exact_mod_cast H.hq⟩

/-- **Step 1.**  Fewer than `4 m²` very low vertices. -/
lemma card_V0 : (V0 adj m q).card < 4 * m ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨I, hI, hIc, hIi⟩ := exists_indep H.c4 m (V0 adj m q) hcon
  refine H.no I hIc hIi ?_
  have h1 : (cov adj I).card ≤ ∑ x ∈ I, (cl adj x).card := card_biUnion_le
  have h2 : ∀ x ∈ I, ((cl adj x).card : ℤ) ≤ q + 2 - m := by
    intro x hx
    have := mem_V0.mp (hI hx)
    rw [card_cl H.c4]
    unfold ex at this
    push_cast
    linarith
  have h3 : ∑ x ∈ I, ((cl adj x).card : ℤ) ≤ I.card * ((q : ℤ) + 2 - m) := by
    have := sum_le_card_nsmul I (fun x => ((cl adj x).card : ℤ)) ((q : ℤ) + 2 - m) h2
    rwa [nsmul_eq_mul] at this
  have h4 : ((cov adj I).card : ℤ) ≤ ∑ x ∈ I, ((cl adj x).card : ℤ) := by
    have : ((cov adj I).card : ℤ) ≤ ((∑ x ∈ I, (cl adj x).card : ℕ) : ℤ) := by exact_mod_cast h1
    rwa [Nat.cast_sum] at this
  unfold Gd
  rw [hIc] at h3 ⊢
  obtain ⟨m2, -⟩ := H.num
  have h5 : (m : ℤ) ≤ m * m := by nlinarith
  nlinarith

/-- all degrees are at most `2 q` -/
lemma deg (v : V) : (nb adj v).card ≤ 2 * q := by
  by_contra hlt
  push Not at hlt
  set T := V0 adj m q with hTdef
  have hT := H.card_V0
  have h1 := sum_deg_nb H.c4 v
  rw [H.card] at h1
  have h2 := sum_sdiff (f := fun u => ((nb adj u).card : ℤ) - 1)
    (inter_subset_left (s₁ := nb adj v) (s₂ := T))
  have h3 : 0 ≤ ∑ u ∈ nb adj v ∩ T, (((nb adj u).card : ℤ) - 1) := by
    refine sum_nonneg (fun u hu => ?_)
    have : 0 < (nb adj u).card :=
      card_pos.mpr ⟨v, mem_nb.mpr (H.c4.symm _ _ (mem_nb.mp (mem_inter.mp hu).1))⟩
    omega
  have h4 : ((nb adj v \ (nb adj v ∩ T)).card : ℤ) * ((q : ℤ) - m) ≤
      ∑ u ∈ nb adj v \ (nb adj v ∩ T), (((nb adj u).card : ℤ) - 1) := by
    have := card_nsmul_le_sum (nb adj v \ (nb adj v ∩ T))
      (fun u => ((nb adj u).card : ℤ) - 1) ((q : ℤ) - m) (fun u hu => by
        have h5 := mem_sdiff.mp hu
        have h6 : u ∉ T := fun h => h5.2 (mem_inter.mpr ⟨h5.1, h⟩)
        have h7 : ¬ (ex adj q u ≤ -(m : ℤ)) := fun h => h6 (mem_V0.mpr h)
        unfold ex at h7
        push Not at h7
        linarith)
    rwa [nsmul_eq_mul] at this
  have h5 : (2 * (q : ℤ) + 1 - 4 * m ^ 2) ≤ (nb adj v \ (nb adj v ∩ T)).card := by
    have a1 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := nb adj v) (s₂ := T))
    have a2 := card_le_card (inter_subset_right (s₁ := nb adj v) (s₂ := T))
    have a3 : ((nb adj v \ (nb adj v ∩ T)).card : ℤ) + (nb adj v ∩ T).card = (nb adj v).card := by
      exact_mod_cast a1
    have a4 : ((nb adj v ∩ T).card : ℤ) ≤ T.card := by exact_mod_cast a2
    have a5 : (T.card : ℤ) < 4 * m ^ 2 := by exact_mod_cast hT
    have a6' : 2 * q + 1 ≤ (nb adj v).card := by omega
    have a6 : (2 * q + 1 : ℤ) ≤ (nb adj v).card := by exact_mod_cast a6'
    linarith
  obtain ⟨m2, q4⟩ := H.num
  obtain ⟨p1, p2, p3⟩ := mpow m2
  have q8 : 8 * (m : ℤ) ^ 2 + 8 ≤ q := by nlinarith
  have h6 : ((nb adj v \ (nb adj v ∩ T)).card : ℤ) * ((q : ℤ) - m) ≤ (q : ℤ) ^ 2 + q + 1 := by
    push_cast at h1
    have := Int.natCast_nonneg (nc adj v).card
    linarith
  have h7 : (2 * (q : ℤ) + 1 - 4 * m ^ 2) * ((q : ℤ) - m) ≤
      ((nb adj v \ (nb adj v ∩ T)).card : ℤ) * ((q : ℤ) - m) :=
    mul_le_mul_of_nonneg_right h5 (by nlinarith)
  have q0 : (0 : ℤ) ≤ q := by linarith
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 8 * m ^ 2 - 8 by linarith) q0,
    mul_nonneg (show (0 : ℤ) ≤ (m : ℤ) ^ 2 - m by nlinarith) q0,
    mul_nonneg (show (0 : ℤ) ≤ m by linarith) q0, pow_nonneg (show (0 : ℤ) ≤ m by linarith) 3]

end HypI

end Kh
