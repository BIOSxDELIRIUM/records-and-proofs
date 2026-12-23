import RamseyC4K3_K4Upper
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Graphs without `C₄` on `q² + q + 2` vertices: good sets of `m` vertices, `q ≥ 200 m³`

A set `T` with `k` elements is *good* (`Gd`) if the closed neighbourhoods of its elements cover at most
`k (q + 1) - k (k - 1) / 2` vertices.  A good set with `m` elements gives a `K_{m,n}` in the complement,
`n = q² - (m - 1) q + (m - 1) (m - 2) / 2 + 1`.  This file contains the counting for a graph without a good
set of `m` elements (`Hyp`).
-/

open Finset LocalCount K4

set_option linter.unusedSectionVars false

namespace Km

variable {V : Type*} [Fintype V] [DecidableEq V]

section Defs

variable (adj : V → V → Prop) [DecidableRel adj]

/-- the union of the closed neighbourhoods of the elements of `T` -/
def cov (T : Finset V) : Finset V := T.biUnion (cl adj)

/-- a good set: its closed neighbourhoods cover at most `k (q + 1) - k (k - 1) / 2` vertices -/
def Gd (q : ℕ) (T : Finset V) : Prop :=
  2 * ((cov adj T).card : ℤ) ≤ 2 * T.card * (q + 1) - T.card * (T.card - 1)

/-- the excess `deg v - (q + 1)` -/
def ex (q : ℕ) (v : V) : ℤ := (nb adj v).card - (q + 1)

/-- the vertices other than `v` that have no common neighbour with `v` -/
def nc (v : V) : Finset V := univ.filter (fun x => x ≠ v ∧ ∀ c, adj v c → ¬ adj c x)

/-- the ordered pairs of adjacent vertices -/
def darts : Finset (V × V) := univ.filter (fun p => adj p.1 p.2)

end Defs

variable {adj : V → V → Prop} [DecidableRel adj] {m q : ℕ}

lemma mem_nc {v x : V} : x ∈ nc adj v ↔ x ≠ v ∧ ∀ c, adj v c → ¬ adj c x := by simp [nc]

lemma mem_darts {p : V × V} : p ∈ darts adj ↔ adj p.1 p.2 := by simp [darts]

lemma cov_insert (x : V) (T : Finset V) : cov adj (insert x T) = cl adj x ∪ cov adj T := biUnion_insert

lemma subset_cov (T : Finset V) : T ⊆ cov adj T := fun t ht =>
  mem_biUnion.mpr ⟨t, ht, mem_cl.mpr (Or.inl rfl)⟩

/-! ### Counting pairs with a common neighbour -/

lemma sum_deg_nb (H : C4Free adj) (v : V) :
    ∑ u ∈ nb adj v, (((nb adj u).card : ℤ) - 1) + (nc adj v).card + 1 = Fintype.card V := by
  have hA : ((nb adj v).biUnion (fun u => (nb adj u).erase v)).card =
      ∑ u ∈ nb adj v, ((nb adj u).erase v).card := by
    refine card_biUnion (fun u hu w hw huw => Finset.disjoint_left.mpr (fun x hx hx' => ?_))
    rw [mem_erase, mem_nb] at hx hx'
    exact huw (H.common_uniq hx.1.symm (mem_nb.mp hu) (H.symm _ _ hx.2) (mem_nb.mp hw)
      (H.symm _ _ hx'.2))
  have hU : ((nb adj v).biUnion (fun u => (nb adj u).erase v)) ∪ nc adj v = univ.erase v := by
    ext x
    simp only [mem_union, mem_biUnion, mem_erase, mem_nb, mem_nc, mem_univ, and_true]
    constructor
    · rintro (⟨u, -, hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    · intro hx
      by_cases h : ∃ u, adj v u ∧ adj u x
      · obtain ⟨u, h1, h2⟩ := h
        exact Or.inl ⟨u, h1, hx, h2⟩
      · exact Or.inr ⟨hx, fun c h1 h2 => h ⟨c, h1, h2⟩⟩
  have hd : Disjoint ((nb adj v).biUnion (fun u => (nb adj u).erase v)) (nc adj v) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    rw [mem_erase, mem_nb] at hxu
    exact (mem_nc.mp hx').2 u (mem_nb.mp hu) hxu.2
  have h1 := card_union_of_disjoint hd
  rw [hU, hA] at h1
  have h2 := card_erase_add_one (mem_univ v)
  rw [card_univ] at h2
  have h3 : ∑ u ∈ nb adj v, (((nb adj u).card : ℤ) - 1) =
      ((∑ u ∈ nb adj v, ((nb adj u).erase v).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl (fun u hu => ?_)
    have := card_erase_add_one (mem_nb.mpr (H.symm _ _ (mem_nb.mp hu)))
    omega
  rw [h3]
  omega

lemma sum_nb_comm (H : C4Free adj) (f : V → ℤ) :
    ∑ v, ∑ u ∈ nb adj v, f u = ∑ u, ((nb adj u).card : ℤ) * f u := by
  have h1 : ∀ v, ∑ u ∈ nb adj v, f u = ∑ u, if adj v u then f u else 0 := fun v => by
    rw [nb, sum_filter]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 3
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_nb]
  exact ⟨H.symm _ _, H.symm _ _⟩

lemma deg_eq_ex (v : V) : ((nb adj v).card : ℤ) = ex adj q v + (q + 1) := by
  unfold ex
  ring

/-- the main identity: `Σ e(v)² + #{ordered pairs without a common neighbour} = N - (2q+1) Σ e(v)` -/
lemma key_sum (H : C4Free adj) (hN : Fintype.card V = q ^ 2 + q + 2) :
    ∑ v, ex adj q v ^ 2 + ((∑ v, (nc adj v).card : ℕ) : ℤ) =
      ((q : ℤ) ^ 2 + q + 2) - (2 * q + 1) * ∑ v, ex adj q v := by
  have h1 : ∑ v, (∑ u ∈ nb adj v, (((nb adj u).card : ℤ) - 1) + (nc adj v).card + 1) =
      ∑ _v : V, (Fintype.card V : ℤ) := sum_congr rfl (fun v _ => sum_deg_nb H v)
  rw [sum_add_distrib, sum_add_distrib, sum_nb_comm H, sum_const, sum_const, card_univ, hN] at h1
  have h2 : ∑ u, ((nb adj u).card : ℤ) * (((nb adj u).card : ℤ) - 1) =
      ∑ v, ex adj q v ^ 2 + (2 * q + 1) * ∑ v, ex adj q v +
        ((q : ℤ) ^ 2 + q + 2) * (q * (q + 1)) := by
    have h3 : ∀ u : V, ((nb adj u).card : ℤ) * (((nb adj u).card : ℤ) - 1) =
        ex adj q u ^ 2 + (2 * q + 1) * ex adj q u + q * (q + 1) := by
      intro u
      rw [deg_eq_ex (q := q) u]
      ring
    rw [sum_congr rfl (fun u _ => h3 u), sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
      card_univ, hN, nsmul_eq_mul]
    push_cast
    ring
  rw [h2] at h1
  rw [Nat.cast_sum]
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  linear_combination h1

/-! ### Pairs of adjacent vertices -/

lemma sum_darts_fst (f : V → ℤ) :
    ∑ p ∈ darts adj, f p.1 = ∑ x, ((nb adj x).card : ℤ) * f x := by
  rw [darts, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl (fun x _ => ?_)
  simp only
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

lemma sum_darts_snd (H : C4Free adj) (f : V → ℤ) :
    ∑ p ∈ darts adj, f p.2 = ∑ x, ((nb adj x).card : ℤ) * f x := by
  rw [darts, sum_filter, Fintype.sum_prod_type, ← sum_nb_comm H]
  refine sum_congr rfl (fun x _ => ?_)
  simp only
  rw [← sum_filter]
  rfl

/-- a pair `x y` of adjacent vertices with a common neighbour `z` that avoids given sets -/
lemma exists_dart (H : C4Free adj) (hdeg : ∀ v, (nb adj v).card ≤ 2 * q) (L : Finset (V × V))
    (hL : L ⊆ darts adj) (B W : Finset V)
    (hc : 2 * (B.card * (2 * q)) + W.card * (2 * q) + ∑ v, (nc adj v).card < L.card) :
    ∃ x y z, (x, y) ∈ L ∧ x ∉ B ∧ y ∉ B ∧ z ∉ W ∧ adj x y ∧ adj x z ∧ adj y z := by
  let B₁ : Finset (V × V) := B.biUnion (fun x => (nb adj x).image (fun y => (x, y)))
  let B₂ : Finset (V × V) := B.biUnion (fun y => (nb adj y).image (fun x => (x, y)))
  let B₃ : Finset (V × V) :=
    W.biUnion (fun z => (darts adj).filter (fun p => adj z p.1 ∧ adj z p.2))
  let B₄ : Finset (V × V) := univ.biUnion (fun x => (nc adj x).image (fun y => (x, y)))
  have c1 : B₁.card ≤ B.card * (2 * q) :=
    card_biUnion_le_card_mul _ _ _ (fun x _ => card_image_le.trans (hdeg x))
  have c2 : B₂.card ≤ B.card * (2 * q) :=
    card_biUnion_le_card_mul _ _ _ (fun x _ => card_image_le.trans (hdeg x))
  have c3 : B₃.card ≤ W.card * (2 * q) := by
    refine card_biUnion_le_card_mul _ _ _ (fun z _ => le_trans ?_ (hdeg z))
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · exact mem_coe.mpr (mem_nb.mpr (mem_filter.mp (mem_coe.mp hp)).2.1)
    · have h1 := mem_filter.mp (mem_coe.mp hp)
      have h2 := mem_filter.mp (mem_coe.mp hp')
      have h3 := mem_darts.mp h1.1
      have h4 := mem_darts.mp h2.1
      rw [← h] at h4
      exact Prod.ext h (H.common_uniq (H.ne_of_adj h1.2.1) h1.2.2 h3 h2.2.2 h4)
  have c4 : B₄.card ≤ ∑ v, (nc adj v).card :=
    card_biUnion_le.trans (sum_le_sum (fun x _ => card_image_le))
  have c5 := card_union_le (B₁ ∪ B₂) (B₃ ∪ B₄)
  have c6 := card_union_le B₁ B₂
  have c7 := card_union_le B₃ B₄
  obtain ⟨⟨x, y⟩, hp, hp'⟩ := exists_mem_notMem_of_card_lt_card
    (show ((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)).card < L.card by omega)
  have hxy : adj x y := mem_darts.mp (hL hp)
  simp only [mem_union, not_or] at hp'
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hp'
  have hz : ∃ z, adj x z ∧ adj z y := by
    by_contra hcon
    refine n4 (mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr ⟨y, mem_nc.mpr
      ⟨(H.ne_of_adj hxy).symm, fun c h1 h2 => hcon ⟨c, h1, h2⟩⟩, rfl⟩⟩)
  obtain ⟨z, hxz, hzy⟩ := hz
  refine ⟨x, y, z, hp, fun h => n1 ?_, fun h => n2 ?_, fun h => n3 ?_, hxy, hxz, H.symm _ _ hzy⟩
  · exact mem_biUnion.mpr ⟨x, h, mem_image.mpr ⟨y, mem_nb.mpr hxy, rfl⟩⟩
  · exact mem_biUnion.mpr ⟨y, h, mem_image.mpr ⟨x, mem_nb.mpr (H.symm _ _ hxy), rfl⟩⟩
  · exact mem_biUnion.mpr ⟨z, h, mem_filter.mpr ⟨mem_darts.mpr hxy, H.symm _ _ hxz, hzy⟩⟩

/-! ### A graph without a good set of `m` elements -/

/-- no `C₄`, `q² + q + 2` vertices, `q ≥ 200 m³`, and no good set of `m` elements -/
structure Hyp (adj : V → V → Prop) [DecidableRel adj] (m q : ℕ) : Prop where
  c4 : C4Free adj
  card : Fintype.card V = q ^ 2 + q + 2
  hm : 2 ≤ m
  hq : 200 * m ^ 3 ≤ q
  no : ∀ T : Finset V, T.card = m → ¬ Gd adj q T

/-- **Step 1.**  All vertices outside a set of fewer than `m` vertices have excess at least `-m`, and the
sum of all excesses is at least `-3 m² q / 2`. -/
lemma Hyp.step1 (H : Hyp adj m q) : ∃ T : Finset V, T.card < m ∧ (∀ x, x ∉ T → -(m : ℤ) ≤ ex adj q x) ∧
    -(3 * (m : ℤ) ^ 2 * q) ≤ 2 * ∑ v, ex adj q v := by
  classical
  have hm := H.hm
  have hq5 : 5 ≤ q := by
    have h1 : 2 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
    have := H.hq
    omega
  -- a good set `T` of fewer than `m` elements with as many elements as possible
  obtain ⟨T, hT, hmax⟩ := exists_max_image
    ((univ : Finset (Finset V)).filter (fun T => Gd adj q T ∧ T.card < m)) Finset.card
    ⟨∅, by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, by rw [card_empty]; omega⟩
      simp [Gd, cov]⟩
  rw [mem_filter] at hT
  obtain ⟨-, hTg, hTm⟩ := hT
  generalize hk : T.card = k at hTm hmax
  obtain ⟨c, hc⟩ := Int.even_mul_pred_self (k : ℤ)
  unfold Gd at hTg
  rw [hk, hc] at hTg
  generalize hs : (k : ℤ) * (q + 1) - c - (cov adj T).card = s
  have hs0 : 0 ≤ s := by
    have e1 : 2 * (k : ℤ) * (q + 1) = 2 * (k * (q + 1)) := by ring
    rw [e1] at hTg
    omega
  -- no vertex can be added
  have add : ∀ x, x ∉ T → (q : ℤ) + 2 - k + s ≤ (cl adj x \ cov adj T).card := by
    intro x hx
    have hx1 : (insert x T).card = k + 1 := by rw [card_insert_of_notMem hx, hk]
    have h1 : ¬ Gd adj q (insert x T) := by
      intro h
      rcases Nat.lt_or_ge (k + 1) m with h2 | h2
      · have := hmax (insert x T) (mem_filter.mpr ⟨mem_univ _, h, by omega⟩)
        omega
      · exact H.no _ (by omega) h
    unfold Gd at h1
    rw [hx1, cov_insert, ← card_sdiff_add_card] at h1
    have e2 : 2 * ((k + 1 : ℕ) : ℤ) * (q + 1) - ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) =
        2 * (k * (q + 1)) + 2 * (q + 1) - 2 * c - 2 * k := by
      push_cast
      linear_combination (-1) * hc
    rw [e2] at h1
    push_cast at h1
    omega
  have hex : ∀ x, x ∉ T → -(k : ℤ) ≤ ex adj q x := by
    intro x hx
    have h1 := add x hx
    have h2 : (cl adj x \ cov adj T).card ≤ (cl adj x).card := card_le_card sdiff_subset
    rw [card_cl H.c4] at h2
    unfold ex
    omega
  refine ⟨T, by omega, fun x hx => by have := hex x hx; omega, ?_⟩
  -- count the pairs `x ∉ T`, `w ∉ cov T`, `w ∈ cl x`
  have dc : ∑ x ∈ Tᶜ, (cl adj x \ cov adj T).card ≤ ∑ w ∈ (cov adj T)ᶜ, (cl adj w).card := by
    calc ∑ x ∈ Tᶜ, (cl adj x \ cov adj T).card
        = ∑ x ∈ Tᶜ, (bipartiteAbove (fun x w => w ∈ cl adj x) (cov adj T)ᶜ x).card := by
          refine sum_congr rfl (fun x _ => ?_)
          congr 1
          ext w
          rw [mem_bipartiteAbove, mem_sdiff, mem_compl]
          exact and_comm
      _ = ∑ w ∈ (cov adj T)ᶜ, (bipartiteBelow (fun x w => w ∈ cl adj x) Tᶜ w).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ w ∈ (cov adj T)ᶜ, (cl adj w).card := by
          refine sum_le_sum (fun w _ => card_le_card (fun x hx => ?_))
          rw [mem_bipartiteBelow] at hx
          rw [mem_cl]
          exact (mem_cl.mp hx.2).imp Eq.symm (H.c4.symm _ _)
  have h1 : (((Tᶜ : Finset V).card : ℤ)) * ((q : ℤ) + 2 - k + s) ≤
      ∑ x ∈ Tᶜ, ((cl adj x \ cov adj T).card : ℤ) := by
    have := card_nsmul_le_sum (Tᶜ : Finset V) (fun x => ((cl adj x \ cov adj T).card : ℤ))
      ((q : ℤ) + 2 - k + s) (fun x hx => add x (mem_compl.mp hx))
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ w ∈ (cov adj T)ᶜ, ((cl adj w).card : ℤ) =
      ∑ w ∈ (cov adj T)ᶜ, ex adj q w + ((cov adj T)ᶜ.card : ℤ) * (q + 2) := by
    have e1 : ∀ w ∈ (cov adj T)ᶜ, ((cl adj w).card : ℤ) = ex adj q w + (q + 2) := by
      intro w _
      rw [card_cl H.c4]
      unfold ex
      push_cast
      ring
    rw [sum_congr rfl e1, sum_add_distrib, sum_const, nsmul_eq_mul]
  have h3 := sum_add_sum_compl (cov adj T) (ex adj q)
  have h4 := sum_sdiff (f := ex adj q) (subset_cov (adj := adj) T)
  have h5 : ((cov adj T \ T).card : ℤ) * (-(k : ℤ)) ≤ ∑ x ∈ cov adj T \ T, ex adj q x := by
    have := card_nsmul_le_sum (cov adj T \ T) (ex adj q) (-(k : ℤ))
      (fun x hx => hex x (mem_sdiff.mp hx).2)
    rwa [nsmul_eq_mul] at this
  have h6 : (k : ℤ) * (-((q : ℤ) + 1)) ≤ ∑ x ∈ T, ex adj q x := by
    have := card_nsmul_le_sum T (ex adj q) (-((q : ℤ) + 1)) (fun x _ => by unfold ex; omega)
    rwa [nsmul_eq_mul, hk] at this
  have c1 : ((Tᶜ : Finset V).card : ℤ) = (q : ℤ) ^ 2 + q + 2 - k := by
    have := card_compl_add_card T
    rw [H.card, hk] at this
    have h : (((Tᶜ : Finset V).card + k : ℕ) : ℤ) = ((q ^ 2 + q + 2 : ℕ) : ℤ) := by rw [this]
    push_cast at h
    linarith
  have c2 : (((cov adj T)ᶜ : Finset V).card : ℤ) = (q : ℤ) ^ 2 + q + 2 - (cov adj T).card := by
    have := card_compl_add_card (cov adj T)
    rw [H.card] at this
    have h : (((cov adj T)ᶜ.card + (cov adj T).card : ℕ) : ℤ) = ((q ^ 2 + q + 2 : ℕ) : ℤ) := by
      rw [this]
    push_cast at h
    linarith
  have c3 : ((cov adj T \ T).card : ℤ) = (cov adj T).card - k := by
    have := card_sdiff_add_card_eq_card (subset_cov (adj := adj) T)
    omega
  have dc' : ∑ x ∈ Tᶜ, ((cl adj x \ cov adj T).card : ℤ) ≤
      ∑ w ∈ (cov adj T)ᶜ, ((cl adj w).card : ℤ) := by exact_mod_cast dc
  rw [c1] at h1
  rw [h2, c2] at dc'
  rw [c3] at h5
  have hu : ((cov adj T).card : ℤ) = k * (q + 1) - c - s := by linarith
  rw [hu] at dc' h5
  generalize ∑ w ∈ (cov adj T)ᶜ, ex adj q w = E1 at *
  generalize ∑ x ∈ cov adj T \ T, ex adj q x = E2 at *
  generalize ∑ x ∈ T, ex adj q x = E3 at *
  generalize ∑ x ∈ cov adj T, ex adj q x = E4 at *
  rw [← h3, ← h4]
  have k0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have q0 : (5 : ℤ) ≤ q := by exact_mod_cast hq5
  have kk : (k : ℤ) ≤ k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h]; norm_num
    · have : (1 : ℤ) ≤ k := by exact_mod_cast h
      nlinarith
  have km : (k : ℤ) * k ≤ m ^ 2 := by
    have : (k : ℤ) ≤ m := by omega
    nlinarith
  have f1 : 0 ≤ (q : ℤ) ^ 2 * s := by positivity
  have f2 : 0 ≤ (k : ℤ) * (q + k * k - k - 4) := mul_nonneg k0 (by linarith)
  have f3 : (k : ℤ) * k * q ≤ m ^ 2 * q := mul_le_mul_of_nonneg_right km (by linarith)
  have f4 : (k : ℤ) * (k - 1) * q = (c + c) * q := by rw [hc]
  have f5 : (k : ℤ) * (k - 1) * k = (c + c) * k := by rw [hc]
  linarith [h1, dc', h5, h6, f1, f2, f3, f4, f5, hc]

/-- **Steps 2 and 3.**  Few pairs without a common neighbour, bounded degrees. -/
lemma Hyp.facts (H : Hyp adj m q) : ∃ T : Finset V, T.card < m ∧
    (∀ x, x ∉ T → -(m : ℤ) ≤ ex adj q x) ∧ -(3 * (m : ℤ) ^ 2 * q) ≤ 2 * ∑ v, ex adj q v ∧
    (2 * (q : ℤ) + 1) * ∑ v, ex adj q v ≤ (q : ℤ) ^ 2 + q + 2 ∧
    ∑ v, (nc adj v).card ≤ 4 * m ^ 2 * q ^ 2 ∧ ∀ v, (nb adj v).card ≤ 2 * q := by
  obtain ⟨T, hTm, hTx, hE⟩ := H.step1
  have hm := H.hm
  have hq1 : 800 * m ≤ q := by
    have h1 : 2 ^ 2 * m ≤ m ^ 2 * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)
    have h2 := H.hq
    have h3 : m ^ 3 = m ^ 2 * m := by ring
    omega
  have hk := key_sum H.c4 H.card
  have hsq : 0 ≤ ∑ v, ex adj q v ^ 2 := sum_nonneg (fun v _ => sq_nonneg _)
  have m2 : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have q2 : (800 : ℤ) * m ≤ q := by exact_mod_cast hq1
  refine ⟨T, hTm, hTx, hE, by linarith [Int.natCast_nonneg (∑ v, (nc adj v).card)], ?_, ?_⟩
  · have h1 : ((∑ v, (nc adj v).card : ℕ) : ℤ) ≤ 4 * (m : ℤ) ^ 2 * q ^ 2 := by
      generalize ∑ v, ex adj q v = E at *
      generalize ((∑ v, (nc adj v).card : ℕ) : ℤ) = P at *
      have g1 : 0 ≤ (2 * (q : ℤ) + 1) * (2 * E + 3 * (m : ℤ) ^ 2 * q) :=
        mul_nonneg (by linarith) (by linarith)
      have g2 : 0 ≤ ((m : ℤ) ^ 2 - 4) * (q * (2 * q - 3)) :=
        mul_nonneg (by nlinarith) (mul_nonneg (by linarith) (by linarith))
      have g3 : 0 ≤ (q : ℤ) * (q - 5) := mul_nonneg (by linarith) (by linarith)
      nlinarith [g1, g2, g3]
    exact_mod_cast h1
  · intro v
    by_contra hlt
    push Not at hlt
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
          have h6 := hTx u (fun h => h5.2 (mem_inter.mpr ⟨h5.1, h⟩))
          unfold ex at h6
          linarith)
      rwa [nsmul_eq_mul] at this
    have h5 : (2 * (q : ℤ) + 1 - m) ≤ (nb adj v \ (nb adj v ∩ T)).card := by
      have a1 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := nb adj v) (s₂ := T))
      have a2 := card_le_card (inter_subset_right (s₁ := nb adj v) (s₂ := T))
      omega
    have h6 : (2 * (q : ℤ) + 1 - m) * (q - m) ≤ (q : ℤ) ^ 2 + q + 1 := by
      have a1 : (2 * (q : ℤ) + 1 - m) * (q - m) ≤
          ((nb adj v \ (nb adj v ∩ T)).card : ℤ) * ((q : ℤ) - m) :=
        mul_le_mul_of_nonneg_right h5 (by linarith)
      have a2 := Int.natCast_nonneg (nc adj v).card
      push_cast at h1
      linarith
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ q by linarith) (show (0 : ℤ) ≤ q - 800 * m by linarith),
      mul_nonneg (show (0 : ℤ) ≤ m by linarith) (show (0 : ℤ) ≤ q - 800 * m by linarith)]

/-- **Step 4.**  Many ordered pairs of adjacent vertices have a nonpositive sum of excesses. -/
lemma Hyp.low_darts (H : Hyp adj m q) {T : Finset V} (hTm : T.card < m)
    (hTx : ∀ x, x ∉ T → -(m : ℤ) ≤ ex adj q x) (hE : -(3 * (m : ℤ) ^ 2 * q) ≤ 2 * ∑ v, ex adj q v)
    (hdeg : ∀ v, (nb adj v).card ≤ 2 * q) :
    2 * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q + 2) - (2 * q + 1) * (3 * (m : ℤ) ^ 2 * q) -
      8 * q * (q + 1) * m ≤ 2 * (2 * (m : ℤ) + 1) *
        ((darts adj).filter (fun p => ex adj q p.1 + ex adj q p.2 ≤ 0)).card := by
  have low : ∀ v, -(m : ℤ) - (q + 1) * (if v ∈ T then 1 else 0) ≤ ex adj q v := by
    intro v
    by_cases h : v ∈ T
    · rw [ite_eq_left h]
      unfold ex
      omega
    · rw [ite_eq_right h]
      have := hTx v h
      linarith
  have hpt : ∀ p ∈ darts adj, (1 : ℤ) - (2 * m + 1) *
      (if ex adj q p.1 + ex adj q p.2 ≤ 0 then 1 else 0) - (q + 1) * (if p.1 ∈ T then 1 else 0) -
        (q + 1) * (if p.2 ∈ T then 1 else 0) ≤ ex adj q p.1 + ex adj q p.2 := by
    intro p _
    have h1 := low p.1
    have h2 := low p.2
    have a1 : (0 : ℤ) ≤ (q + 1) * (if p.1 ∈ T then 1 else 0) := by split_ifs <;> positivity
    have a2 : (0 : ℤ) ≤ (q + 1) * (if p.2 ∈ T then 1 else 0) := by split_ifs <;> positivity
    by_cases h : ex adj q p.1 + ex adj q p.2 ≤ 0
    · rw [ite_eq_left h]
      linarith
    · rw [ite_eq_right h]
      push Not at h
      linarith
  have h1 := sum_le_sum hpt
  have dT : ∑ x, ((nb adj x).card : ℤ) * (if x ∈ T then 1 else 0) ≤ 2 * q * m := by
    have e1 : ∑ x, ((nb adj x).card : ℤ) * (if x ∈ T then 1 else 0) =
        ∑ x ∈ T, ((nb adj x).card : ℤ) := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    have e2 := sum_le_card_nsmul T (fun x => ((nb adj x).card : ℤ)) (2 * q)
      (fun x _ => by exact_mod_cast hdeg x)
    rw [e1]
    rw [nsmul_eq_mul] at e2
    have e3 : (T.card : ℤ) * (2 * q) ≤ m * (2 * q) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hTm.le) (by positivity)
    linarith
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_boole, sum_add_distrib, sum_darts_fst (fun _ => (1 : ℤ)),
    sum_darts_fst (fun x => if x ∈ T then (1 : ℤ) else 0),
    sum_darts_snd H.c4 (fun x => if x ∈ T then (1 : ℤ) else 0), sum_darts_fst, sum_darts_snd H.c4] at h1
  have e1 : ∑ x, ((nb adj x).card : ℤ) * 1 =
      ∑ v, ex adj q v + ((q : ℤ) ^ 2 + q + 2) * (q + 1) := by
    simp_rw [mul_one, deg_eq_ex (q := q)]
    rw [sum_add_distrib, sum_const, card_univ, H.card, nsmul_eq_mul]
    push_cast
    ring
  have e2 : ∑ x, ((nb adj x).card : ℤ) * ex adj q x =
      ∑ v, ex adj q v ^ 2 + (q + 1) * ∑ v, ex adj q v := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    rw [deg_eq_ex (q := q) x]
    ring
  have hk := key_sum H.c4 H.card
  rw [e1, e2] at h1
  have hP := Int.natCast_nonneg (∑ v, (nc adj v).card)
  have q0 : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have hdT := mul_le_mul_of_nonneg_left dT (show (0 : ℤ) ≤ q + 1 by linarith)
  have hE' := mul_le_mul_of_nonneg_left hE (show (0 : ℤ) ≤ 2 * q + 1 by linarith)
  generalize ∑ v, ex adj q v ^ 2 = Q at *
  generalize ∑ v, ex adj q v = E at *
  linarith [h1, hk, hP, hdT, hE']

end Km
