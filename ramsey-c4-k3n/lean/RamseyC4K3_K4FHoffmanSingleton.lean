import RamseyC4K3_K4FBase
import RamseyC4K3_K4Main
import RamseyC4K3_MooreSmall

/-!
# `R(C₄, K_{4,27}) > 50`: the Hoffman–Singleton graph

In a graph without triangles and without `C₄` in which all degrees are 7, the closed
neighbourhoods of any four vertices cover at least 24 vertices.  Two closed neighbourhoods meet in
at most 2 vertices (adjacent) or 1 vertex (not adjacent).  If some vertex of the four is adjacent to
two others, it lies in three of the closed neighbourhoods; otherwise at most two pairs are adjacent.
Bonferroni's inequality with one triple term gives `32 - 9 + 1 = 24` or `32 - 8 = 24`.
-/

open Finset LocalCount K4

namespace K4F

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

omit [Fintype V] in
/-- Bonferroni's inequality for four sets, with one triple intersection -/
lemma bonf (A B C D : Finset V) :
    A.card + B.card + C.card + D.card + (A ∩ B ∩ C).card ≤
      (A ∪ (B ∪ (C ∪ D))).card + ((A ∩ B).card + (A ∩ C).card + (A ∩ D).card + (B ∩ C).card +
        (B ∩ D).card + (C ∩ D).card) := by
  have e1 := card_union_add_card_inter B C
  have e2 := card_union_add_card_inter A (B ∪ C)
  have e3 : A ∩ (B ∪ C) = A ∩ B ∪ A ∩ C := inter_union_distrib_left A B C
  have e4 := card_union_add_card_inter (A ∩ B) (A ∩ C)
  have e5 : A ∩ B ∩ (A ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [mem_inter]
    tauto
  have e6 := card_union_add_card_inter (A ∪ (B ∪ C)) D
  have e7 : (A ∪ (B ∪ C)) ∩ D ⊆ A ∩ D ∪ (B ∩ D ∪ C ∩ D) := by
    intro x
    simp only [mem_inter, mem_union]
    tauto
  have e8 := (card_le_card e7).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have e9 : A ∪ (B ∪ (C ∪ D)) = A ∪ (B ∪ C) ∪ D := by
    simp only [union_assoc]
  rw [e3] at e2
  rw [e5] at e4
  rw [e9]
  omega

section Moore

variable (H : C4Free adj) (htri : ∀ a b c, adj a b → adj b c → ¬ adj c a)
include H htri

lemma inter_adj {x y : V} (hxy : adj x y) : (cl adj x ∩ cl adj y).card ≤ 2 := by
  have hs : cl adj x ∩ cl adj y ⊆ {x, y} := by
    intro t ht
    rw [mem_inter, mem_cl, mem_cl] at ht
    simp only [mem_insert, mem_singleton]
    rcases ht with ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (H.symm _ _ h1) (htri x y t hxy h2)
  exact (card_le_card hs).trans card_le_two

lemma inter_nadj {x y : V} (hne : x ≠ y) (hn : ¬ adj x y) : (cl adj x ∩ cl adj y).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  rw [mem_inter, mem_cl, mem_cl] at ha hb
  have key : ∀ t, (t = x ∨ adj x t) ∧ (t = y ∨ adj y t) → adj x t ∧ adj y t := by
    rintro t ⟨h1 | h1, h2 | h2⟩
    · exact absurd (h1.symm.trans h2) hne
    · rw [h1] at h2
      exact absurd (H.symm _ _ h2) hn
    · rw [h2] at h1
      exact absurd h1 hn
    · exact ⟨h1, h2⟩
  obtain ⟨a1, a2⟩ := key a ha
  obtain ⟨b1, b2⟩ := key b hb
  exact H.common_uniq hne a1 a2 b1 b2

lemma inter_le {x y : V} (hne : x ≠ y) :
    (cl adj x ∩ cl adj y).card ≤ 1 + (if adj x y then 1 else 0) := by
  split_ifs with h
  · exact inter_adj H htri h
  · have := inter_nadj H htri hne h
    omega

/-- a vertex adjacent to two of the others -/
lemma key3 (hdeg : ∀ x, (nb adj x).card = 7) {x y z w : V} (hxy : adj x y) (hxz : adj x z)
    (hyz : y ≠ z) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) :
    24 ≤ (cl adj x ∪ (cl adj y ∪ (cl adj z ∪ cl adj w))).card := by
  have hb := bonf (cl adj x) (cl adj y) (cl adj z) (cl adj w)
  have cc : ∀ t, (cl adj t).card = 8 := fun t => by rw [card_cl H, hdeg]
  have t1 : 0 < (cl adj x ∩ cl adj y ∩ cl adj z).card := card_pos.mpr ⟨x,
    mem_inter.mpr ⟨mem_inter.mpr ⟨mem_cl.mpr (Or.inl rfl), mem_cl.mpr (Or.inr (H.symm _ _ hxy))⟩,
      mem_cl.mpr (Or.inr (H.symm _ _ hxz))⟩⟩
  have nyz : ¬ adj y z := fun h => htri x y z hxy h (H.symm _ _ hxz)
  have pxy := inter_adj H htri hxy
  have pxz := inter_adj H htri hxz
  have pyz := inter_nadj H htri hyz nyz
  have pxw := inter_le H htri (Ne.symm hwx)
  have pyw := inter_le H htri (Ne.symm hwy)
  have pzw := inter_le H htri (Ne.symm hwz)
  have hw1 : (if adj x w then 1 else 0) + (if adj y w then 1 else 0) +
      (if adj z w then 1 else 0) ≤ 1 := by
    by_cases h1 : adj x w <;> by_cases h2 : adj y w <;> by_cases h3 : adj z w <;>
      simp only [h1, h2, h3, ↓reduceIte] <;>
      first
      | omega
      | exact absurd (H.symm _ _ h1) (htri x y w hxy h2)
      | exact absurd (H.symm _ _ h1) (htri x z w hxz h3)
      | exact (H.noC4 x y w z (Ne.symm hwx) hyz hxy h2 (H.symm _ _ h3) (H.symm _ _ hxz)).elim
  rw [cc, cc, cc, cc] at hb
  omega

/-- no vertex adjacent to two of the others -/
lemma key0 (hdeg : ∀ x, (nb adj x).card = 7) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hno : ∀ x ∈ ({a, b, c, d} : Finset V), ∀ y ∈ ({a, b, c, d} : Finset V),
      ∀ z ∈ ({a, b, c, d} : Finset V), y ≠ z → adj x y → ¬ adj x z) :
    24 ≤ (cl adj a ∪ (cl adj b ∪ (cl adj c ∪ cl adj d))).card := by
  have hb := bonf (cl adj a) (cl adj b) (cl adj c) (cl adj d)
  have cc : ∀ t, (cl adj t).card = 8 := fun t => by rw [card_cl H, hdeg]
  have p1 := inter_le H htri hab
  have p2 := inter_le H htri hac
  have p3 := inter_le H htri had
  have p4 := inter_le H htri hbc
  have p5 := inter_le H htri hbd
  have p6 := inter_le H htri hcd
  have sym : ∀ x y, (if adj x y then 1 else 0 : ℕ) = if adj y x then 1 else 0 := by
    intro x y
    by_cases h : adj x y
    · rw [if_pos h, if_pos (H.symm _ _ h)]
    · rw [if_neg h, if_neg (fun h' => h (H.symm _ _ h'))]
  have dg : ∀ x ∈ ({a, b, c, d} : Finset V), ∀ y ∈ ({a, b, c, d} : Finset V),
      ∀ z ∈ ({a, b, c, d} : Finset V), ∀ w ∈ ({a, b, c, d} : Finset V), y ≠ z → y ≠ w → z ≠ w →
      (if adj x y then 1 else 0) + (if adj x z then 1 else 0) + (if adj x w then 1 else 0) ≤ 1 := by
    intro x hx y hy z hz w hw hyz hyw hzw
    by_cases h1 : adj x y <;> by_cases h2 : adj x z <;> by_cases h3 : adj x w <;>
      simp only [h1, h2, h3, ↓reduceIte] <;>
      first
      | omega
      | exact absurd h2 (hno x hx y hy z hz hyz h1)
      | exact absurd h3 (hno x hx y hy w hw hyw h1)
      | exact absurd h3 (hno x hx z hz w hw hzw h2)
  have da := dg a (by simp) b (by simp) c (by simp) d (by simp) hbc hbd hcd
  have db := dg b (by simp) a (by simp) c (by simp) d (by simp) hac had hcd
  have dc := dg c (by simp) a (by simp) b (by simp) d (by simp) hab had hbd
  have dd := dg d (by simp) a (by simp) b (by simp) c (by simp) hab hac hbc
  rw [sym b a] at db
  rw [sym c a, sym c b] at dc
  rw [sym d a, sym d b, sym d c] at dd
  rw [cc, cc, cc, cc] at hb
  omega

/-- any four closed neighbourhoods cover at least 24 vertices -/
theorem cover24 (hdeg : ∀ x, (nb adj x).card = 7) (T : Finset V) (hT : T.card = 4) :
    24 ≤ (T.biUnion (cl adj)).card := by
  by_cases hex : ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ adj x y ∧ adj x z
  · obtain ⟨x, hx, y, hy, z, hz, hyz, hxy, hxz⟩ := hex
    have hxyz : ({x, y, z} : Finset V) ⊆ T := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have h3 : ({x, y, z} : Finset V).card = 3 :=
      card_eq_three.mpr ⟨x, y, z, H.ne_of_adj hxy, H.ne_of_adj hxz, hyz, rfl⟩
    obtain ⟨w, hw⟩ := card_pos.mp
      (show 0 < (T \ {x, y, z}).card by rw [card_sdiff_of_subset hxyz]; omega)
    rw [mem_sdiff] at hw
    simp only [mem_insert, mem_singleton, not_or] at hw
    obtain ⟨hwT, hwx, hwy, hwz⟩ := hw
    have h4 : ({x, y, z, w} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [H.ne_of_adj hxy, H.ne_of_adj hxz, Ne.symm hwx]),
        card_insert_of_notMem (by simp [hyz, Ne.symm hwy]), card_pair (Ne.symm hwz)]
    have hTe : T = {x, y, z, w} := by
      symm
      apply eq_of_subset_of_card_le
      · intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      · omega
    rw [hTe, biUnion_insert, biUnion_insert, biUnion_insert, singleton_biUnion]
    exact key3 H htri hdeg hxy hxz hyz hwx hwy hwz
  · push Not at hex
    obtain ⟨a, T', haT', rfl, hT'⟩ := card_eq_succ.mp hT
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := card_eq_three.mp hT'
    simp only [mem_insert, mem_singleton, not_or] at haT'
    obtain ⟨hab, hac, had⟩ := haT'
    rw [biUnion_insert, biUnion_insert, biUnion_insert, singleton_biUnion]
    exact key0 H htri hdeg hab hac had hbc hbd hcd hex

end Moore

end K4F

open SimpleGraph

/-- the Hoffman–Singleton graph -/
def hsGraph : SimpleGraph (Fin 50) where
  Adj x y := hsAdj x y = true
  symm := ⟨fun x y h => hs_symm x y h⟩
  loopless := ⟨fun x h => hs_irr x h⟩

instance : DecidableRel hsGraph.Adj := fun x y => inferInstanceAs (Decidable (hsAdj x y = true))

/-- **Lower bound.**  The Hoffman–Singleton graph shows `R(C₄, K_{4,27}) > 50`. -/
theorem not_forces_C4_K4_27 :
    ¬ Forces (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 27)) 50 := by
  intro h
  have H : LocalCount.C4Free hsGraph.Adj := ⟨fun x y h => h.symm, fun x => hsGraph.irrefl,
    fun a b c d hac hbd hab hbc hcd hda => hs_C4 a b hab c hbc hac d hcd hbd hda⟩
  rcases h hsGraph with h1 | h2
  · rw [contains_C4_iff] at h1
    obtain ⟨a, b, c, d, -, hac, -, -, hbd, -, h1, h2, h3, h4⟩ := h1
    exact H.noC4 a b c d hac hbd h1 h2 h3 h4
  · rw [contains_Kmn_compl_iff] at h2
    obtain ⟨T, S, hT, hS, h⟩ := h2
    have hc := K4F.cover24 H (fun a b c h1 h2 => hs_tri a b h1 c h2) (fun x => hs_reg x) T hT
    have hsub : S ⊆ (T.biUnion (K4.cl hsGraph.Adj))ᶜ := by
      intro x hx
      rw [Finset.mem_compl, Finset.mem_biUnion]
      rintro ⟨t, ht, hxt⟩
      rw [K4.mem_cl] at hxt
      obtain ⟨h1, h2⟩ := h t ht x hx
      rcases hxt with hxt | hxt
      · exact h1 hxt
      · exact h2 hxt
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at h5
    omega
