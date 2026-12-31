import RamseyC4K3_K4Base

/-!
# There is no `Good4` graph for `q ≥ 4`

All degrees are `q` or `q + 1` (`Good4.deg`).  First the vertices of degree `q` are excluded, then two
disjoint edges in triangles give four vertices that cover only `4q - 2` vertices.
-/

open Finset LocalCount

namespace K4

variable {V : Type*} [Fintype V] [DecidableEq V]
  {adj : V → V → Prop} [DecidableRel adj] {q : ℕ}

/-- the neighbours `u ≠ u₀` of `v` that are not adjacent to `u₀` and have `r v u ≤ q - 1` -/
def typ (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (v u₀ : V) : Finset V :=
  (nb adj v).filter (fun u => u ≠ u₀ ∧ ¬ adj u u₀ ∧ r adj v u ≤ q - 1)

@[simp] lemma mem_typ {v u₀ u : V} :
    u ∈ typ adj q v u₀ ↔ adj v u ∧ u ≠ u₀ ∧ ¬ adj u u₀ ∧ r adj v u ≤ q - 1 := by simp [typ]

namespace Good4

variable (G : Good4 adj q)
include G

/-! ### Vertices of degree `q` -/

/-- **Step 4.**  A vertex of degree `q` is in no triangle. -/
lemma no_tri (hq : 4 ≤ q) {w a b : V} (hw : (nb adj w).card = q) (ha : adj w a) (hb : adj w b)
    (hab : adj a b) : False := by
  have key : ∀ a b, adj w a → adj w b → adj a b → r adj w a + 2 = q := by
    intro a b h1 h2 h3
    have f1 := G.c4.deg_eq h1
    have f2 := G.c4.Mof_card_eq h1 h2 h3
    rcases G.deg hq a with h | h
    · unfold r
      omega
    · have e1 := ((G.top hq h).1 w (G.c4.symm _ _ h1)).1
      have e2 := G.c4.deg_eq (G.c4.symm _ _ h1)
      have e3 := G.c4.Mof_card_eq (G.c4.symm _ _ h1) h3 h2
      unfold r at e1
      omega
  have k1 := key a b ha hb hab
  have k2 := key b a hb ha (G.c4.symm _ _ hab)
  have m1 : a ∈ nb adj w := mem_nb.mpr ha
  have m2 : b ∈ (nb adj w).erase a := mem_erase.mpr ⟨(G.c4.ne_of_adj hab).symm, mem_nb.mpr hb⟩
  have e1 := card_erase_add_one m1
  have e2 := card_erase_add_one m2
  obtain ⟨c, hc⟩ : (((nb adj w).erase a).erase b).Nonempty := by
    rw [← card_pos]
    omega
  have hcb := ne_of_mem_erase hc
  have hca := ne_of_mem_erase (mem_of_mem_erase hc)
  have hcn := mem_nb.mp (mem_of_mem_erase (mem_of_mem_erase hc))
  have h1 := G.star3 ha hb hcn (G.c4.ne_of_adj hab) hca.symm hcb.symm
  have h2 := G.c4.r_succ_le hcn
  have h3 := G.deg_le (by omega) c
  unfold r at h1 k1 k2
  omega

/-- for a vertex `w` of degree `q` and a neighbour `u`, `r w u = deg u - 1` -/
lemma r_low (hq : 4 ≤ q) {w u : V} (hw : (nb adj w).card = q) (hu : adj w u) :
    r adj w u + 1 = (nb adj u).card := by
  have h1 := G.c4.deg_eq hu
  have h2 : (Mof adj w u).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_Mof] at hx
    exact G.no_tri hq hw hu hx.2 hx.1
  unfold r
  omega

/-- a vertex of degree `q` has at most two neighbours of degree `q` -/
lemma low_nb (hq : 4 ≤ q) {w : V} (hw : (nb adj w).card = q) :
    ((nb adj w).filter (fun u => (nb adj u).card = q)).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  have h1 := G.star (hT.trans (filter_subset _ _)) hT3
  have h2 : ∑ u ∈ T, r adj w u ≤ T.card • (q - 1) := sum_le_card_nsmul _ _ _ (fun u hu => by
    have a1 := mem_filter.mp (hT hu)
    have a2 := G.r_low hq hw (mem_nb.mp a1.1)
    omega)
  rw [hT3, smul_eq_mul] at h2
  omega

/-- for a vertex `w` of degree `q`, the number of vertices at distance at least 3 is one more than the
number of neighbours of degree `q` -/
lemma far_low (hq : 4 ≤ q) {w : V} (hw : (nb adj w).card = q) :
    (far adj w).card = 1 + ((nb adj w).filter (fun u => (nb adj u).card = q)).card := by
  have h1 := G.total w
  have h2 : ∑ u ∈ nb adj w, (r adj w u + if (nb adj u).card = q then 1 else 0) =
      ∑ _u ∈ nb adj w, q := by
    refine sum_congr rfl (fun u hu => ?_)
    have a2 := G.r_low hq hw (mem_nb.mp hu)
    rcases G.deg hq u with h | h
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right (by omega)]
      omega
  rw [sum_add_distrib, ← card_filter, sum_const, hw, smul_eq_mul] at h2
  rw [hw, Nat.pow_two] at h1
  omega

/-- **The key step.**  Let `v` have degree `q + 1` and `w` degree `q`, not adjacent, with common
neighbour `u₀`.  Then at most one typical neighbour of `v` has a common neighbour with `w`. -/
lemma key {v w u₀ u u' c c' : V} (hq : 4 ≤ q) (hv : (nb adj v).card = q + 1)
    (hw : (nb adj w).card = q) (hvw : ¬ adj v w) (h0v : adj v u₀) (h0w : adj w u₀)
    (hu : adj v u) (hu' : adj v u') (huu' : u ≠ u') (hr : r adj v u ≤ q - 1)
    (hr' : r adj v u' ≤ q - 1) (hn : ¬ adj u u₀) (hn' : ¬ adj u' u₀)
    (hc : adj u c) (hcw : adj w c) (hc' : adj u' c') (hcw' : adj w c') : False := by
  have hvw' : v ≠ w := by
    rintro rfl
    omega
  have huw : u ≠ w := by
    rintro rfl
    exact hvw hu
  have hu'w : u' ≠ w := by
    rintro rfl
    exact hvw hu'
  have hvu := G.c4.ne_of_adj hu
  have hvu' := G.c4.ne_of_adj hu'
  have h1 := G.cov {v, u, u', w} (by
    rw [card_insert_of_notMem (by simp [hvu, hvu', hvw']),
      card_insert_of_notMem (by simp [huu', huw]), card_pair hu'w])
  have d1 : u₀ ≠ c := by
    rintro rfl
    exact hn hc
  have d2 : u₀ ≠ c' := by
    rintro rfl
    exact hn' hc'
  have d3 : c ≠ c' := by
    rintro rfl
    have := G.c4.common_uniq huu' (G.c4.symm _ _ hu) (G.c4.symm _ _ hu') hc hc'
    rw [← this] at hcw
    exact hvw (G.c4.symm _ _ hcw)
  have hP : ({u₀, c, c'} : Finset V) ⊆ cl adj w := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_cl]
    rcases hx with rfl | rfl | rfl <;> exact Or.inr (by assumption)
  have hPc : ({u₀, c, c'} : Finset V).card = 3 := card_eq_three.mpr ⟨_, _, _, d1, d2, d3, rfl⟩
  have h3 : ({v, u, u', w} : Finset V).biUnion (cl adj) ⊆
      (cl adj v ∪ (Rof adj v u ∪ Rof adj v u')) ∪ (cl adj w \ {u₀, c, c'}) := by
    have left : ∀ x, x ∈ cl adj v ∨ x ∈ cl adj u ∨ x ∈ cl adj u' →
        x ∈ cl adj v ∪ (Rof adj v u ∪ Rof adj v u') := by
      rintro x (h | h | h)
      · exact mem_union_left _ h
      · rcases mem_union.mp (cl_sub hu h) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_union_left _ h)
      · rcases mem_union.mp (cl_sub hu' h) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_union_right _ h)
    intro t ht
    obtain ⟨a, ha, hta⟩ := mem_biUnion.mp ht
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (left t (Or.inl hta))
    · exact mem_union_left _ (left t (Or.inr (Or.inl hta)))
    · exact mem_union_left _ (left t (Or.inr (Or.inr hta)))
    · by_cases h : t ∈ ({u₀, c, c'} : Finset V)
      · simp only [mem_insert, mem_singleton] at h
        refine mem_union_left _ (left t ?_)
        rcases h with rfl | rfl | rfl
        · exact Or.inl (mem_cl.mpr (Or.inr h0v))
        · exact Or.inr (Or.inl (mem_cl.mpr (Or.inr hc)))
        · exact Or.inr (Or.inr (mem_cl.mpr (Or.inr hc')))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hta, h⟩)
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  have h5 := card_union_le (cl adj v) (Rof adj v u ∪ Rof adj v u')
  have h6 := card_union_le (Rof adj v u) (Rof adj v u')
  have h7 := card_cl G.c4 v
  have h8 := card_cl G.c4 w
  rw [card_sdiff_of_subset hP, hPc] at h4
  unfold r at hr hr'
  omega

lemma typ_far (hq : 4 ≤ q) {v w u₀ : V} (hv : (nb adj v).card = q + 1)
    (hw : (nb adj w).card = q) (hvw : ¬ adj v w) (h0v : adj v u₀) (h0w : adj w u₀) :
    (typ adj q v u₀).card ≤ (typ adj q v u₀ ∩ far adj w).card + 1 := by
  have h1 := card_sdiff_add_card_inter (typ adj q v u₀) (far adj w)
  have h2 : (typ adj q v u₀ \ far adj w).card ≤ 1 := by
    have hvw' : v ≠ w := by
      rintro rfl
      omega
    have com : ∀ u ∈ typ adj q v u₀ \ far adj w, ∃ c, adj u c ∧ adj w c := by
      intro u hu
      rw [mem_sdiff, mem_typ, mem_far] at hu
      obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hu
      by_contra hcon
      refine a5 ⟨?_, ?_, fun c hc hcu => hcon ⟨c, G.c4.symm _ _ hcu, hc⟩⟩
      · rintro rfl
        exact hvw a1
      · intro hwu
        exact a2 (G.c4.common_uniq hvw' a1 hwu h0v h0w)
    rw [card_le_one]
    intro u hu u' hu'
    by_contra huu'
    obtain ⟨c, hc, hcw⟩ := com u hu
    obtain ⟨c', hc', hcw'⟩ := com u' hu'
    have a := mem_typ.mp (mem_sdiff.mp hu).1
    have a' := mem_typ.mp (mem_sdiff.mp hu').1
    exact G.key hq hv hw hvw h0v h0w a.1 a'.1 huu' a.2.2.2 a'.2.2.2 a.2.2.1 a'.2.2.1 hc hcw hc' hcw'
  omega

lemma typ_card (hq : 4 ≤ q) {v u₀ : V} (hv : (nb adj v).card = q + 1) :
    q ≤ (typ adj q v u₀).card + (Mof adj v u₀).card + 1 := by
  have h1 : nb adj v ⊆ typ adj q v u₀ ∪ ({u₀} ∪ (Mof adj v u₀ ∪
      (nb adj v).filter (fun u => q ≤ r adj v u))) := by
    intro u hu
    have hu' := mem_nb.mp hu
    by_cases a1 : u = u₀
    · exact mem_union_right _ (mem_union_left _ (mem_singleton.mpr a1))
    by_cases a2 : adj u u₀
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_Mof.mpr ⟨G.c4.symm _ _ a2, hu'⟩)))
    by_cases a3 : q ≤ r adj v u
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hu, a3⟩)))
    · exact mem_union_left _ (mem_typ.mpr ⟨hu', a1, a2, by omega⟩)
  have h2 : ((nb adj v).filter (fun u => q ≤ r adj v u)).card ≤ 1 := by
    rw [card_le_one]
    intro u hu u' hu'
    by_contra huu'
    rw [mem_filter, mem_nb] at hu hu'
    exact (G.top hq hv).2 u u' hu.1 hu'.1 huu' hu.2 hu'.2
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := card_union_le {u₀} (Mof adj v u₀ ∪ (nb adj v).filter (fun u => q ≤ r adj v u))
  have h5 := card_union_le (Mof adj v u₀) ((nb adj v).filter (fun u => q ≤ r adj v u))
  rw [card_singleton] at h4
  omega

/-- **Step 5.**  No two vertices of degree `q` are adjacent. -/
lemma indep (hq : 4 ≤ q) {w a : V} (hw : (nb adj w).card = q) (ha : (nb adj a).card = q)
    (h : adj w a) : False := by
  have h1 := G.low_nb hq ha
  have h2 := card_filter_add_card_filter_not (s := nb adj a) (fun u => (nb adj u).card = q)
  rw [ha] at h2
  obtain ⟨v, hv, v', hv', hvv'⟩ := one_lt_card.mp
    (show 1 < ((nb adj a).filter (fun u => ¬ (nb adj u).card = q)).card by omega)
  rw [mem_filter, mem_nb] at hv hv'
  have claim : ∀ v, adj a v → ¬ (nb adj v).card = q →
      q - 2 ≤ (typ adj q v a ∩ far adj w).card := by
    intro v hav hv
    have hv1 : (nb adj v).card = q + 1 := (G.deg hq v).resolve_left hv
    have hvw : ¬ adj v w := fun h' => G.no_tri hq hw h (G.c4.symm _ _ h') hav
    have e1 := G.typ_far hq hv1 hw hvw (G.c4.symm _ _ hav) h
    have e2 := G.typ_card hq (u₀ := a) hv1
    have e3 : (Mof adj v a).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_Mof] at hx
      exact G.no_tri hq ha hav hx.1 hx.2
    omega
  have c1 := claim v hv.1 hv.2
  have c2 := claim v' hv'.1 hv'.2
  have hdisj : Disjoint (typ adj q v a ∩ far adj w) (typ adj q v' a ∩ far adj w) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have a1 := mem_typ.mp (mem_inter.mp hx).1
    have a2 := mem_typ.mp (mem_inter.mp hx').1
    exact a1.2.1 (G.c4.common_uniq hvv' a1.1 a2.1 (G.c4.symm _ _ hv.1) (G.c4.symm _ _ hv'.1))
  have h3 := card_le_card (union_subset (inter_subset_right (s₁ := typ adj q v a) (s₂ := far adj w))
    (inter_subset_right (s₁ := typ adj q v' a) (s₂ := far adj w)))
  rw [card_union_of_disjoint hdisj, G.far_low hq hw] at h3
  have h4 := G.low_nb hq hw
  omega

lemma far_one (hq : 4 ≤ q) {w : V} (hw : (nb adj w).card = q) : (far adj w).card = 1 := by
  have h : (nb adj w).filter (fun u => (nb adj u).card = q) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_filter, mem_nb] at hx
    exact G.indep hq hw hx.2 hx.1
  rw [G.far_low hq hw, h, card_empty]

/-- **Step 6.**  Every vertex at the end of a path of length 2 that starts in a vertex of degree `q`
has degree `q`. -/
lemma nbnb (hq : 4 ≤ q) {w b x : V} (hw : (nb adj w).card = q) (hb : adj w b) (hx : adj b x) :
    (nb adj x).card = q := by
  rcases G.deg hq x with h | hx1
  · exact h
  exfalso
  have hfar := G.far_one hq hw
  have hwx : ¬ adj x w := fun h' => G.no_tri hq hw hb (G.c4.symm _ _ h') hx
  have e1 := G.typ_far hq hx1 hw hwx (G.c4.symm _ _ hx) hb
  have e2 := G.typ_card hq (u₀ := b) hx1
  have e3 := card_le_card (inter_subset_right (s₁ := typ adj q x b) (s₂ := far adj w))
  have e4 := G.c4.Mof_card_le (G.c4.symm _ _ hx)
  rcases (Mof adj x b).eq_empty_or_nonempty with hM | ⟨y, hy⟩
  · rw [hM, card_empty] at e2
    omega
  · rw [mem_Mof] at hy
    have hy1 : (nb adj y).card = q + 1 := by
      rcases G.deg hq y with h | h
      · exact (G.no_tri hq h (G.c4.symm _ _ hy.1) (G.c4.symm _ _ hy.2) hx).elim
      · exact h
    have hwy : ¬ adj y w := fun h' => G.no_tri hq hw hb (G.c4.symm _ _ h') hy.1
    have f1 := G.typ_far hq hy1 hw hwy (G.c4.symm _ _ hy.1) hb
    have f2 := G.typ_card hq (u₀ := b) hy1
    have f4 := G.c4.Mof_card_le (G.c4.symm _ _ hy.1)
    obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (typ adj q x b ∩ far adj w).card by omega)
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (typ adj q y b ∩ far adj w).card by omega)
    have hst : s = t := card_le_one.mp hfar.le s (mem_inter.mp hs).2 t (mem_inter.mp ht).2
    subst hst
    have a1 := mem_typ.mp (mem_inter.mp hs).1
    have a2 := mem_typ.mp (mem_inter.mp ht).1
    exact a1.2.1 (G.c4.common_uniq (G.c4.ne_of_adj hy.2) a1.1 a2.1 (G.c4.symm _ _ hx)
      (G.c4.symm _ _ hy.1))

/-- **Step 7.**  All vertices have degree `q + 1`. -/
lemma all_top (hq : 4 ≤ q) (w : V) : (nb adj w).card = q + 1 := by
  rcases G.deg hq w with hw | h
  · exfalso
    have hfar := G.far_one hq hw
    obtain ⟨b, hb⟩ : (nb adj w).Nonempty := by
      rw [← card_pos]
      omega
    have hb' := mem_nb.mp hb
    have hdb := G.deg_ge hq b
    have e1 := card_erase_add_one (mem_nb.mpr (G.c4.symm _ _ hb'))
    obtain ⟨a, ha⟩ : ((nb adj b).erase w).Nonempty := by
      rw [← card_pos]
      omega
    have haw := ne_of_mem_erase ha
    have hba := mem_nb.mp (mem_of_mem_erase ha)
    have haA := G.nbnb hq hw hb' hba
    have hsub : (nb adj a).erase b ⊆ far adj w := by
      intro x hx
      have hxb := ne_of_mem_erase hx
      have hax := mem_nb.mp (mem_of_mem_erase hx)
      rw [mem_far]
      refine ⟨?_, ?_, fun c hc hcx => ?_⟩
      · rintro rfl
        exact G.indep hq haA hw hax
      · intro hwx
        exact hxb (G.c4.common_uniq haw.symm hwx hax hb' (G.c4.symm _ _ hba))
      · exact G.indep hq haA (G.nbnb hq hw hc hcx) hax
    have h1 := card_le_card hsub
    have h2 := card_erase_add_one (mem_nb.mpr (G.c4.symm _ _ hba))
    omega
  · exact h

/-! ### The regular case -/

omit G in
/-- the closed neighbourhoods of two adjacent vertices with a common neighbour -/
lemma tri_pair (H : C4Free adj) {x y c : V} (hxy : adj x y) (hxc : adj x c) (hyc : adj y c) :
    (cl adj x ∪ cl adj y).card + 1 ≤ (nb adj x).card + (nb adj y).card := by
  have h1 := card_union_add_card_inter (cl adj x) (cl adj y)
  have h2 : ({x, y, c} : Finset V) ⊆ cl adj x ∩ cl adj y := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rw [mem_inter, mem_cl, mem_cl]
    rcases ht with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr (H.symm _ _ hxy)⟩
    · exact ⟨Or.inr hxy, Or.inl rfl⟩
    · exact ⟨Or.inr hxc, Or.inr hyc⟩
  have h3 := card_le_card h2
  rw [card_eq_three.mpr ⟨x, y, c, H.ne_of_adj hxy, H.ne_of_adj hxc, H.ne_of_adj hyc, rfl⟩] at h3
  rw [card_cl H, card_cl H] at h1
  omega

/-- Two disjoint edges `x y` and `z w`, each in a triangle, in general position: their ends cover
only `4q - 2` vertices. -/
lemma two_edges (hd : ∀ v, (nb adj v).card = q + 1) {x y c z w c' p₁ p₂ p₃ p₄ : V}
    (hxy : adj x y) (hxc : adj x c) (hyc : adj y c)
    (hzw : adj z w) (hzc' : adj z c') (hwc' : adj w c')
    (hzx : z ≠ x) (hzy : z ≠ y) (hwx : w ≠ x) (hwy : w ≠ y)
    (hzc : ¬ adj c z) (hwc : ¬ adj c w) (hxc' : ¬ adj x c') (hyc' : ¬ adj y c')
    (h1 : adj x p₁) (h1' : adj z p₁) (h2 : adj y p₂) (h2' : adj z p₂)
    (h3 : adj x p₃) (h3' : adj w p₃) (h4 : adj y p₄) (h4' : adj w p₄) : False := by
  have hxy' := G.c4.ne_of_adj hxy
  have hzw' := G.c4.ne_of_adj hzw
  have d12 : p₁ ≠ p₂ := by
    rintro rfl
    rw [G.c4.common_uniq hxy' h1 h2 hxc hyc] at h1'
    exact hzc (G.c4.symm _ _ h1')
  have d34 : p₃ ≠ p₄ := by
    rintro rfl
    rw [G.c4.common_uniq hxy' h3 h4 hxc hyc] at h3'
    exact hwc (G.c4.symm _ _ h3')
  have d13 : p₁ ≠ p₃ := by
    rintro rfl
    rw [G.c4.common_uniq hzw' h1' h3' hzc' hwc'] at h1
    exact hxc' h1
  have d24 : p₂ ≠ p₄ := by
    rintro rfl
    rw [G.c4.common_uniq hzw' h2' h4' hzc' hwc'] at h2
    exact hyc' h2
  have d14 : p₁ ≠ p₄ := by
    rintro rfl
    rw [G.c4.common_uniq hxy' h1 h4 hxc hyc] at h1'
    exact hzc (G.c4.symm _ _ h1')
  have d23 : p₂ ≠ p₃ := by
    rintro rfl
    rw [G.c4.common_uniq hxy' h3 h2 hxc hyc] at h2'
    exact hzc (G.c4.symm _ _ h2')
  have hPc : ({p₁, p₂, p₃, p₄} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [d12, d13, d14]),
      card_insert_of_notMem (by simp [d23, d24]), card_pair d34]
  have hP : ({p₁, p₂, p₃, p₄} : Finset V) ⊆ cl adj z ∪ cl adj w := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rw [mem_union, mem_cl, mem_cl]
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inr h1')
    · exact Or.inl (Or.inr h2')
    · exact Or.inr (Or.inr h3')
    · exact Or.inr (Or.inr h4')
  have hcov := G.cov {x, y, z, w} (by
    rw [card_insert_of_notMem (by simp [hxy', hzx.symm, hwx.symm]),
      card_insert_of_notMem (by simp [hzy.symm, hwy.symm]), card_pair hzw'])
  have hsub : ({x, y, z, w} : Finset V).biUnion (cl adj) ⊆
      (cl adj x ∪ cl adj y) ∪ ((cl adj z ∪ cl adj w) \ {p₁, p₂, p₃, p₄}) := by
    intro t ht
    obtain ⟨a, ha, hta⟩ := mem_biUnion.mp ht
    simp only [mem_insert, mem_singleton] at ha
    by_cases h : t ∈ ({p₁, p₂, p₃, p₄} : Finset V)
    · simp only [mem_insert, mem_singleton] at h
      refine mem_union_left _ ?_
      rw [mem_union, mem_cl, mem_cl]
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr (Or.inr h4)
    · rcases ha with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hta)
      · exact mem_union_left _ (mem_union_right _ hta)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ hta, h⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ hta, h⟩)
  have g1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hP, hPc] at g1
  have g2 := tri_pair G.c4 hxy hxc hyc
  have g3 := tri_pair G.c4 hzw hzc' hwc'
  have g4 := card_le_card hP
  rw [hPc] at g4
  rw [hd, hd] at g2 g3
  omega

/-- in the regular case, a neighbour `u` of `v` with `r v u ≤ q - 1` is in a triangle with `v` -/
lemma matched (hd : ∀ v, (nb adj v).card = q + 1) {v u : V} (hu : adj v u)
    (hr : r adj v u ≤ q - 1) (hq : 4 ≤ q) : ∃ c, adj v c ∧ adj u c := by
  have h1 := G.c4.deg_eq hu
  rw [hd] at h1
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (Mof adj v u).card by unfold r at hr; omega)
  rw [mem_Mof] at hc
  exact ⟨c, hc.2, hc.1⟩

/-- in the regular case at most one vertex is at distance at least 3 from `v` -/
lemma far_le (hq : 4 ≤ q) (hd : ∀ v, (nb adj v).card = q + 1) (v : V) :
    (far adj v).card ≤ 1 := by
  have h1 := G.total v
  have h2 := card_nsmul_le_sum (nb adj v) (r adj v) (q - 1)
    (fun u hu => ((G.top hq (hd v)).1 u (mem_nb.mp hu)).1)
  have h3 : (nb adj v).card • (q - 1) + 1 = q ^ 2 := by
    rw [hd, smul_eq_mul]
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h4 : (nb adj v).card • (q - 1) ≤ ∑ u ∈ nb adj v, r adj v u := h2
  rw [hd] at h1
  omega

/-- if `q + 1` is odd, then in the regular case no vertex is at distance at least 3 from `v` -/
lemma far_empty (hq : 4 ≤ q) (heven : q % 2 = 0) (hd : ∀ v, (nb adj v).card = q + 1) (v : V) :
    far adj v = ∅ := by
  by_contra hne
  have h0 : 0 < (far adj v).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have h1 := G.total v
  rw [hd] at h1
  -- then every neighbour of `v` is in a triangle with `v`
  have hall : ∀ u, adj v u → r adj v u ≤ q - 1 := by
    intro u hu
    by_contra hr
    have hu' : u ∈ nb adj v := mem_nb.mpr hu
    have s1 := add_sum_erase (nb adj v) (r adj v) hu'
    have e1 := card_erase_add_one hu'
    rw [hd] at e1
    have e2 : ((nb adj v).erase u).card = q := by omega
    have s2 : q * (q - 1) ≤ ∑ x ∈ (nb adj v).erase u, r adj v x := by
      have := card_nsmul_le_sum ((nb adj v).erase u) (r adj v) (q - 1)
        (fun x hx => ((G.top hq (hd v)).1 x (mem_nb.mp (mem_of_mem_erase hx))).1)
      rwa [e2, smul_eq_mul] at this
    have e3 : q * (q - 1) + q = q ^ 2 := by
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    omega
  have hreg := even_card_of_regular adj G.c4.symm G.c4.irr (nb adj v) 1 (by norm_num) (by
    intro x hx
    have hx' := mem_nb.mp hx
    obtain ⟨c, hc1, hc2⟩ := G.matched hd hx' (hall x hx') hq
    rw [card_eq_one]
    refine ⟨c, ?_⟩
    ext t
    rw [mem_filter, mem_nb, mem_singleton]
    constructor
    · rintro ⟨a1, a2⟩
      exact G.c4.common_uniq (G.c4.ne_of_adj hx') a1 a2 hc1 hc2
    · rintro rfl
      exact ⟨hc1, hc2⟩)
  rw [hd] at hreg
  omega

/-- **Step 8, the end.** -/
theorem false_of_ge_four (hq : 4 ≤ q) : False := by
  have hd := G.all_top hq
  have hsymm := G.c4.symm
  -- a triangle `x y c`
  obtain ⟨x⟩ : Nonempty V := by
    rw [← Fintype.card_pos_iff, G.card]
    omega
  have hspec : ∀ v, ((nb adj v).filter (fun u => q ≤ r adj v u)).card ≤ 1 := by
    intro v
    rw [card_le_one]
    intro u hu u' hu'
    by_contra huu'
    rw [mem_filter, mem_nb] at hu hu'
    exact (G.top hq (hd v)).2 u u' hu.1 hu'.1 huu' hu.2 hu'.2
  obtain ⟨y, hy⟩ : ((nb adj x) \ (nb adj x).filter (fun u => q ≤ r adj x u)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (filter_subset _ _), hd]
    have := hspec x
    omega
  rw [mem_sdiff, mem_filter, mem_nb] at hy
  obtain ⟨hxy, hy2⟩ := hy
  obtain ⟨c, hxc, hyc⟩ := G.matched hd hxy (by
    by_contra h
    exact hy2 ⟨hxy, by omega⟩) hq
  have hcx := hsymm _ _ hxc
  have hcy := hsymm _ _ hyc
  have hyx := hsymm _ _ hxy
  -- the closed neighbourhoods of `x, y, c`
  have hK : (cl adj x ∪ (Rof adj x y ∪ Rof adj x c)).card ≤ 3 * q := by
    have a1 := card_union_le (cl adj x) (Rof adj x y ∪ Rof adj x c)
    have a2 := card_union_le (Rof adj x y) (Rof adj x c)
    have a3 := card_cl G.c4 x
    have a4 := G.c4.deg_eq hxy
    have a5 := G.c4.deg_eq hxc
    have a6 := G.c4.Mof_card_eq hxy hxc hyc
    have a7 := G.c4.Mof_card_eq hxc hxy hcy
    rw [hd] at a3 a4 a5
    omega
  -- a vertex outside is adjacent to none of `x, y, c`
  have hout : ∀ z, z ∉ cl adj x ∪ (Rof adj x y ∪ Rof adj x c) →
      (z ≠ x ∧ ¬ adj x z) ∧ (z ≠ y ∧ ¬ adj y z) ∧ (z ≠ c ∧ ¬ adj c z) := by
    intro z hz
    have b1 : z ∉ cl adj x := fun h => hz (mem_union_left _ h)
    have b2 : z ∉ cl adj y := fun h => by
      rcases mem_union.mp (cl_sub hxy h) with h | h
      · exact b1 h
      · exact hz (mem_union_right _ (mem_union_left _ h))
    have b3 : z ∉ cl adj c := fun h => by
      rcases mem_union.mp (cl_sub hxc h) with h | h
      · exact b1 h
      · exact hz (mem_union_right _ (mem_union_right _ h))
    rw [mem_cl] at b1 b2 b3
    push Not at b1 b2 b3
    exact ⟨b1, b2, b3⟩
  -- a common neighbour of two vertices at distance 2
  have hcom : ∀ a t, t ≠ a → ¬ adj a t → t ∉ far adj a → ∃ p, adj a p ∧ adj t p := by
    intro a t h1 h2 h3
    by_contra hcon
    exact h3 (mem_far.mpr ⟨h1, h2, fun p hp hpt => hcon ⟨p, hp, hsymm _ _ hpt⟩⟩)
  rcases Nat.lt_or_ge q 5 with h5 | h5
  · -- `q = 4`: no vertices at distance 3
    have hfar := G.far_empty hq (by omega) hd
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card
      (show (cl adj x ∪ (Rof adj x y ∪ Rof adj x c)).card < (univ : Finset V).card by
        rw [card_univ, G.card, Nat.pow_two]
        have : 4 * q ≤ q * q := Nat.mul_le_mul_right _ hq
        omega)
    obtain ⟨⟨zx, xz⟩, ⟨zy, yz⟩, zc, cz⟩ := hout z hz
    obtain ⟨p₁, hp1, hp1'⟩ := hcom x z zx xz (by rw [hfar]; exact notMem_empty _)
    obtain ⟨p₂, hp2, hp2'⟩ := hcom y z zy yz (by rw [hfar]; exact notMem_empty _)
    obtain ⟨p₃, hp3, hp3'⟩ := hcom c z zc cz (by rw [hfar]; exact notMem_empty _)
    have hsub : (nb adj z) \ (nb adj z).filter (fun u => q ≤ r adj z u) ⊆ {p₁, p₂, p₃} := by
      intro w hw
      rw [mem_sdiff, mem_filter, mem_nb] at hw
      obtain ⟨hzw, hw2⟩ := hw
      obtain ⟨w', hzw', hww'⟩ := G.matched hd hzw (by
        by_contra h
        exact hw2 ⟨hzw, by omega⟩) hq
      simp only [mem_insert, mem_singleton]
      by_contra hcon
      push Not at hcon
      obtain ⟨n1, n2, n3⟩ := hcon
      -- `t ∈ N(z)` other than `p` is not adjacent to the corresponding vertex
      have na : ∀ a p t, z ≠ a → adj a p → adj z p → adj z t → t ≠ p → ¬ adj a t :=
        fun a p t h1 h2 h3 h4 h6 h7 => h6 (G.c4.common_uniq h1 h4 h7 h3 h2)
      have xw := na x p₁ w zx hp1 hp1' hzw n1
      have yw := na y p₂ w zy hp2 hp2' hzw n2
      have cw := na c p₃ w zc hp3 hp3' hzw n3
      have ne : ∀ a, ¬ adj a z → w ≠ a := by
        rintro a h rfl
        exact h (hsymm _ _ hzw)
      obtain ⟨s₁, hs1, hs1'⟩ := hcom x w (ne x xz) xw (by rw [hfar]; exact notMem_empty _)
      obtain ⟨s₂, hs2, hs2'⟩ := hcom y w (ne y yz) yw (by rw [hfar]; exact notMem_empty _)
      obtain ⟨s₃, hs3, hs3'⟩ := hcom c w (ne c cz) cw (by rw [hfar]; exact notMem_empty _)
      have d12 : p₁ ≠ p₂ := by
        rintro rfl
        rw [G.c4.common_uniq (G.c4.ne_of_adj hxy) hp1 hp2 hxc hyc] at hp1'
        exact cz (hsymm _ _ hp1')
      have d13 : p₁ ≠ p₃ := by
        rintro rfl
        rw [G.c4.common_uniq (G.c4.ne_of_adj hxc) hp1 hp3 hxy hcy] at hp1'
        exact yz (hsymm _ _ hp1')
      have d23 : p₂ ≠ p₃ := by
        rintro rfl
        rw [G.c4.common_uniq (G.c4.ne_of_adj hyc) hp2 hp3 hyx hcx] at hp2'
        exact xz (hsymm _ _ hp2')
      by_cases k1 : w' = p₁
      · have yw' := na y p₂ w' zy hp2 hp2' hzw' (by rw [k1]; exact d12)
        have cw' := na c p₃ w' zc hp3 hp3' hzw' (by rw [k1]; exact d13)
        exact G.two_edges hd hyc hyx hcx hzw hzw' hww' zy zc (ne y yz) (ne c cz) xz xw yw' cw'
          hp2 hp2' hp3 hp3' hs2 hs2' hs3 hs3'
      · have xw' := na x p₁ w' zx hp1 hp1' hzw' k1
        by_cases k2 : w' = p₂
        · have cw' := na c p₃ w' zc hp3 hp3' hzw' (by rw [k2]; exact d23)
          exact G.two_edges hd hxc hxy hcy hzw hzw' hww' zx zc (ne x xz) (ne c cz) yz yw xw' cw'
            hp1 hp1' hp3 hp3' hs1 hs1' hs3 hs3'
        · have yw' := na y p₂ w' zy hp2 hp2' hzw' k2
          exact G.two_edges hd hxy hxc hyc hzw hzw' hww' zx zy (ne x xz) (ne y yz) cz cw xw' yw'
            hp1 hp1' hp2 hp2' hs1 hs1' hs2 hs2'
    have h1 := card_le_card hsub
    have h2 : ({p₁, p₂, p₃} : Finset V).card ≤ 3 := card_le_three
    have h3 := hspec z
    rw [card_sdiff_of_subset (filter_subset _ _), hd] at h1
    omega
  · -- `q ≥ 5`
    let F : Finset V := far adj x ∪ far adj y
    have hF : F.card ≤ 2 := by
      have a1 := card_union_le (far adj x) (far adj y)
      have a2 := G.far_le hq hd x
      have a3 := G.far_le hq hd y
      have a4 : F.card = (far adj x ∪ far adj y).card := rfl
      omega
    have hF2 : (F.biUnion (nb adj)).card ≤ 2 * (q + 1) := by
      have a1 := card_biUnion_le_card_mul F (nb adj) (q + 1) (fun v _ => (hd v).le)
      exact a1.trans (Nat.mul_le_mul_right _ hF)
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card
      (show ((cl adj x ∪ (Rof adj x y ∪ Rof adj x c)) ∪ (F ∪ F.biUnion (nb adj))).card <
        (univ : Finset V).card by
        rw [card_univ, G.card, Nat.pow_two]
        have a1 := card_union_le (cl adj x ∪ (Rof adj x y ∪ Rof adj x c)) (F ∪ F.biUnion (nb adj))
        have a2 := card_union_le F (F.biUnion (nb adj))
        have : 5 * q ≤ q * q := Nat.mul_le_mul_right _ h5
        omega)
    obtain ⟨⟨zx, xz⟩, ⟨zy, yz⟩, zc, cz⟩ := hout z (fun h => hz (mem_union_left _ h))
    have hzF : z ∉ F := fun h => hz (mem_union_right _ (mem_union_left _ h))
    have hzF2 : ∀ t, adj z t → t ∉ F := fun t ht h =>
      hz (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨t, h, mem_nb.mpr (hsymm _ _ ht)⟩)))
    obtain ⟨p₁, hp1, hp1'⟩ := hcom x z zx xz (fun h => hzF (mem_union_left _ h))
    obtain ⟨p₂, hp2, hp2'⟩ := hcom y z zy yz (fun h => hzF (mem_union_right _ h))
    -- an edge `z w` in a triangle `z w w'` that avoids `p₁` and `p₂`
    obtain ⟨w, hw⟩ : ((nb adj z) \ ({p₁, p₂} ∪ (Mof adj z p₁ ∪ (Mof adj z p₂ ∪
        (nb adj z).filter (fun u => q ≤ r adj z u))))).Nonempty := by
      rw [← card_pos]
      have a0 := le_card_sdiff ({p₁, p₂} ∪ (Mof adj z p₁ ∪ (Mof adj z p₂ ∪
        (nb adj z).filter (fun u => q ≤ r adj z u)))) (nb adj z)
      have a1 := card_union_le {p₁, p₂} (Mof adj z p₁ ∪ (Mof adj z p₂ ∪
        (nb adj z).filter (fun u => q ≤ r adj z u)))
      have a2 := card_union_le (Mof adj z p₁) (Mof adj z p₂ ∪
        (nb adj z).filter (fun u => q ≤ r adj z u))
      have a3 := card_union_le (Mof adj z p₂) ((nb adj z).filter (fun u => q ≤ r adj z u))
      have a4 := G.c4.Mof_card_le hp1'
      have a5 := G.c4.Mof_card_le hp2'
      have a6 := hspec z
      have a7 : ({p₁, p₂} : Finset V).card ≤ 2 := card_le_two
      rw [hd] at a0
      omega
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, mem_Mof, mem_filter, mem_nb,
      not_or, not_and] at hw
    obtain ⟨hzw, ⟨n1, n2⟩, m1, m2, hw2⟩ := hw
    obtain ⟨w', hzw', hww'⟩ := G.matched hd hzw (by
      have := hw2 hzw
      omega) hq
    have n1' : w' ≠ p₁ := by
      rintro rfl
      exact m1 (hsymm _ _ hww') hzw
    have n2' : w' ≠ p₂ := by
      rintro rfl
      exact m2 (hsymm _ _ hww') hzw
    -- the same facts for `w` and `w'`
    have facts : ∀ t, adj z t → t ≠ p₁ → t ≠ p₂ →
        (t ≠ x ∧ ¬ adj x t ∧ ∃ p, adj x p ∧ adj t p) ∧ (t ≠ y ∧ ¬ adj y t ∧ ∃ p, adj y p ∧ adj t p) := by
      intro t ht h1 h2
      have tx : t ≠ x := by
        rintro rfl
        exact xz (hsymm _ _ ht)
      have ty : t ≠ y := by
        rintro rfl
        exact yz (hsymm _ _ ht)
      have xt : ¬ adj x t := fun h => h1 (G.c4.common_uniq zx ht h hp1' hp1)
      have yt : ¬ adj y t := fun h => h2 (G.c4.common_uniq zy ht h hp2' hp2)
      exact ⟨⟨tx, xt, hcom x t tx xt (fun h => hzF2 t ht (mem_union_left _ h))⟩,
        ty, yt, hcom y t ty yt (fun h => hzF2 t ht (mem_union_right _ h))⟩
    obtain ⟨⟨wx, xw, s₁, hs1, hs1'⟩, wy, yw, s₂, hs2, hs2'⟩ := facts w hzw n1 n2
    obtain ⟨⟨wx', xw', t₁, ht1, ht1'⟩, wy', yw', t₂, ht2, ht2'⟩ := facts w' hzw' n1' n2'
    by_cases k : adj c w
    · have k' : ¬ adj c w' := fun h =>
        G.c4.ne_of_adj hww' (G.c4.common_uniq zc hzw k hzw' h)
      exact G.two_edges hd hxy hxc hyc hzw' hzw (hsymm _ _ hww') zx zy wx' wy' cz k' xw yw
        hp1 hp1' hp2 hp2' ht1 ht1' ht2 ht2'
    · exact G.two_edges hd hxy hxc hyc hzw hzw' hww' zx zy wx wy cz k xw' yw'
        hp1 hp1' hp2 hp2' hs1 hs1' hs2 hs2'

end Good4

end K4
