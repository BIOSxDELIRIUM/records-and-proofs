import RamseyC4K3_K4FBase

/-!
# Theorem F (b), Steps 1–5

`q ≥ 34`, `N` vertices with `q² + q + 1 ≤ N ≤ q² + 2q - 1`, no `C₄`, and any four closed
neighbourhoods cover at least `4q - 1` vertices.  An edge `vu` is *usable* if
`|N[v] ∪ N[u]| ≤ 2q + 1`; `Us v` is the set of usable neighbours of `v`.
-/

open Finset LocalCount K4

namespace K4F

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- the usable neighbours of `v` -/
def Us (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (v : V) : Finset V :=
  (nb adj v).filter (fun w => (cl adj v ∪ cl adj w).card ≤ 2 * q + 1)

lemma mem_Us {q : ℕ} {v w : V} : w ∈ Us adj q v ↔ adj v w ∧ (cl adj v ∪ cl adj w).card ≤ 2 * q + 1 := by
  simp [Us]

lemma mem_Us_symm (H : C4Free adj) {q : ℕ} {z w : V} : w ∈ Us adj q z ↔ z ∈ Us adj q w := by
  rw [mem_Us, mem_Us, union_comm]
  exact ⟨fun h => ⟨H.symm _ _ h.1, h.2⟩, fun h => ⟨H.symm _ _ h.1, h.2⟩⟩

/-- a vertex outside `N[t] ∪ F(t)` has a common neighbour with `t` -/
lemma comm_nb {t z : V} (h1 : z ∉ cl adj t) (h2 : z ∉ far adj t) : ∃ c, adj t c ∧ adj c z := by
  rw [mem_cl] at h1
  push Not at h1
  by_contra hno
  push Not at hno
  exact h2 (mem_far.mpr ⟨h1.1, h1.2, hno⟩)

/-! ### Arithmetic -/

lemma B_ar1 {q N d c A F L : ℕ} (hq : 34 ≤ q) (hL : L + 1 = 4 * q) (hN2 : N + 1 ≤ q ^ 2 + 2 * q)
    (ht : F + A + d + 1 = N) (hd : q + 2 ≤ d) (hd' : d + 2 ≤ 3 * q)
    (h3 : L ≤ d + 1 + 3 * c) (h4 : L + d * c ≤ d + 1 + A + 3 * c) : False := by
  rcases (show d = q + 2 ∨ q + 3 ≤ d by omega) with rfl | hd3
  · have hc : q ≤ c + 1 := by omega
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
    nlinarith [Nat.mul_le_mul_left m h3]

lemma B_ar4 {q N d c A F L : ℕ} (hq : 34 ≤ q) (hL : L + 1 = 4 * q) (hN2 : N + 1 ≤ q ^ 2 + 2 * q)
    (ht : F + A + d + 1 = N) (hd : 3 * q ≤ d + 1) (h3 : L ≤ 9 + 4 * c)
    (h4 : L + d * c ≤ 9 + A + 4 * c) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
  nlinarith [Nat.mul_le_mul_left m h3]

lemma B_ar_exc {q N r S c Sp F L : ℕ} (hq : 34 ≤ q) (hL : L + 1 = 4 * q)
    (hN2 : N + 1 ≤ q ^ 2 + 2 * q) (hr : r + 2 ≤ q) (hS : S + (q + 2 + r) = L) (h1 : S ≤ 2 * c)
    (h2 : S + q * c ≤ Sp + 2 * c) (ht : F + (r + Sp) + (q + 1) + 1 = N) :
    F = 0 ∧ N + 1 = q ^ 2 + 2 * q := by
  have hc : q ≤ c := by omega
  obtain ⟨e, rfl⟩ : ∃ e, c = q + e := ⟨c - q, by omega⟩
  have h5 : 2 * e ≤ q * e := Nat.mul_le_mul_right e (by omega)
  have h6 : q * (q + e) = q ^ 2 + q * e := by ring
  constructor <;> omega

lemma B_ar_fu {q N d c A F L : ℕ} (hq : 34 ≤ q) (hL : L + 1 = 4 * q) (hN : N + 1 = q ^ 2 + 2 * q)
    (hd1 : q ≤ d + 2) (hd2 : d ≤ q) (ht : F + A + d + 1 = N) (h3 : L ≤ d + 1 + 3 * c)
    (h4 : L + d * c ≤ d + 1 + A + 3 * c) : F ≤ 3 * q := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  nlinarith [Nat.mul_le_mul_left m h3]

/-- the hypotheses of part (b) -/
structure HB (adj : V → V → Prop) [DecidableRel adj] (N L q : ℕ) : Prop where
  G : Cov adj N L
  hL : L + 1 = 4 * q
  hq : 34 ≤ q
  hN1 : q ^ 2 + q + 1 ≤ N
  hN2 : N + 1 ≤ q ^ 2 + 2 * q

namespace HB

variable {N L q : ℕ} (B : HB adj N L q)
include B

/-- **Step 1.**  All degrees are at most `q + 1`. -/
lemma deg_le (v : V) : (nb adj v).card ≤ q + 1 := by
  have hq := B.hq
  by_contra hlt
  push Not at hlt
  have ht := B.G.total v
  rcases Nat.lt_or_ge ((nb adj v).card + 2) (3 * q + 1) with h | h
  · obtain ⟨c, h3, h4⟩ := B.G.three v (by omega)
    exact B_ar1 B.hq B.hL B.hN2 ht hlt (by omega) h3 h4
  · obtain ⟨c, h3, h4⟩ := B.G.fourc v (by omega)
    exact B_ar4 B.hq B.hL B.hN2 ht (by omega) h3 h4

/-- **Step 2.**  All degrees are at least 3. -/
lemma deg_ge (v : V) : 3 ≤ (nb adj v).card := by
  have hq := B.hq
  have hL := B.hL
  have hN1 := B.hN1
  exact B.G.three_le_deg (q + 1) B.deg_le (by omega) (by omega) (by nlinarith) v

lemma r_le {v u : V} (hu : adj v u) : r adj v u ≤ q := by
  have := (B.G.c4.r_succ_le hu).trans (B.deg_le u)
  unfold r
  omega

/-- (3) at a vertex of degree `q + 1`: `ε ≥ -2` -/
lemma exc_low {v u : V} (hv : (nb adj v).card = q + 1) (hu : adj v u) : q ≤ r adj v u + 3 := by
  have hL := B.hL
  obtain ⟨a, ha, b, hb, hab, hau, hbu⟩ := exists_two (B.deg_ge v) u
  rw [mem_nb] at ha hb
  have e1 := B.G.star3 hu ha hb (Ne.symm hau) (Ne.symm hbu) hab
  have e2 := B.r_le ha
  have e3 := B.r_le hb
  omega

/-- **Step 3.**  An exceptional vertex `v` has `F(v) = ∅`, and then `N = q² + 2q - 1`. -/
lemma exc {v u : V} (hv : (nb adj v).card = q + 1) (hu : adj v u) (hr : r adj v u + 2 ≤ q) :
    (far adj v).card = 0 ∧ N + 1 = q ^ 2 + 2 * q := by
  have hL := B.hL
  have hq := B.hq
  have hu' : u ∈ nb adj v := mem_nb.mpr hu
  have hD : ((nb adj v).erase u).card = q := by rw [card_erase_of_mem hu', hv]; rfl
  obtain ⟨c, h1, h2⟩ := ksum (r adj v) ((nb adj v).erase u) 2 (L - (q + 2 + r adj v u))
    (by omega) (by
      intro T hT h2
      obtain ⟨j, k, hjk, rfl⟩ := card_eq_two.mp h2
      have hj := hT (mem_insert_self j {k})
      have hk := hT (mem_insert_of_mem (mem_singleton_self k))
      rw [mem_erase, mem_nb] at hj hk
      have := B.G.star3 hu hj.2 hk.2 (Ne.symm hj.1) (Ne.symm hk.1) hjk
      rw [sum_pair hjk]
      rw [hv] at this
      omega)
  rw [hD] at h2
  have ht := B.G.total v
  rw [← add_sum_erase _ _ hu', hv] at ht
  exact B_ar_exc B.hq B.hL B.hN2 hr (by omega) h1 h2 ht

/-- a vertex of degree `q + 1` all of whose `ε` are `0` or `1` -/
lemma nonexc_far {v : V} (hv : (nb adj v).card = q + 1) (hne : ∀ u, adj v u → q ≤ r adj v u + 1) :
    (far adj v).card + q ^ 2 + q + 1 ≤ N := by
  have h := card_nsmul_le_sum (nb adj v) (fun u => r adj v u + 1) q
    (fun u hu => hne u (mem_nb.mp hu))
  simp only [smul_eq_mul, sum_add_distrib, sum_const, mul_one] at h
  have ht := B.G.total v
  rw [hv] at h ht
  have e : (q + 1) * q = q ^ 2 + q := by ring
  omega

/-- **(4).**  A vertex that is not exceptional has at least three usable edges. -/
lemma us_ge3 (v : V) (hne : (nb adj v).card = q + 1 → ∀ u, adj v u → q ≤ r adj v u + 1) :
    3 ≤ (Us adj q v).card := by
  have H := B.G.c4
  have hN2 := B.hN2
  rcases Nat.lt_or_ge (nb adj v).card (q + 1) with hd | hd
  · have : Us adj q v = nb adj v := by
      apply filter_true_of_mem
      intro w hw
      have e1 := card_edge H (mem_nb.mp hw)
      have e2 := B.r_le (mem_nb.mp hw)
      omega
    rw [this]
    exact B.deg_ge v
  · have hv : (nb adj v).card = q + 1 := le_antisymm (B.deg_le v) hd
    have hne' := hne hv
    have s1 := sum_filter_add_sum_filter_not (nb adj v)
      (fun w => (cl adj v ∪ cl adj w).card ≤ 2 * q + 1) (r adj v)
    have c1 := card_filter_add_card_filter_not (s := nb adj v)
      (fun w => (cl adj v ∪ cl adj w).card ≤ 2 * q + 1)
    have b1 := card_nsmul_le_sum ((nb adj v).filter (fun w => (cl adj v ∪ cl adj w).card ≤ 2 * q + 1))
      (fun u => r adj v u + 1) q (fun u hu => hne' u (mem_nb.mp (mem_filter.mp hu).1))
    have b2 := card_nsmul_le_sum
      ((nb adj v).filter (fun w => ¬ (cl adj v ∪ cl adj w).card ≤ 2 * q + 1)) (r adj v) q
      (fun u hu => by
        have h1 := mem_filter.mp hu
        have e1 := card_edge H (mem_nb.mp h1.1)
        omega)
    simp only [smul_eq_mul, sum_add_distrib, sum_const, mul_one] at b1 b2
    have ht := B.G.total v
    have e : (q + 1) * q = q ^ 2 + q := by ring
    rw [Us]
    nlinarith

/-- **Step 4.**  There are no exceptional vertices. -/
lemma no_exc {v : V} (hv : (nb adj v).card = q + 1) {u : V} (hu : adj v u) :
    q ≤ r adj v u + 1 := by
  by_contra hr
  push Not at hr
  have hq := B.hq
  have hL := B.hL
  have H := B.G.c4
  obtain ⟨hfv, hN⟩ := B.exc hv hu (by omega)
  have hfv' : far adj v = ∅ := card_eq_zero.mp hfv
  have hvu : (cl adj v ∪ cl adj u).card ≤ 2 * q := by
    have := card_edge H hu
    omega
  have hfu : (far adj u).card ≤ 3 * q := by
    have e1 := H.deg_eq hu
    have e2 := H.Mof_card_le hu
    have e3 := B.exc_low hv hu
    have e4 := B.deg_ge u
    unfold r at e3 hr
    obtain ⟨c, h3, h4⟩ := B.G.three u (by omega)
    exact B_ar_fu B.hq B.hL hN (by omega) (by omega) (B.G.total u) h3 h4
  have hBc : ((Mof adj v u).biUnion (cl adj)).card ≤ q + 2 := by
    have h1 := card_biUnion_le (s := Mof adj v u) (t := cl adj)
    have h2 := sum_le_card_nsmul (Mof adj v u) (fun b => (cl adj b).card) (q + 2)
      (fun b _ => by rw [card_cl H]; have := B.deg_le b; omega)
    have h3 := H.Mof_card_le hu
    rw [smul_eq_mul] at h2
    nlinarith
  obtain ⟨S, hS⟩ : ∃ S : Finset V,
      S = cl adj v ∪ cl adj u ∪ far adj u ∪ (Mof adj v u).biUnion (cl adj) := ⟨_, rfl⟩
  have hSc : S.card + 1 ≤ N := by
    rw [hS]
    have := card_union_le (cl adj v ∪ cl adj u ∪ far adj u) ((Mof adj v u).biUnion (cl adj))
    have := card_union_le (cl adj v ∪ cl adj u) (far adj u)
    nlinarith
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Sᶜ.card by
    rw [card_compl, B.G.card]
    omega)
  rw [mem_compl, hS] at hx
  simp only [mem_union, not_or] at hx
  obtain ⟨⟨⟨hxv, hxu⟩, hxfu⟩, hxB⟩ := hx
  have hvx : v ≠ x := fun h => hxv (mem_cl.mpr (Or.inl h.symm))
  have hux : u ≠ x := fun h => hxu (mem_cl.mpr (Or.inl h.symm))
  have nvx : ¬ adj v x := fun h => hxv (mem_cl.mpr (Or.inr h))
  have nux : ¬ adj u x := fun h => hxu (mem_cl.mpr (Or.inr h))
  obtain ⟨xv, hvxv, hxvx⟩ := comm_nb hxv (by rw [hfv']; exact notMem_empty x)
  obtain ⟨xu, huxu, hxux⟩ := comm_nb hxu hxfu
  have hB : ∀ b, adj v b → adj u b → adj b x → False := fun b h1 h2 h3 =>
    hxB (mem_biUnion.mpr ⟨b, mem_Mof.mpr ⟨h2, h1⟩, mem_cl.mpr (Or.inr h3)⟩)
  have hne1 : xv ≠ xu := fun h => hB xv hvxv (by rw [h]; exact huxu) hxvx
  by_cases hxe : (nb adj x).card = q + 1 ∧ ∃ y, adj x y ∧ r adj x y + 2 ≤ q
  · obtain ⟨hxd, y, hxy, hry⟩ := hxe
    have hxy2 : (cl adj x ∪ cl adj y).card ≤ 2 * q := by
      have := card_edge H hxy
      omega
    have h4 : ({xv, xu} : Finset V) ⊆ (cl adj v ∪ cl adj u) ∩ (cl adj x ∪ cl adj y) := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      simp only [mem_inter, mem_union, mem_cl]
      rcases ht with rfl | rfl
      · exact ⟨Or.inl (Or.inr hvxv), Or.inl (Or.inr (H.symm _ _ hxvx))⟩
      · exact ⟨Or.inr (Or.inr huxu), Or.inl (Or.inr (H.symm _ _ hxux))⟩
    have h5 := card_le_card h4
    rw [card_pair hne1] at h5
    have h6 := card_union_add_card_inter (cl adj v ∪ cl adj u) (cl adj x ∪ cl adj y)
    have h8 := B.G.cov4 (a := v) (b := u) (c := x) (d := y) (H.ne_of_adj hu) hvx
      (fun h => nvx (H.symm _ _ (by rw [h]; exact hxy))) hux
      (fun h => nux (H.symm _ _ (by rw [h]; exact hxy))) (H.ne_of_adj hxy)
    rw [← union_assoc] at h8
    omega
  · have hus := B.us_ge3 x (fun hxd y hxy => by
      by_contra h
      push Not at h
      exact hxe ⟨hxd, y, hxy, by omega⟩)
    have hM := H.Mof_card_le (H.symm _ _ hxvx)
    have hne : ((Us adj q x).erase xv \ Mof adj x xv).Nonempty := by
      rw [← card_pos]
      have h1 := le_card_sdiff (Mof adj x xv) ((Us adj q x).erase xv)
      have h2 := pred_card_le_card_erase (s := Us adj q x) (a := xv)
      omega
    obtain ⟨y, hy⟩ := hne
    rw [mem_sdiff, mem_erase, mem_Us] at hy
    obtain ⟨⟨hyxv, hxy, hxy1⟩, hyM⟩ := hy
    have hnxv : ¬ adj xv y := fun h => hyM (mem_Mof.mpr ⟨h, hxy⟩)
    have hyv : y ∉ cl adj v := by
      rw [mem_cl]
      rintro (h | h)
      · exact nvx (H.symm _ _ (by rw [← h]; exact hxy))
      · exact hyxv (H.common_uniq hvx h hxy hvxv (H.symm _ _ hxvx))
    obtain ⟨yv, hvyv, hyvy⟩ := comm_nb hyv (by rw [hfv']; exact notMem_empty y)
    have hne2 : yv ≠ xv := fun h => hnxv (by rw [← h]; exact hyvy)
    have hne3 : yv ≠ xu := fun h => hB yv hvyv (by rw [h]; exact huxu) (by rw [h]; exact hxux)
    have h4 : ({xv, xu, yv} : Finset V) ⊆ (cl adj v ∪ cl adj u) ∩ (cl adj x ∪ cl adj y) := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      simp only [mem_inter, mem_union, mem_cl]
      rcases ht with rfl | rfl | rfl
      · exact ⟨Or.inl (Or.inr hvxv), Or.inl (Or.inr (H.symm _ _ hxvx))⟩
      · exact ⟨Or.inr (Or.inr huxu), Or.inl (Or.inr (H.symm _ _ hxux))⟩
      · exact ⟨Or.inl (Or.inr hvyv), Or.inr (Or.inr (H.symm _ _ hyvy))⟩
    have h5 := card_le_card h4
    rw [card_insert_of_notMem (by simp [hne1, Ne.symm hne2]), card_pair (Ne.symm hne3)] at h5
    have h6 := card_union_add_card_inter (cl adj v ∪ cl adj u) (cl adj x ∪ cl adj y)
    have h8 := B.G.cov4 (a := v) (b := u) (c := x) (d := y) (H.ne_of_adj hu) hvx
      (fun h => hyv (mem_cl.mpr (Or.inl h.symm))) hux
      (fun h => nux (H.symm _ _ (by rw [h]; exact hxy))) (H.ne_of_adj hxy)
    rw [← union_assoc] at h8
    omega

/-- **Step 5.**  All degrees are `q` or `q + 1`. -/
lemma deg (v : V) : (nb adj v).card = q ∨ (nb adj v).card = q + 1 := by
  have h3 := B.deg_ge v
  have hle := B.deg_le v
  have hL := B.hL
  have H := B.G.c4
  by_contra hc
  push Not at hc
  have hlow : (nb adj v).card + 1 ≤ q := by omega
  obtain ⟨u, hu, hru⟩ : ∃ u, adj v u ∧ q ≤ r adj v u := by
    by_contra hno
    push Not at hno
    obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq h3
    have e1 := B.G.star hT hT3
    have e2 := sum_le_card_nsmul T (fun u => r adj v u) (q - 1)
      (fun u hu => by have := hno u (mem_nb.mp (hT hu)); omega)
    rw [hT3, smul_eq_mul] at e2
    omega
  have e1 := H.r_succ_le hu
  have e2 := B.deg_le u
  have hdu : (nb adj u).card = q + 1 := by unfold r at hru; omega
  have e3 := B.no_exc hdu (H.symm _ _ hu)
  have e4 := H.r_succ_le (H.symm _ _ hu)
  unfold r at e3
  omega

/-- a vertex of degree `q` is in no triangle -/
lemma notri_q {w a b : V} (hw : (nb adj w).card = q) (ha : adj w a) (hb : adj w b) (hab : adj a b) :
    False := by
  have H := B.G.c4
  have hL := B.hL
  rcases B.deg a with hda | hda
  · rcases B.deg b with hdb | hdb
    · have e1 := H.deg_eq ha
      have e2 := H.deg_eq hb
      have m1 : (Mof adj w a).card = 1 := H.Mof_card_eq ha hb hab
      have m2 : (Mof adj w b).card = 1 := H.Mof_card_eq hb ha (H.symm _ _ hab)
      obtain ⟨t, ht, hta, htb⟩ := exists_third (s := nb adj w) (by have := B.hq; omega) a b
      rw [mem_nb] at ht
      have e3 := B.G.star3 ha hb ht (H.ne_of_adj hab) (Ne.symm hta) (Ne.symm htb)
      have e4 := B.r_le ht
      unfold r at *
      omega
    · have e1 := B.no_exc hdb (H.symm _ _ hb)
      have e2 := H.deg_eq (H.symm _ _ hb)
      have e3 : (Mof adj b w).card = 1 := H.Mof_card_eq (H.symm _ _ hb) (H.symm _ _ hab) ha
      unfold r at *
      omega
  · have e1 := B.no_exc hda (H.symm _ _ ha)
    have e2 := H.deg_eq (H.symm _ _ ha)
    have e3 : (Mof adj a w).card = 1 := H.Mof_card_eq (H.symm _ _ ha) hab hb
    unfold r at *
    omega

/-- `f(v) ≤ a + 3` -/
lemma far_le (v : V) : (far adj v).card + q ^ 2 + q ≤ N + 1 := by
  have ht := B.G.total v
  have hL := B.hL
  have hq := B.hq
  rcases B.deg v with hd | hd
  · obtain ⟨c, h3, h4⟩ := B.G.three v (by omega)
    rw [hd] at h3 h4 ht
    have hc : q ≤ c := by omega
    nlinarith
  · have := B.nonexc_far hd (fun u hu => B.no_exc hd hu)
    omega

lemma K_le (v : V) : (cl adj v ∪ far adj v).card ≤ 2 * q + 1 := by
  have h1 := card_union_le (cl adj v) (far adj v)
  have h2 := card_cl B.G.c4 v
  have hN2 := B.hN2
  rcases B.deg v with hd | hd
  · have := B.far_le v
    omega
  · have := B.nonexc_far hd (fun u hu => B.no_exc hd hu)
    omega

/-- the common neighbour of the ends of an edge is a usable neighbour -/
lemma tri_us {z w b : V} (hzw : adj z w) (hb : b ∈ Mof adj z w) : b ∈ Us adj q z := by
  have H := B.G.c4
  rw [mem_Mof] at hb
  obtain ⟨hwb, hzb⟩ := hb
  have hdz : (nb adj z).card = q + 1 := by
    rcases B.deg z with h | h
    · exact (B.notri_q h hzw hzb hwb).elim
    · exact h
  have hdb : (nb adj b).card = q + 1 := by
    rcases B.deg b with h | h
    · exact (B.notri_q h (H.symm _ _ hzb) (H.symm _ _ hwb) hzw).elim
    · exact h
  have e1 := B.no_exc hdz hzb
  have e2 := H.deg_eq hzb
  have e3 : (Mof adj z b).card = 1 := H.Mof_card_eq hzb hzw (H.symm _ _ hwb)
  have e4 := card_edge H hzb
  rw [mem_Us]
  unfold r at *
  exact ⟨hzb, by omega⟩

lemma us_ge (v : V) : 3 ≤ (Us adj q v).card :=
  B.us_ge3 v (fun hv u hu => B.no_exc hv hu)

lemma us_le (v : V) : (Us adj q v).card ≤ q + 1 :=
  (card_filter_le _ _).trans (B.deg_le v)

end HB

end K4F
