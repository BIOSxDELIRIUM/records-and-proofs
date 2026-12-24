import RamseyC4K3_K4FBase
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Theorem F (a): no graph on `q² + s` vertices (`1 ≤ s ≤ q - 2`, `q ≥ 6`) without `C₄` in which
any four closed neighbourhoods cover at least `4q - 3` vertices

This gives `R(C₄, K_{4,n}) ≤ n + 4p` for `n = (p - 1)² + s`, `1 ≤ s ≤ p - 1`, `p = q - 1 ≥ 5`.
-/

open Finset LocalCount K4

namespace K4F

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-! ### Arithmetic -/

lemma A_ar1 {q s d c A F L : ℕ} (hq : 6 ≤ q) (hs : s + 2 ≤ q) (hL : L + 3 = 4 * q)
    (ht : F + A + d + 1 = q ^ 2 + s) (hd : q + 1 ≤ d) (hd' : d + 4 ≤ 3 * q)
    (h3 : L ≤ d + 1 + 3 * c) (h4 : L + d * c ≤ d + 1 + A + 3 * c) : False := by
  rcases (show d = q + 1 ∨ d = q + 2 ∨ q + 3 ≤ d by omega) with rfl | rfl | hd3
  · have hc : q ≤ c + 1 := by omega
    nlinarith
  · have hc : q ≤ c + 2 := by omega
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
    nlinarith [Nat.mul_le_mul_left m h3]

lemma A_ar4 {q s d c A F L : ℕ} (hq : 6 ≤ q) (hs : s + 2 ≤ q) (hL : L + 3 = 4 * q)
    (ht : F + A + d + 1 = q ^ 2 + s) (hd : 3 * q ≤ d + 3) (h3 : L ≤ 9 + 4 * c)
    (h4 : L + d * c ≤ 9 + A + 4 * c) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
  nlinarith [Nat.mul_le_mul_left m h3]

lemma A_ar5 {q s X Y M F2 : ℕ} (hq : 6 ≤ q) (hs : s + 2 ≤ q) (hX : X + Y = q ^ 2 + s)
    (hY : Y ≤ 2 * q + 2 * s) (hM : M + 2 = 2 * q) (hF : F2 ≤ 2 * s)
    (h : X * q + M ≤ X + M * q + F2 * q) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 6 := ⟨q - 6, by omega⟩
  obtain rfl : M = 2 * k + 10 := by omega
  have hXY : (k + 6) ^ 2 + s ≤ X + 2 * (k + 6) + 2 * s := by omega
  have hs' : s ≤ k + 4 := by omega
  nlinarith [Nat.mul_le_mul_right (k + 5) hXY, Nat.mul_le_mul_right (k + 6) hF,
    Nat.mul_le_mul_right (3 * k + 17) hs', Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2)]

/-- the hypotheses of part (a) -/
structure HA (adj : V → V → Prop) [DecidableRel adj] (q s L : ℕ) : Prop where
  G : Cov adj (q ^ 2 + s) L
  hL : L + 3 = 4 * q
  hq : 6 ≤ q
  hs1 : 1 ≤ s
  hs : s + 2 ≤ q

namespace HA

variable {q s L : ℕ} (A : HA adj q s L)
include A

/-- **Step 1.**  All degrees are at most `q`. -/
lemma deg_le (v : V) : (nb adj v).card ≤ q := by
  have hq := A.hq
  by_contra hlt
  push Not at hlt
  have ht := A.G.total v
  rcases Nat.lt_or_ge ((nb adj v).card + 4) (3 * q + 1) with h | h
  · obtain ⟨c, h3, h4⟩ := A.G.three v (by omega)
    exact A_ar1 A.hq A.hs A.hL ht hlt (by omega) h3 h4
  · obtain ⟨c, h3, h4⟩ := A.G.fourc v (by omega)
    exact A_ar4 A.hq A.hs A.hL ht (by omega) h3 h4

/-- **Step 2.**  All degrees are at least 3. -/
lemma deg_ge (v : V) : 3 ≤ (nb adj v).card := by
  have hq := A.hq
  have hL := A.hL
  exact A.G.three_le_deg q A.deg_le (by omega) (by omega) (by nlinarith) v

lemma r_le {v u : V} (hu : adj v u) : r adj v u + 1 ≤ q :=
  (A.G.c4.r_succ_le hu).trans (A.deg_le u)

/-- **Step 3**, a vertex of degree `q` -/
lemma degq {v : V} (hv : (nb adj v).card = q) :
    (∀ u, adj v u → (Mof adj v u).card = 0) ∧ q * q ≤ ∑ u ∈ nb adj v, r adj v u + q + 1 ∧
    ∃ u, adj v u ∧ (nb adj u).card = q := by
  have hq := A.hq
  have hL := A.hL
  have hsum : q * q ≤ ∑ u ∈ nb adj v, r adj v u + q + 1 := by
    obtain ⟨c, h3, h4⟩ := A.G.three v (by omega)
    rw [hv] at h3 h4
    have hc : q ≤ c + 1 := by omega
    nlinarith
  refine ⟨fun u hu => ?_, hsum, ?_⟩
  · by_contra hm
    obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hm)
    rw [mem_Mof] at hw
    obtain ⟨t, ht, htu, htw⟩ := exists_third (s := nb adj v) (by omega) u w
    rw [mem_nb] at ht
    have e1 := A.G.c4.deg_eq hu
    have e2 := A.G.c4.deg_eq hw.2
    have e3 := A.G.c4.Mof_card_eq hw.2 hu (A.G.c4.symm _ _ hw.1)
    have e4 := A.G.star3 hu hw.2 ht (A.G.c4.ne_of_adj hw.1) (Ne.symm htu) (Ne.symm htw)
    have e5 := A.deg_le u
    have e6 := A.deg_le w
    have e7 := A.r_le ht
    have e8 := A.G.c4.Mof_card_le hu
    unfold r at *
    omega
  · by_contra hno
    push Not at hno
    have hb : ∑ u ∈ nb adj v, (r adj v u + 2) ≤ (nb adj v).card • q := by
      apply sum_le_card_nsmul
      intro u hu
      rw [mem_nb] at hu
      have := A.G.c4.r_succ_le hu
      have := A.deg_le u
      have := hno u hu
      unfold r
      omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, smul_eq_mul, hv] at hb
    omega

/-- **Step 3**, a vertex of degree less than `q` -/
lemma deglow {v : V} (hv : (nb adj v).card + 1 ≤ q) :
    (nb adj v).card + 1 = q ∧ ∀ u, adj v u → (nb adj u).card = q ∧ (Mof adj v u).card = 0 := by
  have hL := A.hL
  have h3 := A.deg_ge v
  have key : ∀ u, adj v u →
      (nb adj v).card + 1 = q ∧ (nb adj u).card = q ∧ (Mof adj v u).card = 0 := by
    intro u hu
    obtain ⟨a, ha, b, hb, hab, hau, hbu⟩ := exists_two h3 u
    rw [mem_nb] at ha hb
    have e1 := A.G.star3 hu ha hb (Ne.symm hau) (Ne.symm hbu) hab
    have e2 := A.r_le ha
    have e3 := A.r_le hb
    have e4 := A.r_le hu
    have e5 := A.G.c4.deg_eq hu
    have e6 := A.deg_le u
    unfold r at *
    omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (nb adj v).card by omega)
  exact ⟨(key u (mem_nb.mp hu)).1, fun u hu => (key u hu).2⟩

lemma deg (v : V) : (nb adj v).card = q ∨ (nb adj v).card + 1 = q := by
  rcases Nat.lt_or_ge ((nb adj v).card) q with h | h
  · exact Or.inr (A.deglow h).1
  · exact Or.inl (le_antisymm (A.deg_le v) h)

/-- there are no triangles -/
lemma notri {x y : V} (hxy : adj x y) : (Mof adj x y).card = 0 := by
  rcases A.deg x with h | h
  · exact (A.degq h).1 y hxy
  · exact ((A.deglow (le_of_eq h)).2 y hxy).2

/-- a vertex outside `N[t] ∪ F(t)` has a common neighbour with `t` -/
lemma common {t z : V} (h1 : z ∉ cl adj t) (h2 : z ∉ far adj t) : ∃ c, adj t c ∧ adj c z := by
  rw [mem_cl] at h1
  push Not at h1
  by_contra hno
  push Not at hno
  exact h2 (mem_far.mpr ⟨h1.1, h1.2, hno⟩)

/-- **Step 4.**  There is no such graph. -/
theorem false : False := by
  have hq := A.hq
  have hs := A.hs
  have hL := A.hL
  have H := A.G.c4
  have nt : ∀ u v t, adj u v → adj u t → adj v t → False := by
    intro u v t huv hut hvt
    have h0 := A.notri huv
    have h1 : 0 < (Mof adj u v).card := card_pos.mpr ⟨t, mem_Mof.mpr ⟨hvt, hut⟩⟩
    omega
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, adj x y ∧ (nb adj x).card = q ∧ (nb adj y).card = q := by
    have hpos : 0 < Fintype.card V := by rw [A.G.card]; nlinarith
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    rcases A.deg v with h | h
    · obtain ⟨u, hu, hu'⟩ := (A.degq h).2.2
      exact ⟨v, u, hu, h, hu'⟩
    · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (nb adj v).card by have := A.deg_ge v; omega)
      rw [mem_nb] at hu
      have hu' := ((A.deglow (le_of_eq h)).2 u hu).1
      obtain ⟨w, hw, hw'⟩ := (A.degq hu').2.2
      exact ⟨u, w, hw, hu', hw'⟩
  have e2 := sq q
  have fx : (far adj x).card ≤ s := by
    have t1 := A.G.total x
    have t2 := (A.degq hx).2.1
    omega
  have fy : (far adj y).card ≤ s := by
    have t1 := A.G.total y
    have t2 := (A.degq hy).2.1
    omega
  have exy : (cl adj x ∪ cl adj y).card = 2 * q := by
    have e1 := card_edge H hxy
    have e2 := H.deg_eq hxy
    have e3 := A.notri hxy
    unfold r at e1
    omega
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = (cl adj x ∪ cl adj y) ∪ (far adj x ∪ far adj y) :=
    ⟨_, rfl⟩
  have hF2 : (far adj x ∪ far adj y).card ≤ 2 * s := (card_union_le _ _).trans (by omega)
  have hScard : S.card ≤ 2 * q + 2 * s := by
    rw [hS]
    exact (card_union_le _ _).trans (by omega)
  have xS : x ∈ S := by
    rw [hS]; exact mem_union_left _ (mem_union_left _ (mem_cl.mpr (Or.inl rfl)))
  have yS : y ∈ S := by
    rw [hS]; exact mem_union_left _ (mem_union_right _ (mem_cl.mpr (Or.inl rfl)))
  -- no edge outside `S`
  have noedge : ∀ z w, adj z w → z ∉ S → w ∉ S → False := by
    intro z w hzw hz hw
    rw [hS] at hz hw
    simp only [mem_union, not_or] at hz hw
    obtain ⟨⟨hzx, hzy⟩, hzfx, hzfy⟩ := hz
    obtain ⟨⟨hwx, hwy⟩, hwfx, hwfy⟩ := hw
    obtain ⟨a, hxa, haz⟩ := A.common hzx hzfx
    obtain ⟨b, hxb, hbw⟩ := A.common hwx hwfx
    obtain ⟨c, hyc, hcz⟩ := A.common hzy hzfy
    obtain ⟨d, hyd, hdw⟩ := A.common hwy hwfy
    have hab : a ≠ b := fun h => nt z w a hzw (H.symm _ _ haz) (by rw [h]; exact H.symm _ _ hbw)
    have hac : a ≠ c := fun h => nt x y a hxy hxa (by rw [h]; exact hyc)
    have had : a ≠ d := fun h => nt x y a hxy hxa (by rw [h]; exact hyd)
    have hbc : b ≠ c := fun h => nt x y b hxy hxb (by rw [h]; exact hyc)
    have hbd : b ≠ d := fun h => nt x y b hxy hxb (by rw [h]; exact hyd)
    have hcd : c ≠ d := fun h => nt z w c hzw (H.symm _ _ hcz) (by rw [h]; exact H.symm _ _ hdw)
    have h4 : ({a, b, c, d} : Finset V) ⊆ (cl adj x ∪ cl adj y) ∩ (cl adj z ∪ cl adj w) := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      simp only [mem_inter, mem_union, mem_cl]
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨Or.inl (Or.inr hxa), Or.inl (Or.inr (H.symm _ _ haz))⟩
      · exact ⟨Or.inl (Or.inr hxb), Or.inr (Or.inr (H.symm _ _ hbw))⟩
      · exact ⟨Or.inr (Or.inr hyc), Or.inl (Or.inr (H.symm _ _ hcz))⟩
      · exact ⟨Or.inr (Or.inr hyd), Or.inr (Or.inr (H.symm _ _ hdw))⟩
    have h5 := card_le_card h4
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at h5
    have h6 := card_union_add_card_inter (cl adj x ∪ cl adj y) (cl adj z ∪ cl adj w)
    have h7 : (cl adj z ∪ cl adj w).card ≤ 2 * q := by
      have e1 := card_edge H hzw
      have e2 := H.r_succ_le hzw
      have e3 := A.deg_le z
      have e4 := A.deg_le w
      unfold r at e1
      omega
    have h8 := A.G.cov4 (a := x) (b := y) (c := z) (d := w) (H.ne_of_adj hxy)
      (fun h => hzx (mem_cl.mpr (Or.inl h.symm))) (fun h => hwx (mem_cl.mpr (Or.inl h.symm)))
      (fun h => hzy (mem_cl.mpr (Or.inl h.symm))) (fun h => hwy (mem_cl.mpr (Or.inl h.symm)))
      (H.ne_of_adj hzw)
    rw [← union_assoc] at h8
    omega
  have inS : ∀ v, v ∉ S → ∀ u, adj v u → u ∈ S := fun v hv u hu => by
    by_contra h
    exact noedge v u hu hv h
  -- double counting of the edges between `Sᶜ` and `S`
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Sᶜ) (t := S) (r := adj)
  have hL1 : ∀ v ∈ Sᶜ, (S.bipartiteAbove adj v).card = (nb adj v).card := by
    intro v hv
    congr 1
    ext u
    simp only [mem_bipartiteAbove, mem_nb]
    exact ⟨fun h => h.2, fun h => ⟨inS v (mem_compl.mp hv) u h, h⟩⟩
  rw [sum_congr rfl hL1] at hdc
  have hlow : Sᶜ.card * q ≤ ∑ v ∈ Sᶜ, (nb adj v).card + Sᶜ.card := by
    have := card_nsmul_le_sum Sᶜ (fun v => (nb adj v).card + 1) q
      (fun v _ => by have := A.deg v; omega)
    rw [smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at this
    exact this
  have gle : ∀ b, (Sᶜ.bipartiteBelow adj b).card ≤ (nb adj b).card := fun b => by
    apply card_le_card
    intro a ha
    rw [mem_bipartiteBelow] at ha
    exact mem_nb.mpr (H.symm _ _ ha.2)
  have g0 : ∀ t, (∀ a, adj t a → a ∈ S) → (Sᶜ.bipartiteBelow adj t).card = 0 := by
    intro t ht
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_bipartiteBelow, mem_compl] at ha
    exact ha.1 (ht a (H.symm _ _ ha.2))
  have gx := g0 x (fun a ha => by
    rw [hS]; exact mem_union_left _ (mem_union_left _ (mem_cl.mpr (Or.inr ha))))
  have gy := g0 y (fun a ha => by
    rw [hS]; exact mem_union_left _ (mem_union_right _ (mem_cl.mpr (Or.inr ha))))
  have g1 : ∀ b ∈ ((cl adj x ∪ cl adj y).erase x).erase y,
      (Sᶜ.bipartiteBelow adj b).card + 1 ≤ q := by
    intro b hb
    simp only [mem_erase, mem_union, mem_cl] at hb
    obtain ⟨hby, hbx, hb⟩ := hb
    obtain ⟨t, htS, hbt⟩ : ∃ t ∈ S, adj b t := by
      rcases hb with (h | h) | (h | h)
      · exact absurd h hbx
      · exact ⟨x, xS, H.symm _ _ h⟩
      · exact absurd h hby
      · exact ⟨y, yS, H.symm _ _ h⟩
    have hsub : Sᶜ.bipartiteBelow adj b ⊆ (nb adj b).erase t := by
      intro a ha
      rw [mem_bipartiteBelow, mem_compl] at ha
      rw [mem_erase, mem_nb]
      exact ⟨fun h => ha.1 (by rw [h]; exact htS), H.symm _ _ ha.2⟩
    have c1 := card_le_card hsub
    have c2 := card_erase_of_mem (mem_nb.mpr hbt)
    have c3 := A.deg_le b
    have c4 := card_pos.mpr ⟨t, mem_nb.mpr hbt⟩
    omega
  have hM : (((cl adj x ∪ cl adj y).erase x).erase y).card + 2 = 2 * q := by
    have hx' : x ∈ cl adj x ∪ cl adj y := mem_union_left _ (mem_cl.mpr (Or.inl rfl))
    have hy' : y ∈ (cl adj x ∪ cl adj y).erase x :=
      mem_erase.mpr ⟨(H.ne_of_adj hxy).symm, mem_union_right _ (mem_cl.mpr (Or.inl rfl))⟩
    have c1 := card_erase_of_mem hy'
    have c2 := card_erase_of_mem hx'
    have c3 := card_pos.mpr ⟨y, hy'⟩
    omega
  have sP : ∑ b ∈ cl adj x ∪ cl adj y, (Sᶜ.bipartiteBelow adj b).card =
      ∑ b ∈ ((cl adj x ∪ cl adj y).erase x).erase y, (Sᶜ.bipartiteBelow adj b).card := by
    rw [sum_erase (f := fun b => (Sᶜ.bipartiteBelow adj b).card) _ gy,
      sum_erase (f := fun b => (Sᶜ.bipartiteBelow adj b).card) _ gx]
  have hup1 : ∑ b ∈ ((cl adj x ∪ cl adj y).erase x).erase y, (Sᶜ.bipartiteBelow adj b).card +
      (((cl adj x ∪ cl adj y).erase x).erase y).card ≤
      (((cl adj x ∪ cl adj y).erase x).erase y).card * q := by
    have := sum_le_card_nsmul _ (fun b => (Sᶜ.bipartiteBelow adj b).card + 1) q g1
    rw [smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at this
    exact this
  have hup2 : ∑ b ∈ far adj x ∪ far adj y, (Sᶜ.bipartiteBelow adj b).card ≤
      (far adj x ∪ far adj y).card * q := by
    have := sum_le_card_nsmul (far adj x ∪ far adj y) (fun b => (Sᶜ.bipartiteBelow adj b).card) q
      (fun b _ => (gle b).trans (A.deg_le b))
    rwa [smul_eq_mul] at this
  have hsplit : ∑ b ∈ (cl adj x ∪ cl adj y) ∪ (far adj x ∪ far adj y),
      (Sᶜ.bipartiteBelow adj b).card + ∑ b ∈ (cl adj x ∪ cl adj y) ∩ (far adj x ∪ far adj y),
      (Sᶜ.bipartiteBelow adj b).card = ∑ b ∈ cl adj x ∪ cl adj y, (Sᶜ.bipartiteBelow adj b).card +
      ∑ b ∈ far adj x ∪ far adj y, (Sᶜ.bipartiteBelow adj b).card := sum_union_inter
  rw [← hS] at hsplit
  have hX : Sᶜ.card + S.card = q ^ 2 + s := by
    have c1 := card_compl S
    have c2 := card_le_univ S
    rw [A.G.card] at c1 c2
    omega
  exact A_ar5 A.hq A.hs hX hScard hM hF2 (by omega)

end HA

end K4F
