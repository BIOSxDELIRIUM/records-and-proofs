import RamseyC4K3_K4FHigh
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Theorem F (b), Step 6: two random usable edges, with sums in place of probabilities

A pair of usable edges `(zw, xy)` gets the weight `wt z · wt x`, `wt z = 1 / us(z)`; all pairs
together weigh `N²`.  In every pair one of six events happens (`core`), and the six weights add up
to less than `N²` (`B_final`).  `ρ(u) = Σ_{z ∈ Us u} wt z` is `N π(u)`.
-/

open Finset LocalCount K4

namespace K4F

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- the weight of a usable edge `zw` is `1 / us(z)` -/
noncomputable def wt (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (z : V) : ℝ :=
  1 / ((Us adj q z).card : ℝ)

/-- `N π(u)` -/
noncomputable def rho (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (u : V) : ℝ :=
  ∑ z ∈ Us adj q u, wt adj q z

/-- the closed neighbourhoods of the common neighbours of `z` and `w` -/
def Nb (adj : V → V → Prop) [DecidableRel adj] (z w : V) : Finset V :=
  (Mof adj z w).biUnion (cl adj)

/-- the weighted number of pairs of usable edges `(zw, xy)` with property `f` -/
noncomputable def Qs (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) (f : V → V → V → V → ℝ) : ℝ :=
  ∑ z, ∑ w ∈ Us adj q z, ∑ x, ∑ y ∈ Us adj q x, wt adj q z * wt adj q x * f z w x y

lemma wt_nonneg' {q : ℕ} (z : V) : 0 ≤ wt adj q z := by
  unfold wt
  positivity

lemma sum_ind (X : Finset V) : ∑ x, (if x ∈ X then (1 : ℝ) else 0) = X.card := by
  rw [sum_ite_mem_eq]
  simp

lemma Q_left {q : ℕ} (f : V → V → V → V → ℝ) : Qs adj q f =
    ∑ z, ∑ w ∈ Us adj q z, wt adj q z * (∑ x, ∑ y ∈ Us adj q x, wt adj q x * f z w x y) := by
  unfold Qs
  refine sum_congr rfl (fun z _ => sum_congr rfl (fun w _ => ?_))
  rw [mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  ring

lemma Q_right {q : ℕ} (f : V → V → V → V → ℝ) : Qs adj q f =
    ∑ x, ∑ y ∈ Us adj q x, wt adj q x * (∑ z, ∑ w ∈ Us adj q z, wt adj q z * f z w x y) := by
  unfold Qs
  rw [show (∑ z, ∑ w ∈ Us adj q z, ∑ x, ∑ y ∈ Us adj q x, wt adj q z * wt adj q x * f z w x y) =
      ∑ x, ∑ y ∈ Us adj q x, ∑ z, ∑ w ∈ Us adj q z, wt adj q z * wt adj q x * f z w x y by
    calc _ = ∑ z, ∑ x, ∑ w ∈ Us adj q z, ∑ y ∈ Us adj q x,
            wt adj q z * wt adj q x * f z w x y := sum_congr rfl (fun z _ => sum_comm)
      _ = ∑ x, ∑ z, ∑ w ∈ Us adj q z, ∑ y ∈ Us adj q x,
            wt adj q z * wt adj q x * f z w x y := sum_comm
      _ = ∑ x, ∑ z, ∑ y ∈ Us adj q x, ∑ w ∈ Us adj q z,
            wt adj q z * wt adj q x * f z w x y :=
          sum_congr rfl (fun x _ => sum_congr rfl (fun z _ => sum_comm))
      _ = _ := sum_congr rfl (fun x _ => sum_comm)]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  rw [mul_sum]
  refine sum_congr rfl (fun z _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun w _ => ?_)
  ring

lemma Q_mono {q : ℕ} {f g : V → V → V → V → ℝ}
    (h : ∀ z w x y, w ∈ Us adj q z → y ∈ Us adj q x → f z w x y ≤ g z w x y) :
    Qs adj q f ≤ Qs adj q g := by
  unfold Qs
  refine sum_le_sum (fun z _ => sum_le_sum (fun w hw => sum_le_sum (fun x _ =>
    sum_le_sum (fun y hy => ?_))))
  exact mul_le_mul_of_nonneg_left (h z w x y hw hy) (mul_nonneg (wt_nonneg' z) (wt_nonneg' x))

/-! ### The final inequality -/

lemma B_final (q N P X Z W : ℝ) (hq : 34 ≤ q) (hN1 : q ^ 2 + q + 1 ≤ N)
    (hN2 : N ≤ q ^ 2 + 2 * q - 1) (hP0 : 0 ≤ P) (hP : P ≤ (q + 1) / 3 * N)
    (hZ1 : (q * N) ^ 2 ≤ N * Z) (hW : W + Z ≤ N ^ 2 + q * P) (hW0 : 0 ≤ W) (hX : X ^ 2 ≤ P * Z)
    (hmain : N * N ≤ N * (5 * q + 4) + N * (3 * q + 3) + W + 3 * (P + X)) : False := by
  have hN0 : 0 < N := by nlinarith
  have hZ1' : q ^ 2 * N ≤ Z := by
    have : N * (q ^ 2 * N) ≤ N * Z := by nlinarith
    exact le_of_mul_le_mul_left this hN0
  have hZ2 : Z ≤ N ^ 2 + q * P := by linarith
  have h1 : N * (2 * q ^ 2 - 28 * q - 24) ≤ 9 * X := by
    nlinarith [mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ q + 3)]
  have h2 : 0 ≤ N * (2 * q ^ 2 - 28 * q - 24) := mul_nonneg hN0.le (by nlinarith)
  have h3 := pow_le_pow_left₀ h2 h1 2
  have h4 : X ^ 2 ≤ (q + 1) / 3 * N * (N ^ 2 + q * ((q + 1) / 3 * N)) := by
    calc X ^ 2 ≤ P * Z := hX
      _ ≤ (q + 1) / 3 * N * (N ^ 2 + q * ((q + 1) / 3 * N)) := by
        apply mul_le_mul hP _ (by nlinarith) (mul_nonneg (by linarith) hN0.le)
        nlinarith [mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ q)]
  have h5 : (2 * q ^ 2 - 28 * q - 24) ^ 2 ≤ 27 * (q + 1) * N + 9 * q * (q + 1) ^ 2 := by
    by_contra hc
    push Not at hc
    have h6 : N ^ 2 * (27 * (q + 1) * N + 9 * q * (q + 1) ^ 2) <
        N ^ 2 * (2 * q ^ 2 - 28 * q - 24) ^ 2 := mul_lt_mul_of_pos_left hc (by positivity)
    nlinarith
  have hk : 0 ≤ q - 34 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hN2 (by linarith : (0 : ℝ) ≤ 27 * (q + 1)),
    pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4]

namespace HB

variable {N L q : ℕ} (B : HB adj N L q)
include B

lemma card_us_pos (z : V) : (0 : ℝ) < (Us adj q z).card := by
  have := B.us_ge z
  exact_mod_cast (show 0 < (Us adj q z).card by omega)

lemma wt_le (z : V) : wt adj q z ≤ 1 / 3 := by
  unfold wt
  have : (3 : ℝ) ≤ (Us adj q z).card := by exact_mod_cast B.us_ge z
  exact one_div_le_one_div_of_le (by norm_num) this

lemma wt_sum (z : V) : ∑ _w ∈ Us adj q z, wt adj q z = 1 := by
  rw [sum_const, nsmul_eq_mul, wt]
  have := B.card_us_pos z
  field_simp

lemma sumD (g : V → ℝ) : ∑ z, ∑ w ∈ Us adj q z, wt adj q z * g z = ∑ z, g z := by
  refine sum_congr rfl (fun z _ => ?_)
  rw [← sum_mul, B.wt_sum, one_mul]

lemma swapU (F : V → V → ℝ) : ∑ z, ∑ w ∈ Us adj q z, F z w = ∑ w, ∑ z ∈ Us adj q w, F z w :=
  sum_comm' (fun z w => by
    simp only [mem_univ, true_and, and_true]
    exact mem_Us_symm B.G.c4)

lemma sumR (g : V → ℝ) : ∑ z, ∑ w ∈ Us adj q z, wt adj q z * g w = ∑ w, rho adj q w * g w := by
  rw [B.swapU]
  refine sum_congr rfl (fun w _ => ?_)
  rw [rho, sum_mul]

lemma sum_one : ∑ _x : V, (1 : ℝ) = N := by
  simp [B.G.card]

lemma rho_sum : ∑ u, rho adj q u = N := by
  have h1 := B.sumR (fun _ => (1 : ℝ))
  have h2 := B.sumD (fun _ => (1 : ℝ))
  simp only [mul_one] at h1 h2
  rw [← h1, h2, B.sum_one]

lemma rho_nonneg (u : V) : 0 ≤ rho adj q u := sum_nonneg (fun z _ => wt_nonneg' z)

lemma rho_le (u : V) : rho adj q u ≤ (q + 1) / 3 := by
  calc rho adj q u ≤ ∑ _z ∈ Us adj q u, (1 / 3 : ℝ) := sum_le_sum (fun z _ => B.wt_le z)
    _ = (Us adj q u).card / 3 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (q + 1) / 3 := by
        have : ((Us adj q u).card : ℝ) ≤ q + 1 := by exact_mod_cast B.us_le u
        linarith

lemma Nb_card {s t : V} (h : adj s t) : (Nb adj s t).card ≤ q + 2 := by
  have h1 := card_biUnion_le (s := Mof adj s t) (t := cl adj)
  have h2 := sum_le_card_nsmul (Mof adj s t) (fun b => (cl adj b).card) (q + 2)
    (fun b _ => by rw [card_cl B.G.c4]; have := B.deg_le b; omega)
  have h3 := B.G.c4.Mof_card_le h
  rw [smul_eq_mul] at h2
  unfold Nb
  nlinarith

/-- **The six events.**  For two usable edges `zw`, `xy` one of the events happens. -/
lemma core {z w x y : V} (hzw : w ∈ Us adj q z) (hxy : y ∈ Us adj q x) :
    x ∈ (cl adj z ∪ far adj z) ∪ (cl adj w ∪ far adj w) ∪ Nb adj z w ∨
    z ∈ (cl adj y ∪ far adj y) ∪ Nb adj x y ∨ y ∈ far adj w ∨ y ∈ cl adj w ∨
    y ∈ Nb adj z w ∨ w ∈ Nb adj x y := by
  have H := B.G.c4
  have hL := B.hL
  by_contra hc
  simp only [mem_union, not_or] at hc
  obtain ⟨⟨⟨⟨hxz, hxfz⟩, hxw, hxfw⟩, hxN⟩, ⟨⟨hzy, hzfy⟩, hzN⟩, hyfw, hyw, hyN, hwN⟩ := hc
  rw [mem_Us] at hzw hxy
  have inNb : ∀ s t b u, adj s b → adj t b → adj b u → u ∈ Nb adj s t := fun s t b u h1 h2 h3 =>
    mem_biUnion.mpr ⟨b, mem_Mof.mpr ⟨h2, h1⟩, mem_cl.mpr (Or.inr h3)⟩
  obtain ⟨a, hza, hax⟩ := comm_nb hxz hxfz
  obtain ⟨b, hwb, hbx⟩ := comm_nb hxw hxfw
  obtain ⟨c, hyc, hcz⟩ := comm_nb hzy hzfy
  obtain ⟨d, hwd, hdy⟩ := comm_nb hyw hyfw
  have hab : a ≠ b := fun h => hxN (inNb z w a x hza (by rw [h]; exact hwb) hax)
  have hcd : c ≠ d := fun h =>
    hyN (inNb z w c y (H.symm _ _ hcz) (by rw [h]; exact hwd) (H.symm _ _ hyc))
  have hac : a ≠ c := fun h =>
    hzN (inNb x y a z (H.symm _ _ hax) (by rw [h]; exact hyc) (H.symm _ _ hza))
  have had : a ≠ d := fun h =>
    hzN (inNb x y a z (H.symm _ _ hax) (by rw [h]; exact H.symm _ _ hdy) (H.symm _ _ hza))
  have hbc : b ≠ c := fun h =>
    hwN (inNb x y b w (H.symm _ _ hbx) (by rw [h]; exact hyc) (H.symm _ _ hwb))
  have hbd : b ≠ d := fun h =>
    hwN (inNb x y b w (H.symm _ _ hbx) (by rw [h]; exact H.symm _ _ hdy) (H.symm _ _ hwb))
  have h4 : ({a, b, c, d} : Finset V) ⊆ (cl adj z ∪ cl adj w) ∩ (cl adj x ∪ cl adj y) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    simp only [mem_inter, mem_union, mem_cl]
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (Or.inr hza), Or.inl (Or.inr (H.symm _ _ hax))⟩
    · exact ⟨Or.inr (Or.inr hwb), Or.inl (Or.inr (H.symm _ _ hbx))⟩
    · exact ⟨Or.inl (Or.inr (H.symm _ _ hcz)), Or.inr (Or.inr hyc)⟩
    · exact ⟨Or.inr (Or.inr hwd), Or.inr (Or.inr (H.symm _ _ hdy))⟩
  have h5 := card_le_card h4
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at h5
  have h6 := card_union_add_card_inter (cl adj z ∪ cl adj w) (cl adj x ∪ cl adj y)
  have h8 := B.G.cov4 (a := z) (b := w) (c := x) (d := y) (H.ne_of_adj hzw.1)
    (fun h => hxz (mem_cl.mpr (Or.inl h.symm))) (fun h => hzy (mem_cl.mpr (Or.inl h)))
    (fun h => hxw (mem_cl.mpr (Or.inl h.symm))) (fun h => hyw (mem_cl.mpr (Or.inl h.symm)))
    (H.ne_of_adj hxy.1)
  rw [← union_assoc] at h8
  omega

/-- the weight of the pairs whose second edge starts in a given set of size at most `m` -/
lemma bound_left (X : V → V → Finset V) (m : ℝ) (hX : ∀ z w, w ∈ Us adj q z → ((X z w).card : ℝ) ≤ m) :
    ∑ z, ∑ w ∈ Us adj q z, wt adj q z * (∑ x, ∑ y ∈ Us adj q x, wt adj q x *
      (if x ∈ X z w then 1 else 0)) ≤ N * m := by
  calc _ = ∑ z, ∑ w ∈ Us adj q z, wt adj q z * ((X z w).card : ℝ) := by
          refine sum_congr rfl (fun z _ => sum_congr rfl (fun w _ => ?_))
          rw [B.sumD (fun x => if x ∈ X z w then (1 : ℝ) else 0), sum_ind]
    _ ≤ ∑ z, ∑ w ∈ Us adj q z, wt adj q z * m :=
          sum_le_sum (fun z _ => sum_le_sum (fun w hw =>
            mul_le_mul_of_nonneg_left (hX z w hw) (wt_nonneg' z)))
    _ = N * m := by rw [B.sumD (fun _ => m), sum_const, card_univ, B.G.card, nsmul_eq_mul]

lemma inner_right (w : V) (Y : Finset V) :
    ∑ x, ∑ y ∈ Us adj q x, wt adj q x * (if y ∈ Y then (1 : ℝ) else 0) = ∑ y ∈ Y, rho adj q y := by
  rw [B.sumR (fun y => if y ∈ Y then (1 : ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem_eq]

lemma nb_bound : ∑ z, ∑ w ∈ Us adj q z, wt adj q z * ∑ y ∈ Nb adj z w, rho adj q y ≤
    ∑ w, rho adj q w * ∑ y ∈ cl adj w, rho adj q y := by
  have H := B.G.c4
  have step1 : ∀ z w, adj z w →
      ∑ y ∈ Nb adj z w, rho adj q y = ∑ b ∈ Mof adj z w, ∑ y ∈ cl adj b, rho adj q y := by
    intro z w hzw
    unfold Nb
    apply sum_biUnion
    intro b hb b' hb' hne
    exact absurd (card_le_one.mp (H.Mof_card_le hzw) b (mem_coe.mp hb) b' (mem_coe.mp hb')) hne
  have step2 : ∀ z, ∑ w ∈ Us adj q z, ∑ b ∈ Mof adj z w, ∑ y ∈ cl adj b, rho adj q y ≤
      ∑ b ∈ Us adj q z, ∑ y ∈ cl adj b, rho adj q y := by
    intro z
    rw [← sum_biUnion]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro b hb
        obtain ⟨w, hw, hbw⟩ := mem_biUnion.mp hb
        exact B.tri_us (mem_Us.mp hw).1 hbw
      · intro b _ _
        exact sum_nonneg (fun y _ => B.rho_nonneg y)
    · intro w hw w' hw' hne
      show Disjoint (Mof adj z w) (Mof adj z w')
      rw [Finset.disjoint_left]
      intro b hb hb'
      rw [mem_Mof] at hb hb'
      exact hne (H.common_uniq (H.ne_of_adj hb.2) (mem_Us.mp (mem_coe.mp hw)).1
        (H.symm _ _ hb.1) (mem_Us.mp (mem_coe.mp hw')).1 (H.symm _ _ hb'.1))
  calc _ = ∑ z, wt adj q z * ∑ w ∈ Us adj q z, ∑ b ∈ Mof adj z w, ∑ y ∈ cl adj b, rho adj q y := by
          refine sum_congr rfl (fun z _ => ?_)
          rw [mul_sum]
          refine sum_congr rfl (fun w hw => ?_)
          rw [step1 z w (mem_Us.mp hw).1]
    _ ≤ ∑ z, wt adj q z * ∑ b ∈ Us adj q z, ∑ y ∈ cl adj b, rho adj q y :=
          sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (step2 z) (wt_nonneg' z))
    _ = _ := by
          rw [← B.sumR]
          refine sum_congr rfl (fun z _ => ?_)
          rw [mul_sum]

lemma swapN (F : V → V → ℝ) : ∑ u, ∑ y ∈ nb adj u, F u y = ∑ y, ∑ u ∈ nb adj y, F u y :=
  sum_comm' (fun u y => by
    simp only [mem_univ, true_and, and_true, mem_nb]
    exact ⟨B.G.c4.symm _ _, B.G.c4.symm _ _⟩)

/-- the codegree bound behind events 3 and 4 -/
lemma W_bound (y : V) : ∑ u ∈ nb adj y, ∑ y' ∈ nb adj u, rho adj q y' +
    ∑ y' ∈ far adj y, rho adj q y' ≤ N + q * rho adj q y := by
  have H := B.G.c4
  have e1 : ∀ u ∈ nb adj y, ∑ y' ∈ nb adj u, rho adj q y' =
      rho adj q y + ∑ y' ∈ (nb adj u).erase y, rho adj q y' := fun u hu =>
    (add_sum_erase _ _ (mem_nb.mpr (H.symm _ _ (mem_nb.mp hu)))).symm
  rw [sum_congr rfl e1, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hdisj : ((nb adj y : Finset V) : Set V).PairwiseDisjoint (fun u => (nb adj u).erase y) := by
    intro u hu u' hu' hne
    show Disjoint ((nb adj u).erase y) ((nb adj u').erase y)
    rw [Finset.disjoint_left]
    intro t ht ht'
    rw [mem_erase, mem_nb] at ht ht'
    rw [mem_coe, mem_nb] at hu hu'
    exact hne (H.common_uniq (Ne.symm ht.1) hu (H.symm _ _ ht.2) hu' (H.symm _ _ ht'.2))
  rw [← sum_biUnion hdisj]
  have hsub : (nb adj y).biUnion (fun u => (nb adj u).erase y) ⊆ (insert y (far adj y))ᶜ := by
    intro t ht
    obtain ⟨u, hu, ht'⟩ := mem_biUnion.mp ht
    rw [mem_erase, mem_nb] at ht'
    rw [mem_nb] at hu
    rw [mem_compl, mem_insert, mem_far]
    rintro (h | ⟨-, -, h⟩)
    · exact ht'.1 h
    · exact h u hu ht'.2
  have hs1 := sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => B.rho_nonneg t)
  have hs2 := sum_compl_add_sum (insert y (far adj y)) (rho adj q)
  rw [sum_insert (fun h => (mem_far.mp h).1 rfl), B.rho_sum] at hs2
  have hd : ((nb adj y).card : ℝ) ≤ q + 1 := by exact_mod_cast B.deg_le y
  have hr := B.rho_nonneg y
  nlinarith [mul_le_mul_of_nonneg_right hd hr]

set_option maxHeartbeats 4000000 in
/-- **Step 6.**  There is no such graph. -/
theorem false : False := by
  have hq := B.hq
  have hN1 := B.hN1
  have hN2 := B.hN2
  have H := B.G.c4
  have h0 : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 1 else 0 := fun p _ => by
    split_ifs <;> norm_num
  -- every pair of usable edges is in one of the events
  have hQ1 : Qs adj q (fun _ _ _ _ => (1 : ℝ)) = N * N := by
    have e1 : ∑ x, ∑ y ∈ Us adj q x, wt adj q x * (1 : ℝ) = N := by
      rw [B.sumD (fun _ => (1 : ℝ)), B.sum_one]
    rw [Q_left, e1, B.sumD (fun _ => (N : ℝ)), sum_const, card_univ, B.G.card, nsmul_eq_mul]
  have hmono := Q_mono (adj := adj) (q := q) (f := fun _ _ _ _ => (1 : ℝ))
    (g := fun z w x y =>
      (if x ∈ (cl adj z ∪ far adj z) ∪ (cl adj w ∪ far adj w) ∪ Nb adj z w then 1 else 0) +
      (if z ∈ (cl adj y ∪ far adj y) ∪ Nb adj x y then 1 else 0) +
      (if y ∈ far adj w then 1 else 0) + (if y ∈ cl adj w then 1 else 0) +
      (if y ∈ Nb adj z w then 1 else 0) + (if w ∈ Nb adj x y then 1 else 0)) (by
    intro z w x y hzw hxy
    have g1 := h0 (x ∈ (cl adj z ∪ far adj z) ∪ (cl adj w ∪ far adj w) ∪ Nb adj z w)
    have g2 := h0 (z ∈ (cl adj y ∪ far adj y) ∪ Nb adj x y)
    have g3 := h0 (y ∈ far adj w)
    have g4 := h0 (y ∈ cl adj w)
    have g5 := h0 (y ∈ Nb adj z w)
    have g6 := h0 (w ∈ Nb adj x y)
    rcases B.core hzw hxy with h | h | h | h | h | h <;> simp only [h, ↓reduceIte] at g1 g2 g3 g4 g5 g6 ⊢ <;>
      linarith)
  have hsplit : Qs adj q (fun z w x y =>
      (if x ∈ (cl adj z ∪ far adj z) ∪ (cl adj w ∪ far adj w) ∪ Nb adj z w then 1 else 0) +
      (if z ∈ (cl adj y ∪ far adj y) ∪ Nb adj x y then 1 else 0) +
      (if y ∈ far adj w then 1 else 0) + (if y ∈ cl adj w then 1 else 0) +
      (if y ∈ Nb adj z w then 1 else 0) + (if w ∈ Nb adj x y then 1 else 0)) =
      Qs adj q (fun z w x _ =>
        if x ∈ (cl adj z ∪ far adj z) ∪ (cl adj w ∪ far adj w) ∪ Nb adj z w then 1 else 0) +
      Qs adj q (fun z _ x y => if z ∈ (cl adj y ∪ far adj y) ∪ Nb adj x y then 1 else 0) +
      Qs adj q (fun _ w _ y => if y ∈ far adj w then 1 else 0) +
      Qs adj q (fun _ w _ y => if y ∈ cl adj w then 1 else 0) +
      Qs adj q (fun z w _ y => if y ∈ Nb adj z w then 1 else 0) +
      Qs adj q (fun _ w x y => if w ∈ Nb adj x y then 1 else 0) := by
    unfold Qs
    simp only [mul_add, sum_add_distrib]
  -- event 1
  have t1 : Qs adj q (fun z w x _ =>
      if x ∈ (cl adj z ∪ far adj z) ∪ (cl adj w ∪ far adj w) ∪ Nb adj z w then 1 else 0) ≤
      N * (5 * q + 4) := by
    rw [Q_left]
    refine B.bound_left _ _ (fun z w hw => ?_)
    have c1 := card_union_le ((cl adj z ∪ far adj z) ∪ (cl adj w ∪ far adj w)) (Nb adj z w)
    have c2 := card_union_le (cl adj z ∪ far adj z) (cl adj w ∪ far adj w)
    have c3 := B.K_le z
    have c4 := B.K_le w
    have c5 := B.Nb_card (mem_Us.mp hw).1
    exact_mod_cast (show _ ≤ 5 * q + 4 by omega)
  -- event 2
  have t2 : Qs adj q (fun z _ x y => if z ∈ (cl adj y ∪ far adj y) ∪ Nb adj x y then 1 else 0) ≤
      N * (3 * q + 3) := by
    rw [Q_right]
    refine B.bound_left (fun x y => (cl adj y ∪ far adj y) ∪ Nb adj x y) _ (fun x y hy => ?_)
    have c1 := card_union_le (cl adj y ∪ far adj y) (Nb adj x y)
    have c3 := B.K_le y
    have c5 := B.Nb_card (mem_Us.mp hy).1
    exact_mod_cast (show _ ≤ 3 * q + 3 by omega)
  -- events 3 and 4
  have t3 : Qs adj q (fun _ w _ y => if y ∈ far adj w then 1 else 0) =
      ∑ w, rho adj q w * ∑ y ∈ far adj w, rho adj q y := by
    rw [Q_left]
    simp only [fun w => B.inner_right w (far adj w)]
    exact B.sumR (fun w => ∑ y ∈ far adj w, rho adj q y)
  have t4 : Qs adj q (fun _ w _ y => if y ∈ cl adj w then 1 else 0) =
      ∑ w, rho adj q w * ∑ y ∈ cl adj w, rho adj q y := by
    rw [Q_left]
    simp only [fun w => B.inner_right w (cl adj w)]
    exact B.sumR (fun w => ∑ y ∈ cl adj w, rho adj q y)
  have t5 : Qs adj q (fun z w _ y => if y ∈ Nb adj z w then 1 else 0) ≤
      ∑ w, rho adj q w * ∑ y ∈ cl adj w, rho adj q y := by
    rw [Q_left]
    simp only [fun z w => B.inner_right w (Nb adj z w)]
    exact B.nb_bound
  have t6 : Qs adj q (fun _ w x y => if w ∈ Nb adj x y then 1 else 0) ≤
      ∑ w, rho adj q w * ∑ y ∈ cl adj w, rho adj q y := by
    rw [Q_right]
    simp only [fun x y => B.inner_right y (Nb adj x y)]
    exact B.nb_bound
  -- the spectral part
  have hcl : ∑ w, rho adj q w * ∑ y ∈ cl adj w, rho adj q y =
      ∑ u, rho adj q u ^ 2 + ∑ u, rho adj q u * ∑ y ∈ nb adj u, rho adj q y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun u _ => ?_)
    rw [cl, sum_insert (fun h => H.irr u (mem_nb.mp h))]
    ring
  have hZ : ∑ u, (∑ y ∈ nb adj u, rho adj q y) ^ 2 =
      ∑ y, rho adj q y * ∑ u ∈ nb adj y, ∑ y' ∈ nb adj u, rho adj q y' := by
    calc _ = ∑ u, ∑ y ∈ nb adj u, rho adj q y * ∑ y' ∈ nb adj u, rho adj q y' := by
          refine sum_congr rfl (fun u _ => ?_)
          rw [sq, sum_mul]
      _ = ∑ y, ∑ u ∈ nb adj y, rho adj q y * ∑ y' ∈ nb adj u, rho adj q y' := B.swapN _
      _ = _ := by
          refine sum_congr rfl (fun y _ => ?_)
          rw [mul_sum]
  have hW : ∑ w, rho adj q w * ∑ y ∈ far adj w, rho adj q y +
      ∑ u, (∑ y ∈ nb adj u, rho adj q y) ^ 2 ≤ (N : ℝ) ^ 2 + q * ∑ u, rho adj q u ^ 2 := by
    rw [hZ, ← sum_add_distrib]
    calc _ ≤ ∑ y, rho adj q y * (N + q * rho adj q y) := by
          refine sum_le_sum (fun y _ => ?_)
          rw [← mul_add, add_comm (∑ y' ∈ far adj y, rho adj q y')]
          exact mul_le_mul_of_nonneg_left (B.W_bound y) (B.rho_nonneg y)
      _ = _ := by
          rw [sq, ← B.rho_sum, sum_mul, mul_sum]
          rw [← sum_add_distrib]
          refine sum_congr rfl (fun y _ => ?_)
          ring
  have hW0 : 0 ≤ ∑ w, rho adj q w * ∑ y ∈ far adj w, rho adj q y :=
    sum_nonneg (fun w _ => mul_nonneg (B.rho_nonneg w) (sum_nonneg (fun y _ => B.rho_nonneg y)))
  have hX := sum_mul_sq_le_sq_mul_sq univ (fun u => rho adj q u)
    (fun u => ∑ y ∈ nb adj u, rho adj q y)
  have hA : (q : ℝ) * N ≤ ∑ u, ∑ y ∈ nb adj u, rho adj q y := by
    rw [B.swapN (fun _ y => rho adj q y)]
    simp only [sum_const, nsmul_eq_mul]
    rw [← B.rho_sum, mul_sum]
    refine sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right ?_ (B.rho_nonneg y))
    rcases B.deg y with h | h <;> rw [h] <;> push_cast <;> linarith
  have hZ1 : ((q : ℝ) * N) ^ 2 ≤ N * ∑ u, (∑ y ∈ nb adj u, rho adj q y) ^ 2 := by
    have h1 := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ))
      (fun u => ∑ y ∈ nb adj u, rho adj q y)
    simp only [one_mul, one_pow, B.sum_one] at h1
    have h2 : (0 : ℝ) ≤ q * N := by positivity
    exact (pow_le_pow_left₀ h2 hA 2).trans h1
  have hP0 : 0 ≤ ∑ u, rho adj q u ^ 2 := sum_nonneg (fun u _ => sq_nonneg _)
  have hP : ∑ u, rho adj q u ^ 2 ≤ (q + 1) / 3 * N := by
    rw [← B.rho_sum, mul_sum]
    refine sum_le_sum (fun u _ => ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (B.rho_le u) (B.rho_nonneg u)
  have hN1' : (q : ℝ) ^ 2 + q + 1 ≤ N := by exact_mod_cast hN1
  have hN2' : (N : ℝ) ≤ q ^ 2 + 2 * q - 1 := by
    have : (N : ℝ) + 1 ≤ q ^ 2 + 2 * q := by exact_mod_cast hN2
    linarith
  have hq' : (34 : ℝ) ≤ q := by exact_mod_cast hq
  refine B_final q N _ _ _ _ hq' hN1' hN2' hP0 hP hZ1 hW hW0 hX ?_
  rw [← hcl]
  have := hQ1 ▸ hmono
  rw [hsplit, t3, t4] at this
  linarith

end HB

end K4F
