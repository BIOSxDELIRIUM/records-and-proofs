import OddResults

/-! Integer estimates for the endpoint with eleven vertices. -/
open Finset LocalCount K4 Km SimpleGraph
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g] {s n d e : ℕ}

omit [Fintype V] in
lemma pair_total (D : Finset V) (a : V → ℕ) (k : ℕ) (c : 2 ≤ D.card)
    (h : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 2*k ≤ a x + a y + 1) :
    D.card*k ≤ (∑ x ∈ D, a x) + 1 := by
  by_cases small : ∃ x ∈ D, a x < k
  · obtain ⟨x,hx,hk⟩ := small
    have b : 1 ≤ (D.erase x).card := by rw [card_erase_of_mem hx];omega
    obtain ⟨y,hy⟩ := card_pos.mp b
    have p := h x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    have high : ∀ z ∈ (D.erase x).erase y, k ≤ a z := by
      intro z hz
      obtain ⟨ne,m⟩ := mem_erase.mp (mem_erase.mp hz).2
      have := h x hx z m ne.symm
      omega
    have z := card_nsmul_le_sum _ (fun x => a x) _ high
    rw [smul_eq_mul, card_erase_of_mem hy,card_erase_of_mem hx] at z
    have w : D.card-1-1+2 = D.card := by omega
    have u : (D.card-1-1)*k + 2*k = D.card*k := by rw [←add_mul,w]
    rw [←add_sum_erase D a hx,←add_sum_erase (D.erase x) a hy]
    omega
  · push Not at small
    have := card_nsmul_le_sum _ (fun x => a x) _ small
    rw [smul_eq_mul] at this
    omega

omit [Fintype V] [DecidableEq V] in
lemma line (D : Finset V) (a : V → ℕ) (k : ℕ) :
    2*k*(∑ x ∈ D, a x) ≤ (∑ x ∈ D, fare (a x)) + k*(k+1)*D.card := by
  have c : k*(k+1)*D.card = ∑ _x ∈ D, k*(k+1) := by simp [Nat.mul_comm]
  rw [mul_sum,c,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have e : fare (a x) + a x = a x*a x := by
    unfold fare
    rcases Nat.eq_zero_or_pos (a x) with h|h
    · simp [h]
    · calc
        _ = a x*(a x-1+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel h]
  rcases le_or_gt (a x) k with b|b
  · nlinarith only [e,b]
  · have h : k+1 ≤ a x := b
    nlinarith only [e,h]

lemma splitCost (H : C4Free g) (U T Y : Finset V) (dis : Disjoint U T) :
    (∑ v ∈ T, fare (degIn g Y v)) + (∑ v ∈ U, fare (degIn g Y v)) ≤ fare Y.card := by
  rw [←sum_union dis.symm]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
    (moment H Y)

lemma sparseness {l t r : ℕ} (lo : 443 ≤ r) (h₁ : l ≤ 2770)
    (h₂ : t ≤ 473) (h₃ : r ≤ l)
    (test : ∀ i j : ℕ, 2*i*(48*r-1) + 2*j*(7*r+433) ≤
      fare r + i*(i+1)*(l-r) + j*(j+1)*t) : False := by
  have f : fare r+r = r*r := by
    calc
      _ = r*(r-1+1) := by unfold fare;ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rcases le_or_gt r 600 with a|a
  · have v := test 9 7
    have c : r*r + 443*600 ≤ (443+600)*r := by nlinarith only [lo,a]
    omega
  rcases le_or_gt r 1200 with b|b
  · have v := test 15 12
    have c : r*r + 600*1200 ≤ (600+1200)*r := by
      nlinarith only [le_of_lt a,b]
    omega
  have v := test 40 25
  have c : r*r + 1200*2770 ≤ (1200+2770)*r := by
    nlinarith only [le_of_lt b,h₃.trans h₁]
  omega

lemma low_independent (H : C4Free g) (A : Wide g (9+2) n)
    (S : Finset V) (cs : S.card=9) (large : n+96 ≤ (cov g S)ᶜ.card)
    {x y : V} (hx : x ∈ (cov g S)ᶜ) (hy : y ∈ (cov g S)ᶜ)
    (ax : degIn g (cov g S)ᶜ x ≤ 48) (ay : degIn g (cov g S)ᶜ y ≤ 48) : ¬g x y := by
  intro h
  let U := (cov g S)ᶜ
  have nx : x ∉ S := fun e => mem_compl.mp hx (subset_cov _ e)
  have ny : y ∉ S := fun e => mem_compl.mp hy (subset_cov _ e)
  have ct : (insert x (insert y S)).card=9+2 := by
    rw [card_insert_of_notMem (by simp [H.ne_of_adj h,nx] : x ∉ insert y S),card_insert_of_notMem ny,cs]
  have big := A _ ct
  have sub : cov g (insert x (insert y S)) ⊆ cov g S ∪ (nb g x ∩ U) ∪ (nb g y ∩ U) := by
    rw [cov_insert,cov_insert]
    intro z hz
    by_cases t : z ∈ cov g S
    · exact mem_union_left _ (mem_union_left _ t)
    have hu : z ∈ U := mem_compl.mpr t
    rcases mem_union.mp hz with b|b
    · rcases mem_cl.mp b with rfl|b
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_nb.mpr (H.symm _ _ h),hu⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_nb.mpr b,hu⟩))
    rcases mem_cl.mp ((mem_union.mp b).resolve_right t) with rfl|b
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_nb.mpr h,hu⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨mem_nb.mpr b,hu⟩)
  have c := card_le_card sub
  have a := card_union_le (cov g S ∪ (nb g x ∩ U)) (nb g y ∩ U)
  have b := card_union_le (cov g S) (nb g x ∩ U)
  have e := card_compl_add_card (cov g S)
  unfold degIn at ax ay
  unfold U at *
  omega

end OddStep
