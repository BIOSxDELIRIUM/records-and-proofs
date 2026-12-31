import ElevenTools
open Finset LocalCount K4 Km SimpleGraph
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g] {n : ℕ}

lemma periphery (H : C4Free g) (A : Wide g (9+2) n)
    (S : Finset V) (cs : S.card=9) (hn : n ≤ 2674)
    (large : n+96 ≤ (cov g S)ᶜ.card)
    (u : (cov g S)ᶜ.card ≤ 2770)
    (tl : 471 ≤ (cov g S \ S).card) (tu : (cov g S \ S).card ≤ 473) : False := by
  let U := (cov g S)ᶜ
  let T := cov g S \ S
  let a := degIn g U
  let b := degIn g T
  let R := U.filter (fun x => a x ≤ 48)
  let D := U \ R
  let F := (D.filter (fun x => b x=9)).card
  have split (f : V → ℕ) :
      (∑ x ∈ R, f x) + ∑ x ∈ D, f x = ∑ x ∈ U, f x :=
    by rw [add_comm];exact sum_sdiff (filter_subset _ _)
  have sub : R ⊆ U := filter_subset _ _
  have dis : Disjoint U T :=
    disjoint_left.mpr (fun _ hu ht => mem_compl.mp hu (mem_sdiff.mp ht).1)
  have kap : D.card + R.card = U.card := by
    unfold D
    rw [card_sdiff_of_subset sub]
    exact Nat.sub_add_cancel (card_le_card sub)
  have low : ∀ x ∈ R, a x ≤ 48 := fun x h => (mem_filter.mp h).2
  have high : ∀ x ∈ D, 49 ≤ a x := by
    intro x hx
    obtain ⟨hy,hz⟩ := mem_sdiff.mp hx
    by_contra! small
    exact hz (mem_filter.mpr ⟨hy,by omega⟩)
  have inner : ∀ x ∈ D, b x=9 → 50 ≤ a x :=
    fun x hx e => (saturated H A S cs hn large x (mem_sdiff.mp hx).1
      (le_trans (by decide) (high x hx)) e).1
  obtain ⟨pu,pt⟩ := pair_layers H A S cs 48 large
  have bt : T.card*49 ≤ (∑ x ∈ T, a x)+1 :=
    pair_total T a 49 (le_trans (by decide) tl) pt
  have bt' : T.card*49 ≤ (∑ x ∈ U, b x)+1 := by
    rw [show (∑ x ∈ U, b x) = ∑ x ∈ T, a x from turn H U T];exact bt
  have sumt := line T a 48
  have abs : ∀ x ∈ U, b x ≤ 9 := fun x h =>
    (boundary H S (show x ∉ S from fun k => mem_compl.mp h (subset_cov _ k))).trans cs.le
  have bd : (∑ x ∈ D, b x) ≤ 8*D.card+F :=
    at_nine D b (fun x h => abs x (mem_sdiff.mp h).1)
  have br : (∑ x ∈ R, b x) ≤ 9*R.card := by
    calc
      _ ≤ ∑ _x ∈ R, 9 := sum_le_sum (fun x h => abs x (sub h))
      _ = _ := by simp [mul_comm]
  have sd : 2352*D.card+98*F ≤ ∑ x ∈ D, fare (a x) := charged D a b high inner
  have cost : (∑ v ∈ T, fare (a v)) + (∑ v ∈ U, fare (a v)) ≤ fare U.card :=
    splitCost H U T U dis
  have cost' : (∑ v ∈ T, fare (a v)) + (∑ v ∈ U, fare (a v)) ≤ 2769*U.card := by
    apply cost.trans
    unfold fare
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by change U.card ≤ 2770 at u; omega)
  have s₁ := split b
  have s₂ := split (fun x => fare (a x))
  change 471 ≤ T.card at tl
  change T.card ≤ 473 at tu
  change U.card ≤ 2770 at u
  have r : 2 ≤ R.card := by omega
  have rm : R.card*48 ≤ (∑ x ∈ R, a x)+1 :=
    pair_total R a 48 r (fun x hx y hy => pu x (sub hx) y (sub hy))
  have rt := line R a 47
  have rb : 7*R.card+433 ≤ ∑ x ∈ R, b x := by omega
  have nofull : (∑ x ∈ R, b x) ≤ 8*R.card := by
    have p : ∀ x ∈ R, b x ≤ 8 := by
      intro x hx
      have u' := abs x (sub hx)
      have h₁ : 1 ≤ (R.erase x).card := by rw [card_erase_of_mem hx]; omega
      obtain ⟨y,hy⟩ := card_pos.mp h₁
      obtain ⟨ne,hr⟩ := mem_erase.mp hy
      have q : 2*48 ≤ a x + a y + 1 := pu x (sub hx) y (sub hr) ne.symm
      have z := low y hr
      have l : 47 ≤ a x := by omega
      have w := low x hx
      by_contra! bad
      have e : b x=9 := by omega
      have s : 50 ≤ a x := (saturated H A S cs hn large x (sub hx) l e).1
      omega
    calc
      _ ≤ ∑ _x ∈ R, 8 := sum_le_sum (fun x h => p x h)
      _ = _ := by simp [mul_comm]
  have r' : 443 ≤ R.card := by omega
  have ind : ∀ x ∈ R, ∀ y ∈ R, ¬g x y := fun x hx y hy =>
    low_independent H A S cs large (sub hx) (sub hy) (low x hx) (low y hy)
  exact few_low H sub dis ind r' u tu (by rw [mul_comm];exact rm) rb

lemma far (H : C4Free g) (A : Wide g (9+2) n)
    (S : Finset V) (cs : S.card=9) (hn : n ≤ 2674)
    (lo : 3249 ≤ Fintype.card V) (hi : Fintype.card V ≤ 3251)
    (large : n+97 ≤ (cov g S)ᶜ.card) : False := by
  let U := (cov g S)ᶜ
  let T := cov g S \ S
  let a := degIn g U
  let b := degIn g T
  have dis : Disjoint U T :=
    disjoint_left.mpr (fun _ hu ht => mem_compl.mp hu (mem_sdiff.mp ht).1)
  have count : U.card+T.card+9=Fintype.card V := by
    have t : T.card+S.card=(cov g S).card := by
      unfold T;rw [card_sdiff_of_subset (subset_cov _)]
      exact Nat.sub_add_cancel (card_le_card (subset_cov _))
    rw [←cs,add_assoc,t]
    exact card_compl_add_card _
  have lim : U.card ≤ n+115 := window H A hi S cs
  have cost : (∑ v ∈ T, fare (a v)) + (∑ v ∈ U, fare (a v)) ≤ fare U.card :=
    splitCost H U T U dis
  change n+97 ≤ U.card at large
  by_cases extra : n+100 ≤ U.card
  · obtain ⟨pu,pt⟩ := pair_layers H A S cs 50 extra
    have h₁ := bulk U a 50 pu
    have h₂ := bulk T a 51 pt
    have f₁ := fee U a 50
    have f₂ := fee T a 51
    have cap := cost.trans (show fare U.card ≤ U.card*2788 from
      Nat.mul_le_mul_left _ (show U.card-1 ≤ 2788 by omega))
    rw [show fare 50 = 2450 from rfl] at f₁
    rw [show fare 51 = 2550 from rfl] at f₂
    omega
  obtain ⟨pu,pt⟩ := pair_layers H A S cs 48 (by change n+96 ≤ U.card; omega)
  have h₁ := bulk U a 48 pu
  have h₂ := bulk T a 49 pt
  have f₂ := fee T a 49
  have f₁ := higher (s:=9) U a b 48 6 606 (by decide)
    (fun x hx ha hb => (saturated H A S cs hn (by change n+96 ≤ U.card; omega)
      x hx (le_trans (by decide) ha) hb).2 large)
  have incl : ∀ x ∈ U, b x ≤ 9 := fun x h =>
    (boundary H S (show x ∉ S from fun k => mem_compl.mp h (subset_cov _ k))).trans cs.le
  have bd := tally (d:=48) U a b (by decide : 1 ≤ (9:ℕ)) incl
  have br := card_filter_add_card_filter_not (s:=U) (fun x => 48 ≤ a x)
  have bs : (T.filter (fun x => 49 ≤ a x)).card*49 ≤ ∑ x ∈ T, a x := by
    let R := T.filter (fun x => 49 ≤ a x)
    have b' := card_nsmul_le_sum R (fun v => a v) 49 (fun x hx => (mem_filter.mp hx).2)
    rw [smul_eq_mul] at b'
    exact b'.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have same : ∑ x ∈ T, a x = ∑ x ∈ U, b x := turn H T U
  have cap := cost.trans (show fare U.card ≤ U.card*2772 from
    Nat.mul_le_mul_left _ (show U.card-1 ≤ 2772 by omega))
  rw [show fare 48=2256 from rfl] at f₁
  rw [show fare 49=2352 from rfl] at f₂
  omega

theorem eleven_contract (H : C4Free g) (A : Wide g 11 n) (hn : 2673 ≤ n) (hn' : n ≤ 2674)
    (lo : n+576 ≤ Fintype.card V) (hi : Fintype.card V ≤ 3251) :
    Wide g 9 (n+96) := by
  intro S cs
  by_contra! b
  have hu := card_compl_add_card (cov g S)
  have ht : (cov g S \ S).card + S.card = (cov g S).card := by
    rw [card_sdiff_of_subset (subset_cov _)]
    exact Nat.sub_add_cancel (card_le_card (subset_cov _))
  have l : n+96 ≤ (cov g S)ᶜ.card := by omega
  by_cases near : (cov g S)ᶜ.card=n+96
  · exact periphery H A S cs hn' l (by omega) (by omega) (by omega)
  · exact far H A S cs hn' (by omega) hi (by omega)

end OddStep
