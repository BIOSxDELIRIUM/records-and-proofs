import OddStar

open Finset LocalCount K4 Km SimpleGraph
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g] {s n d e : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma bulk (D : Finset V) (a : V → ℕ) (k : ℕ)
    (h : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 2*k ≤ a x + a y + 1) :
    D.card ≤ (D.filter (fun x => k ≤ a x)).card + 1 := by
  have b : (D.filter (fun x => ¬k ≤ a x)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    rw [mem_filter] at hx hy
    by_contra n
    have := h x hx.1 y hy.1 n
    omega
  have c := card_filter_add_card_filter_not (s:=D) (fun x => k ≤ a x)
  omega

omit [Fintype V] [DecidableEq V] in
lemma fee (D : Finset V) (u : V → ℕ) (k : ℕ) :
    (D.filter (fun v => k ≤ u v)).card * fare k ≤ ∑ v ∈ D, fare (u v) := by
  let F := D.filter (fun v => k ≤ u v)
  have p := card_nsmul_le_sum F (fun v => fare (u v)) (fare k)
    (fun v hv => fare_le (mem_filter.mp hv).2)
  rw [smul_eq_mul] at p
  exact p.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

lemma window (H : C4Free g) (A : Wide g (s+2) n) (hi : Fintype.card V ≤ 3251)
    (S : Finset V) (cs : S.card=s) : (cov g S)ᶜ.card ≤ n+115 := by
  let U := (cov g S)ᶜ
  by_contra! bad
  change n+115 < U.card at bad
  have h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      2*58 ≤ degIn g U x + degIn g U y + 1 := by
    intro x hx y hy ne
    have z := add_pair H A S cs
      (show x ∉ S from fun h => mem_compl.mp hx (subset_cov _ h))
      (show y ∉ S from fun h => mem_compl.mp hy (subset_cov _ h)) ne
    dsimp only at z
    rw [ite_eq_left hx,ite_eq_left hy] at z
    unfold U at *
    omega
  have b := bulk U (degIn g U) 58 h
  have f := fee U (degIn g U) 58
  have upper : ∑ v ∈ U, fare (degIn g U v) ≤ fare U.card :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
      (moment H U)
  have top : U.card ≤ 3251 := (card_le_univ _).trans hi
  have z : fare U.card ≤ 3251*(U.card-1) := Nat.mul_le_mul_right _ top
  rw [show fare 58 = 3306 from rfl] at f
  omega

lemma pointGain (H : C4Free g) (A : Wide g (s+2) n) (par : Range s n d e)
    (S : Finset V) (cs : S.card=s) (large : n+2*d ≤ (cov g S)ᶜ.card)
    {x : V} (hx : x ∈ (cov g S)ᶜ) (h : d ≤ degIn g (cov g S)ᶜ x)
    (b : degIn g (cov g S \ S) x = s) :
    d+e ≤ degIn g (cov g S)ᶜ x := by
  have r := star H A S cs hx
  dsimp only at r
  rw [degree_split H S hx,b] at r
  exact surcharge par large h r

omit [Fintype V] [DecidableEq V] in
lemma tally (U : Finset V) (a b : V → ℕ)
    (hs : 1 ≤ s) (h : ∀ x ∈ U, b x ≤ s) :
    (∑ x ∈ U, b x) ≤ U.card*(s-1) +
      (U.filter (fun x => d ≤ a x ∧ b x=s)).card +
      (U.filter (fun x => ¬ d ≤ a x)).card := by
  rw [card_filter,card_filter,show U.card*(s-1) = ∑ _x ∈ U, (s-1) by simp,
    ←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun x hx => by
    have := h x hx
    split_ifs <;> omega)

omit [Fintype V] [DecidableEq V] in
lemma higher (U : Finset V) (a b : V → ℕ) (d e Δ : ℕ)
    (he : fare (d+e) = fare d + Δ)
    (h : ∀ x ∈ U, d ≤ a x → b x = s → d+e ≤ a x) :
    (U.filter (fun x => d ≤ a x)).card*fare d +
      (U.filter (fun x => d ≤ a x ∧ b x=s)).card * Δ ≤ ∑ x ∈ U, fare (a x) := by
  rw [card_filter,card_filter,sum_mul,sum_mul,←sum_add_distrib]
  refine sum_le_sum (fun x hx => ?_)
  by_cases z : d ≤ a x
  · by_cases t : b x=s
    · have y := fare_le (h x hx z t)
      rw [he] at y
      simpa [z,t] using y
    · simpa [z,t] using (fare_le z)
  · simp [z]

lemma joint (H : C4Free g) (A : Wide g (s+2) n) (par : Range s n d e)
    (S : Finset V) (cs : S.card=s) (large : n+2*d ≤ (cov g S)ᶜ.card) :
    let U := (cov g S)ᶜ
    let T := cov g S \ S
    let X := (U.filter (fun x => d ≤ degIn g U x ∧ degIn g T x = s)).card
    (T.card-1)*(d+1) ≤ U.card*(s-1)+X+1 ∧
    (T.card-1)*fare (d+1) + (U.card-1)*fare d +
      X*(fare (d+e)-fare d) ≤ fare U.card := by
  intro U T X
  let a := degIn g U
  let b := degIn g T
  have hs : 1 ≤ s := by rcases par with p|p <;> omega
  have ns : ∀ x ∈ U, x ∉ S := fun x hx h => mem_compl.mp hx (subset_cov _ h)
  have u : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 2*d ≤ a x + a y + 1 := by
    intro x hx y hy ne
    have z := add_pair H A S cs (ns x hx) (ns y hy) ne
    dsimp only at z
    rw [ite_eq_left hx,ite_eq_left hy] at z
    unfold a U;omega
  have t : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2*(d+1) ≤ a x + a y + 1 := by
    intro x hx y hy ne
    have z := add_pair H A S cs (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 ne
    dsimp only at z
    rw [ite_eq_right (notMem_compl.mpr (mem_sdiff.mp hx).1),
        ite_eq_right (notMem_compl.mpr (mem_sdiff.mp hy).1)] at z
    unfold a U;omega
  have tu := bulk U a d u
  have tt := bulk T a (d+1) t
  have ut : U.card-1 ≤ (U.filter (fun x => d ≤ a x)).card := by omega
  have tr : T.card-1 ≤ (T.filter (fun x => d+1 ≤ a x)).card := by omega
  have inv : (U.filter (fun x => ¬ d ≤ a x)).card ≤ 1 := by
    have := card_filter_add_card_filter_not (s:=U) (fun x => d ≤ a x)
    omega
  constructor
  · have bound : ∀ x ∈ U, b x ≤ s := fun x hx =>
      (boundary H S (ns x hx)).trans cs.le
    have ca := tally (d:=d) U a b hs bound
    have cb : (T.filter (fun x => d+1 ≤ a x)).card*(d+1) ≤ ∑ x ∈ T, a x := by
      let F := T.filter (fun x => d+1 ≤ a x)
      have p := card_nsmul_le_sum F a (d+1) (fun x hx => (mem_filter.mp hx).2)
      rw [smul_eq_mul] at p
      exact p.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    have z : ∑ x ∈ T, a x = ∑ x ∈ U, b x := turn H T U
    have ct := (Nat.mul_le_mul_right (d+1) tr).trans cb
    change (T.card-1)*(d+1) ≤ U.card*(s-1)+(U.filter (fun x => d ≤ a x ∧ b x=s)).card+1
    omega
  · have c₁ := (Nat.mul_le_mul_right (fare (d+1)) tr).trans (fee T a (d+1))
    have c₂ := higher (s:=s) U a b d e (fare (d+e)-fare d)
      (by have := fare_le (Nat.le_add_right d e);omega)
      (fun x hx ha hb => pointGain H A par S cs large hx ha hb)
    have p := Nat.mul_le_mul_right (fare d) ut
    have dis : Disjoint T U := by
      exact disjoint_left.mpr (fun _ ht hu => mem_compl.mp hu (mem_sdiff.mp ht).1)
    have j : (∑ v ∈ T, fare (a v)) + ∑ v ∈ U, fare (a v) ≤ fare U.card := by
      rw [←sum_union dis]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
        (moment H U)
    change (T.card-1)*fare (d+1) + (U.card-1)*fare d +
      (U.filter (fun x => d ≤ a x ∧ b x=s)).card*(fare (d+e)-fare d) ≤ fare U.card
    omega

end OddStep
