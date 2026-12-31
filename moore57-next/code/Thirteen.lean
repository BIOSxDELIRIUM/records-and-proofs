import ThirteenTools

open Finset LocalCount K4 Km SimpleGraph MooreBand
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g] {n : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma levels (D : Finset V) (a : V → ℕ) :
    47*(D.filter (fun x => 47 ≤ a x)).card + (D.filter (fun x => 48 ≤ a x)).card ≤
      ∑ x ∈ D, a x := by
  rw [card_filter,card_filter,mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun x _ => by split_ifs <;> omega)

omit [Fintype V] [DecidableEq V] in
lemma single (D : Finset V) (a : V → ℕ) (k : ℕ) :
    (D.filter (fun x => k ≤ a x)).card*k ≤ ∑ x ∈ D, a x := by
  let T := D.filter (fun x => k ≤ a x)
  have b := card_nsmul_le_sum T (fun v => a v) k (fun _ hx => (mem_filter.mp hx).2)
  rw [smul_eq_mul] at b
  exact b.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

theorem thirteen_contract (H : C4Free g) (A : Wide g 13 n) (hn : n ≤ 2582)
    (lo : 3250 ≤ Fintype.card V) (hi : Fintype.card V ≤ 3251) :
    Wide g 11 (n+93) := by
  intro S cs
  by_contra! bad
  let U := (cov g S)ᶜ
  let T := cov g S \ S
  let a := degIn g U
  let b := degIn g T
  have ct : T.card+S.card=(cov g S).card := by
    unfold T;rw [card_sdiff_of_subset (subset_cov _)]
    exact Nat.sub_add_cancel (card_le_card (subset_cov _))
  have cu : U.card+(cov g S).card=Fintype.card V := card_compl_add_card _
  have large : n+93 ≤ U.card := by omega
  have lim : U.card ≤ n+115 := window (s:=11) H A hi S cs
  have top : U.card ≤ 2697 := by omega
  have paired : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 2*46 ≤ a x + a y + 1 := by
    intro x hx y hy ne
    have z := add_pair (s:=11) H A S cs
      (show x ∉ S from fun h => mem_compl.mp hx (subset_cov _ h))
      (show y ∉ S from fun h => mem_compl.mp hy (subset_cov _ h)) ne
    dsimp only at z
    rw [ite_eq_left hx,ite_eq_left hy] at z
    unfold a U
    unfold U at large
    omega
  have ub := bulk U a 46 paired
  have lob := card_filter_add_card_filter_not (s:=U) (fun x => 46 ≤ a x)
  have cn : (∑ x ∈ U, b x) ≤ 10*U.card+(U.filter (fun x => ¬46 ≤ a x)).card := by
    rw [show 10*U.card = ∑ _x ∈ U, 10 by simp [mul_comm],card_filter,←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    by_cases p : 46 ≤ a x
    · have e := cap11 H A S cs large top hn hx p
      simp only [p,not_true_eq_false,ite_false,add_zero]
      exact e
    · have e : b x ≤ 11 := (boundary H S
        (show x ∉ S from fun h => mem_compl.mp hx (subset_cov _ h))).trans cs.le
      rw [ite_eq_left p]
      exact e
  have eq : ∑ x ∈ T, a x = ∑ x ∈ U, b x := turn H T U
  have bridge : ∑ x ∈ T, a x ≤ 10*U.card+1 := by omega
  have pt : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → U.card+1 ≤ n + a x + a y := by
    intro x hx y hy ne
    have z := add_pair (s:=11) H A S cs (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 ne
    dsimp only at z
    rw [ite_eq_right (notMem_compl.mpr (mem_sdiff.mp hx).1),
        ite_eq_right (notMem_compl.mpr (mem_sdiff.mp hy).1),add_zero,add_zero] at z
    exact z
  by_cases near : U.card ≤ n+95
  · have k := bulk T a 47 (fun x hx y hy ne => by have := pt x hx y hy ne; omega)
    have l : (T.filter (fun x => a x ≤ 47)).card ≤ 57 := limited H A S cs large top
    have j := card_filter_add_card_filter_not (s:=T) (fun x => a x ≤ 47)
    have comp : T.filter (fun x => ¬a x ≤ 47) = T.filter (fun x => 48 ≤ a x) := by
      ext x; simp only [mem_filter]; exact and_congr_right (fun _ => by omega)
    rw [comp] at j
    have x := levels T a
    omega
  by_cases mid : U.card ≤ n+98
  · have k := bulk T a 49 (fun x hx y hy ne => by have := pt x hx y hy ne; omega)
    have := single T a 49
    omega
  have k := bulk T a 50 (fun x hx y hy ne => by have := pt x hx y hy ne; omega)
  have := single T a 50
  omega

theorem thirteen_high {N : ℕ} (lo : 3250 ≤ N) (hi : N ≤ 3251)
    (h : Forces (cycleGraph 4) (K 11 2674) N) : Forces (cycleGraph 4) (K 13 2581) N := by
  classical
  intro G
  by_cases c : cycleGraph 4 ⊑ G
  · exact Or.inl c
  right
  by_contra a
  have h' := (h G).resolve_left c
  rw [contains_C4_iff] at c
  have z := thirteen_contract
    (c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) c)
    ((wide_iff G _ _).mpr a) (by decide) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  exact ((wide_iff G 11 2674).mp z) h'

theorem upper13 : Forces (cycleGraph 4) (K 13 2581) 3251 :=
  thirteen_high (by decide) (by decide)
    (eleven (b:=1) (by decide) (by decide) (by decide) second_high)

theorem thirteen_iff :
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 13) (Fin 2581)) = 3251 ↔
      MooreExists 57) ∧ (¬MooreExists 57 → value 13 2581 ≤ 3250) :=
  equivalence (by decide) (by decide) upper13
    (fun h => thirteen_high (by decide) (by decide)
      (eleven (b:=1) (by decide) (by decide) (by decide) (second_five h)))

theorem lower13 : 3205 ≤ value 13 2581 :=
  strip (u:=23) (N:=3204) (by decide) rfl (by decide) upper13

#print axioms thirteen_contract
#print axioms thirteen_iff
#print axioms lower13
end OddStep
