import MooreCover
import MooreFive
import RamseySecondGraph

/-! Two new tests of the possible degree-57 Moore graph via ordinary Ramsey numbers. -/
open SimpleGraph LocalCount Finset K4 Km
namespace MooreBand

abbrev K (m n : ℕ) := completeBipartiteGraph (Fin m) (Fin n)
noncomputable def R (n : ℕ) := graphRamsey (cycleGraph 4) (K 5 n)

theorem transfer {N n : ℕ} (lo : 3249 ≤ N) (hi : N ≤ 3251)
    (a : 2973 ≤ n) (b : n ≤ 2974) (h : Arrows N (n+108)) :
    Forces (cycleGraph 4) (K 5 n) N := by
  intro G
  by_cases c : cycleGraph 4 ⊑ G
  · exact Or.inl c
  right
  by_contra avoid
  exact descent lo hi a b G c avoid (((arrows_iff_simpleGraph _ _).mp h G).resolve_left c)

theorem first_high : Forces (cycleGraph 4) (K 5 2973) 3251 :=
  transfer (by decide) (by decide) (by decide) (by decide) (arrows_add_two 56 (by decide))

theorem second_high : Forces (cycleGraph 4) (K 5 2974) 3251 :=
  transfer (by decide) (by decide) (by decide) (by decide) (arrows_excess_one 57 (by decide))

theorem first_absent (h : ¬ MooreExists 57) : R 2973 ≤ 3249 := by
  have h3 : Arrows 3249 3081 :=
    Classical.byContradiction (fun no => h ((not_arrows_iff_moore 56 (by decide)).mp no))
  exact Nat.sInf_le (s:={N | Forces (cycleGraph 4) (K 5 2973) N})
    (transfer (by decide) (by decide) (by decide) (by decide) h3)

theorem second_absent (h : ¬ MooreExists 57) : R 2974 ≤ 3250 := by
  have h3 : Arrows 3250 3082 :=
    Classical.byContradiction (fun no => h (NearMoore.of_not_arrows 57 (by decide) no))
  exact Nat.sInf_le (s:={N | Forces (cycleGraph 4) (K 5 2974) N})
    (transfer (by decide) (by decide) (by decide) (by decide) h3)

theorem first_iff :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2973)) = 3251 ↔
      MooreExists 57 := by
  constructor
  · intro eq
    by_contra h
    change R 2973=3251 at eq
    have := first_absent h
    omega
  · intro h
    exact graphRamsey_eq_succ (N:=3250) first_high (not_forces_of_moore h 5 2973 (by decide))

theorem second_iff :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2974)) = 3251 ↔
      MooreExists 57 := by
  constructor
  · intro eq
    by_contra h
    change R 2974=3251 at eq
    have := second_absent h
    omega
  · intro h
    exact graphRamsey_eq_succ (N:=3250) second_high (not_forces_of_moore h 5 2974 (by decide))

theorem dichotomy :
    (MooreExists 57 ∧ R 2973=3251 ∧ R 2974=3251) ∨
      (¬MooreExists 57 ∧ R 2973 ≤ 3249 ∧ R 2974 ≤ 3250) := by
  by_cases h : MooreExists 57
  · exact Or.inl ⟨h,first_iff.mpr h,second_iff.mpr h⟩
  · exact Or.inr ⟨h,first_absent h,second_absent h⟩

theorem first_gap : R 2973 ≠ 3250 := by
  rcases dichotomy with ⟨_,e,_⟩|⟨_,e,_⟩ <;> omega

/-- On 3250 labelled vertices the first parameter requires the graph itself to be Moore. -/
theorem first_graph (G : SimpleGraph (Fin 3250)) :
    (¬cycleGraph 4 ⊑ G ∧ ¬K 5 2973 ⊑ Gᶜ) ↔ IsMoore 57 G := by
  constructor
  · rintro ⟨c,a⟩
    have h := descent (N:=3250) (n:=2973) (by decide) (by decide) (by decide) (by decide) G c a
    exact (simpleGraph_good_iff_regular_all 56 56 (by decide) (by decide) G).mp ⟨c,h⟩
  · intro M
    have H : C4Free G.Adj :=
      ⟨fun x y h => h.symm, fun _ => G.irrefl, fun a b c d ac bd e f h i => M.2.2 a b c d ac bd e f h i⟩
    constructor
    · rw [contains_C4_iff]
      rintro ⟨a,b,c,d,_,ac,_,_,bd,_,e,f,i,j⟩
      exact H.noC4 _ _ _ _ ac bd e f i j
    classical
    unfold K
    rw [contains_Kmn_compl_iff]
    rintro ⟨T,S,cT,cS,f⟩
    have b := cover H (k:=57) (fun x => by rw [card_nb_eq_ncard G x];exact M.1 x) M.2.1 T
    rw [cT] at b
    have dis : Disjoint (cov G.Adj T) S := by
      rw [Finset.disjoint_left]
      intro x hx hS
      obtain ⟨v,hv,p⟩ := mem_biUnion.mp hx
      exact (mem_cl.mp p).elim (f v hv x hS).1 (f v hv x hS).2
    have z := card_le_univ (cov G.Adj T ∪ S)
    rw [card_union_of_disjoint dis,cS,Fintype.card_fin] at z
    omega

/-- The second parameter permits deletion of at most one edge on the same labels. -/
theorem second_graph (G : SimpleGraph (Fin 3250)) :
    (¬cycleGraph 4 ⊑ G ∧ ¬K 5 2974 ⊑ Gᶜ) ↔
      ∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M := by
  classical
  constructor
  · rintro ⟨c,a⟩
    have h := descent (N:=3250) (n:=2974) (by decide) (by decide) (by decide) (by decide) G c a
    exact (good_iff_moore_minus_at_most_one_edge 57 (by decide) G).mp ⟨c,h⟩
  rintro ⟨M,hm,e⟩
  refine ⟨((good_iff_moore_minus_at_most_one_edge 57 (by decide) G).mpr ⟨M,hm,e⟩).1,?_⟩
  unfold K
  rw [contains_Kmn_compl_iff]
  rintro ⟨T,S,cT,cS,f⟩
  have pick : ∀ x ∈ cov M.Adj T ∩ S, ∃ u ∈ T, M.Adj u x ∧ ¬G.Adj u x := by
    intro x hx
    obtain ⟨hc,hs⟩ := mem_inter.mp hx
    obtain ⟨u,hu,p⟩ := mem_biUnion.mp hc
    exact ⟨u,hu,(mem_cl.mp p).resolve_left (f u hu x hs).1,(f u hu x hs).2⟩
  have small : (cov M.Adj T ∩ S).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨u,hu,a,b⟩ := pick x hx
    obtain ⟨v,hv,c,d⟩ := pick y hy
    rcases e.2 u x v y a b c d with p|p
    · exact p.2
    exact ((f u hu y (mem_inter.mp hy).2).1 p.1.symm).elim
  have H : C4Free M.Adj :=
    ⟨fun x y h => h.symm, fun _ => M.irrefl, fun a b c d ac bd e f h i => hm.2.2 a b c d ac bd e f h i⟩
  have b := cover H (k:=57) (fun x => by rw [card_nb_eq_ncard M x];exact hm.1 x) hm.2.1 T
  rw [cT] at b
  have z := card_le_univ (cov M.Adj T ∪ S)
  rw [Fintype.card_fin] at z
  have := card_union_add_card_inter (cov M.Adj T) S
  omega

#print axioms first_iff
#print axioms second_iff
#print axioms first_gap
#print axioms first_graph
#print axioms second_graph
end MooreBand
