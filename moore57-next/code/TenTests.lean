import Eleven
import RamseyNewFamily

/-! The two consecutive endpoints for each odd part from 3 to 11. -/
open SimpleGraph LocalCount Finset K4 Km MooreBand
namespace OddStep

def start (m : ℕ) := 3251 + m*m/2 - 58*m

def listed (m : ℕ) : Prop := m=3 ∨ m=5 ∨ m=7 ∨ m=9 ∨ m=11

/-- At each entry the displayed equality is equivalent to the same graph-existence question. -/
theorem ten {m : ℕ} (hm : listed m) :
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin (start m))) = 3251 ↔
       MooreExists 57) ∧
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin (start m+1))) = 3251 ↔
       MooreExists 57) ∧
    (¬MooreExists 57 → value m (start m) ≤ 3249 ∧ value m (start m+1) ≤ 3250) := by
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact ⟨graphRamsey_C4_K3_3081,graphRamsey_C4_K3_3082,double_moore_57.2⟩
  · exact ⟨MooreBand.first_iff,MooreBand.second_iff,fun h =>
      ⟨MooreBand.first_absent h,MooreBand.second_absent h⟩⟩
  · exact ⟨seven0.1,seven1.1,fun h => ⟨seven0.2 h,seven1.2 h⟩⟩
  · exact ⟨nine0.1,nine1.1,fun h => ⟨nine0.2 h,nine1.2 h⟩⟩
  · exact ⟨eleven0.1,eleven1.1,fun h => ⟨eleven0.2 h,eleven1.2 h⟩⟩

theorem missing_value {m : ℕ} (hm : listed m) : value m (start m) ≠ 3250 := by
  by_cases h : MooreExists 57
  · have z : value m (start m)=3251 := (ten hm).1.mpr h
    omega
  · have := ((ten hm).2.2 h).1
    omega

def Good (G : SimpleGraph (Fin 3250)) (m n : ℕ) :=
  ¬cycleGraph 4 ⊑ G ∧ ¬K m n ⊑ Gᶜ

lemma down {G : SimpleGraph (Fin 3250)} {m b : ℕ} (hm : listed m) (hb : b ≤ 1)
    (h : Good G m (start m+b)) : Good G 3 (3081+b) := by
  obtain ⟨c,o⟩ := h
  refine ⟨c,?_⟩
  have five : ¬K 5 (2973+b) ⊑ Gᶜ → ¬K 3 (3081+b) ⊑ Gᶜ := by
    intro ht
    have y := MooreBand.descent (by decide) (by decide) (by omega) (by omega) G c ht
    rwa [show 2973+b+108=3081+b by omega] at y
  have se : ¬K 7 (2869+b) ⊑ Gᶜ → ¬K 5 (2973+b) ⊑ Gᶜ := by
    intro ht
    have y := descent (show Range 5 (2869+b) 52 5 from Or.inl (by omega))
      (by decide) (by decide) G c ht
    rwa [show 2869+b+2*52=2973+b by omega] at y
  have ni : ¬K 9 (2769+b) ⊑ Gᶜ → ¬K 7 (2869+b) ⊑ Gᶜ := by
    intro ht
    have y := descent (show Range 7 (2769+b) 50 4 from Or.inr (by omega))
      (by decide) (by decide) G c ht
    rwa [show 2769+b+2*50=2869+b by omega] at y
  have el : ¬K 11 (2673+b) ⊑ Gᶜ → ¬K 9 (2769+b) ⊑ Gᶜ := by
    intro ht
    have y := eleven_descent (n:=2673+b) (by omega) (by omega) (by omega) (by decide) G c ht
    rwa [show 2673+b+96=2769+b by omega] at y
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact o
  · exact five o
  · exact five (se o)
  · exact five (se (ni o))
  · exact five (se (ni (el o)))

lemma cost {m : ℕ} (hm : listed m) :
    2*3250 + m*m < 2*(start m) + 2*(m*57) + 2*m := by
  rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide

theorem rigid (G : SimpleGraph (Fin 3250)) {m : ℕ} (hm : listed m) :
    Good G m (start m) ↔ IsMoore 57 G := by
  classical
  constructor
  · intro h
    have a := down (b:=0) hm (by decide) h
    exact (simpleGraph_good_iff_regular_all 56 56 (by decide) (by decide) G).mp a
  intro ok
  refine ⟨((first_graph G).mpr ok).1,?_⟩
  apply (wide_iff G _ _).mp
  intro T ct
  have H : C4Free G.Adj :=
    ⟨fun x y h => h.symm,fun _ => G.irrefl,fun a b c d ac bd e f h i => ok.2.2 a b c d ac bd e f h i⟩
  have e := cover H (k:=57) (fun x => by rw [card_nb_eq_ncard G x];exact ok.1 x) ok.2.1 T
  rw [ct] at e
  have := cost hm
  rw [Fintype.card_fin]
  omega

theorem one_edge (G : SimpleGraph (Fin 3250)) {m : ℕ} (hm : listed m) :
    Good G m (start m+1) ↔
      ∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M := by
  classical
  constructor
  · intro h
    exact (good_iff_moore_minus_at_most_one_edge 57 (by decide) G).mp
      (down (b:=1) hm (by decide) h)
  rintro ⟨M,ok,e⟩
  refine ⟨((second_graph G).mpr ⟨M,ok,e⟩).1,?_⟩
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
    ⟨fun x y h => h.symm,fun _ => M.irrefl,fun a b c d ac bd e f h i => ok.2.2 a b c d ac bd e f h i⟩
  have b := cover H (k:=57) (fun x => by rw [card_nb_eq_ncard M x];exact ok.1 x) ok.2.1 T
  rw [cT] at b
  have z := card_le_univ (cov M.Adj T ∪ S)
  rw [Fintype.card_fin] at z
  have := card_union_add_card_inter (cov M.Adj T) S
  have w := cost hm
  omega

theorem lower_all :
    3243 ≤ value 3 3081 ∧ 3244 ≤ value 3 3082 ∧
    3233 ≤ value 5 2973 ∧ 3234 ≤ value 5 2974 ∧
    3226 ≤ value 7 2869 ∧ 3227 ≤ value 7 2870 ∧
    3219 ≤ value 9 2769 ∧ 3220 ≤ value 9 2770 ∧
    3212 ≤ value 11 2673 ∧ 3213 ≤ value 11 2674 := by
  have a : 3243 ≤ value 3 3081 ∧ 3244 ≤ value 3 3082 := by
    unfold value K
    rw [← ramseyC4K3_eq_graphRamsey,← ramseyC4K3_eq_graphRamsey]
    rcases tight_alternatives_57 with ⟨_,p,q⟩|⟨_,p,_,q,_⟩ <;> omega
  have b : 3233 ≤ value 5 2973 ∧ 3234 ≤ value 5 2974 := by
    change 3233 ≤ MooreBand.R 2973 ∧ 3234 ≤ MooreBand.R 2974
    rcases MooreBand.intervals with ⟨_,p,q⟩|⟨_,p,_,q,_⟩ <;> omega
  obtain ⟨c,d,e,f⟩ := lower_strip
  exact ⟨a.1,a.2,b.1,b.2,c,d,e,f,final_strip⟩

#print axioms ten
#print axioms rigid
#print axioms one_edge
#print axioms lower_all
#print axioms missing_value
end OddStep
