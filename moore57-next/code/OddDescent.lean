import OddBudget

open Finset LocalCount K4 Km SimpleGraph
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g] {s n d e : ℕ}

lemma arithmetic (par : Range s n d e) {L T X : ℕ}
    (lo : 3249 ≤ L+T+s) (u : n+2*d ≤ L) (bound : L ≤ n+115)
    (a : (T-1)*(d+1) ≤ L*(s-1)+X+1)
    (b : (T-1)*fare (d+1) + (L-1)*fare d + X*(fare (d+e)-fare d) ≤ fare L) : False := by
  rcases par with ⟨rfl,_,nhi,rfl,rfl⟩|⟨rfl,_,nhi,rfl,rfl⟩
  · have f := b.trans (fare_le (show L ≤ 2985 by omega))
    norm_num [fare] at f
    omega
  · have f := b.trans (fare_le (show L ≤ 2885 by omega))
    norm_num [fare] at f
    omega

theorem contract (H : C4Free g) (A : Wide g (s+2) n) (par : Range s n d e)
    (lo : 3249 ≤ Fintype.card V) (hi : Fintype.card V ≤ 3251) :
    Wide g s (n+2*d) := by
  intro S cs
  by_contra! h
  have hu := card_compl_add_card (cov g S)
  have ht : (cov g S \ S).card + S.card = (cov g S).card := by
    rw [card_sdiff_of_subset (subset_cov _)]
    exact Nat.sub_add_cancel (card_le_card (subset_cov _))
  have p : n+2*d ≤ (cov g S)ᶜ.card := by omega
  have q := window H A hi S cs
  have c := joint H A par S cs p
  dsimp only at c
  exact arithmetic par (by omega) p q c.1 c.2

lemma wide_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (m n : ℕ) :
    Wide G.Adj m n ↔ ¬MooreBand.K m n ⊑ Gᶜ := by
  unfold MooreBand.K
  rw [contains_Kmn_compl_iff]
  constructor
  · rintro A ⟨S,T,cs,ct,f⟩
    have h := A S cs
    have dis : Disjoint (cov G.Adj S) T := by
      rw [Finset.disjoint_left]
      intro z hz zt
      obtain ⟨x,hx,p⟩ := mem_biUnion.mp hz
      exact (mem_cl.mp p).elim (f x hx z zt).1 (f x hx z zt).2
    have cap := card_le_univ (cov G.Adj S ∪ T)
    rw [card_union_of_disjoint dis,ct] at cap
    omega
  · intro avoid S cs
    by_contra! h
    have cap := card_compl_add_card (cov G.Adj S)
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (show n ≤ (cov G.Adj S)ᶜ.card by omega)
    apply avoid
    refine ⟨S,T,cs,ct,?_⟩
    intro x hx y hy
    have b : y ∉ cl G.Adj x :=
      fun u => mem_compl.mp (ht hy) (mem_biUnion.mpr ⟨x,hx,u⟩)
    rwa [mem_cl,not_or] at b

theorem descent {N : ℕ} (par : Range s n d e)
    (lo : 3249 ≤ N) (hi : N ≤ 3251) (G : SimpleGraph (Fin N))
    (c4 : ¬cycleGraph 4 ⊑ G) (avoid : ¬MooreBand.K (s+2) n ⊑ Gᶜ) :
    ¬MooreBand.K s (n+2*d) ⊑ Gᶜ := by
  classical
  rw [contains_C4_iff] at c4
  exact (wide_iff G _ _).mp (contract
    (c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) c4)
    ((wide_iff G _ _).mpr avoid) par (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]))

theorem transfer {N : ℕ} (par : Range s n d e)
    (lo : 3249 ≤ N) (hi : N ≤ 3251)
    (h : Forces (cycleGraph 4) (MooreBand.K s (n+2*d)) N) :
    Forces (cycleGraph 4) (MooreBand.K (s+2) n) N := by
  intro G
  by_cases c : cycleGraph 4 ⊑ G
  · exact Or.inl c
  right
  by_contra a
  exact descent par lo hi G c a ((h G).resolve_left c)

#print axioms descent
#print axioms transfer
end OddStep
