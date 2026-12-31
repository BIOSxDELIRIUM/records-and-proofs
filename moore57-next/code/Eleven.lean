import ElevenStep
open Finset LocalCount K4 Km SimpleGraph MooreBand
namespace OddStep

theorem eleven_descent {N n : ℕ} (hn : 2673 ≤ n) (hn' : n ≤ 2674)
    (lo : n+576 ≤ N) (hi : N ≤ 3251) (G : SimpleGraph (Fin N))
    (c4 : ¬cycleGraph 4 ⊑ G) (avoid : ¬K 11 n ⊑ Gᶜ) :
    ¬K 9 (n+96) ⊑ Gᶜ := by
  classical
  rw [contains_C4_iff] at c4
  exact (wide_iff G _ _).mp (eleven_contract
    (c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) c4)
    ((wide_iff G _ _).mpr avoid) hn hn' (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]))

theorem eleven {N : ℕ} {b : ℕ} (hb : b ≤ 1) (lo : 3249+b ≤ N) (hi : N ≤ 3251)
    (h : Forces (cycleGraph 4) (K 5 (2973+b)) N) :
    Forces (cycleGraph 4) (K 11 (2673+b)) N := by
  intro G
  by_cases c : cycleGraph 4 ⊑ G
  · exact Or.inl c
  right
  by_contra a
  have o := eleven_descent (n:=2673+b) (by omega) (by omega) (by omega) hi G c a
  rw [show 2673+b+96=2769+b by omega] at o
  exact o ((nine (by omega) hi hb h G).resolve_left c)

theorem eleven0 :
    (value 11 2673=3251 ↔ MooreExists 57) ∧ (¬MooreExists 57 → value 11 2673 ≤ 3249) :=
  equivalence (by decide) (by decide)
    (eleven (b:=0) (by decide) (by decide) (by decide) first_high)
    (fun h => eleven (b:=0) (by decide) (by decide) (by decide) (first_five h))

theorem eleven1 :
    (value 11 2674=3251 ↔ MooreExists 57) ∧ (¬MooreExists 57 → value 11 2674 ≤ 3250) :=
  equivalence (by decide) (by decide)
    (eleven (b:=1) (by decide) (by decide) (by decide) second_high)
    (fun h => eleven (b:=1) (by decide) (by decide) (by decide) (second_five h))

theorem final_strip :
    3212 ≤ value 11 2673 ∧ 3213 ≤ value 11 2674 := by
  exact ⟨strip (u:=30) (N:=3211) (by decide) rfl (by decide)
    (eleven (b:=0) (by decide) (by decide) (by decide) first_high),
    strip (u:=31) (N:=3212) (by decide) rfl (by decide)
    (eleven (b:=1) (by decide) (by decide) (by decide) second_high)⟩

theorem final_gap : value 11 2673 ≠ 3250 := by
  by_cases h : MooreExists 57
  · have := eleven0.1.mpr h
    omega
  · have := eleven0.2 h
    omega

theorem six_equivalences :
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2869)) = 3251 ↔ MooreExists 57) ∧
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2870)) = 3251 ↔ MooreExists 57) ∧
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2769)) = 3251 ↔ MooreExists 57) ∧
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2770)) = 3251 ↔ MooreExists 57) ∧
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2673)) = 3251 ↔ MooreExists 57) ∧
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2674)) = 3251 ↔ MooreExists 57) :=
  ⟨seven0.1,seven1.1,nine0.1,nine1.1,eleven0.1,eleven1.1⟩

#print axioms six_equivalences
#print axioms eleven0
#print axioms eleven1
#print axioms final_strip
#print axioms final_gap
end OddStep
