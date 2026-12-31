import Results
open SimpleGraph
namespace Audit

example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3082)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=3) (by unfold OddStep.listed; decide)).1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 3) (Fin 3082) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=3) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3083)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=3) (by unfold OddStep.listed; decide)).2.1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 3) (Fin 3081) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=3) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2974)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=5) (by unfold OddStep.listed; decide)).1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 5) (Fin 2974) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=5) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2975)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=5) (by unfold OddStep.listed; decide)).2.1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 5) (Fin 2973) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=5) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2870)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=7) (by unfold OddStep.listed; decide)).1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 7) (Fin 2870) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=7) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2871)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=7) (by unfold OddStep.listed; decide)).2.1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 7) (Fin 2869) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=7) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2770)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=9) (by unfold OddStep.listed; decide)).1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2770) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=9) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2771)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=9) (by unfold OddStep.listed; decide)).2.1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2769) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=9) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2674)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=11) (by unfold OddStep.listed; decide)).1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2674) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=11) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2675)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=11) (by unfold OddStep.listed; decide)).2.1
example : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2673) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=11) (by unfold OddStep.listed; decide)
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 13) (Fin 2582)) = 3251 ↔ MooreExists 57 := OddStep.thirteen_iff.1
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 13) (Fin 2581)) ≠ 3250 := OddStep.missing_value (m:=11) (by unfold OddStep.listed; decide)
end Audit
