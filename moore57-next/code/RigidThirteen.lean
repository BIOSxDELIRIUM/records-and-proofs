import RigidWitness

/-! Classifying the first 13-vertex Ramsey endpoint on 3250 labels.
No assumption of existence is used in the biconditional. -/
open Finset LocalCount K4 Km OddStep SimpleGraph
namespace ThirteenAudit

lemma modelOfMoore (M : SimpleGraph (Fin 3250)) [DecidableRel M.Adj] (h : IsMoore 57 M) :
    Model M.Adj := by
  refine ⟨⟨fun _ _ e => e.symm,fun _ => M.irrefl,fun a b c d e f => h.2.2 a b c d e f⟩,
      Fintype.card_fin _,?_,h.2.1⟩
  intro x
  rw [card_nb_eq_ncard M x]
  exact h.1 x

/-- Every proper spanning subgraph of a degree-57 Moore graph fails the first 13-test. -/
theorem deleted13 (G M : SimpleGraph (Fin 3250)) (m : IsMoore 57 M)
    (sub : ∀ x y, G.Adj x y → M.Adj x y) {u v : Fin 3250}
    (uv : M.Adj u v) (miss : ¬ G.Adj u v) :
    completeBipartiteGraph (Fin 13) (Fin 2581) ⊑ Gᶜ := by
  classical
  obtain ⟨T,c,t⟩ := missing (modelOfMoore M m) uv sub miss
  by_contra h
  have e := (wide_iff G 13 2581).mpr h T c
  rw [Fintype.card_fin] at e
  omega

theorem rigid13 (G : SimpleGraph (Fin 3250)) :
    (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2581) ⊑ Gᶜ) ↔
      IsMoore 57 G := by
  classical
  constructor
  · rintro ⟨c,h⟩
    have aux := c
    rw [contains_C4_iff] at aux
    have e := thirteen_contract (n:=2581)
      (c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) aux)
      ((wide_iff G _ _).mpr h) (by decide) (by norm_num) (by norm_num)
    have g : Good G 11 (start 11+1) := ⟨c,(wide_iff G 11 2674).mp e⟩
    obtain ⟨M,m,sub,_⟩ := (one_edge G (m:=11) (by unfold listed;decide)).mp g
    have eq : G = M := by
      apply SimpleGraph.ext
      funext u v
      apply propext
      refine ⟨sub u v,?_⟩
      intro uv
      by_contra miss
      exact h (deleted13 G M m sub uv miss)
    exact eq.symm ▸ m
  · intro m
    refine ⟨((rigid G (m:=11) (by unfold listed;decide)).mpr m).1,?_⟩
    apply (wide_iff G 13 2581).mp
    intro S s
    have H := modelOfMoore G m
    have q := MooreBand.cover H.toC4Free H.reg H.tri S
    rw [s] at q
    rw [Fintype.card_fin]
    omega

#print axioms edge
#print axioms excluded
#print axioms available
#print axioms twelve
#print axioms finishers
#print axioms witness
#print axioms missing
#print axioms deleted13
#print axioms rigid13

end ThirteenAudit
