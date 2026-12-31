import Results
open SimpleGraph
namespace Audit

theorem m3_3081 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=3) (by unfold OddStep.listed; decide)).1
#print axioms m3_3081

theorem m3_3081_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) ≤ 3249 := fun h => ((OddStep.ten (m:=3) (by unfold OddStep.listed; decide)).2.2 h).1
#print axioms m3_3081_absent

theorem m3_3081_lower : 3243 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) := OddStep.lower_all.1
#print axioms m3_3081_lower

theorem m3_3081_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 3) (Fin 3081) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=3) (by unfold OddStep.listed; decide)
#print axioms m3_3081_class

theorem m3_3081_gap : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) ≠ 3250 := OddStep.missing_value (m:=3) (by unfold OddStep.listed; decide)
#print axioms m3_3081_gap

theorem m3_3082 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3082)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=3) (by unfold OddStep.listed; decide)).2.1
#print axioms m3_3082

theorem m3_3082_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3082)) ≤ 3250 := fun h => ((OddStep.ten (m:=3) (by unfold OddStep.listed; decide)).2.2 h).2
#print axioms m3_3082_absent

theorem m3_3082_lower : 3244 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3082)) := OddStep.lower_all.2.1
#print axioms m3_3082_lower

theorem m3_3082_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 3) (Fin 3082) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=3) (by unfold OddStep.listed; decide)
#print axioms m3_3082_class

theorem m5_2973 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2973)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=5) (by unfold OddStep.listed; decide)).1
#print axioms m5_2973

theorem m5_2973_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2973)) ≤ 3249 := fun h => ((OddStep.ten (m:=5) (by unfold OddStep.listed; decide)).2.2 h).1
#print axioms m5_2973_absent

theorem m5_2973_lower : 3233 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2973)) := OddStep.lower_all.2.2.1
#print axioms m5_2973_lower

theorem m5_2973_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 5) (Fin 2973) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=5) (by unfold OddStep.listed; decide)
#print axioms m5_2973_class

theorem m5_2973_gap : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2973)) ≠ 3250 := OddStep.missing_value (m:=5) (by unfold OddStep.listed; decide)
#print axioms m5_2973_gap

theorem m5_2974 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2974)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=5) (by unfold OddStep.listed; decide)).2.1
#print axioms m5_2974

theorem m5_2974_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2974)) ≤ 3250 := fun h => ((OddStep.ten (m:=5) (by unfold OddStep.listed; decide)).2.2 h).2
#print axioms m5_2974_absent

theorem m5_2974_lower : 3234 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 5) (Fin 2974)) := OddStep.lower_all.2.2.2.1
#print axioms m5_2974_lower

theorem m5_2974_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 5) (Fin 2974) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=5) (by unfold OddStep.listed; decide)
#print axioms m5_2974_class

theorem m7_2869 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2869)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=7) (by unfold OddStep.listed; decide)).1
#print axioms m7_2869

theorem m7_2869_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2869)) ≤ 3249 := fun h => ((OddStep.ten (m:=7) (by unfold OddStep.listed; decide)).2.2 h).1
#print axioms m7_2869_absent

theorem m7_2869_lower : 3226 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2869)) := OddStep.lower_all.2.2.2.2.1
#print axioms m7_2869_lower

theorem m7_2869_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 7) (Fin 2869) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=7) (by unfold OddStep.listed; decide)
#print axioms m7_2869_class

theorem m7_2869_gap : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2869)) ≠ 3250 := OddStep.missing_value (m:=7) (by unfold OddStep.listed; decide)
#print axioms m7_2869_gap

theorem m7_2870 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2870)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=7) (by unfold OddStep.listed; decide)).2.1
#print axioms m7_2870

theorem m7_2870_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2870)) ≤ 3250 := fun h => ((OddStep.ten (m:=7) (by unfold OddStep.listed; decide)).2.2 h).2
#print axioms m7_2870_absent

theorem m7_2870_lower : 3227 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 7) (Fin 2870)) := OddStep.lower_all.2.2.2.2.2.1
#print axioms m7_2870_lower

theorem m7_2870_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 7) (Fin 2870) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=7) (by unfold OddStep.listed; decide)
#print axioms m7_2870_class

theorem m9_2769 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2769)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=9) (by unfold OddStep.listed; decide)).1
#print axioms m9_2769

theorem m9_2769_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2769)) ≤ 3249 := fun h => ((OddStep.ten (m:=9) (by unfold OddStep.listed; decide)).2.2 h).1
#print axioms m9_2769_absent

theorem m9_2769_lower : 3219 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2769)) := OddStep.lower_all.2.2.2.2.2.2.1
#print axioms m9_2769_lower

theorem m9_2769_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2769) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=9) (by unfold OddStep.listed; decide)
#print axioms m9_2769_class

theorem m9_2769_gap : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2769)) ≠ 3250 := OddStep.missing_value (m:=9) (by unfold OddStep.listed; decide)
#print axioms m9_2769_gap

theorem m9_2770 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2770)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=9) (by unfold OddStep.listed; decide)).2.1
#print axioms m9_2770

theorem m9_2770_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2770)) ≤ 3250 := fun h => ((OddStep.ten (m:=9) (by unfold OddStep.listed; decide)).2.2 h).2
#print axioms m9_2770_absent

theorem m9_2770_lower : 3220 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 9) (Fin 2770)) := OddStep.lower_all.2.2.2.2.2.2.2.1
#print axioms m9_2770_lower

theorem m9_2770_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2770) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=9) (by unfold OddStep.listed; decide)
#print axioms m9_2770_class

theorem m11_2673 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2673)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=11) (by unfold OddStep.listed; decide)).1
#print axioms m11_2673

theorem m11_2673_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2673)) ≤ 3249 := fun h => ((OddStep.ten (m:=11) (by unfold OddStep.listed; decide)).2.2 h).1
#print axioms m11_2673_absent

theorem m11_2673_lower : 3212 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2673)) := OddStep.lower_all.2.2.2.2.2.2.2.2.1
#print axioms m11_2673_lower

theorem m11_2673_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2673) ⊑ Gᶜ) ↔ IsMoore 57 G := fun G => OddStep.rigid G (m:=11) (by unfold OddStep.listed; decide)
#print axioms m11_2673_class

theorem m11_2673_gap : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2673)) ≠ 3250 := OddStep.missing_value (m:=11) (by unfold OddStep.listed; decide)
#print axioms m11_2673_gap

theorem m11_2674 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2674)) = 3251 ↔ MooreExists 57 := (OddStep.ten (m:=11) (by unfold OddStep.listed; decide)).2.1
#print axioms m11_2674

theorem m11_2674_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2674)) ≤ 3250 := fun h => ((OddStep.ten (m:=11) (by unfold OddStep.listed; decide)).2.2 h).2
#print axioms m11_2674_absent

theorem m11_2674_lower : 3213 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 11) (Fin 2674)) := OddStep.lower_all.2.2.2.2.2.2.2.2.2
#print axioms m11_2674_lower

theorem m11_2674_class : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2674) ⊑ Gᶜ) ↔ (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G => OddStep.one_edge G (m:=11) (by unfold OddStep.listed; decide)
#print axioms m11_2674_class

theorem m13_2581 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 13) (Fin 2581)) = 3251 ↔ MooreExists 57 := OddStep.thirteen_iff.1
#print axioms m13_2581

theorem m13_2581_absent : ¬MooreExists 57 → graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 13) (Fin 2581)) ≤ 3250 := OddStep.thirteen_iff.2
#print axioms m13_2581_absent

theorem m13_2581_lower : 3205 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 13) (Fin 2581)) := OddStep.lower13
#print axioms m13_2581_lower

theorem descend_2673_3249 : ∀ G : SimpleGraph (Fin 3249), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2673) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2769) ⊑ Gᶜ) := fun G h => ⟨h.1, OddStep.eleven_descent (n:=2673) (by decide) (by decide) (by decide) (by decide) G h.1 h.2⟩
#print axioms descend_2673_3249

theorem descend_2673_3250 : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2673) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2769) ⊑ Gᶜ) := fun G h => ⟨h.1, OddStep.eleven_descent (n:=2673) (by decide) (by decide) (by decide) (by decide) G h.1 h.2⟩
#print axioms descend_2673_3250

theorem descend_2673_3251 : ∀ G : SimpleGraph (Fin 3251), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2673) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2769) ⊑ Gᶜ) := fun G h => ⟨h.1, OddStep.eleven_descent (n:=2673) (by decide) (by decide) (by decide) (by decide) G h.1 h.2⟩
#print axioms descend_2673_3251

theorem descend_2674_3250 : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2674) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2770) ⊑ Gᶜ) := fun G h => ⟨h.1, OddStep.eleven_descent (n:=2674) (by decide) (by decide) (by decide) (by decide) G h.1 h.2⟩
#print axioms descend_2674_3250

theorem descend_2674_3251 : ∀ G : SimpleGraph (Fin 3251), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2674) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 9) (Fin 2770) ⊑ Gᶜ) := fun G h => ⟨h.1, OddStep.eleven_descent (n:=2674) (by decide) (by decide) (by decide) (by decide) G h.1 h.2⟩
#print axioms descend_2674_3251

theorem descend_2581_3250 : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2581) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2674) ⊑ Gᶜ) := by
  classical
  intro G h
  refine ⟨h.1,?_⟩
  have c := h.1
  rw [contains_C4_iff] at c
  have w := OddStep.thirteen_contract (n:=2581)
    (LocalCount.c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) c)
    ((OddStep.wide_iff G _ _).mpr h.2) (by decide)
    (by norm_num) (by norm_num)
  exact (OddStep.wide_iff G _ _).mp w
#print axioms descend_2581_3250

theorem descend_2581_3251 : ∀ G : SimpleGraph (Fin 3251), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2581) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2674) ⊑ Gᶜ) := by
  classical
  intro G h
  refine ⟨h.1,?_⟩
  have c := h.1
  rw [contains_C4_iff] at c
  have w := OddStep.thirteen_contract (n:=2581)
    (LocalCount.c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) c)
    ((OddStep.wide_iff G _ _).mpr h.2) (by decide)
    (by norm_num) (by norm_num)
  exact (OddStep.wide_iff G _ _).mp w
#print axioms descend_2581_3251

theorem descend_2582_3250 : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2582) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2675) ⊑ Gᶜ) := by
  classical
  intro G h
  refine ⟨h.1,?_⟩
  have c := h.1
  rw [contains_C4_iff] at c
  have w := OddStep.thirteen_contract (n:=2582)
    (LocalCount.c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) c)
    ((OddStep.wide_iff G _ _).mpr h.2) (by decide)
    (by norm_num) (by norm_num)
  exact (OddStep.wide_iff G _ _).mp w
#print axioms descend_2582_3250

theorem descend_2582_3251 : ∀ G : SimpleGraph (Fin 3251), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2582) ⊑ Gᶜ) → (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 11) (Fin 2675) ⊑ Gᶜ) := by
  classical
  intro G h
  refine ⟨h.1,?_⟩
  have c := h.1
  rw [contains_C4_iff] at c
  have w := OddStep.thirteen_contract (n:=2582)
    (LocalCount.c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) c)
    ((OddStep.wide_iff G _ _).mpr h.2) (by decide)
    (by norm_num) (by norm_num)
  exact (OddStep.wide_iff G _ _).mp w
#print axioms descend_2582_3251

theorem thirteen_graph_necessary : ∀ G : SimpleGraph (Fin 3250), (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2581) ⊑ Gᶜ) → (∃ M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ NearMoore.OneAway G.Adj M) := fun G h => (m11_2674_class G).mp (descend_2581_3250 G h)
#print axioms thirteen_graph_necessary

end Audit
