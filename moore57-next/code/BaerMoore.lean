import Cut

/-!
Cuts for an exterior of a Baer subplane, with and without a prescribed root.
The theorems apply to arbitrary relations on Fin 3250 with the indicated edge
count. The construction of that relation is checked separately.
-/
open Finset LocalCount CutCertificate
namespace BaerMoore
abbrev Node := Fin (57^2+1)

def between (g : Node → Node → Prop) [DecidableRel g]
    (S T : Finset Node) : ℕ := ∑ v ∈ T, row g S v

lemma excess (f : Node → ℕ) (W : Finset Node) :
    6 * (∑ v ∈ W, f v) ≤ (∑ v ∈ W, f v*f v) + W.card*9 := by
  have e : W.card*9 = ∑ _x ∈ W, (9:ℕ) := by simp
  rw [mul_sum,e,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  nlinarith [sq_nonneg ((f x : ℤ)-3)]

lemma partition_four (S T U V : Finset Node) (st : Disjoint S T)
    (su : Disjoint (S ∪ T) U) (rest : (S ∪ T ∪ U)ᶜ = V) (f : Node → ℕ) :
    (∑ v, f v) = (∑ v ∈ S, f v) + (∑ v ∈ T, f v) +
      (∑ v ∈ U, f v) + ∑ v ∈ V, f v := by
  rw [← sum_union st, ← sum_union su, ← rest, sum_add_sum_compl]

/-- Each vertex of U contributes a known amount. With U empty the placement is arbitrary. -/
theorem general (G : SimpleGraph Node) [DecidableRel G.Adj] (ok : IsMoore 57 G)
    (S T U V : Finset Node) (st : Disjoint S T) (su : Disjoint (S ∪ T) U)
    (rest : (S ∪ T ∪ U)ᶜ = V) (s : S.card = 336) (t : T.card = 2058) :
    9*between G.Adj S T + (∑ v ∈ U, row G.Adj S v * row G.Adj S v) ≤
      134064 + 9*V.card + 6*between G.Adj S U := by
  have reg : ∀ x, (nb G.Adj x).card = 57 := by
    intro x
    have he : (↑(nb G.Adj x) : Set _) = G.neighborSet x := by ext; simp
    rw [← Set.ncard_coe_finset,he]
    exact ok.1 x
  have H : C4Free G.Adj := ⟨fun _ _ e => e.symm, fun _ => G.irrefl, ok.2.2⟩
  have tot : (∑ v, row G.Adj S v) = S.card * 57 := by
    rw [← sum_add_sum_compl S]
    exact total G.Adj reg S
  have m := moments G.Adj (k:=56) H ok.2.1 reg S
  have l := tangent (row G.Adj S) S 2
  have h := tangent (row G.Adj S) T 7
  have v := excess (row G.Adj S) V
  rw [partition_four S T U V st su rest (fun v => row G.Adj S v*row G.Adj S v),s] at m
  rw [partition_four S T U V st su rest (row G.Adj S),s] at tot
  rw [s] at l
  rw [t] at h
  unfold between
  omega

lemma charge (g h : Node → Node → Prop) [DecidableRel g] [DecidableRel h]
    (S T : Finset Node) :
    between g S T ≤ between h S T + between (fun x y => g x y ∧ ¬h x y) S T := by
  unfold between row
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases e : g x v <;> by_cases d : h x v <;> simp [entry,e,d]

/-- No hypothesis on the placement of the seed vertices or on which edges changed elsewhere. -/
theorem arbitrary (G : SimpleGraph Node) [DecidableRel G.Adj] (ok : IsMoore 57 G)
    (S T : Finset Node) (st : Disjoint S T) (s : S.card = 336) (t : T.card = 2058) :
    between G.Adj S T ≤ 15752 := by
  have b := general G ok S T ∅ (S ∪ T ∪ ∅)ᶜ st (by simp) rfl s t
  have c : (S ∪ T)ᶜ.card = 856 := by
    rw [card_compl, card_union_of_disjoint st,s,t]; simp [Node]
  simp only [union_empty,c,sum_empty,between] at b
  unfold between
  omega

/-- The parent vertices and root contribute 336 incidences and second moment 2352. -/
theorem aligned (G : SimpleGraph Node) [DecidableRel G.Adj] (ok : IsMoore 57 G)
    (S T U : Finset Node) (st : Disjoint S T) (su : Disjoint (S ∪ T) U)
    (s : S.card = 336) (t : T.card = 2058) (u : U.card = 58)
    (parents : between G.Adj S U = 336)
    (sq : (∑ v ∈ U, row G.Adj S v * row G.Adj S v) = 2352) :
    between G.Adj S T ≤ 15656 := by
  have b := general G ok S T U (S ∪ T ∪ U)ᶜ st su rfl s t
  have c : (S ∪ T ∪ U)ᶜ.card = 798 := by
    rw [card_compl, card_union_of_disjoint su, card_union_of_disjoint st,s,t,u]; simp [Node]
  rw [parents,sq,c] at b
  omega

theorem loss376 (seed : Node → Node → Prop) [DecidableRel seed]
    (G : SimpleGraph Node) [DecidableRel G.Adj] (ok : IsMoore 57 G)
    (S T : Finset Node) (st : Disjoint S T) (s : S.card = 336) (t : T.card = 2058)
    (count : between seed S T = 16128) :
    376 ≤ between (fun x y => seed x y ∧ ¬G.Adj x y) S T := by
  have := charge seed G.Adj S T
  have := arbitrary G ok S T st s t
  omega

theorem loss472 (seed : Node → Node → Prop) [DecidableRel seed]
    (G : SimpleGraph Node) [DecidableRel G.Adj] (ok : IsMoore 57 G)
    (S T U : Finset Node) (st : Disjoint S T) (su : Disjoint (S ∪ T) U)
    (s : S.card = 336) (t : T.card = 2058) (u : U.card = 58)
    (parents : between G.Adj S U = 336)
    (sq : (∑ v ∈ U, row G.Adj S v * row G.Adj S v) = 2352)
    (count : between seed S T = 16128) :
    472 ≤ between (fun x y => seed x y ∧ ¬G.Adj x y) S T := by
  have := charge seed G.Adj S T
  have := aligned G ok S T U st su s t u parents sq
  omega

#print axioms arbitrary
#print axioms aligned
#print axioms loss376
#print axioms loss472
end BaerMoore
