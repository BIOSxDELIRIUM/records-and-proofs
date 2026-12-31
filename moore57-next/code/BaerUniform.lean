import BaerMoore

/-!
A variable-size cut lemma for any Moore graph, and the consequences of
the geometric hypotheses proved in the accompanying note. No classification
of projective planes is built into the theorem.
-/
open Finset LocalCount CutCertificate BaerMoore
namespace BaerUniform

theorem cut (G : SimpleGraph Node) [DecidableRel G.Adj] (ok : IsMoore 57 G)
    (S T U : Finset Node) (st : Disjoint S T) (su : Disjoint (S ∪ T) U)
    (h : S.card + T.card = 2394) :
    9*between G.Adj S T + 336*S.card + 9*U.card +
      (∑ v ∈ U, row G.Adj S v * row G.Adj S v) ≤
      S.card * S.card + 141768 + 6*between G.Adj S U := by
  let V := (S ∪ T ∪ U)ᶜ
  have hc : V.card + U.card = 856 := by
    have h' : (S ∪ T ∪ U).card ≤ 3250 := by
      simpa [Node] using (Finset.card_le_univ (S ∪ T ∪ U))
    rw [card_union_of_disjoint su,card_union_of_disjoint st] at h'
    unfold V
    rw [card_compl,card_union_of_disjoint su,card_union_of_disjoint st]
    rw [show Fintype.card Node = 3250 from Fintype.card_fin _]
    omega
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
  have high := tangent (row G.Adj S) T 7
  have v := excess (row G.Adj S) V
  rw [partition_four S T U V st su rfl (fun v => row G.Adj S v*row G.Adj S v),
      Nat.mul_add] at m
  rw [partition_four S T U V st su rfl (row G.Adj S)] at tot
  unfold between
  omega

/-- Alpha is the total number of absolute points, including the eight in the small plane.
The hypothesis is the sum-of-squares estimate on all nonabsolute points. -/
theorem absolute_bound (a : ℕ) (sq : (49*(a+8))^2 ≤ (2451:ℕ)*(48*(a+8)+(a+8)^2) -
    (a+8)*(48*(a+8)+(a+8)^2)) : a ≤ 336 := by
  by_contra! ha
  have e : 0 < (49*(a+8))^2 := by positivity
  have b : (49*(a+8))^2 + (a+8)*(48*(a+8)+(a+8)^2) ≤
      2451*(48*(a+8)+(a+8)^2) := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 337 ≤ a by omega)
  rw [hk] at b
  have hp : 0 < (337+k+8)*(k+1)*(337+k+350) := by positivity
  nlinarith only [b,hp]

/-- E counts retained source edges including the internal matchings.
The last two inequalities encode the edge-disjoint triangles and the cap
on retained edges incident with an absolute vertex. -/
theorem arbitrary (G : SimpleGraph Node) [DecidableRel G.Adj] (ok : IsMoore 57 G)
    (S T : Finset Node) (st : Disjoint S T) (size : S.card + T.card = 2394)
    (m : S.card ≤ 336) (r : S.card % 14 = 0)
    (E : ℕ) (tri : 2*E ≤ 78890+31*S.card)
    (inc : 2*E + 65*S.card ≤ 78890 + 2*between G.Adj S T) : E ≤ 44277 := by
  have v := cut G ok S T ∅ st (by simp) size
  simp only [card_empty,sum_empty,between] at v
  unfold between at inc
  rcases (show S.card ≤ 308 ∨ S.card = 322 ∨ S.card = 336 by omega) with h|h|h
  · omega
  · rw [h] at v inc
    omega
  · rw [h] at v inc
    omega

theorem aligned (G : SimpleGraph Node) [DecidableRel G.Adj] (ok : IsMoore 57 G)
    (S T U : Finset Node) (st : Disjoint S T) (su : Disjoint (S ∪ T) U)
    (size : S.card + T.card = 2394) (u : U.card = 58)
    (m : S.card ≤ 336) (r : S.card % 14 = 0)
    (p : between G.Adj S U = S.card)
    (q : S.card * S.card ≤ 49*(∑ v ∈ U, row G.Adj S v * row G.Adj S v))
    (eq : S.card = 336 → 2352 ≤ (∑ v ∈ U, row G.Adj S v * row G.Adj S v))
    (E : ℕ) (tri : E ≤ 38416+16*S.card)
    (inc : E + 32*S.card ≤ 38416 + between G.Adj S T) : E ≤ 43320 := by
  have b := cut G ok S T U st su size
  rw [u,p] at b
  rcases (show S.card ≤ 294 ∨ S.card = 308 ∨ S.card = 322 ∨ S.card = 336 by omega)
      with h|h|h|h
  · omega
  · rw [h] at b inc q
    omega
  · rw [h] at b inc q
    omega
  · specialize eq h
    rw [h] at b inc
    omega
#print axioms cut
#print axioms absolute_bound
#print axioms arbitrary
#print axioms aligned
end BaerUniform
