import RigidMatching

/-! Complete the twelve-set, meet the cover bound exactly, and make a chosen edge essential. -/
open Finset LocalCount K4 Km OddStep
namespace ThirteenAudit
variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]
variable (H : Model g) {u v z : V} {S : Finset V}
include H

lemma finishers (P : Pack g S) (s : S.card = 12) (v : V) :
    180 ≤ (S ∪ doubles g S ∪ touch g (doubles g S) ∪ cl g v)ᶜ.card := by
  have e := (counts H P).1
  rw [s] at e
  have b : (doubles g S).card = 60 := by omega
  have t := excluded H P s.le
  dsimp only at t
  rw [b,s] at t
  have clv := card_cl H.toC4Free v
  rw [H.reg] at clv
  have subset : S ⊆ touch g (doubles g S) := by
    intro x hx
    have u := (r_limits H P x).2 hx
    exact memT.mpr (by omega)
  have sub : S ∪ doubles g S ∪ touch g (doubles g S) ⊆
      doubles g S ∪ touch g (doubles g S) := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · rcases mem_union.mp a with c|c
      · exact mem_union_right _ (subset c)
      exact mem_union_left _ c
    exact mem_union_right _ a
  have y := (card_le_card sub).trans (card_union_le _ _)
  have w := card_union_le (S ∪ doubles g S ∪ touch g (doubles g S)) (cl g v)
  have f := card_compl_add_card (S ∪ doubles g S ∪ touch g (doubles g S) ∪ cl g v)
  rw [H.size] at f
  omega

lemma overlap (P : Pack g S) (zn : z ∉ S) (zb : z ∉ doubles g S)
    (zt : z ∉ touch g (doubles g S)) :
    (cl g z ∩ cov g S).card = S.card := by
  have asInd {x : V} (b : x ∉ doubles g S) :
      degIn g S x = if x ∈ touch g S then 1 else 0 := by
    have t := P.two x
    have u : degIn g S x ≠ 2 := fun e => b (memD.mpr e)
    split
    · next h => have := memT.mp h; omega
    · next h => exact degZero.mpr (avoidT.mp h)
  have q : (∑ x ∈ nb g z, degIn g S x) = degIn g (touch g S) z := by
    unfold degIn
    rw [←indSum]
    exact sum_congr rfl (fun x hx => asInd (fun h => avoidT.mp zt x h (mem_nb.mp hx)))
  have f := localCount H S z
  rw [ite_eq_right zn,add_zero,q,asInd zb] at f
  rw [coverTouch H P,clr H.toC4Free]
  exact f

lemma finishAt (P : Rooted g u v S) (s : S.card = 12)
    (h : z ∈ (S ∪ doubles g S ∪ touch g (doubles g S) ∪ cl g v)ᶜ) :
    (insert z S).card = 13 ∧ u ∈ insert z S ∧
      (∀ x ∈ insert z S, x ≠ u → x ∉ cl g v) ∧ (cov g (insert z S)).card = 670 := by
  have n := mem_compl.mp h
  simp only [mem_union,not_or] at n
  obtain ⟨⟨⟨zn,zb⟩,zt⟩,zv⟩ := n
  refine ⟨?_,mem_insert_of_mem P.root,?_,?_⟩
  · rw [card_insert_of_notMem zn,s]
  · intro x hx e
    rcases mem_insert.mp hx with rfl|hx
    · exact zv
    exact P.unique x hx e
  · rw [cov_insert]
    obtain ⟨a,b⟩ := counts H P.toPack
    rw [s] at a b
    have u := card_union_add_card_inter (cl g z) (cov g S)
    rw [overlap H P.toPack zn zb zt,s,card_cl H.toC4Free,H.reg] at u
    omega

theorem witness (uv : g u v) :
    ∃ T : Finset V, T.card = 13 ∧ u ∈ T ∧
        (∀ x ∈ T, x ≠ u → x ∉ cl g v) ∧ (cov g T).card = 670 := by
  obtain ⟨S,P,s⟩ := twelve H uv
  obtain ⟨z,h⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide) (finishers H P.toPack s v))
  exact ⟨_,finishAt H P s h⟩

lemma loss (uv : g u v) {f : V → V → Prop} [DecidableRel f]
    (le : ∀ x y, f x y → g x y) (miss : ¬f u v) {T : Finset V}
    (r : u ∈ T) (unique : ∀ x ∈ T, x ≠ u → x ∉ cl g v) (c : (cov g T).card = 670) :
    v ∉ T ∧ (cov f T).card ≤ 669 := by
  have absent : v ∉ cov f T := by
    intro hv
    obtain ⟨x,hx,p⟩ := mem_biUnion.mp hv
    by_cases e : x=u
    · subst x
      exact miss ((mem_cl.mp p).resolve_left (H.toC4Free.ne_of_adj uv).symm)
    apply unique x hx e
    apply mem_cl.mpr
    rcases mem_cl.mp p with eq|a
    · exact Or.inl eq.symm
    exact Or.inr (H.symm _ _ (le x v a))
  have inc : insert v (cov f T) ⊆ cov g T := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_biUnion.mpr ⟨u,r,mem_cl.mpr (Or.inr uv)⟩
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨x,hx,mem_cl.mpr ((mem_cl.mp e).imp_right (le _ _))⟩
  have k := card_le_card inc
  rw [card_insert_of_notMem absent,c] at k
  exact ⟨fun hv => absent (subset_cov _ hv),by omega⟩

theorem missing (uv : g u v) {f : V → V → Prop} [DecidableRel f]
    (le : ∀ x y, f x y → g x y) (miss : ¬f u v) :
    ∃ T : Finset V, T.card = 13 ∧ (cov f T).card ≤ 669 := by
  obtain ⟨T,t,r,unique,c⟩ := witness H uv
  exact ⟨T,t,(loss H uv le miss r unique c).2⟩

end ThirteenAudit
