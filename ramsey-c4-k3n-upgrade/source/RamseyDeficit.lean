import RamseyDeficitFill
import RamseyC4K3_Sharp
import RamseyC4K3_MooreHoffmanSingletonTheorem
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A search stopping rule at Moore order. Low total degree deficit forces a unique
completion. A constructive rule using any valid anchors is certified separately. -/

namespace MooreRepair
open Finset LocalCount NearMoore

namespace Frame
variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]
    {k : ℕ} {w : V → V} (H : Frame g k w)
include H

lemma no_tri {x y z : V} (xy : fill g w x y) (yz : fill g w y z) (zx : fill g w z x) : False := by
  have ne : x ≠ y := fun h => H.irreflexive y (h ▸ xy)
  have he := H.all_walks x y
  have pos := card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_nb.mpr (H.symmetric zx),mem_nb.mpr yz⟩⟩
  simp only [walks,xy,ite_true,ite_eq_right ne] at he
  omega

lemma no_four {a b c d : V} (ac : a ≠ c) (bd : b ≠ d) (ab : fill g w a b) (bc : fill g w b c)
    (cd : fill g w c d) (da : fill g w d a) : False := by
  have he := H.all_walks a c
  have h2 : 1 < (nb (fill g w) a ∩ nb (fill g w) c).card :=
    one_lt_card.mpr ⟨b,mem_inter.mpr ⟨mem_nb.mpr ab,mem_nb.mpr (H.symmetric bc)⟩,
      d,mem_inter.mpr ⟨mem_nb.mpr (H.symmetric da),mem_nb.mpr cd⟩,bd⟩
  simp only [walks,ite_eq_right ac] at he
  omega

/-- The formula describes the output on the input labelling. -/
theorem recover (e : V ≃ Fin (k^2+1)) :
    ∃ M : SimpleGraph (Fin (k^2+1)), IsMoore k M ∧
      ∀ x y, M.Adj (e x) (e y) ↔ (g x y ∨ y ∈ far g (w x)) := by
  exact exists_isMoore_of_rel e (fill g w) (fun _ _ h => H.symmetric h)
    H.irreflexive H.regular (fun _ _ _ h₁ h₂ => H.no_tri h₁ h₂)
    (fun _ _ _ _ h₁ h₂ h₃ h₄ h₅ => H.no_four h₁ h₂ h₃ h₄ h₅)

end Frame

variable {k : ℕ} {g : Fin (k^2+1) → Fin (k^2+1) → Prop} [DecidableRel g]
    {w : Fin (k^2+1) → Fin (k^2+1)}

theorem Frame.forced (H : Frame g k w) {M : SimpleGraph (Fin (k^2+1))}
    (hm : IsMoore k M) (hsub : ∀ x y, g x y → M.Adj x y) (x y : Fin (k^2+1)) :
    M.Adj x y ↔ fill g w x y := by
  classical
  have sub : nb M.Adj x ⊆ nb (fill g w) x := by
    intro z hz
    rw [mem_nb] at hz ⊢
    by_cases e : g x z
    · exact Or.inl e
    have ex := H.sees x
    have hzx : z ≠ w x := fun h => e (h.symm ▸ H.flip ex)
    refine Or.inr (mem_far.mpr ⟨hzx,?_,?_⟩)
    · intro h
      exact hm.2.1 (w x) x z (hsub _ _ ex) hz (hsub _ _ h).symm
    · intro u hu huz
      have hxu : x ≠ u := by rintro rfl; exact e huz
      exact hm.2.2 (w x) x z u hzx.symm hxu (hsub _ _ ex) hz (hsub _ _ huz).symm (hsub _ _ hu).symm
  have eq : nb M.Adj x = nb (fill g w) x := by
    apply eq_of_subset_of_card_le sub
    rw [card_nb_eq_ncard,hm.1]
    exact (H.regular x).le
  simpa only [mem_nb] using (show y ∈ nb M.Adj x ↔ y ∈ nb (fill g w) x by rw [eq])

theorem unique_of_anchors (H : Partial g k)
    (h : ∀ v, ∃ u, Anchor g k v u) :
    ∃! M : SimpleGraph (Fin (k^2+1)), IsMoore k M ∧ ∀ x y, g x y → M.Adj x y := by
  choose a ha using h
  have K : Frame g k a := ⟨H,ha⟩
  obtain ⟨M,hm,he⟩ := K.recover (Equiv.refl _)
  change ∀ x y, M.Adj x y ↔ fill g a x y at he
  refine ⟨M,⟨hm,fun x y e => (he x y).mpr (Or.inl e)⟩,?_⟩
  rintro M' ⟨hm',hs⟩
  apply SimpleGraph.ext
  funext x y
  apply propext
  exact (K.forced hm' hs x y).trans (he x y).symm

theorem unique_of_deficit (H : Partial g k) (hd : (∑ v, (k - deg g v)) < k) :
    ∃! M : SimpleGraph (Fin (k^2+1)), IsMoore k M ∧ ∀ x y, g x y → M.Adj x y :=
  unique_of_anchors H (H.anchors hd)

/-- A graph-theoretic input condition, independent of any Ramsey bound. -/
def Admissible {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  (∀ x, G.degree x ≤ d) ∧
  (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) ∧
  (∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a)

/-- A unique completion is forced when fewer than k units of degree are missing. -/
theorem complete_of_edges (k : ℕ) (G : SimpleGraph (Fin (k^2+1))) [DecidableRel G.Adj]
    (ok : Admissible G k) (he : (k^2+1)*k < 2*G.edgeFinset.card+k) :
    ∃! M : SimpleGraph (Fin (k^2+1)), IsMoore k M ∧ G ≤ M := by
  have hd : ∀ x, deg G.Adj x = G.degree x := by
    intro x
    unfold deg
    rw [card_nb_eq_ncard,SimpleGraph.ncard_neighborSet]
  have H : Partial G.Adj k :=
    ⟨⟨fun _ _ h => h.symm,fun _ => G.irrefl,ok.2.2⟩,fun h₁ h₂ => ok.2.1 _ _ _ h₁ h₂,
      fun x => (hd x).trans_le (ok.1 x),by rw [Fintype.card_fin,sq]⟩
  have eq : (∑ v, (k - deg G.Adj v)) + 2 * G.edgeFinset.card = (k^2+1)*k := by
    rw [← G.sum_degrees_eq_twice_card_edges,← sum_add_distrib]
    have t : ∀ v, k - deg G.Adj v + G.degree v = k :=
      fun v => by rw [hd]; exact Nat.sub_add_cancel (ok.1 v)
    simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  obtain ⟨M,⟨hm,hs⟩,uniq⟩ := unique_of_deficit H (by omega)
  exact ⟨M,⟨hm,fun _ _ e => hs _ _ e⟩,fun M' h => uniq M' ⟨h.1,fun _ _ e => h.2 e⟩⟩

/-- On 3,250 vertices a partial construction with at least 92,597 edges suffices. -/
theorem complete_57 (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj]
    (ok : Admissible G 57) (he : 92597 ≤ G.edgeFinset.card) :
    ∃! M : SimpleGraph (Fin 3250), IsMoore 57 M ∧ G ≤ M :=
  complete_of_edges 57 G ok (by
    change 185250 < 2*G.edgeFinset.card + 57
    omega)

/-- Search can stop at a certified threshold, with no assumption on the automorphism group. -/
theorem threshold_57 :
    (∃ G : SimpleGraph (Fin 3250), ∃ _ : DecidableRel G.Adj,
       Admissible G 57 ∧ 92597 ≤ G.edgeFinset.card) ↔ MooreExists 57 := by
  classical
  constructor
  · rintro ⟨G,hdec,hG,he⟩
    obtain ⟨M,⟨hm,-⟩,-⟩ := complete_57 G hG he
    exact ⟨M,hm⟩
  · rintro ⟨G,hd,h₃,h₄⟩
    have hdeg : ∀ x, G.degree x = 57 := by
      intro x
      rw [← SimpleGraph.ncard_neighborSet]
      exact hd x
    refine ⟨G,inferInstance,⟨fun x => (hdeg x).le,h₃,h₄⟩,?_⟩
    have he := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at he
    norm_num at he
    omega

/-- In every degree excluded by Hoffman–Singleton, the top edge counts cannot occur. -/
theorem forced_gap (k : ℕ) (hk : 4 ≤ k) (ne7 : k ≠ 7) (ne57 : k ≠ 57)
    (G : SimpleGraph (Fin (k^2+1))) [DecidableRel G.Adj] (ok : Admissible G k) :
    2*G.edgeFinset.card+k ≤ (k^2+1)*k := by
  by_contra! h
  obtain ⟨M,⟨hm,-⟩,-⟩ := complete_of_edges k G ok h
  have t : MooreExists k := ⟨M,hm⟩
  have := t.degree
  omega

#print axioms unique_of_anchors
#print axioms complete_of_edges
#print axioms complete_57

#print axioms threshold_57
#print axioms forced_gap

end MooreRepair
