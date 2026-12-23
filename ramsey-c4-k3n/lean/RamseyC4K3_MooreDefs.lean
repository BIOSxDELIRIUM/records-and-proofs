import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Moore graphs of diameter 2

`MooreExists d` says: there is a `d`-regular graph on `d^2+1` vertices without triangles and
without 4-cycles, i.e. a Moore graph of diameter 2 and degree `d` (for `d ≥ 2`).
-/

/-- a `d`-regular graph on `d² + 1` vertices without triangles and without 4-cycles exists -/
def MooreExists (d : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin (d ^ 2 + 1)), (∀ v, (Set.ncard (G.neighborSet v)) = d) ∧
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)

/-- `G` is a Moore graph of diameter 2 and degree `d`: `d`-regular on `d²+1` vertices, without
triangles and without 4-cycles. -/
def IsMoore (d : ℕ) (G : SimpleGraph (Fin (d ^ 2 + 1))) : Prop :=
  (∀ v, (Set.ncard (G.neighborSet v)) = d) ∧
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)

theorem mooreExists_iff {d : ℕ} : MooreExists d ↔ ∃ G, IsMoore d G := Iff.rfl

/-- A Moore graph may be given as a relation on any type in bijection with `Fin (d²+1)`. -/
theorem exists_isMoore_of_rel {W : Type*} [Fintype W] {d : ℕ} (e : W ≃ Fin (d ^ 2 + 1))
    (adj : W → W → Prop) [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hreg : ∀ x, (Finset.univ.filter (adj x)).card = d)
    (htri : ∀ a b c, adj a b → adj b c → ¬ adj c a)
    (hC4 : ∀ a b c d, a ≠ c → b ≠ d → adj a b → adj b c → adj c d → ¬ adj d a) :
    ∃ G : SimpleGraph (Fin (d ^ 2 + 1)), IsMoore d G ∧ ∀ x y, G.Adj (e x) (e y) ↔ adj x y := by
  refine ⟨{ Adj := fun x y => adj (e.symm x) (e.symm y)
            symm := ⟨fun x y h => hsymm _ _ h⟩
            loopless := ⟨fun x h => hirr _ h⟩ }, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    have h1 : {y | adj (e.symm v) (e.symm y)} =
        (((Finset.univ.filter (adj (e.symm v))).map e.toEmbedding : Finset _) : Set _) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · intro h
        exact ⟨e.symm y, h, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        rw [e.symm_apply_apply]
        exact hx
    change Set.ncard {y | adj (e.symm v) (e.symm y)} = d
    rw [h1, Set.ncard_coe_finset, Finset.card_map, hreg]
  · exact fun a b c h1 h2 => htri _ _ _ h1 h2
  · exact fun a b c d' hac hbd h1 h2 h3 =>
      hC4 _ _ _ _ (e.symm.injective.ne hac) (e.symm.injective.ne hbd) h1 h2 h3
  · intro x y
    change adj (e.symm (e x)) (e.symm (e y)) ↔ adj x y
    rw [e.symm_apply_apply, e.symm_apply_apply]
