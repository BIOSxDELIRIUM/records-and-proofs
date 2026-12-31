import RigidMultiplicity
open SimpleGraph Finset Km ThirteenAudit
-- Wrong thresholds and small part.
example (G : SimpleGraph (Fin 3250)) :
    (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2582) ⊑ Gᶜ) ↔
    IsMoore 57 G := rigid13 G
example (G : SimpleGraph (Fin 3250)) :
    (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2580) ⊑ Gᶜ) ↔
    IsMoore 57 G := rigid13 G
example (G : SimpleGraph (Fin 3250)) :
    (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 12) (Fin 2581) ⊑ Gᶜ) ↔
    IsMoore 57 G := rigid13 G
-- Reversing the graph colour or dropping the square-free hypothesis.
example (G : SimpleGraph (Fin 3250)) :
    (¬cycleGraph 4 ⊑ G ∧ ¬completeBipartiteGraph (Fin 13) (Fin 2581) ⊑ G) ↔
    IsMoore 57 G := rigid13 G
example (G : SimpleGraph (Fin 3250)) :
    (¬completeBipartiteGraph (Fin 13) (Fin 2581) ⊑ Gᶜ) ↔ IsMoore 57 G := rigid13 G
-- These numeric changes deliberately fail to reuse the certified statements.
variable {V : Type} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]
example (H : Model g) (S : Finset V) (p : Pack g S) (s : S.card=12) (v : V) :
    181 ≤ (S ∪ doubles g S ∪ touch g (doubles g S) ∪ K4.cl g v)ᶜ.card := finishers H p s v
example (H : Model g) {u v : V} (uv : g u v) :
    ∃ T : Finset V, T.card = 13 ∧ u ∈ T ∧
        (∀ x ∈ T, x ≠ u → x ∉ K4.cl g v) ∧ (cov g T).card = 669 := witness H uv
example (G M : SimpleGraph (Fin 3250)) (m : IsMoore 57 M)
    (sub : ∀ x y, G.Adj x y → M.Adj x y) {u v : Fin 3250}
    (uv : M.Adj u v) (miss : ¬G.Adj u v) :
    ∃ F : Finset (Finset (Fin 3250)), 15121 ≤ F.card ∧ ∀ T ∈ F, T.card=13 ∧
      ∃ R : Finset (Fin 3250), R.card=2581 ∧ ∀ x ∈ T, ∀ y ∈ R, y ≠ x ∧ ¬ G.Adj x y :=
    many13 G M m sub uv miss
