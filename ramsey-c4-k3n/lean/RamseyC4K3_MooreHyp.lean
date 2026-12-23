import RamseyC4K3_Local

/-!
# Theorem C: the hypotheses on a good graph with `(q+1)²` vertices
-/

namespace MooreC

/-- Standing hypotheses: no `C4`, no `K_{3,q^2-q+1}` in the complement (in the form
`|U(T)| ≥ 3q-2` for all triples `T`), `|V| = (q+1)^2`, `q ≥ 3`. -/
structure Hyp {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (q : ℕ) : Prop extends LocalCount.C4Free adj where
  bigU : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 3 * q ≤ (LocalCount.U3 adj a b c).card + 2
  q3 : 3 ≤ q
  card : Fintype.card V = q * q + 2 * q + 1

end MooreC
