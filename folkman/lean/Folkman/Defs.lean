module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Order.Lattice.Nat

/-!
# Edge Folkman numbers: definitions
-/

@[expose] public section

namespace Folkman

/-- `G → (a, b)`: for every colouring `c` of the edges with two colours, `true` (red) and `false`
(blue), there is a clique with `a` vertices all whose edges are red or a clique with `b` vertices
all whose edges are blue. (The colouring is defined on all pairs; only the edges of `G` matter.) -/
def Arrows {V : Type*} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ c : Sym2 V → Bool,
    (∃ s : Finset V, G.IsNClique a s ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → c s(u, v) = true) ∨
    (∃ s : Finset V, G.IsNClique b s ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → c s(u, v) = false)

/-- The edge Folkman number `F_e(a, b; q)`: the least number of vertices of a graph without a clique
with `q` vertices that arrows `(a, b)`. -/
noncomputable def edgeFolkman (a b q : ℕ) : ℕ :=
  sInf {n | ∃ G : SimpleGraph (Fin n), G.CliqueFree q ∧ Arrows G a b}

/-- `K_m + H`, all edges between the two parts are present. -/
def joinComplete (m : ℕ) {W : Type*} (H : SimpleGraph W) : SimpleGraph (Fin m ⊕ W) where
  Adj
    | .inl u, .inl v => u ≠ v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => H.Adj x y
  symm := ⟨by
    rintro (u | x) (v | y) h
    · exact Ne.symm h
    · trivial
    · trivial
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    rintro (u | x) h
    · exact h rfl
    · exact H.loopless.irrefl x h⟩

/-- `C_5 + ... + C_5` with `k` pentagons. -/
def pentagons (k : ℕ) : SimpleGraph (Fin k × Fin 5) where
  Adj x y := x.1 ≠ y.1 ∨ (SimpleGraph.cycleGraph 5).Adj x.2 y.2
  symm := ⟨by
    rintro x y (h | h)
    · exact Or.inl (Ne.symm h)
    · exact Or.inr (SimpleGraph.Adj.symm h)⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact h rfl
    · exact SimpleGraph.irrefl _ h⟩

/-- The graph `K_m + C_5 + ... + C_5` with `k` pentagons. -/
abbrev pentagonJoin (m k : ℕ) : SimpleGraph (Fin m ⊕ Fin k × Fin 5) := joinComplete m (pentagons k)

end Folkman
