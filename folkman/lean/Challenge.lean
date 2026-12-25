module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Order.Lattice.Nat

/-!
# The edge Folkman numbers F_e(3,5;13) = 18 and F_e(4,4;17) = 22

`G → (a, b)` means: every colouring of the edges of `G` in red and blue contains a red `K_a` or a
blue `K_b`. The edge Folkman number `F_e(a, b; q)` is the least number of vertices of a graph
without `K_q` such that `G → (a, b)`. The upper bounds are attained by `K_8 + C_5 + C_5` and
`K_12 + C_5 + C_5`, where `+` is the join of graphs. C. A. Wood found the first
value in 2013 with a SAT solver; for the second the bounds 22 to 25 were known.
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

/-- The complement of the circulant graph with 13 vertices and the distances 1 and 5. -/
abbrev graphQ : SimpleGraph (Fin 13) := (SimpleGraph.circulantGraph {1, 5})ᶜ

/-- `K_8 + C_5 + C_5 → (3, 5)`. N. Kolev wrote in 2008 that nobody had been able to check this;
C. A. Wood did it in 2013 with a SAT solver. -/
theorem arrows_K8_C5_C5 : Arrows (pentagonJoin 8 2) 3 5 := by
  sorry

/-- `K_12 + C_5 + C_5 → (4, 4)`. -/
theorem arrows_K12_C5_C5 : Arrows (pentagonJoin 12 2) 4 4 := by
  sorry

/-- The edge Folkman number `F_e(3, 5; 13)` is 18. -/
theorem edgeFolkman_3_5_13 : edgeFolkman 3 5 13 = 18 := by
  sorry

/-- The edge Folkman number `F_e(4, 4; 17)` is 22. -/
theorem edgeFolkman_4_4_17 : edgeFolkman 4 4 17 = 22 := by
  sorry

/-- `K_7 + Q` does not arrow `(3, 5)`; this answers a question of N. D. Nenov (2010). -/
theorem not_arrows_K7_Q : ¬ Arrows (joinComplete 7 graphQ) 3 5 := by
  sorry

end Folkman
