module

public import Folkman.Lower
public import Folkman.Upper

/-!
# `K_7 + Q` does not arrow (3, 5)

`Q` is the complement of the circulant graph with 13 vertices and the distances 1 and 5. N. D. Nenov
asked in 2010 whether `K_7 + Q → (3, 5)`.
-/

@[expose] public section

namespace Folkman

/-- The complement of the circulant graph with 13 vertices and the distances 1 and 5. -/
abbrev graphQ : SimpleGraph (Fin 13) := (SimpleGraph.circulantGraph {1, 5})ᶜ

instance (m : ℕ) {W : Type} (H : SimpleGraph W) [DecidableRel H.Adj] :
    DecidableRel (joinComplete m H).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (u ≠ v))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr x, .inr y => inferInstanceAs (Decidable (H.Adj x y))

/-- The vertices of `K_7 + Q` as numbers: first `K_7`, then `Q`. -/
def numQ : Fin 7 ⊕ Fin 13 → ℕ
  | .inl u => u.val
  | .inr x => 7 + x.val

/-- The red pairs `u < w`, bit `20 * u + w`. -/
def redQ : ℕ := 0x400005000008000400000400027000d28000c000420003118088880b98803312004260c0c400001e

/-- A colouring of the edges of `K_7 + Q`. -/
def colourQ (e : Sym2 (Fin 7 ⊕ Fin 13)) : Bool :=
  e.lift ⟨fun x y => redQ.testBit (20 * numQ x + numQ y) || redQ.testBit (20 * numQ y + numQ x),
    fun _ _ => Bool.or_comm _ _⟩

theorem good_Q : GoodC (joinComplete 7 graphQ) 3 5 colourQ :=
  goodC_of_search ((List.finRange 7).map .inl ++ (List.finRange 13).map .inr)
    (by rintro (u | x) <;> simp) (by decide +kernel) (by decide +kernel)

end Folkman
