module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Defs
import ClosedCycles.All

/-!
# The cycle with 14 vertices has no closed labeling

A closed labeling of the cycle with `n` vertices gives distinct elements of GF(2^d) to its vertices
such that the sums along the edges are again exactly these elements. R. E. Jamison and D. Zheng (On
closed cycles in GF(2^d), 1992) settled all `n` except `n = 14`.
-/

public section

/-- The cycle with 14 vertices has no closed labeling: if `G` is an abelian group in which every
element is its own inverse (for example the additive group of GF(2^d)), and the labels
`x 0, ..., x 13` are distinct, then the sums `x i + x (i + 1)` along the edges are not again exactly
these labels. (Indices are taken modulo 14.) -/
theorem no_closed_labeling_14 {G : Type*} [AddCommGroup G] (h : ∀ g : G, g + g = 0)
    (x : Fin 14 → G) (hx : Function.Injective x) :
    Set.range (fun i => x i + x (i + 1)) ≠ Set.range x := 
  fun hr => ClosedCycles.top_dead ⟨h, hx, hr⟩
