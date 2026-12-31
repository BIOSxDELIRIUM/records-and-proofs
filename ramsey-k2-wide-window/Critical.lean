import Results
import Circulant
import ScalarBand

namespace BiRamsey.Ordinary
open Completion SumColour

/-- A symmetric binary packing matrix suffices for sharpness, allowing
    arbitrary diagonal entries and without cyclic assumptions. -/
theorem sharpPacking (r b m n : Nat) (lo : 3≤r) (hi : r≤b) (prod : r*b=m^2+1)
    {M : Nat → Nat → Nat} (p : Packing M (List.range (r+b+2*m)) (r+m) r) :
    Forced n (r+1) (b+1) ↔ r+b+2*m+1≤n := by
  obtain ⟨G,h,_⟩ := (existence (L:=List.range (r+b+2*m)) (r:=r) (b:=b) (m:=m)
    List.length_range).mpr ⟨M,p⟩
  refine ⟨?_,square_plus_one r b m n lo hi prod⟩
  intro forced
  apply Nat.le_of_not_lt;intro below
  exact lower G h (show n≤r+b+2*m by omega) forced

theorem fromMask {n mask k r : Nat} (h : Design n mask k r) :
    Packing (inc n mask) (List.range n) k r := by
  refine ⟨List.nodup_range,?_,incSym n mask,fun _ hi => rowTotal h (List.mem_range.mp hi),
    fun _ hi _ hj ne => overlapCap h (List.mem_range.mp hi) (List.mem_range.mp hj) ne⟩
  intro i j;unfold inc;have := bitValue mask (shift n i j);omega

/-- The second lower example also passes through the general matrix route. -/
theorem packed35 (n : Nat) : Forced n 6 14 ↔ 35≤n :=
  sharpPacking 5 13 8 n (by decide) (by decide) (by decide) (fromMask design34)

/-- In the restricted class of circulant colourings, the order directly
    below the general upper bound already forces a copy. -/
theorem circulantBound (r b m n : Nat) (lo : 3≤r) (hi : r≤b) (prod : r*b=m^2+1)
    (size : n=r+b+2*m) (G : Colour Nat)
    (translation : ∀ x<n, ∀ y<n, G.a (shift n x y) x=G.a 0 y) :
    HasK2 G.a (List.range n) (r+1) ∨ HasK2 G.b (List.range n) (b+1) := by
  by_cases red : HasK2 G.a (List.range n) (r+1)
  · exact Or.inl red
  refine Or.inr (Classical.byContradiction ?_)
  intro blue
  have p := (caps_iff G _ List.nodup_range r b).mpr ⟨red,blue⟩
  exact noCirculant G lo (by omega) size prod p translation

end BiRamsey.Ordinary

#print axioms BiRamsey.Ordinary.sharpPacking
#print axioms BiRamsey.Ordinary.fromMask
#print axioms BiRamsey.Ordinary.packed35
#print axioms BiRamsey.Ordinary.circulantBound
