import Core
import Embedding

/- A cyclic sum construction. Diagonal entries are discarded after
   completing the incidence matrix, so regularity is unnecessary. -/
namespace BiRamsey.SumColour

def shift (n d x : Nat) := if d+x<n then d+x else d+x-n

theorem shiftSym (n d x : Nat) : shift n d x=shift n x d := by
  unfold shift;rw [Nat.add_comm]

theorem shiftBound {n d x : Nat} (hd : d<n) (hx : x<n) : shift n d x<n := by
  unfold shift;split <;> omega

theorem injective {n d x y : Nat} (hx : x<n) (hy : y<n)
    (eq : shift n d x=shift n d y) : x=y := by
  unfold shift at eq;split at eq <;> split at eq <;> omega

theorem noDup {n d : Nat} {L : List Nat} (nd : L.Nodup)
    (sub : L ⊆ List.range n) : (L.map (shift n d)).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons i L ih =>
    have h := List.nodup_cons.mp nd
    have t : L ⊆ List.range n := fun _ h => sub (by simp [h])
    refine List.nodup_cons.mpr ⟨?_,ih h.2 t⟩
    intro he
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp he
    have e := injective (List.mem_range.mp (t hu))
      (List.mem_range.mp (sub (show i ∈ i::L by simp))) eq
    exact h.1 (e ▸ hu)

theorem permutation {n d : Nat} (hd : d<n) :
    ((List.range n).map (shift n d)).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup (noDup (n:=n) (d:=d) List.nodup_range (fun _ h => h))
    List.nodup_range).mpr
  intro x
  rw [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact shiftBound hd (List.mem_range.mp hy)
  intro hx
  by_cases h : d≤x
  · refine ⟨x-d,List.mem_range.mpr (by omega),?_⟩
    unfold shift;split <;> omega
  refine ⟨n+x-d,List.mem_range.mpr (by omega),?_⟩
  unfold shift;split <;> omega

theorem offset {n x y : Nat} (hx : x<n) (hy : y<n) (ne : x≠y) :
    ∃ d, 0<d ∧ d<n ∧ ∀ j, j<n → shift n d (shift n x j)=shift n y j := by
  by_cases h : x≤y
  · refine ⟨y-x,by omega,by omega,?_⟩
    intro j hj
    unfold shift;split <;> split <;> split <;> omega
  refine ⟨n+y-x,by omega,by omega,?_⟩
  intro j hj
  unfold shift;split <;> split <;> split <;> omega

theorem translated {n d : Nat} (hd : d<n) (f : Nat → Nat) :
    S (List.range n) (fun i => f (shift n d i)) = S (List.range n) f := by
  have h := Adaptive.nperm (permutation hd) f
  unfold S at h;rw [List.map_map] at h;exact h

def bit (mask x : Nat) : Nat := (mask >>> x)%2
def inc (n mask i j : Nat) := bit mask (shift n i j)
def overlap (n mask d : Nat) :=
  S (List.range n) (fun j => bit mask j * bit mask (shift n d j))

abbrev Design (n mask k r : Nat) :=
  S (List.range n) (bit mask)=k ∧
    (List.range n).all (fun d => decide (d=0 ∨ overlap n mask d ≤ r)) = true

theorem bitValue (mask x : Nat) : bit mask x=0 ∨ bit mask x=1 := by unfold bit;omega

theorem incSym (n mask i j : Nat) : inc n mask i j = inc n mask j i := by
  unfold inc;rw [shiftSym]

variable {n mask k r b : Nat}
theorem rowTotal (h : Design n mask k r) {i : Nat} (hi : i<n) :
    degree (inc n mask) (List.range n) i=k := (translated hi (bit mask)).trans h.1

theorem overlapCap (h : Design n mask k r) {i j : Nat} (hi : i<n) (hj : j<n)
    (ne : i≠j) : pair (inc n mask) (List.range n) i j ≤ r := by
  obtain ⟨d,hd,dn,eq⟩ := offset hi hj ne
  have he : d=0 ∨ overlap n mask d ≤ r :=
    of_decide_eq_true (List.all_eq_true.mp h.2 d (List.mem_range.mpr dn))
  have hc := he.resolve_left (by omega)
  have hu : pair (inc n mask) (List.range n) i j = overlap n mask d := by
    unfold overlap;rw [←translated hi]
    apply congr; intro z hz;unfold inc;rw [eq z (List.mem_range.mp hz)]
  rw [hu];exact hc

def dual (n mask i j : Nat) := 1-inc n mask i j
theorem dualCap (h : Design n mask k r) (lim : n+r≤b+2*k) {i j : Nat}
    (hi : i<n) (hj : j<n) (ne : i≠j) :
    pair (dual n mask) (List.range n) i j ≤ b := by
  have eq (x : Nat) (_ : x ∈ List.range n) :
      dual n mask i x * dual n mask j x + inc n mask i x + inc n mask j x =
       1 + inc n mask i x * inc n mask j x := by
    unfold dual inc
    rcases bitValue mask (shift n i x) with he|he <;>
      rcases bitValue mask (shift n j x) with hf|hf <;> rw [he,hf] <;> decide
  have e := congr eq
  rw [add,add,add,const,List.length_range,Nat.one_mul] at e
  have c := overlapCap h hi hj ne
  have t := rowTotal h hi
  have u := rowTotal h hj
  unfold degree at t u
  unfold pair at c ⊢
  omega

def red (n mask i j : Nat) := if j=i then 0 else inc n mask i j
def blue (n mask i j : Nat) := if j=i then 0 else dual n mask i j

def graph (n mask : Nat) : Colour Nat where
  a := red n mask
  b := blue n mask
  sym := by
    intro x y;unfold red
    by_cases e : x=y
    · subst y;rfl
    rw [ite_eq_right e,ite_eq_right (Ne.symm e),incSym]
  split := by
    intro i j
    unfold red blue dual one
    by_cases e : j=i
    · simp [e]
    simp only [e,ite_false,Nat.zero_add]
    unfold inc
    rcases bitValue mask (shift n i j) with h|h <;> rw [h] <;> decide

theorem sumGraph (h : Design n mask k r) (lim : n+r≤b+2*k) :
    Caps (graph n mask) (List.range n) r b := by
  refine ⟨List.nodup_range,?_,?_⟩
  · intro i hi j hj ne
    refine Nat.le_trans ?_ (overlapCap h (List.mem_range.mp hi) (List.mem_range.mp hj) ne)
    apply mono;intro x _
    simp only [graph,red];split <;> split <;> omega
  intro i hi j hj ne
  refine Nat.le_trans ?_ (dualCap h lim (List.mem_range.mp hi) (List.mem_range.mp hj) ne)
  apply mono;intro x _
  simp only [graph,blue];split <;> split <;> omega

end BiRamsey.SumColour

#print axioms BiRamsey.SumColour.shiftSym
#print axioms BiRamsey.SumColour.shiftBound
#print axioms BiRamsey.SumColour.injective
#print axioms BiRamsey.SumColour.noDup
#print axioms BiRamsey.SumColour.permutation
#print axioms BiRamsey.SumColour.offset
#print axioms BiRamsey.SumColour.translated
#print axioms BiRamsey.SumColour.bitValue
#print axioms BiRamsey.SumColour.incSym
#print axioms BiRamsey.SumColour.rowTotal
#print axioms BiRamsey.SumColour.overlapCap
#print axioms BiRamsey.SumColour.dualCap
#print axioms BiRamsey.SumColour.sumGraph
