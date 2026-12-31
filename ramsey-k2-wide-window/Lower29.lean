import Embedding
import Shift
/- Four copies of Z/7 and a fixed point. These differences are an exact
   encoding of Alejandro Zarco's archived K29 witness (colour 2 here is red).
   Git blob 7d64f7ce9e5dc396240a784ad571d1b2178fed33. -/
namespace BiRamsey
namespace Zarco29

def step : Nat → Nat → List Nat
  | 0, 0 => [1,6]
  | 0, 1 => [2,5,6]
  | 0, 2 => [1,2,4,6]
  | 0, 3 => [1]
  | 1, 1 => [2,5]
  | 1, 2 => [6]
  | 1, 3 => [0,4,5,6]
  | 2, 2 => [2,3,4,5]
  | 2, 3 => [2,5,6]
  | 3, 3 => [1,3,4,6]
  | _, _ => []

def arc (x y : Nat) : Bool :=
  if y == 28 then x < 14
  else (step (x/7) (y/7)).contains ((7 + y%7 - x%7)%7)

def red (x y : Nat) : Nat :=
  if x < y then if arc x y then 1 else 0
  else if y < x then if arc y x then 1 else 0
  else 0

def blue (x y : Nat) : Nat := 1 - one x y - red x y

theorem symmetric (i j : Nat) : red i j = red j i := by
  unfold red
  by_cases h : i < j
  · simp [h, Nat.not_lt_of_le (Nat.le_of_lt h)]
  · by_cases q : j < i
    · simp [q, h]
    · simp [q, h]

theorem partitions (i j : Nat) : one i j + (red i j + blue i j) = 1 := by
  unfold blue red one
  split <;> split <;> split <;> first | omega | split <;> omega

def graph : Colour Nat := ⟨red, blue, symmetric, partitions⟩
def vertices : List Nat := List.range 29
def valid (x y : Nat) : Bool :=
  if x = y then true
  else decide (pair graph.a vertices x y ≤ 5 ∧ pair graph.b vertices x y ≤ 10)



set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

abbrev rise := rotateAt 7 28

theorem perm : (vertices.map rise).Perm vertices := by decide +kernel

theorem action : vertices.all (fun i => vertices.all (keeps graph rise i))=true := by
  decide +kernel

theorem baseRow {x : Nat} (ok : vertices.all (valid x)=true) :
    Ready graph vertices 5 10 x := by
  intro y hy ne
  have h := List.all_eq_true.mp ok y hy
  simpa [valid,ne] using h

theorem row_0 : vertices.all (valid 0) = true := by decide +kernel
theorem row_7 : vertices.all (valid 7) = true := by decide +kernel
theorem row_14 : vertices.all (valid 14) = true := by decide +kernel
theorem row_21 : vertices.all (valid 21) = true := by decide +kernel
theorem row_28 : vertices.all (valid 28) = true := by decide +kernel

theorem everyRow (i : Nat) (hi : i ∈ vertices) : Ready graph vertices 5 10 i := by
  have lt := List.mem_range.mp hi
  clear hi
  induction i with
  | zero => exact baseRow row_0
  | succ i ih =>
    have alt : rise i=i+1 ∨ i+1=7 ∨ i+1=14 ∨ i+1=21 ∨ i+1=28 := by
      unfold rise rotateAt;split <;> first | omega | split <;> omega
    rcases alt with e|e|e|e|e
    · have hx : i ∈ vertices := List.mem_range.mpr (by omega)
      rw [←e]
      exact stepRow perm action hx (ih (by omega))
    · rw [e];exact baseRow row_7
    · rw [e];exact baseRow row_14
    · rw [e];exact baseRow row_21
    · rw [e];exact baseRow row_28

theorem limits (i : Nat) (hi : i ∈ vertices) (j : Nat) (hj : j ∈ vertices) (ne : i ≠ j) :
    pair graph.a vertices i j ≤ 5 ∧ pair graph.b vertices i j ≤ 10 := by
  exact everyRow i hi j hj ne

theorem certified : Caps graph vertices 5 10 :=
  ⟨List.nodup_range, fun i hi j hj h => (limits i hi j hj h).1,
    fun i hi j hj h => (limits i hi j hj h).2⟩

end Zarco29

/-- This is the lower bound R(K₂,₆, K₂,₁₁) ≥ 30, with actual subgraph witnesses. -/
theorem lower29 :
    ∃ (G : Colour Nat) (l : List Nat), l.Nodup ∧ l.length = 29 ∧
      ¬ HasK2 G.a l 6 ∧ ¬ HasK2 G.b l 11 := by
  exact ⟨Zarco29.graph, Zarco29.vertices, List.nodup_range, List.length_range,
    (caps_iff _ _ List.nodup_range 5 10).mp Zarco29.certified⟩

end BiRamsey

#print axioms BiRamsey.Zarco29.symmetric
#print axioms BiRamsey.Zarco29.partitions
#print axioms BiRamsey.Zarco29.perm
#print axioms BiRamsey.Zarco29.action
#print axioms BiRamsey.Zarco29.baseRow
#print axioms BiRamsey.Zarco29.row_0
#print axioms BiRamsey.Zarco29.row_7
#print axioms BiRamsey.Zarco29.row_14
#print axioms BiRamsey.Zarco29.row_21
#print axioms BiRamsey.Zarco29.row_28
#print axioms BiRamsey.Zarco29.everyRow
#print axioms BiRamsey.Zarco29.limits
#print axioms BiRamsey.Zarco29.certified
#print axioms BiRamsey.lower29
