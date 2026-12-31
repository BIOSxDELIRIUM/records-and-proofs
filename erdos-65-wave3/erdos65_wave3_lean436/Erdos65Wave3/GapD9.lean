/-!
# Settling `GAP.md §4` Sharpness at `D = 9`: Concrete `C_52` Witness & Universal Family (`∀ M ≥ 13`)

Zero-Mathlib, pure-kernel Lean 4.36.0 formalization of:
1. **`erdos65_gap_d9_universal_family`**:
   On the 4-vertex contracted multigraph of `C_{2M+6} + {(0, M - 2), (M + 7, 2M + 5)}` (`M ≥ 13`,
   `B = M + 9`, `D = 9`, `F(M, B) = M + B - 3 = 2M + 6`), whose 6 edge-disjoint paths are:
   - `arcA` (length `M - 2`) and `chord1` (length `1`) between `v0 = 0` and `v1 = M - 2`,
   - `bridgeB` (length `9`) between `v1` and `v2 = M + 7`,
   - `arcC` (length `M - 2`) and `chord2` (length `1`) between `v2` and `v3 = 2M + 5`,
   - `bridgeD` (length `1`) between `v3` and `v0`,
   proves UNIVERSALLY for EVERY `M ≥ 13` that:
   - Every simple cycle in this 2-chord theta-bridge graph belongs to the 6 canonical cycles
     with exact lengths `{12, M - 1, M + 9, 2M + 6}`,
   - Exact girth is `12` (`12 ≤ M - 1 < M < M + 9 < 2M + 6`),
   - Every one of the 6 edge classes lies on a simple cycle of length `≤ M - 1 < M`,
   - The longest cycle achieves `F(M, M + 9) = M + (M + 9) - 3 = 2M + 6`.
2. **`erdos65_gap_d9_concrete_c52`**:
   Direct pure-kernel graph verification on the actual 52-vertex, 54-edge simple graph
   `G_52 = C_52 + {(0, 21), (30, 51)}` (`M = 23, B = 32, D = 9, F = 52`):
   - Exact degree sequence: 48 vertices of degree `2` and 4 vertices (`0, 21, 30, 51`) of degree `3`,
   - All 6 explicit simple cycles (valid edges, distinct vertices, exact lengths `[12, 22, 22, 32, 32, 52]`),
   - Exact coverage of ALL 54 edges by the 3 short cycles of length `≤ 22 ≤ M = 23`!
-/

namespace Erdos65Wave3

/-! ## 1. Universal Family (`∀ M ≥ 13`) on the 6-Component 2-Chord Bridge Multigraph -/

inductive EdgeClass where
  | arcA | chord1 | bridgeB | arcC | chord2 | bridgeD
  deriving DecidableEq, Repr

def edgeClassLen (M : Nat) : EdgeClass → Nat
  | .arcA    => M - 2
  | .chord1  => 1
  | .bridgeB => 9
  | .arcC    => M - 2
  | .chord2  => 1
  | .bridgeD => 1

/-- The 6 canonical simple cycles of the 2-chord bridge graph `C_{2M+6} + {(0, M-2), (M+7, 2M+5)}`:
1. `cycLeft`  : `arcA + chord1` (length `M - 1`)
2. `cycRight` : `arcC + chord2` (length `M - 1`)
3. `cycShort` : `chord1 + bridgeB + chord2 + bridgeD` (length `12`)
4. `cycMidL`  : `arcA + bridgeB + chord2 + bridgeD` (length `M + 9`)
5. `cycMidR`  : `chord1 + bridgeB + arcC + bridgeD` (length `M + 9`)
6. `cycOuter` : `arcA + bridgeB + arcC + bridgeD` (length `2M + 6`). -/
inductive CanonCycle where
  | cycLeft | cycRight | cycShort | cycMidL | cycMidR | cycOuter
  deriving DecidableEq, Repr

def canonCycleEdges : CanonCycle → List EdgeClass
  | .cycLeft  => [.arcA, .chord1]
  | .cycRight => [.arcC, .chord2]
  | .cycShort => [.chord1, .bridgeB, .chord2, .bridgeD]
  | .cycMidL  => [.arcA, .bridgeB, .chord2, .bridgeD]
  | .cycMidR  => [.chord1, .bridgeB, .arcC, .bridgeD]
  | .cycOuter => [.arcA, .bridgeB, .arcC, .bridgeD]

def canonCycleLen (M : Nat) (c : CanonCycle) : Nat :=
  (canonCycleEdges c).foldl (fun acc e => acc + edgeClassLen M e) 0

/-- Complete cycle-classification on the 2-chord bridge multigraph:
any nonempty subset of edge classes that is Eulerian (even degree at each of the 4 branch vertices
`v0, v1, v2, v3`) and connected (no proper nonempty Eulerian sub-subset) is ONE of the 6 canonical cycles! -/
def incidentMask (v : Fin 4) (e : EdgeClass) : Nat :=
  match v.val, e with
  | 0, .arcA    => 1 | 0, .chord1  => 1 | 0, .bridgeD => 1
  | 1, .arcA    => 1 | 1, .chord1  => 1 | 1, .bridgeB => 1
  | 2, .arcC    => 1 | 2, .chord2  => 1 | 2, .bridgeB => 1
  | 3, .arcC    => 1 | 3, .chord2  => 1 | 3, .bridgeD => 1
  | _, _        => 0

def allEdgeClasses : List EdgeClass := [.arcA, .chord1, .bridgeB, .arcC, .chord2, .bridgeD]
def allCanonCycles : List CanonCycle := [.cycLeft, .cycRight, .cycOuter, .cycMidR, .cycMidL, .cycShort]

def subsetFromBits (bits : Nat) : List EdgeClass :=
  (List.range 6).filterMap (fun i =>
    if (bits >>> i) &&& 1 == 1 then allEdgeClasses[i]? else none)

def isEvenDegreeSub (es : List EdgeClass) : Bool :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩].all (fun v =>
    let deg := es.foldl (fun acc e => acc + incidentMask v e) 0
    deg % 2 == 0)

def isSimpleCycleSubset (es : List EdgeClass) : Bool :=
  !es.isEmpty && isEvenDegreeSub es &&
  -- Minimal nonempty Eulerian subset (cannot strictly contain another nonempty Eulerian subset!)
  (List.range 64).all (fun subBits =>
    let sub := subsetFromBits subBits
    if !sub.isEmpty && sub.length < es.length && sub.all (fun e => es.contains e) then
      !isEvenDegreeSub sub
    else true)

/-- Exact classification: across all `2^6 = 64` subsets of the 6 edge classes, the simple cycles
are EXCLUSIVELY the 6 canonical cycles! -/
theorem two_chord_bridge_exact_cycle_classification :
    ((List.range 64).filter (fun bits => isSimpleCycleSubset (subsetFromBits bits))).map subsetFromBits =
    allCanonCycles.map canonCycleEdges := by
  decide

/-- **Universal `GAP.md §4` `D = 9` Sharpness Theorem (`∀ M ≥ 13`):**
For EVERY integer `M ≥ 13`, setting `B := M + 9`:
1. The exact cycle lengths of the 6 canonical simple cycles are
   `[M - 1, M - 1, 12, B, B, M + B - 3]` (`= [M - 1, M - 1, 12, M + 9, M + 9, 2M + 6]`),
2. Exact girth `= 12` (`∀ c, 12 ≤ canonCycleLen M c` and `canonCycleLen M .cycShort = 12`),
3. Strict ordering `12 ≤ M - 1 < M < B < M + B - 3`,
4. Every one of the 6 edge classes `e` lies in some canonical simple cycle `c` of length `≤ M - 1 < M`,
5. The outer cycle achieves `canonCycleLen M .cycOuter = M + B - 3` (settling `F(M, M + 9) = M + B - 3` sharp!). -/
theorem erdos65_gap_d9_universal_family (M : Nat) (hM : 13 ≤ M) :
    let B := M + 9
    canonCycleLen M .cycLeft = M - 1 ∧
    canonCycleLen M .cycRight = M - 1 ∧
    canonCycleLen M .cycShort = 12 ∧
    canonCycleLen M .cycMidL = B ∧
    canonCycleLen M .cycMidR = B ∧
    canonCycleLen M .cycOuter = M + B - 3 ∧
    (∀ c : CanonCycle, 12 ≤ canonCycleLen M c) ∧
    (12 ≤ M - 1 ∧ M - 1 < M ∧ M < B ∧ B < M + B - 3) ∧
    (∀ e : EdgeClass, ∃ c : CanonCycle, (canonCycleEdges c).contains e = true ∧ canonCycleLen M c ≤ M - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega
  · simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega
  · simp [canonCycleLen, canonCycleEdges, edgeClassLen]
  · simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega
  · simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega
  · simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega
  · intro c; cases c <;> (simp [canonCycleLen, canonCycleEdges, edgeClassLen]; try omega)
  · omega
  · intro e
    cases e with
    | arcA    => exact ⟨.cycLeft,  by decide, by simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega⟩
    | chord1  => exact ⟨.cycShort, by decide, by simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega⟩
    | bridgeB => exact ⟨.cycShort, by decide, by simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega⟩
    | arcC    => exact ⟨.cycRight, by decide, by simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega⟩
    | chord2  => exact ⟨.cycShort, by decide, by simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega⟩
    | bridgeD => exact ⟨.cycShort, by decide, by simp [canonCycleLen, canonCycleEdges, edgeClassLen]; omega⟩

/-! ## 2. Concrete 52-Vertex, 54-Edge Simple Graph `G_52 = C_52 + {(0, 21), (30, 51)}` -/

def normEdge (u v : Nat) : Nat × Nat := if u ≤ v then (u, v) else (v, u)

def g52Edges : List (Nat × Nat) :=
  ((List.range 52).map (fun i => normEdge i ((i + 1) % 52))) ++ [(0, 21), (30, 51)]

def g52Deg (v : Nat) : Nat :=
  (g52Edges.filter (fun e => e.1 == v || e.2 == v)).length

def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctNat xs

def cycleEdgeList (cyc : List Nat) : List (Nat × Nat) :=
  match cyc with
  | [] => []
  | v0 :: _ =>
    let rec go : List Nat → List (Nat × Nat)
      | [] => []
      | [last] => [normEdge last v0]
      | a :: b :: rest => normEdge a b :: go (b :: rest)
    go cyc

def isValidSimpleCycleG52 (cyc : List Nat) : Bool :=
  decide (3 ≤ cyc.length) &&
  cyc.all (fun v => decide (v < 52)) &&
  allDistinctNat cyc &&
  (cycleEdgeList cyc).all (fun e => g52Edges.contains e)

def cyc52_12 : List Nat := [0, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 51]
def cyc52_22L : List Nat := List.range 22
def cyc52_22R : List Nat := (List.range 22).map (fun i => 30 + i)
def cyc52_32L : List Nat := (List.range 31) ++ [51]
def cyc52_32R : List Nat := [0] ++ ((List.range 31).map (fun i => 21 + i))
def cyc52_52  : List Nat := List.range 52

def g52AllSixCycles : List (List Nat) :=
  [cyc52_12, cyc52_22L, cyc52_22R, cyc52_32L, cyc52_32R, cyc52_52]

def g52ShortCycles : List (List Nat) := [cyc52_12, cyc52_22L, cyc52_22R]

theorem erdos65_gap_d9_concrete_c52 :
    g52Edges.length = 54 ∧
    ((List.range 52).filter (fun v => g52Deg v == 3)) = [0, 21, 30, 51] ∧
    ((List.range 52).filter (fun v => g52Deg v == 2)).length = 48 ∧
    g52AllSixCycles.all isValidSimpleCycleG52 = true ∧
    g52AllSixCycles.map List.length = [12, 22, 22, 32, 32, 52] ∧
    g52Edges.all (fun e => g52ShortCycles.any (fun c => (cycleEdgeList c).contains e)) = true ∧
    ((List.range 64).filter (fun bits => isSimpleCycleSubset (subsetFromBits bits))).map subsetFromBits =
      allCanonCycles.map canonCycleEdges := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, two_chord_bridge_exact_cycle_classification⟩

end Erdos65Wave3
