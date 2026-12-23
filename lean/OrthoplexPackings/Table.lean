import Lean.Data.RArray
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Eval

/-! # Reading the data files

The data of a certificate are plain text files with integers. While Lean compiles, `eval%` reads such a file, packs
every line into one natural number and puts these numbers into a binary search tree. Nothing in this file has to be
trusted: the kernel sees only the resulting numbers and checks everything that is claimed about them. -/

namespace Orthoplex

open Lean

/-- The integers in a text file, line by line. -/
def lines (s : String) : Array (Array ℤ) :=
  ((s.splitOn "\n").filter (· ≠ "")).toArray.map fun l => (l.splitOn " ").toArray.map String.toInt!

/-- The full rows of a symmetric matrix from its lower triangle. -/
def symmetric (a : Array (Array ℤ)) : Array (Array ℤ) :=
  (Array.range a.size).map fun i => (Array.range a.size).map fun j => if j ≤ i then a[i]![j]! else a[j]![i]!

/-- The number with the digits `a[0] + shift`, `a[1] + shift`, … in base `2 ^ W`. -/
def pack (W shift : ℕ) (a : Array ℤ) : ℕ := a.foldr (fun (x : ℤ) acc => acc <<< W + (x + shift).toNat) 0

/-- The format of `rowDot`, for integers of size less than `2 ^ h`. -/
def packRow (h : ℕ) : Array ℤ → ℕ := pack (2 * h + 10) (2 ^ h - 1)

/-- The equations: all pairs `i < j` of subspaces from different groups, except the pairs of two extra members. The
groups are intervals of the given sizes, and the last member of a group is the extra one. -/
def equations (sizes : List ℕ) : Array (ℕ × ℕ) := Id.run do
  let group := (sizes.mapIdx fun g s => List.replicate s g).flatten.toArray
  let extra := (Array.range group.size).filter fun i => group[i + 1]? ≠ group[i]?
  let mut a := #[]
  for i in [0:group.size] do
    for j in [i + 1:group.size] do
      if group[i]! ≠ group[j]! ∧ ¬(extra.contains i ∧ extra.contains j) then a := a.push (i, j)
  return a

/-- The number of the equation for `i < j`, at place `i * N + j`. -/
def equationIndex (sizes : List ℕ) : Array ℕ :=
  let a := equations sizes
  (Array.range (sizes.sum ^ 2)).map fun x => a.idxOf (x / sizes.sum, x % sizes.sum)

/-- A table with fast access for the kernel. -/
def table (a : Array ℕ) : RArray ℕ := if h : 0 < a.size then .ofArray a h else .leaf 0

/-- The numbers enter a term as they are; Lean's parser would need a long time for numerals of this length. -/
instance : ToExpr (RArray ℕ) where
  toTypeExpr := mkApp (mkConst ``RArray [0]) (mkConst ``Nat)
  toExpr := go
where
  go : RArray ℕ → Expr
    | .leaf x => mkApp2 (mkConst ``RArray.leaf [0]) (mkConst ``Nat) (mkRawNatLit x)
    | .branch p l r => mkApp4 (mkConst ``RArray.branch [0]) (mkConst ``Nat) (mkRawNatLit p) (go l) (go r)

end Orthoplex
