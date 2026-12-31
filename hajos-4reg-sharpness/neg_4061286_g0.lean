/- Independent fast Lean 4.36.0 negative control for id=4061286:
   G_0 (n=11, two B_6 blocks sharing cut-vertex 5, exact c(G_0) = 4).
   Claiming a 3-cycle partition (even reusing valid B_6 cycles!) MUST fail `lean` (exit 1). -/
namespace Neg4061286G0

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

def sameEdge {n : Nat} (a b c d : Fin n) : Bool :=
  (a == c && b == d) || (a == d && b == c)

def cycleEdgesAux {n : Nat} (first : Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | [x] => [(x, first)]
  | x :: y :: rest => (x, y) :: cycleEdgesAux first (y :: rest)

def cycleEdges {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | first :: rest => cycleEdgesAux first (first :: rest)

def cycleHasEdge {n : Nat} (cyc : List (Fin n)) (u v : Fin n) : Bool :=
  (cycleEdges cyc).any (fun e => sameEdge e.1 e.2 u v)

def isNodupBool {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && isNodupBool xs

def checkSimpleCycle {n : Nat} (G : SimpleGraph n) (cyc : List (Fin n)) : Bool :=
  decide (cyc.length ≥ 3) && isNodupBool cyc && (cycleEdges cyc).all (fun e => G.adj e.1 e.2)

def checkCyclePartition {n : Nat} (G : SimpleGraph n) (D : List (List (Fin n))) : Bool :=
  D.all (fun cyc => checkSimpleCycle G cyc) &&
  (List.finRange n).all (fun u =>
    (List.finRange n).all (fun v =>
      !(G.adj u v) || decide (D.countP (fun cyc => cycleHasEdge cyc u v) = 1)))

def G0 : SimpleGraph 11 where
  adj u v :=
    let a := u.val; let b := v.val
    let left := (a ≤ 5 && b ≤ 5) && !((a == 0 && b == 1) || (a == 1 && b == 0)) &&
      !(a == 5 && b ≥ 2 && b ≤ 4) && !(b == 5 && a ≥ 2 && a ≤ 4)
    let right := (a ≥ 5 && b ≥ 5) && !((a == 6 && b == 7) || (a == 7 && b == 6)) &&
      !(a == 5 && b ≥ 8) && !(b == 5 && a ≥ 8)
    (a != b) && (left || right)
  symm u v := by revert u v; decide
  loopless u := by simp

-- FALSE claim: G_0 has a 3-cycle partition (missing one cycle of right B_6!)
theorem neg_g0_3cycles_must_fail :
    checkCyclePartition G0
      [[5, 0, 2, 3, 4, 1], [0, 3, 1, 2, 4], [5, 6, 8, 9, 10, 7]] = true := by decide

-- FALSE claim: G_0 has a 4-cycle partition with a repeated vertex in cycle 1
theorem neg_g0_repeated_vertex_must_fail :
    checkCyclePartition G0
      [[5, 0, 2, 5, 3, 4, 1], [0, 3, 1, 2, 4], [5, 6, 8, 9, 10, 7], [6, 9, 7, 8, 10]] = true := by decide

end Neg4061286G0
