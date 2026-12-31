/-
  negative_control.lean — Independent Negative Control for Hajos4Reg.lean (id=4061286)
  MUST FAIL `/opt/homebrew/bin/lean` with exit code 1!
  Tests that `checkCyclePartition` rejects corrupted decompositions (a 1-cycle attempt
  on K_5 and a corrupted 2-cycle attempt on G10_K5eRing, whose true minimum is c = 3).
-/

namespace Hajos4RegNegCtrl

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

def checkSimpleCycle {n : Nat} (G : SimpleGraph n) (cyc : List (Fin n)) : Bool :=
  decide (cyc.length ≥ 3) &&
  decide cyc.Nodup &&
  (cycleEdges cyc).all (fun e => G.adj e.1 e.2)

def checkCyclePartition {n : Nat} (G : SimpleGraph n) (D : List (List (Fin n))) : Bool :=
  D.all (checkSimpleCycle G) &&
  (List.finRange n).all (fun u =>
    (List.finRange n).all (fun v =>
      if G.adj u v then D.countP (fun cyc => cycleHasEdge cyc u v) == 1 else true))

def K5 : SimpleGraph 5 where
  adj u v := u != v
  symm u v := by revert u v; decide
  loopless u := by simp

def G10_K5eRing : SimpleGraph 10 where
  adj u v :=
    let a := u.val
    let b := v.val
    (a != b) && (
      (a < 5 && b < 5 && !((a == 3 && b == 4) || (a == 4 && b == 3))) ||
      (a ≥ 5 && b ≥ 5 && !((a == 5 && b == 6) || (a == 6 && b == 5))) ||
      (a == 3 && b == 5) || (a == 5 && b == 3) ||
      (a == 4 && b == 6) || (a == 6 && b == 4)
    )
  symm u v := by
    have : ∀ a b : Fin 10,
      ((a.val != b.val) && (
        (a.val < 5 && b.val < 5 && !((a.val == 3 && b.val == 4) || (a.val == 4 && b.val == 3))) ||
        (a.val ≥ 5 && b.val ≥ 5 && !((a.val == 5 && b.val == 6) || (a.val == 6 && b.val == 5))) ||
        (a.val == 3 && b.val == 5) || (a.val == 5 && b.val == 3) ||
        (a.val == 4 && b.val == 6) || (a.val == 6 && b.val == 4))) =
      ((b.val != a.val) && (
        (b.val < 5 && a.val < 5 && !((b.val == 3 && a.val == 4) || (b.val == 4 && a.val == 3))) ||
        (b.val ≥ 5 && a.val ≥ 5 && !((b.val == 5 && a.val == 6) || (b.val == 6 && a.val == 5))) ||
        (b.val == 3 && a.val == 5) || (b.val == 5 && a.val == 3) ||
        (b.val == 4 && a.val == 6) || (b.val == 6 && a.val == 4))) := by decide
    exact this u v
  loopless u := by simp

-- NEGATIVE CONTROL 1 (FALSE): K_5 cannot be partitioned into 1 simple cycle.
theorem neg_ctrl_k5_one_cycle :
    checkCyclePartition K5 [[0, 1, 2, 3, 4]] = true := by decide

-- NEGATIVE CONTROL 2 (FALSE): G10_K5eRing (c = 3) cannot be partitioned into 2 cycles.
theorem neg_ctrl_g10_two_cycles :
    checkCyclePartition G10_K5eRing
      [[0, 1, 2, 3, 5, 7, 8, 9, 6, 4], [0, 2, 4, 1, 3, 5, 8, 6, 7, 9]] = true := by decide

end Hajos4RegNegCtrl
