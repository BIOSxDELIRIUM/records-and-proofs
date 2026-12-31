-- Independent negative control for comb-2225453:
-- Removing edge [0, 4] from C_5 breaks odd-cycle arrowing certificate (MUST fail Lean!)
def disjointB (e1 e2 : List Nat) : Bool := e1.all (fun v => !(e2.contains v))
def checkOddCycleIdx (E : List (List Nat)) (cyc : List Nat) : Bool :=
  (cyc.length % 2 == 1) && (cyc.length >= 3) && cyc.all (fun i => i < E.length) &&
  (List.range cyc.length).all (fun t =>
    disjointB (E.getD (cyc.getD t 0) []) (E.getD (cyc.getD ((t + 1) % cyc.length) 0) []))
def P5 : List (List Nat) := [[0, 1], [1, 2], [2, 3], [3, 4]]
theorem bad_p5_odd_cycle : checkOddCycleIdx P5 [0, 2, 0, 3, 1] = true := by decide
