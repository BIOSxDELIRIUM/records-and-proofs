/-
  neg_control_petersen.lean
  Independent zero-import Lean 4.36.0 compile-fail negative control for verify-637305.
  Must FAIL Lean compilation (exit code 1) via `decide` proving the proposition false.
  Tests that NO pair of valid 1-factorizations of K_6 encoded as edge-covering
  partitions of K_5 (the v=33 Petersen graph kernel) can be coordinate-disjoint.
-/

namespace VerifyNegControlPetersen

def k4Of (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4].filter (· != u)

def matchingOf (u c : Nat) : (Nat × Nat) × (Nat × Nat) :=
  match k4Of u, c with
  | [a, b, d, e], 0 => ((a, b), (d, e))
  | [a, b, d, e], 1 => ((a, d), (b, e))
  | [a, b, d, e], 2 => ((a, e), (b, d))
  | _, _ => ((0, 0), (0, 0))

def normEdge (p : Nat × Nat) : Nat × Nat :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

def coversAllK5 (f : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let cs := [f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2]
  let covered := ((List.range 5).zip cs).flatMap fun (u, c) =>
    let m := matchingOf u c
    [normEdge m.1, normEdge m.2]
  let target := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
  target.all (fun e => covered.contains e)

def validK5 : List (Nat × Nat × Nat × Nat × Nat) :=
  [0,1,2].flatMap fun a =>
  [0,1,2].flatMap fun b =>
  [0,1,2].flatMap fun c =>
  [0,1,2].flatMap fun d =>
  [0,1,2].filterMap fun e =>
    let f := (a, b, c, d, e)
    if coversAllK5 f then some f else none

-- MUST FAIL: every two valid K5 assignments share at least one coordinate!
theorem exists_disjoint_petersen_pair_must_fail :
    validK5.any (fun f =>
      validK5.any (fun g =>
        f.1 != g.1 && f.2.1 != g.2.1 && f.2.2.1 != g.2.2.1 &&
        f.2.2.2.1 != g.2.2.2.1 && f.2.2.2.2 != g.2.2.2.2)) = true := by
  decide

end VerifyNegControlPetersen
