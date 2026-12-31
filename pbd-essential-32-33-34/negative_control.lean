/-
  negative_control.lean
  Independent Lean 4.36.0 compile-fail negative control for Open Problem 637305.
  Must FAIL `/opt/homebrew/bin/lean` with exit code 1.
  Tests that mutating the PG(2, 5) Singer difference set from {0,1,3,8,12,18}
  to {0,1,3,8,12,19} (mod 31) is REJECTED by the exact uniqueness checker.
-/

namespace NegControl637305

def corruptedDiffSet : List Nat := [0, 1, 3, 8, 12, 19]

def diffPairsFor (d : Nat) : List (Nat × Nat) :=
  corruptedDiffSet.flatMap fun a =>
    corruptedDiffSet.filterMap fun b =>
      if (b + 31 - a) % 31 == d then some (a, b) else none

-- MUST FAIL: corrupted set repeats difference 11 (19-8 = 12-1) and misses difference 10!
theorem corrupted_pg25_must_fail :
    (List.range 30).all (fun k => (diffPairsFor (k + 1)).length == 1) = true := by
  decide

end NegControl637305
