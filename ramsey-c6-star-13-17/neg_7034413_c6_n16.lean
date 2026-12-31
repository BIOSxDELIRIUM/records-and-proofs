-- Independent Lean 4.36.0 negative control #2 (two-edge bridge in n=16 four disjoint K_5s):
-- Adds edges (1,6) and (2,7) between the first two K_5s {0..4} and {5..9}, creating
-- red C_6 = (0, 1, 6, 5, 7, 2). Asserting it is false MUST fail (exit code 1).

def blockColor16 (u v : Fin 20) : Bool :=
  (u != v) && (u.val / 5 == v.val / 5)

def badColor16 (u v : Fin 20) : Bool :=
  blockColor16 u v ||
  (u.val == 1 && v.val == 6) || (u.val == 6 && v.val == 1) ||
  (u.val == 2 && v.val == 7) || (u.val == 7 && v.val == 2)

def isC6_20 (G : Fin 20 → Fin 20 → Bool) (a b c d e f : Fin 20) : Bool :=
  (a != b) && (a != c) && (a != d) && (a != e) && (a != f) &&
  (b != c) && (b != d) && (b != e) && (b != f) &&
  (c != d) && (c != e) && (c != f) &&
  (d != e) && (d != f) &&
  (e != f) &&
  G a b && G b c && G c d && G d e && G e f && G f a

-- Corrupted assertion: MUST FAIL because (0, 1, 6, 5, 7, 2) is a red C_6.
theorem badColor16_no_c6 :
    isC6_20 badColor16 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
                       ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨2, by decide⟩ = false := by
  decide
