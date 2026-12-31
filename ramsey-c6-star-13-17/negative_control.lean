-- Independent Lean 4.36.0 negative control for R(C_6, K_{1,13}) = 18.
-- Takes the exact 17-vertex n=13 lower-bound graph (four K_5s sharing hub 0),
-- adds the single forbidden cross-block edge (1, 5), and attempts to assert
-- that it is still C_6-free. MUST be rejected by Lean (exit code 1).
-- (Witness cycle: 0 - 1 - 5 - 6 - 7 - 8 - 0.)

def blockColor13 (u v : Fin 17) : Bool :=
  if u == v then false
  else if u.val == 0 || v.val == 0 then true
  else (u.val - 1) / 4 == (v.val - 1) / 4

def badColor13 (u v : Fin 17) : Bool :=
  blockColor13 u v || (u.val == 1 && v.val == 5) || (u.val == 5 && v.val == 1)

def isC6 (G : Fin 17 → Fin 17 → Bool) (a b c d e f : Fin 17) : Bool :=
  (a != b) && (a != c) && (a != d) && (a != e) && (a != f) &&
  (b != c) && (b != d) && (b != e) && (b != f) &&
  (c != d) && (c != e) && (c != f) &&
  (d != e) && (d != f) &&
  (e != f) &&
  G a b && G b c && G c d && G d e && G e f && G f a

-- Corrupted assertion: MUST FAIL because (0, 1, 5, 6, 7, 8) is a red C_6.
theorem badColor13_no_c6_0_1_5_6_7_8 :
    isC6 badColor13 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩
                    ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ = false := by
  decide
