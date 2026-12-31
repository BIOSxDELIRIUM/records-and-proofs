-- Independent Lean 4.36.0 negative control #1 (blue star):
-- Takes the exact 17-vertex n=13 lower-bound graph from RC6Star.lb_13,
-- deletes the single edge (1, 2) dropping deg(1) from 4 to 3, and tries
-- to claim vertex 1 has no blue K_{1,13}. MUST fail (exit code 1).

def blockColor13 (u v : Fin 17) : Bool :=
  (u != v) && (u.val == 0 || v.val == 0 || (u.val - 1) / 4 == (v.val - 1) / 4)

def dropEdge12 (u v : Fin 17) : Bool :=
  blockColor13 u v && !((u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1))

def isBlueStar13 (G : Fin 17 → Fin 17 → Bool) (v : Fin 17) (leaves : List (Fin 17)) : Bool :=
  (leaves.length == 13) && leaves.Nodup && !(leaves.contains v) && leaves.all (fun u => !G v u)

-- Corrupted assertion: vertex 1 is non-adjacent to {2,5,6,7,8,9,10,11,12,13,14,15,16} (13 vertices).
theorem dropEdge12_no_blue_star :
    isBlueStar13 dropEdge12 ⟨1, by decide⟩
      [⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
       ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩,
       ⟨16, by decide⟩] = false := by
  decide
