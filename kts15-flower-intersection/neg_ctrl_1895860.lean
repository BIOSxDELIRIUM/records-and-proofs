-- Independent Lean 4.36 negative control for comb-1895860 (Kts15K22Sound.hasZeroPC).
-- Claims a triple belonging to a genuine parallel class of wit0A has zero parallel classes.
-- MUST fail Lean typechecking (exit 1).
namespace VerifyCore2Neg1895860

abbrev Triple := Nat × Nat × Nat
def triMask (a b c : Nat) : Nat := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
def sameTriple (t1 t2 : Triple) : Bool := t1.1 == t2.1 && t1.2.1 == t2.2.1 && t1.2.2 == t2.2.2

def canCoverPC (used : Nat) : List Triple → Bool
  | [] => used == 32767
  | u :: rest =>
    if used == 32767 then true
    else
      let um := triMask u.1 u.2.1 u.2.2
      if (used &&& um) == 0 then
        canCoverPC (used ||| um) rest || canCoverPC used rest
      else canCoverPC used rest

def hasZeroPC (blks : List Triple) (t : Triple) : Bool :=
  blks.any (fun u => sameTriple u t) &&
  let tm := triMask t.1 t.2.1 t.2.2
  let cands := blks.filter (fun u => (triMask u.1 u.2.1 u.2.2 &&& tm) == 0)
  !canCoverPC tm cands

def validKts0 : List Triple := [
  (0,1,2),(3,5,7),(4,8,9),(6,12,14),(10,11,13),
  (0,3,4),(1,5,10),(2,9,12),(6,8,13),(7,11,14),
  (0,5,6),(1,9,11),(2,3,13),(4,7,12),(8,10,14),
  (0,7,8),(1,4,13),(2,6,11),(3,10,12),(5,9,14),
  (0,9,10),(1,6,7),(2,4,14),(3,8,11),(5,12,13),
  (0,11,12),(1,3,14),(2,5,8),(4,6,10),(7,9,13),
  (0,13,14),(1,8,12),(2,7,10),(3,6,9),(4,5,11)
]

-- (0,1,2) IS in day 0 parallel class [(0,1,2),(3,5,7),(4,8,9),(6,12,14),(10,11,13)], so this MUST fail!
theorem fake_zero_pc_must_fail : hasZeroPC validKts0 (0, 1, 2) = true := by decide

end VerifyCore2Neg1895860
