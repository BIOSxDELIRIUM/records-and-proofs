-- Zero-import Lean 4.36 exhaustive proof that Trade #0 (Fano-minus-1, n=7) admits NO
-- pair of KTS(15) sharing a common flower F0 outside V(T1).
namespace Kts15K22T0

abbrev Triple := Nat × Nat × Nat

inductive Cert where
  | dp (u v : Nat)
  | cf (u1 v1 w1 u2 v2 w2 : Nat)
  | nd (u v w : Nat)
  | ds (d u : Nat)
  | ud (u v w d : Nat) (sub : Cert)
  | bd (u v w : Nat) (kids : List (Nat × Cert))
  | us (d u b c : Nat) (sub : Cert)
  | bs (d u : Nat) (kids : List (Nat × Nat × Cert))
  | lf (badBlocks : List Triple)

def pIdx (a b : Nat) : Nat :=
  let (x, y) := if a < b then (a, b) else (b, a)
  x * (29 - x) / 2 + (y - x - 1)

def pUsed (lo hi a b : Nat) : Bool :=
  if a == b || a >= 15 || b >= 15 then true
  else
    let idx := pIdx a b
    if idx < 53 then (lo &&& (1 <<< idx)) != 0
    else (hi &&& (1 <<< (idx - 53))) != 0

def pSet (lo hi a b : Nat) : Nat × Nat :=
  let idx := pIdx a b
  if idx < 53 then (lo ||| (1 <<< idx), hi)
  else (lo, hi ||| (1 <<< (idx - 53)))

def addTri (lo hi a b c : Nat) : Nat × Nat :=
  let (lo1, hi1) := pSet lo hi a b
  let (lo2, hi2) := pSet lo1 hi1 a c
  pSet lo2 hi2 b c

def normTri (a b c : Nat) : Triple :=
  let (x, y) := if a < b then (a, b) else (b, a)
  if y < c then (x, y, c)
  else if x < c then (x, c, y)
  else (c, x, y)

def uniqueNeighborGo (lo hi u v : Nat) : Nat → Option Nat → Option Nat
  | 0, found => found
  | w' + 1, found =>
    if w' == u || w' == v || pUsed lo hi u w' || pUsed lo hi v w' then
      uniqueNeighborGo lo hi u v w' found
    else match found with
      | none => uniqueNeighborGo lo hi u v w' (some w')
      | some _ => none

def uniqueNeighbor (lo hi u v : Nat) : Option Nat :=
  uniqueNeighborGo lo hi u v 15 none

def noCommonNeighborGo (lo hi u v : Nat) : Nat → Bool
  | 0 => true
  | w' + 1 => (w' == u || w' == v || pUsed lo hi u w' || pUsed lo hi v w') && noCommonNeighborGo lo hi u v w'

def noCommonNeighbor (lo hi u v : Nat) : Bool :=
  noCommonNeighborGo lo hi u v 15

def dayAt : List Nat → Nat → Nat
  | [], _ => 32767
  | m :: _, 0 => m
  | _ :: rest, d + 1 => dayAt rest d

def daySet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: rest, 0, nm => nm :: rest
  | m :: rest, d + 1, nm => m :: daySet rest d nm

def triMask (a b c : Nat) : Nat := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

def hasPt (m p : Nat) : Bool := (m &&& (1 <<< p)) != 0

def availDaysGo (fm : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | m :: rest, d =>
    if (m &&& fm) == 0 then d :: availDaysGo fm rest (d + 1)
    else availDaysGo fm rest (d + 1)

def availDays (days : List Nat) (fm : Nat) : List Nat :=
  availDaysGo fm days 0

def validPairsC (lo hi dayMask u b' : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | c' + 1, acc =>
    if c' <= b' || c' == u || hasPt dayMask c' || pUsed lo hi u c' || pUsed lo hi b' c' then
      validPairsC lo hi dayMask u b' c' acc
    else
      validPairsC lo hi dayMask u b' c' ((b', c') :: acc)

def validPairsB (lo hi dayMask u : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | b' + 1, acc =>
    if b' == u || hasPt dayMask b' || pUsed lo hi u b' then
      validPairsB lo hi dayMask u b' acc
    else
      validPairsB lo hi dayMask u b' (validPairsC lo hi dayMask u b' 15 acc)

def validPairs (lo hi dayMask u : Nat) : List (Nat × Nat) :=
  validPairsB lo hi dayMask u 15 []

def sameTriple (t1 t2 : Triple) : Bool :=
  t1.1 == t2.1 && t1.2.1 == t2.2.1 && t1.2.2 == t2.2.2

def shareTwo (t1 t2 : Triple) : Bool :=
  let hits := (if t1.1 == t2.1 || t1.1 == t2.2.1 || t1.1 == t2.2.2 then 1 else 0)
            + (if t1.2.1 == t2.1 || t1.2.1 == t2.2.1 || t1.2.1 == t2.2.2 then 1 else 0)
            + (if t1.2.2 == t2.1 || t1.2.2 == t2.2.1 || t1.2.2 == t2.2.2 then 1 else 0)
  hits == 2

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

def checkLeafList (blks : List Triple) : List (List Triple) → List Triple → Bool
  | [], [] => true
  | t2 :: r2, bt :: rb => hasZeroPC (t2 ++ blks) bt && checkLeafList blks r2 rb
  | _, _ => false

mutual
def checkCert (t1 : List Triple) (t2List : List (List Triple)) (lo hi : Nat) (days : List Nat) (blks : List Triple) : Cert → Bool
  | .dp u v => u < v && v < 15 && !pUsed lo hi u v && noCommonNeighbor lo hi u v
  | .cf u1 v1 w1 u2 v2 w2 =>
    u1 < v1 && v1 < 15 && !pUsed lo hi u1 v1 && uniqueNeighbor lo hi u1 v1 == some w1 &&
    u2 < v2 && v2 < 15 && !pUsed lo hi u2 v2 && uniqueNeighbor lo hi u2 v2 == some w2 &&
    shareTwo (normTri u1 v1 w1) (normTri u2 v2 w2)
  | .nd u v w =>
    u < v && v < 15 && !pUsed lo hi u v && uniqueNeighbor lo hi u v == some w &&
    (availDays days (triMask u v w)).isEmpty
  | .ds d u =>
    d < 7 && u < 15 && !hasPt (dayAt days d) u && (validPairs lo hi (dayAt days d) u).isEmpty
  | .ud u v w d sub =>
    u < v && v < 15 && !pUsed lo hi u v && uniqueNeighbor lo hi u v == some w &&
    availDays days (triMask u v w) == [d] &&
    let (lo', hi') := addTri lo hi u v w
    let days' := daySet days d (dayAt days d ||| triMask u v w)
    checkCert t1 t2List lo' hi' days' (normTri u v w :: blks) sub
  | .bd u v w kids =>
    u < v && v < 15 && !pUsed lo hi u v && uniqueNeighbor lo hi u v == some w &&
    checkKidsD t1 t2List lo hi days blks u v w (availDays days (triMask u v w)) kids
  | .us d u b c sub =>
    d < 7 && u < 15 && !hasPt (dayAt days d) u &&
    validPairs lo hi (dayAt days d) u == [(b, c)] &&
    let (lo', hi') := addTri lo hi u b c
    let days' := daySet days d (dayAt days d ||| triMask u b c)
    checkCert t1 t2List lo' hi' days' (normTri u b c :: blks) sub
  | .bs d u kids =>
    d < 7 && u < 15 && !hasPt (dayAt days d) u &&
    checkKidsS t1 t2List lo hi days blks d u (validPairs lo hi (dayAt days d) u) kids
  | .lf badBlocks =>
    lo == 9007199254740991 && hi == 4503599627370495 &&
    blks.length == 29 && badBlocks.length == t2List.length &&
    checkLeafList blks t2List badBlocks

def checkKidsD (t1 : List Triple) (t2List : List (List Triple)) (lo hi : Nat) (days : List Nat) (blks : List Triple)
    (u v w : Nat) : List Nat → List (Nat × Cert) → Bool
  | [], [] => true
  | d :: ar, (d', sub) :: kr =>
    d == d' &&
    let (lo', hi') := addTri lo hi u v w
    let days' := daySet days d (dayAt days d ||| triMask u v w)
    checkCert t1 t2List lo' hi' days' (normTri u v w :: blks) sub &&
    checkKidsD t1 t2List lo hi days blks u v w ar kr
  | _, _ => false

def checkKidsS (t1 : List Triple) (t2List : List (List Triple)) (lo hi : Nat) (days : List Nat) (blks : List Triple)
    (d u : Nat) : List (Nat × Nat) → List (Nat × Nat × Cert) → Bool
  | [], [] => true
  | (b, c) :: ar, (b', c', sub) :: kr =>
    b == b' && c == c' &&
    let (lo', hi') := addTri lo hi u b c
    let days' := daySet days d (dayAt days d ||| triMask u b c)
    checkCert t1 t2List lo' hi' days' (normTri u b c :: blks) sub &&
    checkKidsS t1 t2List lo hi days blks d u ar kr
  | _, _ => false
end

def t0_1 : List Triple := [(0,1,4),(0,2,5),(0,3,6),(1,2,6),(1,3,5),(2,3,4)]
def t0_2 : List (List Triple) := [[(0,1,5),(0,2,6),(0,3,4),(1,2,4),(1,3,6),(2,3,5)], [(0,1,6),(0,2,4),(0,3,5),(1,2,5),(1,3,4),(2,3,6)]]

-- orb 0 da=[2, 1, 4, 0, 6, 5]
def cert0 : Cert := (.dp 0 1)
theorem bad_t0_cfg0 : checkCert t0_1 t0_2 602268165988479 3696627898425416 [16583, 16679, 16919, 17416, 18521, 20540, 24682] [(0,7,14),(1,8,14),(2,9,14),(3,10,14),(4,11,14),(5,12,14),(6,13,14)] cert0 = true := by decide
end Kts15K22T0
