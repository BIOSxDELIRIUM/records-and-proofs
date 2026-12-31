-- Zero-import Lean 4.36 soundness theorem for the KTS(15) 6-block trade refutation checker `checkCert`.
-- Proves: if `checkCert t1 t2List lo hi days blks cert = true`, then NO completion `remDays` of
-- `(lo, hi, days, blks)` into a valid KTS(15) can yield a resolvable `K2 = t2 ++ (blks ++ remDays.flatten)`
-- for any `t2 ∈ t2List`.
-- Standard axioms only (propext, Classical.choice, Quot.sound), zero sorry, zero native_decide.

namespace Kts15K22Sound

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

-- ============================================================
-- Bitmask and helper specification lemmas
-- ============================================================

def inT (t : Triple) (x : Nat) : Prop := t.1 = x ∨ t.2.1 = x ∨ t.2.2 = x
def pairIn (x y : Nat) (t : Triple) : Prop := x ≠ y ∧ inT t x ∧ inT t y
def ord15 (t : Triple) : Prop := t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 15

-- Zero-import bit helpers
theorem testBit_one_iff (k : Nat) : (1 : Nat).testBit k = true ↔ k = 0 := by
  cases k with
  | zero => simp
  | succ k' =>
    have hpow : 1 < 2 ^ (k' + 1) := by have := Nat.lt_two_pow_self (n := k' + 1); omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]

theorem nat_and_ne_zero_iff {x y : Nat} : ((x &&& y) != 0) = true ↔ ∃ i, x.testBit i = true ∧ y.testBit i = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    apply Classical.byContradiction
    intro hnot
    apply hne
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : x.testBit i <;> cases hy : y.testBit i
    · rfl
    · rfl
    · rfl
    · exact False.elim (hnot ⟨i, hx, hy⟩)
  · rintro ⟨i, hx, hy⟩ hz
    have := congrArg (fun n => n.testBit i) hz
    rw [Nat.testBit_and, Nat.zero_testBit, hx, hy] at this
    contradiction

theorem nat_and_eq_zero_iff {x y : Nat} : (x &&& y) = 0 ↔ ∀ i, x.testBit i = true → y.testBit i = false := by
  constructor
  · intro hz i hx
    have := congrArg (fun n => n.testBit i) hz
    rw [Nat.testBit_and, Nat.zero_testBit, hx] at this
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : x.testBit i
    · rfl
    · rw [h i hx]; rfl

theorem pIdx_lt_105 {a b : Nat} (ha : a < 15) (hb : b < 15) (hab : a ≠ b) : pIdx a b < 105 := by
  have h : ∀ x < 15, ∀ y < 15, x ≠ y → pIdx x y < 105 := by decide
  exact h a ha b hb hab

theorem pIdx_symm (a b : Nat) : pIdx a b = pIdx b a := by
  unfold pIdx
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · have : a = b := by omega
      subst this; rfl

theorem pIdx_inj {a b c d : Nat} (ha : a < 15) (hb : b < 15) (hab : a ≠ b)
    (hc : c < 15) (hd : d < 15) (hcd : c ≠ d) (heq : pIdx a b = pIdx c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h : ∀ x < 15, ∀ y < 15, x ≠ y → ∀ x' < 15, ∀ y' < 15, x' ≠ y' →
      pIdx x y = pIdx x' y' → (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
    have mono : ∀ u < 15, ∀ v < 15, u < v →
        u * (29 - u) / 2 ≤ pIdx u v ∧ pIdx u v < (u + 1) * (29 - (u + 1)) / 2 := by decide
    have bound : ∀ u1 < 15, ∀ u2 < 15, u1 ≤ u2 →
        u1 * (29 - u1) / 2 ≤ u2 * (29 - u2) / 2 := by decide
    have lin : ∀ u < 15, ∀ v1 < 15, ∀ v2 < 15, u < v1 → u < v2 →
        pIdx u v1 = pIdx u v2 → v1 = v2 := by
      intro u _ v1 _ v2 _ h1 h2 he
      unfold pIdx at he
      simp [h1, h2] at he
      omega
    intro x hx y hy hxy x' hx' y' hy' hxy' he
    by_cases h1 : x < y <;> by_cases h2 : x' < y'
    · have m1 := mono x hx y hy h1
      have m2 := mono x' hx' y' hy' h2
      have hxx : x = x' := by
        by_cases hlt : x < x'
        · have := bound (x + 1) (by omega) x' hx' (by omega); omega
        · by_cases hgt : x' < x
          · have := bound (x' + 1) (by omega) x hx (by omega); omega
          · omega
      subst hxx
      exact Or.inl ⟨rfl, lin x hx y hy y' hy' h1 h2 he⟩
    · have h2' : y' < x' := by omega
      rw [pIdx_symm x' y'] at he
      have m1 := mono x hx y hy h1
      have m2 := mono y' hy' x' hx' h2'
      have hxx : x = y' := by
        by_cases hlt : x < y'
        · have := bound (x + 1) (by omega) y' hy' (by omega); omega
        · by_cases hgt : y' < x
          · have := bound (y' + 1) (by omega) x hx (by omega); omega
          · omega
      subst hxx
      exact Or.inr ⟨rfl, lin x hx y hy x' hx' h1 h2' he⟩
    · have h1' : y < x := by omega
      rw [pIdx_symm x y] at he
      have m1 := mono y hy x hx h1'
      have m2 := mono x' hx' y' hy' h2
      have hxx : y = x' := by
        by_cases hlt : y < x'
        · have := bound (y + 1) (by omega) x' hx' (by omega); omega
        · by_cases hgt : x' < y
          · have := bound (x' + 1) (by omega) y hy (by omega); omega
          · omega
      subst hxx
      exact Or.inr ⟨lin y hy x hx y' hy' h1' h2 he, rfl⟩
    · have h1' : y < x := by omega
      have h2' : y' < x' := by omega
      rw [pIdx_symm x y, pIdx_symm x' y'] at he
      have m1 := mono y hy x hx h1'
      have m2 := mono y' hy' x' hx' h2'
      have hxx : y = y' := by
        by_cases hlt : y < y'
        · have := bound (y + 1) (by omega) y' hy' (by omega); omega
        · by_cases hgt : y' < y
          · have := bound (y' + 1) (by omega) y hy (by omega); omega
          · omega
      subst hxx
      exact Or.inl ⟨lin y hy x hx x' hx' h1' h2' he, rfl⟩
  exact h a ha b hb hab c hc d hd hcd heq

theorem pUsed_symm (lo hi a b : Nat) : pUsed lo hi a b = pUsed lo hi b a := by
  unfold pUsed
  rw [pIdx_symm]
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    have h1 : (a == b) = false := by simp [h]
    have h2 : (b == a) = false := by simp [h']
    rw [h1, h2]
    by_cases ha : a ≥ 15 <;> by_cases hb : b ≥ 15 <;> simp [ha, hb]

theorem pUsed_full {a b : Nat} (ha : a < 15) (hb : b < 15) (hab : a ≠ b) :
    pUsed 9007199254740991 4503599627370495 a b = true := by
  have hlt := pIdx_lt_105 ha hb hab
  unfold pUsed
  have hne : (a == b) = false := by simp [hab]
  have ha' : (a >= 15) = false := by simp; omega
  have hb' : (b >= 15) = false := by simp; omega
  have hbit_lo : ∀ k < 53, (9007199254740991 &&& (1 <<< k)) != 0 := by decide
  have hbit_hi : ∀ k < 52, (4503599627370495 &&& (1 <<< k)) != 0 := by decide
  simp only [hne, ha', hb', Bool.false_or]
  by_cases hlo : pIdx a b < 53
  · rw [ite_eq_left hlo]; exact hbit_lo (pIdx a b) hlo
  · rw [ite_eq_right hlo]; exact hbit_hi (pIdx a b - 53) (by omega)

-- Check theorems of Kts15K22Sound: prove directly for `noCommonNeighborGo`, `uniqueNeighborGo`, `availDaysGo`, `validPairsB`.
theorem noCommonNeighborGo_sound {lo hi u v n w : Nat}
    (h : noCommonNeighborGo lo hi u v n = true) (hw : w < n)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    pUsed lo hi u w = true ∨ pUsed lo hi v w = true := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [noCommonNeighborGo, Bool.and_eq_true] at h
    by_cases heq : w = n'
    · subst heq
      have hh := h.1
      simp only [Bool.or_eq_true, beq_iff_eq] at hh
      rcases hh with ((rfl | rfl) | h1) | h2
      · exact absurd rfl hwu
      · exact absurd rfl hwv
      · exact Or.inl h1
      · exact Or.inr h2
    · exact ih h.2 (by omega)

theorem uniqueNeighborGo_some {lo hi u v n x y : Nat}
    (h : uniqueNeighborGo lo hi u v n (some x) = some y) :
    x = y ∧ ∀ z < n, z ≠ u → z ≠ v → pUsed lo hi u z = false → pUsed lo hi v z = false → False := by
  induction n with
  | zero =>
    unfold uniqueNeighborGo at h
    exact ⟨Option.some.inj h, fun _ hz => by omega⟩
  | succ n' ih =>
    unfold uniqueNeighborGo at h
    by_cases hcond : (n' == u || n' == v || pUsed lo hi u n' || pUsed lo hi v n') = true
    · rw [ite_eq_left hcond] at h
      obtain ⟨hxy, hall⟩ := ih h
      refine ⟨hxy, fun z hz hzu hzv hu' hv' => ?_⟩
      by_cases hzm : z = n'
      · subst hzm; simp [hzu, hzv, hu', hv'] at hcond
      · exact hall z (by omega) hzu hzv hu' hv'
    · rw [ite_eq_right hcond] at h
      simp at h

theorem uniqueNeighborGo_sound {lo hi u v n w0 w : Nat}
    (h : uniqueNeighborGo lo hi u v n none = some w0)
    (hw : w < n) (hwu : w ≠ u) (hwv : w ≠ v)
    (hpu : pUsed lo hi u w = false) (hpv : pUsed lo hi v w = false) :
    w = w0 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    unfold uniqueNeighborGo at h
    by_cases hcond : (n' == u || n' == v || pUsed lo hi u n' || pUsed lo hi v n') = true
    · rw [ite_eq_left hcond] at h
      by_cases heq : w = n'
      · subst heq; simp [hwu, hwv, hpu, hpv] at hcond
      · exact ih h (by omega)
    · rw [ite_eq_right hcond] at h
      obtain ⟨hxy, hall⟩ := uniqueNeighborGo_some h
      by_cases heq : w = n'
      · subst heq; exact hxy
      · exact False.elim (hall w (by omega) hwu hwv hpu hpv)

theorem uniqueNeighbor_sound {lo hi u v w0 w : Nat}
    (h : uniqueNeighbor lo hi u v = some w0)
    (hw : w < 15) (hwu : w ≠ u) (hwv : w ≠ v)
    (hpu : pUsed lo hi u w = false) (hpv : pUsed lo hi v w = false) :
    w = w0 :=
  uniqueNeighborGo_sound h hw hwu hwv hpu hpv

theorem noCommonNeighbor_sound {lo hi u v w : Nat}
    (h : noCommonNeighbor lo hi u v = true) (hw : w < 15)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    pUsed lo hi u w = true ∨ pUsed lo hi v w = true :=
  noCommonNeighborGo_sound h hw hwu hwv

theorem pUsed_pSet_self (lo hi a b : Nat) (ha : a < 15) (hb : b < 15) (hab : a ≠ b) :
    let (l', h') := pSet lo hi a b
    pUsed l' h' a b = true := by
  have hlt := pIdx_lt_105 ha hb hab
  unfold pSet pUsed
  have hne : (a == b) = false := by simp [hab]
  have ha' : (a >= 15) = false := by simp; omega
  have hb' : (b >= 15) = false := by simp; omega
  by_cases hlo : pIdx a b < 53
  · simp only [hlo, ↓reduceIte, hne, ha', hb', Bool.false_or, decide_false, Bool.false_eq_true]
    rw [nat_and_ne_zero_iff]
    exact ⟨pIdx a b, by rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp,
      by rw [Nat.testBit_shiftLeft]; simp⟩
  · simp only [hlo, ↓reduceIte, hne, ha', hb', Bool.false_or, decide_false, Bool.false_eq_true]
    rw [nat_and_ne_zero_iff]
    exact ⟨pIdx a b - 53, by rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp,
      by rw [Nat.testBit_shiftLeft]; simp⟩

theorem pUsed_pSet_other (lo hi a b x y : Nat)
    (ha : a < 15) (hb : b < 15) (hab : a ≠ b)
    (hx : x < 15) (hy : y < 15) (hxy : x ≠ y)
    (hne1 : ¬ (x = a ∧ y = b)) (hne2 : ¬ (x = b ∧ y = a)) :
    let (l', h') := pSet lo hi a b
    pUsed l' h' x y = pUsed lo hi x y := by
  have hidx_ne : pIdx x y ≠ pIdx a b := fun heq => by
    rcases pIdx_inj hx hy hxy ha hb hab heq with h | h
    · exact hne1 h
    · exact hne2 h
  unfold pSet pUsed
  have hxne : (x == y) = false := by simp [hxy]
  have hx' : (x >= 15) = false := by simp; omega
  have hy' : (y >= 15) = false := by simp; omega
  by_cases h1 : pIdx a b < 53 <;> by_cases h2 : pIdx x y < 53
  · simp only [h1, h2, ↓reduceIte, hxne, hx', hy', Bool.false_or, Bool.false_eq_true]
    congr 2
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi1 : i = pIdx x y
    · subst hi1
      have : pIdx x y - pIdx a b ≠ 0 ∨ ¬ pIdx a b ≤ pIdx x y := by omega
      rcases this with hd | hle
      · have : (1 : Nat).testBit (pIdx x y - pIdx a b) = false := by
          cases hb0 : (1 : Nat).testBit (pIdx x y - pIdx a b); rfl; exfalso; exact hd ((testBit_one_iff _).mp hb0)
        simp [this]
      · simp [hle]
    · have : i - pIdx x y ≠ 0 ∨ ¬ pIdx x y ≤ i := by omega
      rcases this with hd | hle
      · have : (1 : Nat).testBit (i - pIdx x y) = false := by
          cases hb0 : (1 : Nat).testBit (i - pIdx x y); rfl; exfalso; exact hd ((testBit_one_iff _).mp hb0)
        simp [this]
      · simp [hle]
  · simp only [h1, h2, ↓reduceIte, hxne, hx', hy', Bool.false_or, Bool.false_eq_true]
  · simp only [h1, h2, ↓reduceIte, hxne, hx', hy', Bool.false_or, Bool.false_eq_true]
  · simp only [h1, h2, ↓reduceIte, hxne, hx', hy', Bool.false_or, Bool.false_eq_true]
    congr 2
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi1 : i = pIdx x y - 53
    · subst hi1
      have : (pIdx x y - 53) - (pIdx a b - 53) ≠ 0 ∨ ¬ pIdx a b - 53 ≤ pIdx x y - 53 := by omega
      rcases this with hd | hle
      · have : (1 : Nat).testBit ((pIdx x y - 53) - (pIdx a b - 53)) = false := by
          cases hb0 : (1 : Nat).testBit ((pIdx x y - 53) - (pIdx a b - 53)); rfl; exfalso; exact hd ((testBit_one_iff _).mp hb0)
        simp [this]
      · simp [hle]
    · have : i - (pIdx x y - 53) ≠ 0 ∨ ¬ pIdx x y - 53 ≤ i := by omega
      rcases this with hd | hle
      · have : (1 : Nat).testBit (i - (pIdx x y - 53)) = false := by
          cases hb0 : (1 : Nat).testBit (i - (pIdx x y - 53)); rfl; exfalso; exact hd ((testBit_one_iff _).mp hb0)
        simp [this]
      · simp [hle]

theorem availDaysGo_mem (fm : Nat) : ∀ (ds : List Nat) (start d : Nat),
    d < ds.length → (dayAt ds d &&& fm) = 0 → (start + d) ∈ availDaysGo fm ds start
  | [], _, _, hd, _ => by simp at hd
  | m :: rest, start, 0, _, h0 => by
    simp [dayAt] at h0
    simp [availDaysGo, h0]
  | m :: rest, start, d' + 1, hd, h0 => by
    simp [dayAt] at h0
    simp only [List.length_cons] at hd
    have ih := availDaysGo_mem fm rest (start + 1) d' (by omega) h0
    have heq : start + 1 + d' = start + (d' + 1) := by omega
    rw [heq] at ih
    unfold availDaysGo
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

theorem validPairsC_acc (lo hi dm u b' : Nat) (p : Nat × Nat) : ∀ (n : Nat) (acc : List (Nat × Nat)),
    p ∈ acc → p ∈ validPairsC lo hi dm u b' n acc
  | 0, _, h => h
  | n' + 1, acc, h => by
    unfold validPairsC
    split
    · exact validPairsC_acc lo hi dm u b' p n' acc h
    · exact validPairsC_acc lo hi dm u b' p n' _ (List.mem_cons_of_mem _ h)

theorem validPairsC_mem (lo hi dm u b' : Nat) : ∀ (n c : Nat) (acc : List (Nat × Nat)),
    (b', c) ∈ acc ∨ (c < n ∧ b' < c ∧ c ≠ u ∧ hasPt dm c = false ∧ pUsed lo hi u c = false ∧ pUsed lo hi b' c = false) →
    (b', c) ∈ validPairsC lo hi dm u b' n acc
  | 0, c, acc, h => by
    rcases h with h1 | ⟨hc, _⟩
    · exact h1
    · omega
  | n' + 1, c, acc, h => by
    unfold validPairsC
    by_cases heq : c = n'
    · rcases h with h1 | ⟨_, hbc, hcu, hdm, huc, hbc'⟩
      · rw [heq] at h1 ⊢
        split
        · exact validPairsC_acc lo hi dm u b' (b', n') n' acc h1
        · exact validPairsC_acc lo hi dm u b' (b', n') n' _ (List.mem_cons_of_mem _ h1)
      · rw [heq] at hbc hcu hdm huc hbc' ⊢
        have hcond : (n' <= b' || n' == u || hasPt dm n' || pUsed lo hi u n' || pUsed lo hi b' n') = false := by
          simp [hcu, hdm, huc, hbc', show ¬ (n' ≤ b') by omega]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact validPairsC_acc lo hi dm u b' (b', n') n' _ List.mem_cons_self
    · split
      · apply validPairsC_mem lo hi dm u b' n' c acc
        rcases h with h1 | ⟨hc, rest⟩
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, rest⟩
      · apply validPairsC_mem lo hi dm u b' n' c _
        rcases h with h1 | ⟨hc, rest⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨by omega, rest⟩

theorem validPairsB_mem (lo hi dm u : Nat) : ∀ (n b c : Nat) (acc : List (Nat × Nat)),
    (b, c) ∈ acc ∨ (b < n ∧ c < 15 ∧ b < c ∧ b ≠ u ∧ c ≠ u ∧
      hasPt dm b = false ∧ hasPt dm c = false ∧
      pUsed lo hi u b = false ∧ pUsed lo hi u c = false ∧ pUsed lo hi b c = false) →
    (b, c) ∈ validPairsB lo hi dm u n acc
  | 0, b, c, acc, h => by
    rcases h with h1 | ⟨hb, _⟩
    · exact h1
    · omega
  | n' + 1, b, c, acc, h => by
    unfold validPairsB
    by_cases heq : b = n'
    · rcases h with h1 | ⟨_, hc, hbc, hbu, hcu, hdmb, hdmc, hub, huc, hbc'⟩
      · rw [heq] at h1 ⊢
        split
        · exact validPairsB_mem lo hi dm u n' n' c acc (Or.inl h1)
        · exact validPairsB_mem lo hi dm u n' n' c _ (Or.inl (validPairsC_acc lo hi dm u n' (n', c) 15 acc h1))
      · rw [heq] at hbc hbu hdmb hub hbc' ⊢
        have hcond : (n' == u || hasPt dm n' || pUsed lo hi u n') = false := by
          simp [hbu, hdmb, hub]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hin := validPairsC_mem lo hi dm u n' 15 c acc (Or.inr ⟨hc, hbc, hcu, hdmc, huc, hbc'⟩)
        exact validPairsB_mem lo hi dm u n' n' c _ (Or.inl hin)
    · split
      · apply validPairsB_mem lo hi dm u n' b c acc
        rcases h with h1 | ⟨hb, rest⟩
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, rest⟩
      · apply validPairsB_mem lo hi dm u n' b c _
        rcases h with h1 | ⟨hb, rest⟩
        · exact Or.inl (validPairsC_acc lo hi dm u n' (b, c) 15 acc h1)
        · exact Or.inr ⟨by omega, rest⟩

theorem validPairs_mem {lo hi dm u b c : Nat}
    (hb : b < 15) (hc : c < 15) (hbc : b < c) (hbu : b ≠ u) (hcu : c ≠ u)
    (hdmb : hasPt dm b = false) (hdmc : hasPt dm c = false)
    (hub : pUsed lo hi u b = false) (huc : pUsed lo hi u c = false) (hbc' : pUsed lo hi b c = false) :
    (b, c) ∈ validPairs lo hi dm u :=
  validPairsB_mem lo hi dm u 15 b c [] (Or.inr ⟨hb, hc, hbc, hbu, hcu, hdmb, hdmc, hub, huc, hbc'⟩)

theorem canCoverPC_complete : ∀ (sub cands : List Triple) (used : Nat),
    (∀ t ∈ sub, t ∈ cands) →
    (∀ t₁ ∈ sub, ∀ t₂ ∈ sub, t₁ ≠ t₂ → (triMask t₁.1 t₁.2.1 t₁.2.2 &&& triMask t₂.1 t₂.2.1 t₂.2.2) = 0) →
    sub.Nodup →
    (∀ t ∈ sub, (used &&& triMask t.1 t.2.1 t.2.2) = 0) →
    sub.foldl (fun acc t => acc ||| triMask t.1 t.2.1 t.2.2) used = 32767 →
    canCoverPC used cands = true
  | sub, [], used, hsub, _, _, _, hfold => by
    cases sub with
    | nil => simp only [List.foldl_nil] at hfold; simp [canCoverPC, hfold]
    | cons t _ => exact False.elim (by simpa using hsub t List.mem_cons_self)
  | sub, u :: rest, used, hsub, hdisj, hnd, hdu, hfold => by
    unfold canCoverPC
    by_cases hfull : used = 32767
    · simp [hfull]
    · simp only
      by_cases hu : u ∈ sub
      · have hzero := hdu u hu
        simp only [hzero]
        have hrem_sub : ∀ t ∈ sub.erase u, t ∈ rest := by
          intro t ht
          have hne : t ≠ u := fun he => by subst he; exact hnd.not_mem_erase ht
          have hmem : t ∈ sub := List.mem_of_mem_erase ht
          rcases List.mem_cons.mp (hsub t hmem) with rfl | hr
          · exact absurd rfl hne
          · exact hr
        have hrem_du : ∀ t ∈ sub.erase u, ((used ||| triMask u.1 u.2.1 u.2.2) &&& triMask t.1 t.2.1 t.2.2) = 0 := by
          intro t ht
          have hne : t ≠ u := fun he => by subst he; exact hnd.not_mem_erase ht
          have hmem : t ∈ sub := List.mem_of_mem_erase ht
          apply nat_and_eq_zero_iff.mpr; intro i hi
          rw [Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h1 | h2
          · exact nat_and_eq_zero_iff.mp (hdu t hmem) i h1
          · exact nat_and_eq_zero_iff.mp (hdisj u hu t hmem hne.symm) i h2
        have hrem_disj : ∀ t₁ ∈ sub.erase u, ∀ t₂ ∈ sub.erase u, t₁ ≠ t₂ →
            (triMask t₁.1 t₁.2.1 t₁.2.2 &&& triMask t₂.1 t₂.2.1 t₂.2.2) = 0 := fun t1 h1 t2 h2 hne =>
          hdisj t1 (List.mem_of_mem_erase h1) t2 (List.mem_of_mem_erase h2) hne
        have hfold_perm : ∀ (xs : List Triple) (acc : Nat),
            xs.foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) acc =
            acc ||| xs.foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 := by
          intro xs; induction xs with
          | nil => intro acc; simp
          | cons x xs ih =>
            intro acc; simp only [List.foldl_cons]
            rw [ih (acc ||| triMask x.1 x.2.1 x.2.2), ih (0 ||| triMask x.1 x.2.1 x.2.2)]
            simp [Nat.or_assoc]
        have hfold_eq : (sub.erase u).foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) (used ||| triMask u.1 u.2.1 u.2.2) = 32767 := by
          -- Both foldl over sub and (u :: sub.erase u) compute the same bitwise OR!
          have heq_or : ∀ (xs : List Triple) (x : Triple), x ∈ xs →
              xs.foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 =
              triMask x.1 x.2.1 x.2.2 ||| (xs.erase x).foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 := by
            intro xs x hx; induction xs with
            | nil => simp at hx
            | cons y ys ih =>
              simp only [List.foldl_cons]
              by_cases hxy : y = x
              · subst hxy; simp [List.erase_cons_head]; rw [hfold_perm]
              · have hxb : (y == x) = false := by simp [hxy]
                simp only [List.erase_cons, hxb, Nat.zero_or]
                have hxys : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hxy)
                have hcons : (y :: ys.erase x).foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 =
                    triMask y.1 y.2.1 y.2.2 ||| (ys.erase x).foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 := by
                  rw [List.foldl_cons, Nat.zero_or, hfold_perm]
                rw [hfold_perm ys (triMask y.1 y.2.1 y.2.2), ih hxys]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hcons]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]; cases (triMask y.1 y.2.1 y.2.2).testBit i <;> cases (triMask x.1 x.2.1 x.2.2).testBit i <;> simp
          rw [hfold_perm sub used, heq_or sub u hu] at hfold
          rw [hfold_perm (sub.erase u) (used ||| triMask u.1 u.2.1 u.2.2), Nat.or_assoc]
          exact hfold
        have ih := canCoverPC_complete (sub.erase u) rest (used ||| triMask u.1 u.2.1 u.2.2)
          hrem_sub hrem_disj (hnd.erase u) hrem_du hfold_eq
        simp [ih]
      · have hrem_sub : ∀ t ∈ sub, t ∈ rest := fun t ht =>
          (List.mem_cons.mp (hsub t ht)).resolve_left (fun he => hu (he ▸ ht))
        have ih := canCoverPC_complete sub rest used hrem_sub hdisj hnd hdu hfold
        split <;> simp [ih]

/-- Mathematical invariant of a partial completion `remDays` of `(lo, hi, days, blks)` into a KTS(15). -/
structure ValidExt (lo hi : Nat) (days : List Nat) (blks : List Triple) (remDays : List (List Triple)) : Prop where
  days_len : days.length = 7
  rem_len : remDays.length = 7
  ord : ∀ t ∈ remDays.flatten, ord15 t
  day_disj : ∀ d < 7, ∀ t ∈ remDays.getD d [],
    (dayAt days d &&& triMask t.1 t.2.1 t.2.2) = 0
  day_pair_disj : ∀ d < 7, ∀ t₁ ∈ remDays.getD d [], ∀ t₂ ∈ remDays.getD d [], t₁ ≠ t₂ →
    (triMask t₁.1 t₁.2.1 t₁.2.2 &&& triMask t₂.1 t₂.2.1 t₂.2.2) = 0
  day_cover_pt : ∀ d < 7, ∀ p < 15,
    hasPt (dayAt days d) p = false → ∃ t ∈ remDays.getD d [], inT t p
  pair_unused_iff : ∀ a < 15, ∀ b < 15, a ≠ b →
    (pUsed lo hi a b = false ↔ ∃ t ∈ remDays.flatten, pairIn a b t)
  pair_unique : ∀ t₁ ∈ remDays.flatten, ∀ t₂ ∈ remDays.flatten, ∀ x y,
    pairIn x y t₁ → pairIn x y t₂ → t₁ = t₂
  rem_nodup : remDays.flatten.Nodup
  total_len : blks.length + remDays.flatten.length = 29

def IsResolvable (blocks : List Triple) : Prop :=
  ∃ pcs : List (List Triple),
    (∀ pc ∈ pcs,
      (∀ t ∈ pc, t ∈ blocks) ∧
      pc.Nodup ∧
      (∀ t₁ ∈ pc, ∀ t₂ ∈ pc, t₁ ≠ t₂ → (triMask t₁.1 t₁.2.1 t₁.2.2 &&& triMask t₂.1 t₂.2.1 t₂.2.2) = 0) ∧
      pc.foldl (fun acc t => acc ||| triMask t.1 t.2.1 t.2.2) 0 = 32767) ∧
    (∀ t ∈ blocks, ∃ pc ∈ pcs, t ∈ pc)

theorem hasZeroPC_sound {blks : List Triple} {bt : Triple} (h : hasZeroPC blks bt = true) :
    ¬ IsResolvable blks := by
  intro ⟨pcs, hpcs, hcov⟩
  unfold hasZeroPC at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hbt : bt ∈ blks := by
    rcases List.any_eq_true.mp h.1 with ⟨u, hu, heq⟩
    simp only [sameTriple, Bool.and_eq_true, beq_iff_eq] at heq
    rcases bt with ⟨b1, b2, b3⟩; rcases u with ⟨u1, u2, u3⟩
    rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact hu
  obtain ⟨pc, hpc, hbt_pc⟩ := hcov bt hbt
  obtain ⟨hpc_sub, hpc_nd, hpc_disj, hpc_fold⟩ := hpcs pc hpc
  let tm := triMask bt.1 bt.2.1 bt.2.2
  let cands := blks.filter (fun u => (triMask u.1 u.2.1 u.2.2 &&& tm) == 0)
  have hsub_cands : ∀ t ∈ pc.erase bt, t ∈ cands := by
    intro t ht
    have hne : t ≠ bt := fun he => by subst he; exact hpc_nd.not_mem_erase ht
    have hm : t ∈ pc := List.mem_of_mem_erase ht
    refine List.mem_filter.mpr ⟨hpc_sub t hm, ?_⟩
    simp only [beq_iff_eq]
    rw [Nat.and_comm]
    exact hpc_disj bt hbt_pc t hm hne.symm
  have hdisj_er : ∀ t₁ ∈ pc.erase bt, ∀ t₂ ∈ pc.erase bt, t₁ ≠ t₂ →
      (triMask t₁.1 t₁.2.1 t₁.2.2 &&& triMask t₂.1 t₂.2.1 t₂.2.2) = 0 :=
    fun t1 h1 t2 h2 hne => hpc_disj t1 (List.mem_of_mem_erase h1) t2 (List.mem_of_mem_erase h2) hne
  have hdu_er : ∀ t ∈ pc.erase bt, (tm &&& triMask t.1 t.2.1 t.2.2) = 0 := by
    intro t ht
    have hne : t ≠ bt := fun he => by subst he; exact hpc_nd.not_mem_erase ht
    exact hpc_disj bt hbt_pc t (List.mem_of_mem_erase ht) hne.symm
  have hfold_er : (pc.erase bt).foldl (fun acc t => acc ||| triMask t.1 t.2.1 t.2.2) tm = 32767 := by
    have hperm : ∀ (xs : List Triple) (acc : Nat),
        xs.foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) acc =
        acc ||| xs.foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        rw [ih (acc ||| triMask x.1 x.2.1 x.2.2), ih (0 ||| triMask x.1 x.2.1 x.2.2)]
        simp [Nat.or_assoc]
    have heq_or : ∀ (xs : List Triple) (x : Triple), x ∈ xs →
        xs.foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 =
        triMask x.1 x.2.1 x.2.2 ||| (xs.erase x).foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 := by
      intro xs x hx; induction xs with
      | nil => simp at hx
      | cons y ys ih =>
        simp only [List.foldl_cons]
        by_cases hxy : y = x
        · subst hxy; simp [List.erase_cons_head]; rw [hperm]
        · have hxb : (y == x) = false := by simp [hxy]
          simp only [List.erase_cons, hxb, Nat.zero_or]
          have hxys : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hxy)
          have hcons : (y :: ys.erase x).foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 =
              triMask y.1 y.2.1 y.2.2 ||| (ys.erase x).foldl (fun a t => a ||| triMask t.1 t.2.1 t.2.2) 0 := by
            rw [List.foldl_cons, Nat.zero_or, hperm]
          rw [hperm ys (triMask y.1 y.2.1 y.2.2), ih hxys]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hcons]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]; cases (triMask y.1 y.2.1 y.2.2).testBit i <;> cases (triMask x.1 x.2.1 x.2.2).testBit i <;> simp
    rw [hperm (pc.erase bt) tm, ← heq_or pc bt hbt_pc, hpc_fold]
  have hcan := canCoverPC_complete (pc.erase bt) cands tm hsub_cands hdisj_er (hpc_nd.erase bt) hdu_er hfold_er
  have hf := h.2
  rw [hcan] at hf
  contradiction

theorem checkLeafList_sound {blks : List Triple} :
    ∀ {t2List : List (List Triple)} {badBlocks : List Triple},
    checkLeafList blks t2List badBlocks = true →
    ∀ t2 ∈ t2List, ¬ IsResolvable (t2 ++ blks)
  | [], [], _, t2, ht2 => by simp at ht2
  | t2 :: r2, bt :: rb, h, x, hx => by
    simp only [checkLeafList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact hasZeroPC_sound h.1
    · exact checkLeafList_sound h.2 x hxr
  | _ :: _, [], h, _, _ => by simp [checkLeafList] at h
  | [], _ :: _, h, _, _ => by simp [checkLeafList] at h

theorem normTri_inT (a b c z : Nat) : inT (normTri a b c) z ↔ z = a ∨ z = b ∨ z = c := by
  unfold normTri inT
  by_cases h1 : a < b <;> simp only [h1, ↓reduceIte]
  · by_cases h2 : b < c <;> simp only [h2, ↓reduceIte]
    · omega
    · by_cases h3 : a < c <;> simp only [h3, ↓reduceIte] <;> omega
  · by_cases h2 : a < c <;> simp only [h2, ↓reduceIte]
    · omega
    · by_cases h3 : b < c <;> simp only [h3, ↓reduceIte] <;> omega

theorem triple_eq_normTri {t : Triple} (ho : ord15 t) {a b c : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : inT t a) (hb : inT t b) (hc : inT t c) : t = normTri a b c := by
  rcases t with ⟨t1, t2, t3⟩
  unfold ord15 at ho; dsimp only at ho
  simp only [inT] at ha hb hc
  unfold normTri
  by_cases h1 : a < b <;> simp only [h1, ↓reduceIte]
  · by_cases h2 : b < c <;> simp only [h2, ↓reduceIte]
    · rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> first | rfl | omega
    · by_cases h3 : a < c <;> simp only [h3, ↓reduceIte] <;>
        rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> first | rfl | omega
  · by_cases h2 : a < c <;> simp only [h2, ↓reduceIte]
    · rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> first | rfl | omega
    · by_cases h3 : b < c <;> simp only [h3, ↓reduceIte] <;>
        rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> first | rfl | omega

theorem pUsed_addTri_iff {lo hi a b c x y : Nat}
    (ha : a < 15) (hb : b < 15) (hc : c < 15) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x < 15) (hy : y < 15) (hxy : x ≠ y) :
    let (l', h') := addTri lo hi a b c
    pUsed l' h' x y = true ↔ pUsed lo hi x y = true ∨ pairIn x y (normTri a b c) := by
  unfold addTri
  cases hp1 : pSet lo hi a b with
  | mk l1 h1 =>
    cases hp2 : pSet l1 h1 a c with
    | mk l2 h2 =>
      cases hp3 : pSet l2 h2 b c with
      | mk l3 h3 =>
        dsimp only
        have step : ∀ (la ha' u v : Nat), u < 15 → v < 15 → u ≠ v →
            let (lb, hb') := pSet la ha' u v
            pUsed lb hb' x y = true ↔ pUsed la ha' x y = true ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
          intro la ha' u v hu hv huv
          by_cases h1' : x = u ∧ y = v
          · rcases h1' with ⟨rfl, rfl⟩
            have hs := pUsed_pSet_self la ha' x y hu hv huv
            cases hp : pSet la ha' x y with
            | mk lb hb' => rw [hp] at hs; dsimp only at hs ⊢; simp [hs]
          · by_cases h2' : x = v ∧ y = u
            · rcases h2' with ⟨rfl, rfl⟩
              have hs := pUsed_pSet_self la ha' y x hu hv huv
              cases hp : pSet la ha' y x with
              | mk lb hb' =>
                dsimp only; rw [pUsed_symm lb hb' x y]; rw [hp] at hs; dsimp only at hs; simp [hs]
            · have ho := pUsed_pSet_other la ha' u v x y hu hv huv hx hy hxy h1' h2'
              cases hp : pSet la ha' u v with
              | mk lb hb' =>
                rw [hp] at ho; dsimp only at ho ⊢; simp [ho, h1', h2']
        have s1 := step lo hi a b ha hb hab; rw [hp1] at s1; dsimp only at s1
        have s2 := step l1 h1 a c ha hc hac; rw [hp2] at s2; dsimp only at s2
        have s3 := step l2 h2 b c hb hc hbc; rw [hp3] at s3; dsimp only at s3
        rw [hp2, hp3]; dsimp only
        rw [s3, s2, s1]
        simp only [pairIn, normTri_inT, hxy, ne_eq, not_false_eq_true, true_and]
        constructor
        · rintro (((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact Or.inr ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
          · exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
          · exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        · rintro (h | ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩) <;> simp_all

theorem testBit_triMask {a b c p : Nat} :
    hasPt (triMask a b c) p = true ↔ p = a ∨ p = b ∨ p = c := by
  unfold hasPt triMask
  rw [nat_and_ne_zero_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [Nat.testBit_shiftLeft] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff] at h2
    have hip : i = p := by omega
    subst hip
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff] at h1
    omega
  · intro hp
    refine ⟨p, ?_, ?_⟩
    · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff]
      omega
    · rw [Nat.testBit_shiftLeft]; simp

theorem dayAt_daySet_self : ∀ (days : List Nat) (d v : Nat), d < days.length →
    dayAt (daySet days d v) d = v
  | [], _, _, hd => by simp at hd
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, d' + 1, v, hd => by
    simp only [List.length_cons] at hd
    exact dayAt_daySet_self rest d' v (by omega)

theorem dayAt_daySet_other : ∀ (days : List Nat) (d d' v : Nat), d ≠ d' →
    dayAt (daySet days d v) d' = dayAt days d'
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: rest, d + 1, d' + 1, v, hne => dayAt_daySet_other rest d d' v (by omega)

theorem daySet_length : ∀ (days : List Nat) (d v : Nat), (daySet days d v).length = days.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: rest, d + 1, v => by simp [daySet, daySet_length rest d v]

theorem erase_day_mem_flatten {remDays : List (List Triple)} {d : Nat} {t : Triple}
    (hd : d < remDays.length) (hnd : remDays.flatten.Nodup) (ht : t ∈ remDays.getD d []) :
    let remDays' := remDays.set d ((remDays.getD d []).erase t)
    (∀ x, x ∈ remDays'.flatten ↔ x ∈ remDays.flatten ∧ x ≠ t) ∧
    remDays'.flatten.Nodup ∧
    remDays'.flatten.length + 1 = remDays.flatten.length := by
  induction remDays generalizing d with
  | nil => simp at hd
  | cons ds rest ih =>
    cases d with
    | zero =>
      simp only [List.getD_cons_zero, List.set_cons_zero, List.flatten_cons, List.nodup_append] at ht hnd ⊢
      have hnd_ds : ds.Nodup := hnd.1
      have hnd_rest : rest.flatten.Nodup := hnd.2.1
      have hdisj : ∀ a ∈ ds, ∀ b ∈ rest.flatten, a ≠ b := hnd.2.2
      refine ⟨fun x => ?_, ?_, ?_⟩
      · constructor
        · intro hx
          rcases List.mem_append.mp hx with h1 | h2
          · have hne : x ≠ t := fun he => by subst he; exact hnd_ds.not_mem_erase h1
            exact ⟨List.mem_append.mpr (Or.inl (List.mem_of_mem_erase h1)), hne⟩
          · exact ⟨List.mem_append.mpr (Or.inr h2), fun he => hdisj t ht x h2 he.symm⟩
        · rintro ⟨hx, hne⟩
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append.mpr (Or.inl ((List.mem_erase_of_ne hne).mpr h1))
          · exact List.mem_append.mpr (Or.inr h2)
      · exact ⟨hnd_ds.erase t, hnd_rest, fun a ha b hb => hdisj a (List.mem_of_mem_erase ha) b hb⟩
      · have her := List.length_erase_of_mem ht
        have hpos : 0 < ds.length := List.length_pos_of_mem ht
        simp only [List.length_append]; omega
    | succ d' =>
      simp only [List.getD_cons_succ, List.set_cons_succ, List.flatten_cons, List.nodup_append] at ht hnd ⊢
      simp only [List.length_cons] at hd
      obtain ⟨hmem, hnd', hlen'⟩ := ih (by omega) hnd.2.1 ht
      refine ⟨fun x => ?_, ?_, ?_⟩
      · constructor
        · intro hx
          rcases List.mem_append.mp hx with h1 | h2
          · have hne : x ≠ t := by
              intro he; subst he
              have ht_rest : x ∈ rest.flatten := by
                have hget : rest.getD d' [] = rest[d']'(by omega) := by simp [List.getD, show d' < rest.length by omega]
                rw [hget] at ht
                exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, ht⟩
              exact hnd.2.2 x h1 x ht_rest rfl
            exact ⟨List.mem_append.mpr (Or.inl h1), hne⟩
          · have ⟨hm, hne⟩ := (hmem x).mp h2
            exact ⟨List.mem_append.mpr (Or.inr hm), hne⟩
        · rintro ⟨hx, hne⟩
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append.mpr (Or.inl h1)
          · exact List.mem_append.mpr (Or.inr ((hmem x).mpr ⟨h2, hne⟩))
      · refine ⟨hnd.1, hnd', fun a ha b hb => ?_⟩
        exact hnd.2.2 a ha b ((hmem b).mp hb).1
      · simp only [List.length_append]; omega

theorem triMask_eq_normTri (a b c : Nat) :
    let t0 := normTri a b c
    triMask t0.1 t0.2.1 t0.2.2 = triMask a b c := by
  dsimp only
  apply Nat.eq_of_testBit_eq; intro i
  have ht0 : ∀ p, (triMask (normTri a b c).1 (normTri a b c).2.1 (normTri a b c).2.2).testBit p = true ↔ p = a ∨ p = b ∨ p = c := by
    intro p; unfold triMask; simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff]
    have hn := normTri_inT a b c p; unfold inT at hn
    constructor
    · intro h
      apply hn.mp
      rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    · intro h
      rcases hn.mpr h with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr ⟨by omega, by omega⟩
  have habc : ∀ p, (triMask a b c).testBit p = true ↔ p = a ∨ p = b ∨ p = c := by
    intro p; unfold triMask; simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> omega
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr ⟨by omega, by omega⟩
  cases hb1 : (triMask (normTri a b c).1 (normTri a b c).2.1 (normTri a b c).2.2).testBit i <;>
  cases hb2 : (triMask a b c).testBit i
  · rfl
  · have := (ht0 i).mpr ((habc i).mp hb2); rw [hb1] at this; contradiction
  · have := (habc i).mpr ((ht0 i).mp hb1); rw [hb2] at this; contradiction
  · rfl

theorem hasPt_or_eq {m1 m2 p : Nat} : hasPt (m1 ||| m2) p = (hasPt m1 p || hasPt m2 p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true]
  unfold hasPt
  rw [nat_and_ne_zero_iff, nat_and_ne_zero_iff, nat_and_ne_zero_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [Nat.testBit_or, Bool.or_eq_true] at h1
    rcases h1 with hm1 | hm2
    · exact Or.inl ⟨i, hm1, h2⟩
    · exact Or.inr ⟨i, hm2, h2⟩
  · rintro (⟨i, hm1, h2⟩ | ⟨i, hm2, h2⟩)
    · exact ⟨i, by rw [Nat.testBit_or, hm1]; rfl, h2⟩
    · exact ⟨i, by rw [Nat.testBit_or, hm2]; simp, h2⟩

theorem getD_set_self {α : Type} : ∀ (xs : List α) (d : Nat) (v defv : α), d < xs.length → (xs.set d v).getD d defv = v
  | [], _, _, _, hd => by simp at hd
  | _ :: _, 0, _, _, _ => rfl
  | _ :: rest, d' + 1, v, defv, hd => by
    simp only [List.length_cons] at hd
    exact getD_set_self rest d' v defv (by omega)

theorem getD_set_other {α : Type} : ∀ (xs : List α) (d d' : Nat) (v defv : α), d ≠ d' → (xs.set d v).getD d' defv = xs.getD d' defv
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | _ :: rest, d + 1, d' + 1, v, defv, hne => getD_set_other rest d d' v defv (by omega)

theorem nodup_of_mem_flatten {α : Type} : ∀ {xs : List (List α)} {l : List α},
    xs.flatten.Nodup → l ∈ xs → l.Nodup
  | [], _, _, h => by simp at h
  | _ :: _, _, hnd, hm => by
    simp only [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hm with rfl | hr
    · exact hnd.1
    · exact nodup_of_mem_flatten hnd.2.1 hr

theorem validExt_step {lo hi : Nat} {days : List Nat} {blks : List Triple}
    {remDays : List (List Triple)} (hv : ValidExt lo hi days blks remDays)
    {d a b c : Nat} (hd : d < 7)
    (ha : a < 15) (hb : b < 15) (hc : c < 15)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : normTri a b c ∈ remDays.getD d []) :
    let (lo', hi') := addTri lo hi a b c
    let days' := daySet days d (dayAt days d ||| triMask a b c)
    let remDays' := remDays.set d ((remDays.getD d []).erase (normTri a b c))
    ValidExt lo' hi' days' (normTri a b c :: blks) remDays' := by
  let t0 := normTri a b c
  have htm_eq : triMask t0.1 t0.2.1 t0.2.2 = triMask a b c := triMask_eq_normTri a b c
  have hd_rem : d < remDays.length := by rw [hv.rem_len]; exact hd
  have hd_days : d < days.length := by rw [hv.days_len]; exact hd
  have hmem_flat : t0 ∈ remDays.flatten := by
    have heq : remDays.getD d [] = remDays[d]'hd_rem := by simp [List.getD, hd_rem]
    rw [heq] at ht
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hd_rem, ht⟩
  have hfl := erase_day_mem_flatten hd_rem hv.rem_nodup ht
  cases hadd : addTri lo hi a b c with
  | mk lo' hi' =>
    dsimp only
    refine {
      days_len := by rw [daySet_length, hv.days_len]
      rem_len := by rw [List.length_set, hv.rem_len]
      ord := fun t ht' => hv.ord t ((hfl.1 t).mp ht').1
      day_disj := fun d' hd' t ht' => by
        by_cases he : d = d'
        · subst he
          rw [dayAt_daySet_self days d _ hd_days]
          rw [getD_set_self remDays d _ [] hd_rem] at ht'
          have hne : t ≠ t0 := fun heq => by
            subst heq
            have hget : remDays.getD d [] = remDays[d]'hd_rem := by simp [List.getD, hd_rem]
            have hnd : (remDays.getD d []).Nodup := by
              rw [hget]
              exact nodup_of_mem_flatten hv.rem_nodup (List.getElem_mem hd_rem)
            exact hnd.not_mem_erase ht'
          have hm : t ∈ remDays.getD d [] := List.mem_of_mem_erase ht'
          apply nat_and_eq_zero_iff.mpr; intro i hi
          rw [Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h1 | h2
          · exact nat_and_eq_zero_iff.mp (hv.day_disj d hd' t hm) i h1
          · have h2' : (triMask t0.1 t0.2.1 t0.2.2).testBit i = true := by rw [htm_eq]; exact h2
            exact nat_and_eq_zero_iff.mp (hv.day_pair_disj d hd' t0 ht t hm hne.symm) i h2'
        · rw [getD_set_other remDays d d' _ [] he] at ht'
          rw [dayAt_daySet_other days d d' _ he]
          exact hv.day_disj d' hd' t ht'
      day_pair_disj := fun d' hd' t1 h1 t2 h2 hne => by
        by_cases he : d = d'
        · subst he; rw [getD_set_self remDays d _ [] hd_rem] at h1 h2
          exact hv.day_pair_disj d hd' t1 (List.mem_of_mem_erase h1) t2 (List.mem_of_mem_erase h2) hne
        · rw [getD_set_other remDays d d' _ [] he] at h1 h2
          exact hv.day_pair_disj d' hd' t1 h1 t2 h2 hne
      day_cover_pt := fun d' hd' p hp hnp => by
        by_cases he : d = d'
        · subst he
          rw [dayAt_daySet_self days d _ hd_days] at hnp
          rw [hasPt_or_eq, Bool.or_eq_false_iff] at hnp
          obtain ⟨t, ht_d, hpt⟩ := hv.day_cover_pt d hd' p hp hnp.1
          have hne : t ≠ t0 := by
            intro heq; subst heq
            have : p = a ∨ p = b ∨ p = c := (normTri_inT a b c p).mp hpt
            have := testBit_triMask.mpr this
            rw [hnp.2] at this; contradiction
          refine ⟨t, ?_, hpt⟩
          rw [getD_set_self remDays d _ [] hd_rem]
          exact (List.mem_erase_of_ne hne).mpr ht_d
        · rw [dayAt_daySet_other days d d' _ he] at hnp
          rw [getD_set_other remDays d d' _ [] he]
          exact hv.day_cover_pt d' hd' p hp hnp
      pair_unused_iff := fun x hx y hy hxy => by
        have hstep := pUsed_addTri_iff (lo := lo) (hi := hi) ha hb hc hab hac hbc hx hy hxy
        rw [hadd] at hstep; dsimp only at hstep
        have hf : pUsed lo' hi' x y = false ↔ ¬ (pUsed lo hi x y = true ∨ pairIn x y t0) := by
          cases hp : pUsed lo' hi' x y
          · constructor
            · intro _ hbad; have := hstep.mpr hbad; rw [hp] at this; contradiction
            · intro _; rfl
          · constructor
            · intro h; contradiction
            · intro hnot; exact False.elim (hnot (hstep.mp hp))
        rw [hf]
        constructor
        · intro hnot
          have h1 : pUsed lo hi x y = false := by cases hp : pUsed lo hi x y; rfl; exfalso; exact hnot (Or.inl hp)
          obtain ⟨t, ht_f, hpt⟩ := (hv.pair_unused_iff x hx y hy hxy).mp h1
          have hne : t ≠ t0 := fun heq => hnot (Or.inr (heq ▸ hpt))
          exact ⟨t, (hfl.1 t).mpr ⟨ht_f, hne⟩, hpt⟩
        · rintro ⟨t, ht_f, hpt⟩ hbad
          obtain ⟨ht_old, hne⟩ := (hfl.1 t).mp ht_f
          rcases hbad with hu | hp0
          · have hf0 := (hv.pair_unused_iff x hx y hy hxy).mpr ⟨t, ht_old, hpt⟩
            rw [hu] at hf0; contradiction
          · exact hne (hv.pair_unique t ht_old t0 hmem_flat x y hpt hp0)
      pair_unique := fun t1 h1 t2 h2 x y hp1 hp2 =>
        hv.pair_unique t1 ((hfl.1 t1).mp h1).1 t2 ((hfl.1 t2).mp h2).1 x y hp1 hp2
      rem_nodup := hfl.2.1
      total_len := by simp only [List.length_cons]; have := hfl.2.2; have := hv.total_len; omega
    }

theorem triple_from_pair_in_rem {lo hi : Nat} {days : List Nat} {blks : List Triple}
    {remDays : List (List Triple)} (hv : ValidExt lo hi days blks remDays)
    {u v : Nat} (hu : u < 15) (hv' : v < 15) (huv : u ≠ v) (hpu : pUsed lo hi u v = false) :
    ∃ t ∈ remDays.flatten, ∃ w < 15, w ≠ u ∧ w ≠ v ∧
      t = normTri u v w ∧ pUsed lo hi u w = false ∧ pUsed lo hi v w = false := by
  obtain ⟨t, ht, hpt⟩ := (hv.pair_unused_iff u hu v hv' huv).mp hpu
  have ho := hv.ord t ht
  have hw_ex : ∃ w, w ≠ u ∧ w ≠ v ∧ inT t w := by
    rcases t with ⟨a, b, c⟩
    simp only [ord15, inT, pairIn] at ho hpt
    rcases hpt.2.1 with rfl | rfl | rfl <;> rcases hpt.2.2 with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact ⟨c, by omega, by omega, Or.inr (Or.inr rfl)⟩
    · exact ⟨b, by omega, by omega, Or.inr (Or.inl rfl)⟩
    · exact ⟨c, by omega, by omega, Or.inr (Or.inr rfl)⟩
    · exact absurd rfl huv
    · exact ⟨a, by omega, by omega, Or.inl rfl⟩
    · exact ⟨b, by omega, by omega, Or.inr (Or.inl rfl)⟩
    · exact ⟨a, by omega, by omega, Or.inl rfl⟩
    · exact absurd rfl huv
  obtain ⟨w, hwu, hwv, hwt⟩ := hw_ex
  have hw15 : w < 15 := by
    rcases t with ⟨a, b, c⟩; simp only [ord15, inT] at ho hwt; omega
  have hteq := triple_eq_normTri ho huv hwu.symm hwv.symm hpt.2.1 hpt.2.2 hwt
  have hpuw := (hv.pair_unused_iff u hu w hw15 hwu.symm).mpr ⟨t, ht, ⟨hwu.symm, hpt.2.1, hwt⟩⟩
  have hpvw := (hv.pair_unused_iff v hv' w hw15 hwv.symm).mpr ⟨t, ht, ⟨hwv.symm, hpt.2.2, hwt⟩⟩
  exact ⟨t, ht, w, hw15, hwu, hwv, hteq, hpuw, hpvw⟩

theorem day_of_mem_flatten {remDays : List (List Triple)} {t : Triple} (hlen : remDays.length = 7)
    (ht : t ∈ remDays.flatten) : ∃ d < 7, t ∈ remDays.getD d [] := by
  obtain ⟨ds, hds, ht_ds⟩ := List.mem_flatten.mp ht
  obtain ⟨⟨d, hd⟩, heq⟩ := List.mem_iff_get.mp hds
  refine ⟨d, by omega, ?_⟩
  have hget : remDays.getD d [] = remDays.get ⟨d, hd⟩ := by simp [List.getD, hd]
  rw [hget, heq]; exact ht_ds

theorem hasPt_false_of_disj {dm a b c p : Nat} (hd : (dm &&& triMask a b c) = 0)
    (hp : p = a ∨ p = b ∨ p = c) : hasPt dm p = false := by
  cases hb : hasPt dm p
  · rfl
  · exfalso
    unfold hasPt at hb
    obtain ⟨i, hdm, hip⟩ := nat_and_ne_zero_iff.mp hb
    rw [Nat.testBit_shiftLeft] at hip
    simp only [Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff] at hip
    have h0 : i = p := by omega
    subst h0
    have ht : (triMask a b c).testBit i = true := by
      unfold triMask
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff]
      omega
    have hf := (nat_and_eq_zero_iff.mp hd) i hdm
    rw [ht] at hf; contradiction

/-- Main soundness theorem: a verified certificate rules out EVERY valid KTS(15) extension
    whose replacement `K2 = t2 ++ (blks ++ remDays.flatten)` is resolvable! -/
theorem checkCert_sound {t1 : List Triple} {t2List : List (List Triple)} :
    ∀ (cert : Cert) {lo hi : Nat} {days : List Nat} {blks : List Triple} {remDays : List (List Triple)},
    checkCert t1 t2List lo hi days blks cert = true →
    ValidExt lo hi days blks remDays →
    ∀ t2 ∈ t2List, ¬ IsResolvable (t2 ++ blks ++ remDays.flatten)
  | .dp u v, lo, hi, days, blks, remDays, hc, hv, _, _, _ => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨huv, hv15⟩, hpu⟩, hnc⟩ := hc
    obtain ⟨_, _, w, hw15, hwu, hwv, _, hpuw, hpvw⟩ := triple_from_pair_in_rem hv (by omega) hv15 (by omega) hpu
    rcases noCommonNeighbor_sound hnc hw15 hwu hwv with h1 | h2
    · rw [hpuw] at h1; contradiction
    · rw [hpvw] at h2; contradiction
  | .cf u1 v1 w1 u2 v2 w2, lo, hi, days, blks, remDays, hc, hv, _, _, _ => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hp1⟩, hu1⟩, h3⟩, h4⟩, hp2⟩, hu2⟩, hsh⟩ := hc
    obtain ⟨tA, htA, wA, hwA, hwuA, hwvA, hteqA, huwA, hvwA⟩ := triple_from_pair_in_rem hv (by omega) h2 (by omega) hp1
    obtain ⟨tB, htB, wB, hwB, hwuB, hwvB, hteqB, huwB, hvwB⟩ := triple_from_pair_in_rem hv (by omega) h4 (by omega) hp2
    have ewA := uniqueNeighbor_sound hu1 hwA hwuA hwvA huwA hvwA
    have ewB := uniqueNeighbor_sound hu2 hwB hwuB hwvB huwB hvwB
    subst ewA; subst ewB
    -- tA = normTri u1 v1 wA and tB = normTri u2 v2 wB share 2 distinct vertices, hence tA = tB!
    have hmem_pair : ∃ x y, x ≠ y ∧ inT tA x ∧ inT tA y ∧ inT tB x ∧ inT tB y := by
      unfold shareTwo at hsh
      rw [← hteqA, ← hteqB] at hsh
      rcases tA with ⟨a1, a2, a3⟩; rcases tB with ⟨b1, b2, b3⟩
      have hoA := hv.ord (a1, a2, a3) htA
      have hoB := hv.ord (b1, b2, b3) htB
      simp only [ord15] at hoA hoB
      simp only [inT]
      cases h1' : (a1 == b1 || a1 == b2 || a1 == b3) <;>
      cases h2' : (a2 == b1 || a2 == b2 || a2 == b3) <;>
      cases h3' : (a3 == b1 || a3 == b2 || a3 == b3)
      · rw [h1', h2', h3'] at hsh; exact absurd hsh (by decide)
      · rw [h1', h2', h3'] at hsh; exact absurd hsh (by decide)
      · rw [h1', h2', h3'] at hsh; exact absurd hsh (by decide)
      · have p2 : a2 = b1 ∨ a2 = b2 ∨ a2 = b3 := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h2'
        have p3 : a3 = b1 ∨ a3 = b2 ∨ a3 = b3 := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h3'
        exact ⟨a2, a3, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega, by omega⟩
      · rw [h1', h2', h3'] at hsh; exact absurd hsh (by decide)
      · have p1 : a1 = b1 ∨ a1 = b2 ∨ a1 = b3 := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h1'
        have p3 : a3 = b1 ∨ a3 = b2 ∨ a3 = b3 := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h3'
        exact ⟨a1, a3, by omega, Or.inl rfl, Or.inr (Or.inr rfl), by omega, by omega⟩
      · have p1 : a1 = b1 ∨ a1 = b2 ∨ a1 = b3 := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h1'
        have p2 : a2 = b1 ∨ a2 = b2 ∨ a2 = b3 := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h2'
        exact ⟨a1, a2, by omega, Or.inl rfl, Or.inr (Or.inl rfl), by omega, by omega⟩
      · rw [h1', h2', h3'] at hsh; exact absurd hsh (by decide)
    obtain ⟨x, y, hxy, hxa, hya, hxb, hyb⟩ := hmem_pair
    have heq := hv.pair_unique tA htA tB htB x y ⟨hxy, hxa, hya⟩ ⟨hxy, hxb, hyb⟩
    rw [heq, hteqB] at hteqA
    rw [← hteqA] at hsh
    have hoB := hv.ord tB htB
    rw [hteqB] at hoB
    rcases htri : normTri u2 v2 wB with ⟨c1, c2, c3⟩
    rw [htri] at hsh hoB
    simp only [ord15] at hoB
    unfold shareTwo at hsh
    simp at hsh
  | .nd u v w, lo, hi, days, blks, remDays, hc, hv, _, _, _ => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨huv, hv15⟩, hpu⟩, hun⟩, hempty⟩ := hc
    obtain ⟨t, ht, w', hw', hwu, hwv, hteq, hpuw, hpvw⟩ := triple_from_pair_in_rem hv (by omega) hv15 (by omega) hpu
    have ew := uniqueNeighbor_sound hun hw' hwu hwv hpuw hpvw; subst ew
    obtain ⟨d, hd, htd⟩ := day_of_mem_flatten hv.rem_len ht
    have hdisj := hv.day_disj d hd t htd
    rw [hteq, triMask_eq_normTri] at hdisj
    have hmem := availDaysGo_mem (triMask u v w') days 0 d (by rw [hv.days_len]; exact hd) hdisj
    simp only [availDays, List.isEmpty_iff] at hempty
    rw [hempty] at hmem; simp at hmem
  | .ds d u, lo, hi, days, blks, remDays, hc, hv, _, _, _ => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hd, hu⟩, hnp⟩, hempty⟩ := hc
    obtain ⟨t, htd, htu⟩ := hv.day_cover_pt d hd u hu hnp
    have ht_flat : t ∈ remDays.flatten := by
      have hr : d < remDays.length := by rw [hv.rem_len]; exact hd
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem hr, by simpa [List.getD, hr] using htd⟩
    have ho := hv.ord t ht_flat
    have hdisj := hv.day_disj d hd t htd
    have hbc_ex : ∃ b c, b < c ∧ c < 15 ∧ b ≠ u ∧ c ≠ u ∧ inT t b ∧ inT t c := by
      rcases t with ⟨a, b, c⟩; simp only [ord15, inT] at ho htu
      rcases htu with rfl | rfl | rfl
      · exact ⟨b, c, by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨a, c, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨a, b, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    obtain ⟨b, c, hbc, hc15, hbu, hcu, htb, htc⟩ := hbc_ex
    have htri := triple_eq_normTri ho hbu.symm hcu.symm (by omega) htu htb htc
    rw [htri, triMask_eq_normTri] at hdisj
    have hmem := validPairs_mem (by omega) hc15 hbc hbu hcu
      (hasPt_false_of_disj hdisj (Or.inr (Or.inl rfl)))
      (hasPt_false_of_disj hdisj (Or.inr (Or.inr rfl)))
      ((hv.pair_unused_iff u hu b (by omega) hbu.symm).mpr ⟨t, ht_flat, ⟨hbu.symm, htu, htb⟩⟩)
      ((hv.pair_unused_iff u hu c hc15 hcu.symm).mpr ⟨t, ht_flat, ⟨hcu.symm, htu, htc⟩⟩)
      ((hv.pair_unused_iff b (by omega) c hc15 (by omega)).mpr ⟨t, ht_flat, ⟨by omega, htb, htc⟩⟩)
    simp only [List.isEmpty_iff] at hempty
    rw [hempty] at hmem; simp at hmem
  | .ud u v w d sub, lo, hi, days, blks, remDays, hc, hv, t2, ht2, hres => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨huv, hv15⟩, hpu⟩, hun⟩, hav⟩, hsub⟩ := hc
    obtain ⟨t, ht, w', hw', hwu, hwv, hteq, hpuw, hpvw⟩ := triple_from_pair_in_rem hv (by omega) hv15 (by omega) hpu
    have ew := uniqueNeighbor_sound hun hw' hwu hwv hpuw hpvw; subst ew
    obtain ⟨d', hd', htd'⟩ := day_of_mem_flatten hv.rem_len ht
    have hdisj := hv.day_disj d' hd' t htd'
    rw [hteq, triMask_eq_normTri] at hdisj
    have hmem : d' ∈ availDays days (triMask u v w') := by
      simpa [availDays] using availDaysGo_mem (triMask u v w') days 0 d' (by rw [hv.days_len]; exact hd') hdisj
    rw [hav] at hmem; simp at hmem; subst hmem
    have hstep := validExt_step hv hd' (by omega) hv15 hw' (by omega) hwu.symm hwv.symm (hteq ▸ htd')
    cases hadd : addTri lo hi u v w' with
    | mk lo' hi' =>
      rw [hadd] at hstep hsub; dsimp only at hstep hsub
      have hih := checkCert_sound sub hsub hstep t2 ht2
      apply hih
      -- Same set of triples: t2 ++ (normTri u v w' :: blks) ++ remDays'.flatten has same membership as t2 ++ blks ++ remDays.flatten!
      have hd_rem : d' < remDays.length := by rw [hv.rem_len]; exact hd'
      have hfl := erase_day_mem_flatten hd_rem hv.rem_nodup (hteq ▸ htd')
      have hflat_m : normTri u v w' ∈ remDays.flatten := hteq ▸ ht
      obtain ⟨pcs, hpcs, hcov⟩ := hres
      refine ⟨pcs, fun pc hpc => ?_, fun blk hblk => ?_⟩
      · obtain ⟨psub, pnd, pdisj, pfold⟩ := hpcs pc hpc
        refine ⟨fun x hx => ?_, pnd, pdisj, pfold⟩
        have hm := psub x hx
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inr h2))
        · by_cases hxt : x = normTri u v w'
          · exact Or.inl (Or.inr (Or.inl hxt))
          · exact Or.inr ((hfl.1 x).mpr ⟨h3, hxt⟩)
      · simp only [List.mem_append, List.mem_cons] at hblk
        apply hcov blk; simp only [List.mem_append]
        rcases hblk with (h1 | (rfl | h2)) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr hflat_m
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ((hfl.1 blk).mp h3).1
  | .bd u v w kids, lo, hi, days, blks, remDays, hc, hv, t2, ht2, hres => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨huv, hv15⟩, hpu⟩, hun⟩, hkids⟩ := hc
    obtain ⟨t, ht, w', hw', hwu, hwv, hteq, hpuw, hpvw⟩ := triple_from_pair_in_rem hv (by omega) hv15 (by omega) hpu
    have ew := uniqueNeighbor_sound hun hw' hwu hwv hpuw hpvw; subst ew
    obtain ⟨d', hd', htd'⟩ := day_of_mem_flatten hv.rem_len ht
    have hdisj := hv.day_disj d' hd' t htd'
    rw [hteq, triMask_eq_normTri] at hdisj
    have hmem : d' ∈ availDays days (triMask u v w') := by
      simpa [availDays] using availDaysGo_mem (triMask u v w') days 0 d' (by rw [hv.days_len]; exact hd') hdisj
    have hpick : ∀ (av : List Nat) (ks : List (Nat × Cert)),
        checkKidsD t1 t2List lo hi days blks u v w' av ks = true → d' ∈ av →
        ∃ sub, (d', sub) ∈ ks ∧ checkCert t1 t2List (addTri lo hi u v w').1 (addTri lo hi u v w').2
          (daySet days d' (dayAt days d' ||| triMask u v w')) (normTri u v w' :: blks) sub = true := by
      intro av; induction av with
      | nil => intro _ _ hm; simp at hm
      | cons a ar ih =>
        intro ks hks hm
        cases ks with
        | nil => simp [checkKidsD] at hks
        | cons k kr =>
          rcases k with ⟨kd, sub⟩
          simp only [checkKidsD, Bool.and_eq_true, beq_iff_eq] at hks
          obtain ⟨hd_eq, hsub_ok, hrest_ok⟩ := hks
          rcases List.mem_cons.mp hm with rfl | hr
          · refine ⟨sub, ?_, hsub_ok⟩
            rw [hd_eq]; exact List.mem_cons_self
          · obtain ⟨s', hs', hok⟩ := ih kr hrest_ok hr
            exact ⟨s', List.mem_cons_of_mem _ hs', hok⟩
    obtain ⟨sub, hsub_mem, hsub⟩ := hpick _ _ hkids hmem
    have hsz : sizeOf sub < sizeOf kids := by
      have h1 := List.sizeOf_lt_of_mem hsub_mem
      have h2 : sizeOf sub < sizeOf (d', sub) := by simp; omega
      omega
    have hstep := validExt_step hv hd' (by omega) hv15 hw' (by omega) hwu.symm hwv.symm (hteq ▸ htd')
    cases hadd : addTri lo hi u v w' with
    | mk lo' hi' =>
      rw [hadd] at hstep hsub; dsimp only at hstep hsub
      have hih := checkCert_sound sub hsub hstep t2 ht2
      apply hih
      have hd_rem : d' < remDays.length := by rw [hv.rem_len]; exact hd'
      have hfl := erase_day_mem_flatten hd_rem hv.rem_nodup (hteq ▸ htd')
      have hflat_m : normTri u v w' ∈ remDays.flatten := hteq ▸ ht
      obtain ⟨pcs, hpcs, hcov⟩ := hres
      refine ⟨pcs, fun pc hpc => ?_, fun blk hblk => ?_⟩
      · obtain ⟨psub, pnd, pdisj, pfold⟩ := hpcs pc hpc
        refine ⟨fun x hx => ?_, pnd, pdisj, pfold⟩
        have hm := psub x hx; simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inr h2))
        · by_cases hxt : x = normTri u v w'
          · exact Or.inl (Or.inr (Or.inl hxt))
          · exact Or.inr ((hfl.1 x).mpr ⟨h3, hxt⟩)
      · simp only [List.mem_append, List.mem_cons] at hblk
        apply hcov blk; simp only [List.mem_append]
        rcases hblk with (h1 | (rfl | h2)) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr hflat_m
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ((hfl.1 blk).mp h3).1
  | .us d u b c sub, lo, hi, days, blks, remDays, hc, hv, t2, ht2, hres => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hd, hu⟩, hnp⟩, hvp⟩, hsub⟩ := hc
    obtain ⟨t, htd, htu⟩ := hv.day_cover_pt d hd u hu hnp
    have hd_rem : d < remDays.length := by rw [hv.rem_len]; exact hd
    have ht_flat : t ∈ remDays.flatten :=
      List.mem_flatten.mpr ⟨_, List.getElem_mem hd_rem, by simpa [List.getD, hd_rem] using htd⟩
    have ho := hv.ord t ht_flat
    have hdisj := hv.day_disj d hd t htd
    have hbc_ex : ∃ b' c', b' < c' ∧ c' < 15 ∧ b' ≠ u ∧ c' ≠ u ∧ inT t b' ∧ inT t c' := by
      rcases t with ⟨x, y, z⟩; simp only [ord15, inT] at ho htu
      rcases htu with rfl | rfl | rfl
      · exact ⟨y, z, by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨x, z, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨x, y, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    obtain ⟨b', c', hbc', hc15, hbu, hcu, htb, htc⟩ := hbc_ex
    have htri := triple_eq_normTri ho hbu.symm hcu.symm (by omega) htu htb htc
    rw [htri, triMask_eq_normTri] at hdisj
    have hmem := validPairs_mem (by omega) hc15 hbc' hbu hcu
      (hasPt_false_of_disj hdisj (Or.inr (Or.inl rfl)))
      (hasPt_false_of_disj hdisj (Or.inr (Or.inr rfl)))
      ((hv.pair_unused_iff u hu b' (by omega) hbu.symm).mpr ⟨t, ht_flat, ⟨hbu.symm, htu, htb⟩⟩)
      ((hv.pair_unused_iff u hu c' hc15 hcu.symm).mpr ⟨t, ht_flat, ⟨hcu.symm, htu, htc⟩⟩)
      ((hv.pair_unused_iff b' (by omega) c' hc15 (by omega)).mpr ⟨t, ht_flat, ⟨by omega, htb, htc⟩⟩)
    rw [hvp] at hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
    have hstep := validExt_step hv hd hu (by omega) hc15 hbu.symm hcu.symm (by omega) (htri ▸ htd)
    cases hadd : addTri lo hi u b' c' with
    | mk lo' hi' =>
      rw [hadd] at hstep hsub; dsimp only at hstep hsub
      have hih := checkCert_sound sub hsub hstep t2 ht2
      apply hih
      have hfl := erase_day_mem_flatten hd_rem hv.rem_nodup (htri ▸ htd)
      have hflat_m : normTri u b' c' ∈ remDays.flatten := htri ▸ ht_flat
      obtain ⟨pcs, hpcs, hcov⟩ := hres
      refine ⟨pcs, fun pc hpc => ?_, fun blk hblk => ?_⟩
      · obtain ⟨psub, pnd, pdisj, pfold⟩ := hpcs pc hpc
        refine ⟨fun x hx => ?_, pnd, pdisj, pfold⟩
        have hm := psub x hx; simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inr h2))
        · by_cases hxt : x = normTri u b' c'
          · exact Or.inl (Or.inr (Or.inl hxt))
          · exact Or.inr ((hfl.1 x).mpr ⟨h3, hxt⟩)
      · simp only [List.mem_append, List.mem_cons] at hblk
        apply hcov blk; simp only [List.mem_append]
        rcases hblk with (h1 | (rfl | h2)) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr hflat_m
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ((hfl.1 blk).mp h3).1
  | .bs d u kids, lo, hi, days, blks, remDays, hc, hv, t2, ht2, hres => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hd, hu⟩, hnp⟩, hkids⟩ := hc
    obtain ⟨t, htd, htu⟩ := hv.day_cover_pt d hd u hu hnp
    have hd_rem : d < remDays.length := by rw [hv.rem_len]; exact hd
    have ht_flat : t ∈ remDays.flatten :=
      List.mem_flatten.mpr ⟨_, List.getElem_mem hd_rem, by simpa [List.getD, hd_rem] using htd⟩
    have ho := hv.ord t ht_flat
    have hdisj := hv.day_disj d hd t htd
    have hbc_ex : ∃ b' c', b' < c' ∧ c' < 15 ∧ b' ≠ u ∧ c' ≠ u ∧ inT t b' ∧ inT t c' := by
      rcases t with ⟨x, y, z⟩; simp only [ord15, inT] at ho htu
      rcases htu with rfl | rfl | rfl
      · exact ⟨y, z, by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨x, z, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨x, y, by omega, by omega, by omega, by omega, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    obtain ⟨b', c', hbc', hc15, hbu, hcu, htb, htc⟩ := hbc_ex
    have htri := triple_eq_normTri ho hbu.symm hcu.symm (by omega) htu htb htc
    rw [htri, triMask_eq_normTri] at hdisj
    have hmem := validPairs_mem (by omega) hc15 hbc' hbu hcu
      (hasPt_false_of_disj hdisj (Or.inr (Or.inl rfl)))
      (hasPt_false_of_disj hdisj (Or.inr (Or.inr rfl)))
      ((hv.pair_unused_iff u hu b' (by omega) hbu.symm).mpr ⟨t, ht_flat, ⟨hbu.symm, htu, htb⟩⟩)
      ((hv.pair_unused_iff u hu c' hc15 hcu.symm).mpr ⟨t, ht_flat, ⟨hcu.symm, htu, htc⟩⟩)
      ((hv.pair_unused_iff b' (by omega) c' hc15 (by omega)).mpr ⟨t, ht_flat, ⟨by omega, htb, htc⟩⟩)
    have hpick : ∀ (av : List (Nat × Nat)) (ks : List (Nat × Nat × Cert)),
        checkKidsS t1 t2List lo hi days blks d u av ks = true → (b', c') ∈ av →
        ∃ sub, (b', c', sub) ∈ ks ∧ checkCert t1 t2List (addTri lo hi u b' c').1 (addTri lo hi u b' c').2
          (daySet days d (dayAt days d ||| triMask u b' c')) (normTri u b' c' :: blks) sub = true := by
      intro av; induction av with
      | nil => intro _ _ hm; simp at hm
      | cons a ar ih =>
        intro ks hks hm
        cases ks with
        | nil => simp [checkKidsS] at hks
        | cons k kr =>
          rcases a with ⟨ab, ac⟩; rcases k with ⟨kb, kc, sub⟩
          simp only [checkKidsS, Bool.and_eq_true, beq_iff_eq, and_assoc] at hks
          obtain ⟨hb_eq, hc_eq, hsub_ok, hrest_ok⟩ := hks
          rcases List.mem_cons.mp hm with heq | hr
          · cases heq
            subst hb_eq; subst hc_eq
            exact ⟨sub, List.mem_cons_self, hsub_ok⟩
          · obtain ⟨s', hs', hok⟩ := ih kr hrest_ok hr
            exact ⟨s', List.mem_cons_of_mem _ hs', hok⟩
    obtain ⟨sub, hsub_mem, hsub⟩ := hpick _ _ hkids hmem
    have hsz : sizeOf sub < sizeOf kids := by
      have h1 := List.sizeOf_lt_of_mem hsub_mem
      have h2 : sizeOf sub < sizeOf (b', c', sub) := by simp; omega
      omega
    have hstep := validExt_step hv hd hu (by omega) hc15 hbu.symm hcu.symm (by omega) (htri ▸ htd)
    cases hadd : addTri lo hi u b' c' with
    | mk lo' hi' =>
      rw [hadd] at hstep hsub; dsimp only at hstep hsub
      have hih := checkCert_sound sub hsub hstep t2 ht2
      apply hih
      have hfl := erase_day_mem_flatten hd_rem hv.rem_nodup (htri ▸ htd)
      have hflat_m : normTri u b' c' ∈ remDays.flatten := htri ▸ ht_flat
      obtain ⟨pcs, hpcs, hcov⟩ := hres
      refine ⟨pcs, fun pc hpc => ?_, fun blk hblk => ?_⟩
      · obtain ⟨psub, pnd, pdisj, pfold⟩ := hpcs pc hpc
        refine ⟨fun x hx => ?_, pnd, pdisj, pfold⟩
        have hm := psub x hx; simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inr h2))
        · by_cases hxt : x = normTri u b' c'
          · exact Or.inl (Or.inr (Or.inl hxt))
          · exact Or.inr ((hfl.1 x).mpr ⟨h3, hxt⟩)
      · simp only [List.mem_append, List.mem_cons] at hblk
        apply hcov blk; simp only [List.mem_append]
        rcases hblk with (h1 | (rfl | h2)) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr hflat_m
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ((hfl.1 blk).mp h3).1
  | .lf badBlocks, lo, hi, days, blks, remDays, hc, hv, t2, ht2, hres => by
    simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hlo_eq, hhi_eq⟩, _⟩, _⟩, hleaf⟩ := hc
    subst hlo_eq; subst hhi_eq
    have hrem_nil : remDays.flatten = [] := by
      cases hrf : remDays.flatten with
      | nil => rfl
      | cons t rest =>
        have ht : t ∈ remDays.flatten := by rw [hrf]; exact List.mem_cons_self
        have ho := hv.ord t ht
        rcases t with ⟨a, b, c⟩; simp only [ord15] at ho
        have hp := (hv.pair_unused_iff a (by omega) b (by omega) (by omega)).mpr
          ⟨(a, b, c), ht, ⟨by omega, Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩
        rw [pUsed_full (by omega) (by omega) (by omega)] at hp
        contradiction
    rw [hrem_nil, List.append_nil] at hres
    exact checkLeafList_sound hleaf t2 ht2 hres
termination_by cert => sizeOf cert
decreasing_by
  all_goals first | decreasing_tactic | (simp only [Cert.bd.sizeOf_spec, Cert.bs.sizeOf_spec, Cert.ud.sizeOf_spec, Cert.us.sizeOf_spec]; omega)

#print axioms checkCert_sound

end Kts15K22Sound
