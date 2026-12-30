#!/usr/bin/env python3
"""Generate deterministic standalone Lean 4.36 certificates from selected points/*.json.

    python3 certify.py --out lean points/triangle-n025.json
    python3 certify.py --out lean --check points/triangle-n025.json
    lean +leanprover/lean4:v4.36.0 -j1 lean/Triangle25.lean

--check compares bytes. Run Lean separately to check the theorem.
"""
import argparse
import hashlib
import json
import re
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path


FRAMES = dict(square="unit-square", triangle="right", circle="unit-disk", convex="free")
CONTAINERS = dict(
    square="∀ p ∈ raw, 0 ≤ p.1 ∧ p.1 ≤ S ∧ 0 ≤ p.2 ∧ p.2 ≤ S",
    triangle="∀ p ∈ raw, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ S",
    circle="∀ p ∈ raw, p.1 * p.1 + p.2 * p.2 ≤ (S : Int) * S",
)
DIGITS = 32
BATCH = 5500  # split kernel reductions to bound peak memory


def det(a, b, c):
    return (b[0]-a[0]) * (c[1]-a[1]) - (b[1]-a[1]) * (c[0]-a[0])


def hull(points):
    def half(seq):
        chain = []
        for i in seq:
            while len(chain) > 1 and det(points[chain[-2]], points[chain[-1]], points[i]) <= 0:
                chain.pop()
            chain.append(i)
        return chain[:-1]

    order = sorted(range(len(points)), key=points.__getitem__)
    return half(order) + half(reversed(order))


def parse(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    shape, n, raw = data["variant"], data["n"], data["points"]
    if shape not in FRAMES or data["frame"] != FRAMES[shape]:
        raise ValueError(f"{path}: unknown frame or variant")
    if type(n) is not int or n < 3 or not isinstance(raw, list) or len(raw) != n:
        raise ValueError(f"{path}: wrong number of points")
    if not all(isinstance(p, list) and len(p) == 2 and all(
            isinstance(c, str) and re.fullmatch(r"-?[0-9]+(?:\.[0-9]+)?", c) for c in p) for p in raw):
        raise ValueError(f"{path}: expected pairs of plain decimal strings")
    # Formatting zeros must not change the mathematical certificate.
    k = max(len(c.partition(".")[2].rstrip("0")) for p in raw for c in p)
    scale = 10 ** k
    # The common power of ten clears every denominator, including trailing zeros.
    points = [tuple(int(Fraction(c) * scale) for c in p) for p in raw]
    return shape, n, k, points


CORE = '''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NAMESPACE
-- A common translation puts all coordinates in Nat for fast kernel arithmetic.
-- The theorem below checks the inverse map on the entire input, in order.
abbrev P := Nat × Nat
-- The two cyclic sums of the signed shoelace determinant.
def cyclic (a b c : P) : Nat := a.1*b.2 + b.1*c.2 + c.1*a.2
def det (a b c : P) : Int := (cyclic a b c : Int) - (cyclic a c b : Int)
def big (m : Nat) (a b c : P) :=
  let x := cyclic a b c
  let y := cyclic a c b
  (x+m).ble y || (y+m).ble x
theorem big_sound {m a b c} (h : big m a b c = true) :
    (m : Int) ≤ det a b c ∨ (m : Int) ≤ -det a b c := by
  simp only [big, Bool.or_eq_true, Nat.ble_eq] at h
  unfold det
  rw [Int.neg_sub]
  rcases h with h | h
  · right
    exact Int.le_sub_left_of_add_le (by rw [← Int.natCast_add]; exact Int.ofNat_le.mpr h)
  · left
    exact Int.le_sub_left_of_add_le (by rw [← Int.natCast_add]; exact Int.ofNat_le.mpr h)
def all1 (m : Nat) (a b : P) : List P → Bool | [] => true | c :: l => big m a b c && all1 m a b l
def all2 (m : Nat) (a : P) : List P → Bool | [] => true | b :: l => all1 m a b l && all2 m a l
def all3 (m : Nat) : List P → Bool | [] => true | a :: l => all2 m a l && all3 m l

-- Each batch covers the triples whose first index lies in its prefix.
def batch (m : Nat) : Nat → List P → Bool
  | 0, _ | _, [] => true
  | i+1, a :: l => all2 m a l && batch m i l
theorem join {m : Nat} : ∀ i (l : List P), batch m i l = true → all3 m (l.drop i) = true → all3 m l = true
  | 0, _, _, h => by simpa only [List.drop_zero] using h
  | _+1, [], _, _ => rfl
  | i+1, a::l, h, t => by
    simp only [batch, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1, join i l h.2 t⟩
theorem all1_sound {m a b} : ∀ {l : List P}, all1 m a b l = true → ∀ {c}, [c].Sublist l → big m a b c = true
  | [], _, _, h => by cases h
  | x :: l, h, c, s => by
    simp only [all1, Bool.and_eq_true] at h
    cases s with
    | cons _ s => exact all1_sound h.2 s
    | cons_cons _ _ => exact h.1
theorem all2_sound {m a} : ∀ {l : List P}, all2 m a l = true → ∀ {b c}, [b, c].Sublist l → big m a b c = true
  | [], _, _, _, h => by cases h
  | x :: l, h, b, c, s => by
    simp only [all2, Bool.and_eq_true] at h
    cases s with
    | cons _ s => exact all2_sound h.2 s
    | cons_cons _ s => exact all1_sound h.1 s
theorem all3_sound {m} : ∀ {l : List P}, all3 m l = true → ∀ {a b c}, [a, b, c].Sublist l →
    (m : Int) ≤ det a b c ∨ (m : Int) ≤ -det a b c
  | [], _, _, _, _, h => by cases h
  | x :: l, h, a, b, c, s => by
    simp only [all3, Bool.and_eq_true] at h
    cases s with
    | cons _ s => exact all3_sound h.2 s
    | cons_cons _ s => exact big_sound (all2_sound h.1 s)
'''

CONVEX = """
def boundary : List P := [VERTICES]
def edges := boundary.zip (boundary.drop 1 ++ boundary.take 1)
def area2 : Int :=
  (edges.map fun e => (e.1.1 : Int) * e.2.2 - (e.2.1 : Int) * e.1.2).sum

def verticesOK := 3 ≤ boundary.length ∧ boundary.Nodup ∧ ∀ p ∈ boundary, p ∈ pts
def encloses := ∀ e ∈ edges, e.1 ≠ e.2 ∧ ∀ p ∈ pts, 0 ≤ det e.1 e.2 p
def complete := ∀ a ∈ pts, ∀ b ∈ pts, a ≠ b →
    (∀ c ∈ pts, 0 ≤ det a b c) → (a,b) ∈ edges
-- The elementary list implications suffice here, with no function extensionality.
theorem fromAll {α : Type} {f : α → Bool} {l : List α} (h : l.all f = true) :
    ∀ x ∈ l, f x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hx => exact ih h.2 x hx

theorem fromAny {α : Type} {f : α → Bool} {l : List α} (h : l.any f = true) :
    ∃ x ∈ l, f x = true := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨y, .head _, h⟩
    · obtain ⟨x, hx, eq⟩ := ih h
      exact ⟨x, .tail _ hx, eq⟩

def found {α : Type} [DecidableEq α] (x : α) (l : List α) := l.any fun y => decide (x = y)
theorem fromFound {α : Type} [DecidableEq α] {x : α} {l : List α}
    (h : found x l = true) : x ∈ l := by
  obtain ⟨y, hy, eq⟩ := fromAny h
  have e : x = y := of_decide_eq_true eq
  rw [e]
  exact hy

theorem vertices : verticesOK := by
  have h : 3 ≤ boundary.length ∧ boundary.Nodup ∧
      (∀ p ∈ boundary, found p pts = true) := by decide +kernel
  exact ⟨h.1, h.2.1, fun p hp => fromFound (h.2.2 p hp)⟩
theorem inside : encloses := by unfold encloses; decide +kernel
-- A pair omitted from the cycle has a vertex strictly to its right.
def checked (a b : P) :=
  decide (a = b) || (boundary.any fun c => (cyclic a b c).blt (cyclic a c b)) || found (a,b) edges
def row (a : P) := pts.all (checked a)
theorem joinRows (i : Nat) (l : List P) (h : (l.take i).all row = true)
    (t : (l.drop i).all row = true) : l.all row = true := by
  have s : (l.take i ++ l.drop i).all row = true :=
    List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨h,t⟩)
  rwa [List.take_append_drop] at s
ROWS
theorem exhaustive : complete := by
  intro a ha b hb ne supp
  have hr : pts.all (checked a) = true := fromAll omitted a ha
  have ok := fromAll hr b hb
  simp only [checked, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (eq | witness) | edge
  · exact (ne eq).elim
  · obtain ⟨c, hc, neg⟩ := fromAny witness
    simp only [Nat.blt_eq] at neg
    have bad : det a b c < 0 := Int.sub_neg_of_lt (Int.ofNat_lt.mpr neg)
    exact (Int.not_lt_of_ge (supp c (vertices.2.2 c hc)) bad).elim
  · exact fromFound edge
theorem area : (D : Int) = area2 := by decide +kernel
"""


def row_batches(n):
    starts = range(0, n, 12)
    return "".join(f"theorem rows{i} : ((pts.drop {i}).take 12).all row = true := by decide +kernel\n"
                   for i in starts) + "theorem omitted : pts.all row = true :=\n" + "".join(
        f"  joinRows 12 (pts.drop {i}) rows{i} (\n" for i in starts) + "  (by rfl)" + ")" * len(starts) + "\n"


def batches(n):
    start, parts = 0, []
    while start < n:
        stop = start + 1
        while stop < n and comb(n-start, 3) - comb(n-stop-1, 3) <= BATCH:
            stop += 1
        parts.append((start, stop - start))
        start = stop
    return "".join(f"theorem batch{i} : batch M {k} (pts.drop {i}) = true := by decide +kernel\n"
                   for i, k in parts) + "theorem triples : all3 M pts = true :=\n" + "".join(
        f"  join {k} (pts.drop {i}) batch{i} (\n" for i, k in parts) + "  (by rfl)" + ")" * len(parts) + "\n"


def witness(indices):
    # Construct Sublist directly. Lean's general decision procedure uses additional axioms.
    proof = "List.nil_sublist _"
    for j in reversed(range(indices[-1] + 1)):
        proof = (".cons_cons _ (" if j in indices else ".cons _ (") + proof + ")"
    return ", ".join(f"raw[{i}]!" for i in indices) + ", " + proof


def certificate(path):
    """Return the file name and exact source for a single path."""
    shape, n, k, points = parse(path)
    name = shape.capitalize() + str(n)
    s = 10 ** k
    shift = max(0, -min(min(p) for p in points))
    m, indices = min((abs(det(points[i], points[j], points[l])), (i, j, l))
                     for i, j, l in combinations(range(n), 3))
    if not m:
        raise ValueError(f"{path}: collinear or repeated points")
    if shape == "convex":
        border = hull(points)
        area = sum(det((0, 0), points[a], points[b]) for a, b in zip(border, border[1:]+border[:1]))
        denominator = str(area)
        region = CONVEX.replace("ROWS", row_batches(n)).replace("VERTICES", ", ".join(f"pts[{i}]!" for i in border))
        condition = "verticesOK ∧ encloses ∧ complete ∧ (D : Int) = area2"
        evidence = "⟨vertices, inside, exhaustive, area⟩"
    else:
        area = s * s * (1 if shape == "triangle" else 2)
        denominator = "S * S" if shape == "triangle" else "2 * S * S"
        condition = CONTAINERS[shape]
        region = f"theorem inside : {condition} := by decide +kernel\n"
        evidence = "inside"
    lower = m * 10**DIGITS // area
    if lower <= 0:
        raise ValueError(f"{path}: positive lower bound needs more decimal places")
    units = "triangle area before division by pi" if shape == "circle" else "triangle area / container area"
    lines = ",\n  ".join(map(str, points))
    return name + ".lean", f"""/-! Heilbronn, {shape}, n = {n}. Divide raw coordinates by 10^{k}.
The minimum {units} is at least {lower // 10**DIGITS}.{lower % 10**DIGITS:0{DIGITS}d}.
Core Lean 4.36. The integer statement is at the end of the file. -/
{CORE.replace("NAMESPACE", name)}
def S : Nat := 10^{k}
def shift : Nat := {shift}
def raw : List (Int × Int) := [
  {lines}]
def encode (p : Int × Int) : P := ((p.1 + shift).toNat, (p.2 + shift).toNat)
def decode (p : P) : Int × Int := ((p.1 : Int) - shift, (p.2 : Int) - shift)
def pts := raw.map encode
def M : Nat := {m}
def D : Nat := {denominator}
def lower : Nat := {lower}

theorem faithful : (∀ p ∈ raw, decode (encode p) = p) := by decide +kernel
theorem count : raw.length = {n} ∧ raw.Nodup ∧ pts.length = {n} ∧ pts.Nodup := by decide +kernel
{region}
{batches(n)}
def determinant (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

-- Relate the fast cyclic sums to the ordinary determinant on the signed input.
theorem invariant (a b c : P) :
    determinant (decode a) (decode b) (decode c) = det a b c := by
  have diff (x y z : Int) : x - z - (y - z) = x - y := Int.add_sub_add_right x (-z) y
  have swap (x y z w : Int) : x - y - (z - w) = x - z - (y - w) := by
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
      Int.add_assoc, Int.add_comm, Int.add_left_comm]
  simp only [determinant, decode, diff, det, cyclic, Int.natCast_add, Int.natCast_mul,
    Int.sub_mul, Int.mul_sub]
  rw [swap, diff]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem exact_bound (a b c : Int × Int) (h : [a,b,c].Sublist raw) :
    (M : Int) ≤ determinant a b c ∨ (M : Int) ≤ -determinant a b c := by
  have h' : [encode a, encode b, encode c].Sublist pts := h.map encode
  have e := invariant (encode a) (encode b) (encode c)
  rw [faithful a (h.subset (by simp)), faithful b (h.subset (by simp)),
    faithful c (h.subset (by simp))] at e
  rw [e]
  exact all3_sound triples h'

theorem sharp : ∃ a b c, [a,b,c].Sublist raw ∧ (determinant a b c = M ∨ determinant a b c = -(M : Int)) :=
  ⟨{witness(indices)}, by decide +kernel⟩
def bounds := 0 < M ∧ 0 < D ∧ 0 < lower ∧
    lower * D ≤ M * 10^{DIGITS} ∧ M * 10^{DIGITS} < (lower + 1) * D
theorem arithmetic : bounds := by unfold bounds; decide +kernel

theorem record : raw.length = {n} ∧ raw.Nodup ∧ pts.length = {n} ∧ pts.Nodup ∧
    (∀ p ∈ raw, decode (encode p) = p) ∧ ({condition}) ∧ bounds ∧
    (∃ a b c, [a,b,c].Sublist raw ∧ (determinant a b c = M ∨ determinant a b c = -(M : Int))) ∧
    (∀ a b c, [a,b,c].Sublist raw → (M : Int) ≤ determinant a b c ∨ (M : Int) ≤ -determinant a b c) :=
  ⟨count.1, count.2.1, count.2.2.1, count.2.2.2, faithful, {evidence}, arithmetic,
   sharp, exact_bound⟩
end {name}
#print axioms {name}.record
"""


REFERENCE = "Reference44.lean"
# The existing CI example was first shipped under Square44.lean. It is
# deliberately independent of the current set of table credits.
REFERENCE_SHA256 = "32b26d1f06316c33b7cabc67de14f7367941ce1b200d5a472d6bd2eb8266a9fa"


def reference_ok(folder):
    sample = folder / REFERENCE
    if (not sample.is_file() or sample.is_symlink()
            or hashlib.sha256(sample.read_bytes()).hexdigest() != REFERENCE_SHA256):
        raise ValueError("the historical 44-point reference is missing or has changed")


def verify_index(inputs, folder):
    """Require a bijection between the point files and the current Lean proofs."""
    reference_ok(folder)
    expected = {REFERENCE}
    for path in inputs:
        name, body = certificate(path)
        if name in expected:
            raise ValueError(f"duplicate proof name: {name}")
        data = json.loads(path.read_text(encoding="utf-8"))
        if path.name != f"{data['variant']}-n{data['n']:03d}.json":
            raise ValueError(f"wrong point file name: {path.name}")
        out = folder / name
        if not out.is_file() or out.is_symlink() or out.read_bytes() != body.encode("utf-8"):
            raise ValueError(f"missing or stale certificate: {name}")
        expected.add(name)
    if len(expected) == 1:
        raise ValueError("empty set of current configurations")
    extra = {p.name for p in folder.glob("*.lean")} - expected
    if extra:
        raise ValueError(f"unmatched certificates: {sorted(extra)}")
    return len(expected) - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("inputs", nargs="+", type=Path)
    args = parser.parse_args()
    if not args.check:
        args.out.mkdir(parents=True, exist_ok=True)
    seen = set()
    for path in args.inputs:
        filename, body = certificate(path)
        file = args.out / filename
        if file in seen:
            raise SystemExit(f"duplicate certificate target: {file}")
        seen.add(file)
        if args.check:
            if not file.is_file() or file.read_bytes() != body.encode("utf-8"):
                raise SystemExit(f"missing or stale certificate: {file}")
        else:
            file.write_bytes(body.encode("utf-8"))
        print(file)


if __name__ == "__main__":
    main()
