-- Negative control: claiming k = 22 is valid with a corrupted triple / wrong count MUST fail Lean typechecking.
namespace Kts15NegCtrl

abbrev Triple := Nat × Nat × Nat
abbrev PClass := List Triple
abbrev Kts := List PClass

def tripleValid (t : Triple) : Bool := t.1 < t.2.1 && t.2.1 < t.2.2 && t.2.2 < 15
def pcMask : List Triple → Nat
  | [] => 0
  | t :: rest => ((1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)) ||| pcMask rest
def pclassValid (pc : PClass) : Bool := pc.length == 5 && pc.all tripleValid && pcMask pc == 32767

def badPC : PClass := [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13)]
theorem bad_pc_must_fail : pclassValid badPC = true := by decide

end Kts15NegCtrl
