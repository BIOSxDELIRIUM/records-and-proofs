-- Independent negative control for comb-6644180:
-- Claims W_5' with triangular outer face [0,1,2] is resolved by [0, 1] (FALSE: dim(W_5')=3!).
def w5AdjList : List (List Bool) :=
  [[false, true, true, true, true, true], [true, false, true, false, false, true],
   [true, true, false, true, false, false], [true, false, true, false, true, false],
   [true, false, false, true, false, true], [true, true, false, false, true, false]]
def w5DistList : List (List Nat) :=
  [[0, 1, 1, 1, 1, 1], [1, 0, 1, 2, 2, 1], [1, 1, 0, 1, 2, 2],
   [1, 2, 1, 0, 1, 2], [1, 2, 2, 1, 0, 1], [1, 1, 2, 2, 1, 0]]
def w5Outer : List Nat := [0, 1, 2]
def proj (x : Nat) : Nat := if x < 6 then x else w5Outer.getD (x - 6) 0
def pendDist (x y : Nat) : Nat :=
  if x == y then 0
  else (w5DistList.getD (proj x) []).getD (proj y) 0 + (if x < 6 then 0 else 1) + (if y < 6 then 0 else 1)
def badRes2 : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b =>
    if a == b then true else pendDist 0 a != pendDist 0 b || pendDist 1 a != pendDist 1 b
theorem bad_w5p_res2 : badRes2 = true := by decide
