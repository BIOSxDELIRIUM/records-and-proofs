/-!
# Zero-Mathlib Exact Rational Kernel (`RatQ`) for Erdős #65(ii) Wave 3 Formalization

Zero `set_option`, zero `sorry`, zero `native_decide`.
Provides reduced exact rationals (`RatQ.mkRed`) with `Decidable` `le`, `lt`, `equiv`,
plus exact definitions of `short(t) = 2t(1 + (t - 1)^2)`, `T_rowA(v, Δ, p)`, and
`T_heavy(v, Δ, p)` matching `erdos65_stationary_20261228/heavy.json` (`B_H = 642118608`,
`C_H = 7756472`, `τ_H = 726`).
-/

namespace Erdos65Wave3

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace RatQ

def mkRed (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  let g := Nat.gcd n.natAbs d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hd' : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg
  ⟨n / (g : Int), d / g, hd'⟩

def ofInt (n : Int) : RatQ := ⟨n, 1, by decide⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := mkRed n d hd

def add (a b : RatQ) : RatQ :=
  mkRed (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
        (Nat.mul_pos a.den_pos b.den_pos)

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  mkRed (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def invPos (a : RatQ) (h : 0 < a.num) : RatQ :=
  have ha : 0 < a.num.natAbs := by omega
  mkRed (a.den : Int) a.num.natAbs ha

def divNat (a : RatQ) (d : Nat) (hd : 0 < d) : RatQ :=
  mkRed a.num (a.den * d) (Nat.mul_pos a.den_pos hd)

def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def equiv (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

instance (a b : RatQ) : Decidable (le a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : RatQ) : Decidable (lt a b) := inferInstanceAs (Decidable (_ < _))
instance (a b : RatQ) : Decidable (equiv a b) := inferInstanceAs (Decidable (_ = _))

def sq (a : RatQ) : RatQ := mul a a
def pow (a : RatQ) : Nat → RatQ
  | 0 => ofInt 1
  | k + 1 => mul a (pow a k)

def minQ (a b : RatQ) : RatQ := if le a b then a else b
def maxQ (a b : RatQ) : RatQ := if le a b then b else a

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

end RatQ

/-! ## Exact Parameters of Row A and `heavy.json` (`sha256=3f1254bc...`) -/

def B_A : Int := 600600
def C_A : Int := 5100
def B_H : Int := 642118608   -- 2 * (111998800 + 114292994 + 94767510)
def C_H : Int := 7756472     -- 2 * (2809684 + 4762742 - 3694190)
def tau_H : Int := 726

/-- `short(t) = 2 * t * (1 + (t - 1)^2)` for exact rational `t`. -/
def shortQ (t : RatQ) : RatQ :=
  RatQ.mul (RatQ.mul (RatQ.ofInt 2) t)
    (RatQ.add (RatQ.ofInt 1) (RatQ.sq (RatQ.sub t (RatQ.ofInt 1))))

/-- `T_rowA(v, Δ, p)` for positive integer `v > 0`. -/
def T_rowA (v : Nat) (hv : 0 < v) (delta p : Int) : RatQ :=
  let t := RatQ.add (RatQ.ofInt 6) (RatQ.mkRed (2 * p - 18) v hv)
  let term := RatQ.add (RatQ.mul (RatQ.ofInt B_A) (RatQ.sub (RatQ.mkPos p 3) (RatQ.ofInt 3)))
                       (RatQ.ofInt (C_A * delta))
  RatQ.add (RatQ.add (RatQ.mul (RatQ.ofInt 13750) t) (shortQ t))
           (RatQ.divNat term v hv)

/-- `T_heavy(v, Δ, p)` for positive integer `v > 0` using `heavy.json` (`B_H, C_H, tau_H`). -/
def T_heavy (v : Nat) (hv : 0 < v) (delta p : Int) : RatQ :=
  let t := RatQ.add (RatQ.ofInt 6) (RatQ.mkRed (2 * p - 18) v hv)
  let term1 := RatQ.mul (RatQ.ofInt B_H) (RatQ.sub (RatQ.mkPos p 3) (RatQ.ofInt 3))
  let term2 := RatQ.ofInt (C_H * delta - 2 * tau_H * delta * (delta + 2 * p - 18))
  let num := RatQ.add term1 term2
  RatQ.add (RatQ.add (RatQ.mul (RatQ.ofInt 13750) t) (shortQ t))
           (RatQ.divNat num (1000 * v) (Nat.mul_pos (by decide) hv))

/-- Exact rational value `T_heavy(82800, 209, 0) = 36269402681488831 / 438012000000`. -/
def T_H_82800 : RatQ := T_heavy 82800 (by decide) 209 0

def NEW_ORDER : Nat := 82805
def NEW_NONBIP : Nat := 82824
def NEW_NONBIP_CORE : Nat := 84068

end Erdos65Wave3
