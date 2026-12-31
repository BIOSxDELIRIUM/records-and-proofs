import Tight

namespace BiRamsey.Adaptive

theorem budgetFails {u : Param} {m f : Nat} (hm : 3≤m)
    (hf : u.r+u.t+u.s ≤ 2*f+1)
    (h : (order u : Int) + 2*((m:Int)*m-1)*(f:Int) ≤
      (m:Int)*(residual u+extra u*m+1)) : False := by
  have hn : 0 ≤ (m:Int)*m-1 := by
    have x := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤m by omega)
      (show 0≤(m:Int) by omega)
    rw [Int.mul_one] at x;omega
  have hle := Int.mul_le_mul_of_nonneg_left
    (show (u.r:Int)+u.t+u.s-1 ≤ 2*(f:Int) by omega) hn
  have hp := Int.mul_nonneg (show 0 ≤ (u.r:Int)+u.t by omega)
      (Int.mul_nonneg (show 0 ≤ (m:Int)-1 by omega) (show 0 ≤ (m:Int)-3 by omega))
  have id : (order u:Int)+((m:Int)*m-1)*((u.r:Int)+u.t+u.s-1) =
      (m:Int)*(residual u+extra u*m+1) +
      ((u.r:Int)+u.t)*(((m:Int)-1)*((m:Int)-3))+2*((m:Int)+1) := by
    unfold order residual extra
    simp only [Int.natCast_add,Int.natCast_mul];grind
  rw [show ((m:Int)*m-1)*(2*(f:Int)) = 2*((m:Int)*m-1)*(f:Int) by grind] at hle
  omega

theorem sumEven {V : Type} {f : V → Nat} {l : List V}
    (h : ∀ i ∈ l, f i%2=0) : S l f % 2=0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    rw [cons];omega

theorem sqGe {x n : Int} (hn : 0 < n) (h : x ≤ -n ∨ n ≤ x) : n*n ≤ x*x := by
  rcases h with h|h
  · have hm := Int.mul_nonneg (show 0 ≤ -x-n by omega) (show 0 ≤ -x+n by omega)
    have he : (-x-n)*(-x+n) = x*x-n*n := by grind
    omega
  · have hm := Int.mul_nonneg (show 0 ≤ x-n by omega) (show 0 ≤ x+n by omega)
    have he : (x-n)*(x+n) = x*x-n*n := by grind
    omega

theorem oddAbs {x : Int} (h : x%2=1) : 1 ≤ x*x := by
  have := sqGe (x:=x) (n:=1) (by decide) (by omega)
  omega

theorem twoFactor {m x y : Int} (hm : 0<m)
    (he : m*x=2*y) (hy : y%2=1) (hx : x%2=0) : m*m ≤ y*y := by
  have h0 : x ≠ 0 := by intro hz;rw [hz,Int.mul_zero] at he;omega
  have hr : x ≤ -2 ∨ 2≤x := by omega
  apply sqGe hm
  rcases hr with h|h
  · have h1 := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hm)
    omega
  · have h1 := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hm)
    omega

variable {V : Type} [DecidableEq V]
namespace World.Pack
variable {W : World V} {cs : List (Block V)}
    (p : W.Pack W.L cs) {a b : Block V}
include p

theorem weightedLarge (ha : a ∈ cs) (hb : b ∈ cs) (ho : a.size%2=1) :
    (b.size:Int)+2*((a.size:Int)*a.size-1)*(b.atSize 2 : Int) ≤
      (a.size:Int) * (W.cost a b + I a b) := by
  have h0 := p.costNonneg ha hb
  have ha0 := a.geTwo
  have na : 0 < (a.size:Int) := by omega
  by_cases same : a=b
  · subst b
    have ne : a.size ≠ 2 := by omega
    have hzero : a.atSize 2=0 := by simp [Block.atSize,ne]
    have hn := Int.mul_nonneg (Int.le_of_lt na) h0
    rw [hzero,ieq,Int.natCast_zero,Int.mul_zero,Int.mul_add,Int.mul_one]
    omega
  rw [ine same,Int.add_zero]
  have bal := (p.valid a ha).balance (p.valid b hb)
  have he : (a.size:Int)*W.cost a b = (b.size:Int)*(W.q b a * W.q b a) := by
    unfold cost;rw [←Int.mul_assoc,bal,Int.mul_assoc]
  have hy : W.q b a%2 = 1 := by
    rw [p.parity hb ha (Ne.symm same)];omega
  have nb : 0 ≤ (b.size:Int) := by omega
  rw [he]
  by_cases sb : b.size=2
  · have hx : W.q a b % 2 = 0 := by rw [p.parity ha hb same,sb];decide
    rw [sb] at bal
    have ht := twoFactor na (x:=W.q a b) (y:=W.q b a) (by simpa using bal) hy hx
    rw [show b.atSize 2=1 by simp [Block.atSize,sb],sb]
    omega
  · have ht := Int.mul_le_mul_of_nonneg_left (oddAbs hy) nb
    simpa [Block.atSize,sb] using ht

theorem even (ha : a ∈ cs) : a.size%2=0 := by
  by_cases hn : narrow W.u.t W.u.r W.u.f
  · rw [(p.allShort hn ha).2]
  apply Classical.byContradiction; intro no
  have ho : a.size%2=1 := by omega
  have hm : 3≤a.size := by have := a.geTwo;omega
  have h := zlower (fun b hb => p.weightedLarge ha hb ho)
  rw [zadd,zscale,zcast,zcast,p.total,zscale,zadd,p.norm ha,eye p.nd ha] at h
  exact budgetFails hm (p.lowerTwo hn) h

theorem evenOrder : order W.u % 2=0 := by
  rw [←p.total]
  exact sumEven (fun _ h => p.even h)

end World.Pack
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.budgetFails
#print axioms BiRamsey.Adaptive.sumEven
#print axioms BiRamsey.Adaptive.sqGe
#print axioms BiRamsey.Adaptive.oddAbs
#print axioms BiRamsey.Adaptive.twoFactor
#print axioms BiRamsey.Adaptive.World.Pack.weightedLarge
#print axioms BiRamsey.Adaptive.World.Pack.even
#print axioms BiRamsey.Adaptive.World.Pack.evenOrder
