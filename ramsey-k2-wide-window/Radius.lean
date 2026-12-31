import Twins

/- A local five-term relation. No classification of cycle lengths, eigenbasis
   of cycles or irrational-number decision procedure is used. -/
namespace BiRamsey.Adaptive.World

variable {V : Type} [DecidableEq V] {W : World V} {cs : List (Block V)}
  {x y l r z t : V}

theorem entryBound (hx : x ∈ W.L) (hy : y ∈ W.L) (hz : z ∈ W.L) :
    -(1+2*I x z+I y z) ≤ W.h x z*W.h z y ∧
    W.h x z*W.h z y ≤ 1+2*I x z+I y z := by
  by_cases nx : x=z
  · subst z;rw [ieq,W.hd]
    have hs := W.srange hx
    by_cases ny : y=x
    · subst y;rw [ieq,W.hd]
      rcases hs with h|h|h <;> rw [h] <;> decide
    rw [ine ny]
    rcases W.hoff (Ne.symm ny) with h|h <;> rw [h] <;> unfold sign at hs <;> omega
  rw [ine nx]
  by_cases ny : y=z
  · subst y;rw [ieq,W.hd]
    have hs := W.srange hz
    rcases W.hoff nx with h|h <;> rw [h] <;> unfold sign at hs <;> omega
  rw [ine ny]
  rcases W.hoff nx with h|h <;> rcases W.hoff (Ne.symm ny) with g|g <;>
    rw [h,g] <;> decide

theorem spread (W : World V) (U : List V) (x z t l r : V) :
    Z U (fun i => W.h x i*(W.h z i+W.h t i+2*W.h x i-2*W.h l i-2*W.h r i)) =
      mul U W.h W.h x z + mul U W.h W.h x t + 2*mul U W.h W.h x x -
      2*mul U W.h W.h x l - 2*mul U W.h W.h x r := by
  unfold mul;rw [←zscale,←zscale,←zscale,←zadd,←zadd,←zsub,←zsub]
  apply zcongr;intro i _
  rw [W.hs z i,W.hs t i,W.hs x i,W.hs l i,W.hs r i];grind

namespace Pack
variable (p : W.Pack W.L cs)
include p

theorem dotBound (hx : x ∈ activeSet cs) (hy : y ∈ activeSet cs) :
    -((activeSet cs).length:Int)-3 ≤ mul (activeSet cs) W.h W.h x y ∧
    mul (activeSet cs) W.h W.h x y ≤ ((activeSet cs).length:Int)+3 := by
  have pt := fun z (hz : z ∈ activeSet cs) =>
    entryBound (p.activeSub hx) (p.activeSub hy) (p.activeSub hz)
  have up := zlower (fun z hz => (pt z hz).2)
  have lo := zlower (fun z hz => (pt z hz).1)
  have h0 : Z (activeSet cs) (fun i => -(1+2*I x i+I y i)) =
      -1*Z (activeSet cs) (fun i => 1+2*I x i+I y i) := by
    rw [←zscale];exact zcongr (fun i _ => by omega)
  rw [h0] at lo
  rw [zadd,zadd,zscale,zconst,eye p.activeND hx,eye p.activeND hy] at up lo
  unfold mul;omega

/-- The vector with coordinates 1,1,2,-2,-2 on the two-step walk from x
    maps to zero off the active set. Repeated indices are allowed. -/
theorem outerRadius (hx : x ∈ activeSet cs) (hl : l ∈ activeSet cs) (hr : r ∈ activeSet cs)
    (hz : z ∈ activeSet cs) (ht : t ∈ activeSet cs)
    (e : W.Edge l x r) (f : W.Edge x l z) (g : W.Edge x r t)
    {i : V} (hi : i ∈ other W.L (activeSet cs)) :
    W.h z i+W.h t i+2*W.h x i-2*W.h l i-2*W.h r i = 0 := by
  obtain ⟨j,hj,ei,ej⟩ := p.outerPair hi
  have ii := (memOther.mp hi).1
  have ij := (memOther.mp hj).1
  have a := W.edgeComm e ei (p.activeSub hl) (p.activeSub hx) (p.activeSub hr) ii ii ij
  have b := W.edgeComm e ej (p.activeSub hl) (p.activeSub hx) (p.activeSub hr) ii ij ij
  have c := W.edgeComm f ei (p.activeSub hx) (p.activeSub hl) (p.activeSub hz) ii ii ij
  have d := W.edgeComm g ei (p.activeSub hx) (p.activeSub hr) (p.activeSub ht) ii ii ij
  omega

theorem radiusLower (hx : x ∈ activeSet cs) (hl : l ∈ activeSet cs) (hr : r ∈ activeSet cs)
    (hz : z ∈ activeSet cs) (ht : t ∈ activeSet cs)
    (nl : l≠x) (nr : r≠x)
    (e : W.Edge l x r) (f : W.Edge x l z) (g : W.Edge x r t) :
    W.u.r+W.u.t ≤ (activeSet cs).length+3 := by
  have eq := zrestrict W.nd p.activeND p.activeSub
    (f:=fun i => W.h x i*(W.h z i+W.h t i+2*W.h x i-2*W.h l i-2*W.h r i))
    (fun i hi n => by
      rw [p.outerRadius hx hl hr hz ht e f g (memOther.mpr ⟨hi,n⟩),Int.mul_zero])
  rw [spread,spread] at eq
  have xx := p.activeSub hx
  have s := W.edgeState e xx nl nr
  have d : W.p x x=0 := by rw [W.pd];rcases s with h|h <;> rw [h] <;> decide
  have b1 (y : V) (h : y ∈ activeSet cs) : extra W.u - 8 ≤ mul W.L W.h W.h x y := by
    have ee : 0 ≤ energy W.u := by unfold energy;omega
    rw [W.sq xx (p.activeSub h),e y (p.activeSub h)]
    by_cases neq : x=y
    · subst y;rw [ieq,ine nl,ine nr];omega
    rw [ine neq,Int.mul_zero]
    unfold I one;split <;> split <;> omega
  have b2 (y : V) (h : y ∈ activeSet cs) (n : y≠x) :
      mul W.L W.h W.h x y ≤ extra W.u := by
    have hn := W.pn xx (p.activeSub h)
    rw [W.sq xx (p.activeSub h),ine (Ne.symm n),Int.mul_zero];omega
  have bz := b1 z hz
  have bt := b1 t ht
  have bl := b2 l hl nl
  have br := b2 r hr nr
  rw [W.sq xx xx,d,ieq,Int.mul_one] at eq
  have ax := (p.dotBound hx hx).2
  have az := (p.dotBound hx hz).2
  have at' := (p.dotBound hx ht).2
  have al := (p.dotBound hx hl).1
  have ar := (p.dotBound hx hr).1
  unfold energy at eq;omega

end Pack
end BiRamsey.Adaptive.World

#print axioms BiRamsey.Adaptive.World.entryBound
#print axioms BiRamsey.Adaptive.World.spread
#print axioms BiRamsey.Adaptive.World.Pack.dotBound
#print axioms BiRamsey.Adaptive.World.Pack.outerRadius
#print axioms BiRamsey.Adaptive.World.Pack.radiusLower
