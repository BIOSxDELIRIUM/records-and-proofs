import EvenRow
import IntTrace

namespace BiRamsey.Adaptive
variable {V : Type}

def act (L : List V) (A : V → V → Int) (f : V → Int) (i : V) :=
  Z L (fun j => A i j * f j)

theorem actMul (L : List V) (A B : V → V → Int) (f : V → Int) (i : V) :
    act L A (act L B f) i = act L (mul L A B) f i := by
  let D : V → V → Int := fun j _ => f j
  exact (mul_assoc L A B D i i).symm

theorem zAxis (L : List V) (A : V → V → Int) (f : V → Int)
    (c : Int) (h : ∀ i ∈ L, Z L (fun j => A j i) = c) :
    Z L (act L A f) = c * Z L f := by
  unfold act
  rw [zswap L L (fun i j => A i j*f j),←zscale]
  apply zcongr
  intro j hj
  rw [zright,h j hj]

variable [DecidableEq V]

namespace World
variable (W : World V)
def Kernel (f : V → Int) : Prop := ∀ i ∈ W.L, act W.L W.p f i = 0
abbrev image (f : V → Int) := act W.L W.h f

namespace Kernel
variable {W} {f : V → Int} (h : W.Kernel f)
include h

theorem sum : Z W.L f = 0 := by
  have hc : ∀ i ∈ W.L, Z W.L (fun j => W.p j i) = 2 := by
    intro i hi
    rw [zcongr (l:=W.L) (fun j _ => W.ps j i),W.ptotal hi]
  have hz := zzeros h
  rw [zAxis W.L W.p f 2 hc] at hz
  omega

theorem neighbours {l x r : V} (e : W.Edge l x r) (hl : l ∈ W.L)
    (hx : x ∈ W.L) (hr : r ∈ W.L) : f l+f r=0 := by
  rw [←W.edgeFun e hl hr f]
  exact h x hx

theorem neighbourZero {l x r : V} (e : W.Edge l x r) (hl : l ∈ W.L)
    (hx : x ∈ W.L) (hr : r ∈ W.L) (hz : f l=0 ∨ f r=0)
    {z : V} (hL : z ∈ W.L) (nz : f z ≠ 0) : W.p x z = 0 := by
  have h0 := h.neighbours e hl hx hr
  have nl : l ≠ z := by intro he;subst z;omega
  have nr : r ≠ z := by intro he;subst z;omega
  rw [e z hL,ine nl,ine nr];rfl

theorem stable : W.Kernel (W.image f) := by
  intro i hi
  unfold image
  rw [actMul]
  have eq : act W.L (mul W.L W.p W.h) f i = act W.L (mul W.L W.h W.p) f i :=
    zcongr (fun j hj => by rw [W.comm hi hj])
  rw [eq,←actMul]
  apply zzeros
  intro j hj
  rw [h j hj,Int.mul_zero]

theorem resquare {i : V} (hi : i ∈ W.L) : W.image (W.image f) i = energy W.u*f i := by
  unfold image
  rw [actMul]
  have eq : act W.L (mul W.L W.h W.h) f i =
      Z W.L (fun j => energy W.u*(I i j*f j) + extra W.u*f j - 4*(W.p i j*f j)) := by
    apply zcongr;intro j hj
    rw [W.sq hi hj,Int.sub_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc]
  rw [eq,zsub,zadd,zscale,zscale,zscale,pulse W.nd hi,h.sum,Int.mul_zero,Int.add_zero]
  have hz := h i hi
  unfold act at hz
  rw [hz];omega

theorem localValue {b : Block V}
    {x : V} (hx : x ∈ W.L) (zero : ∀ z ∈ W.L, z ∉ b.nodes → f z = 0)
    (fx : f x=1) (v : Int)
    (rule : ∀ z ∈ b.nodes, f z ≠ 0 → W.h x z = v + v * I x z - 2*v*W.p x z) :
    W.image f x = v := by
  have hs : W.image f x =
      Z W.L (fun z => v*f z + v*(I x z*f z) - (2*v)*(W.p x z*f z)) := by
    apply zcongr;intro z hz
    by_cases hv : f z = 0
    · simp [hv]
    have hm : z ∈ b.nodes := Classical.byContradiction (fun no => hv (zero z hz no))
    rw [rule z hm hv,Int.sub_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc]
  have hp := h x hx
  unfold act at hp
  rw [hs,zsub,zadd,zscale,zscale,zscale,h.sum,pulse W.nd hx,hp,fx]
  simp

end Kernel
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.actMul
#print axioms BiRamsey.Adaptive.zAxis
#print axioms BiRamsey.Adaptive.World.Kernel.sum
#print axioms BiRamsey.Adaptive.World.Kernel.neighbours
#print axioms BiRamsey.Adaptive.World.Kernel.neighbourZero
#print axioms BiRamsey.Adaptive.World.Kernel.stable
#print axioms BiRamsey.Adaptive.World.Kernel.resquare
#print axioms BiRamsey.Adaptive.World.Kernel.localValue
