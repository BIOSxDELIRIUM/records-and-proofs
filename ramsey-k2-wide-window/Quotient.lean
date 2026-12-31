import PackStats

namespace BiRamsey.Adaptive
variable {V : Type} [DecidableEq V]

namespace World
variable (W : World V)
def part (b : Block V) (i : V) := Z b.nodes (W.h i)
def q (a b : Block V) := W.part b a.first
def cost (a b : Block V) := W.q a b * W.q b a

variable {W} {a b : Block V}
theorem Good.internalSum (g : W.Good b) {x : V} (hx : x ∈ b.nodes) :
    Z b.nodes (W.p x) = 2 := by
  rw [← zrestrict W.nd g.closed.nd g.closed.sub
    (g.closed.sep x hx), W.ptotal (g.closed.sub hx)]

theorem Good.externalSum (g : W.Good b) {x : V} (hx : x ∈ W.L) (n : x ∉ b.nodes) :
    Z b.nodes (W.p x) = 0 := by
  apply zzeros; intro y hy;rw [W.ps];exact g.closed.sep y hy x hx n

theorem Good.harmonic (g : W.Good b) {l x r : V} (e : W.Edge l x r)
    (hl : l ∈ W.L) (hx : x ∈ W.L) (hr : r ∈ W.L) :
    W.part b l + W.part b r = 2 * W.part b x := by
  calc
    _ = Z b.nodes (fun y => mul W.L W.h W.p x y) := by
      unfold part
      rw [←zadd]
      apply zcongr;intro y hy
      rw [←W.comm hx (g.closed.sub hy)]
      exact (W.edgeFun e hl hr (fun z => W.h z y)).symm
    _ = Z W.L (fun z => W.h x z * Z b.nodes (W.p z)) := by
      unfold mul
      rw [zswap b.nodes W.L (fun y z => W.h x z * W.p z y)]
      apply zcongr;intro z _
      rw [zscale]
    _ = Z b.nodes (fun z => W.h x z * 2) := by
      rw [zrestrict W.nd g.closed.nd g.closed.sub (f:=fun z => W.h x z * Z b.nodes (W.p z))
        (fun _ hz nz => by rw [g.externalSum hz nz, Int.mul_zero])]
      apply zcongr;intro z hz; rw [g.internalSum hz]
    _ = _ := by rw [zright,Int.mul_comm]; rfl

theorem Good.slope (g : W.Good b) {l x r : V} {t : List V}
    (h : W.Chain l x t r) (hl : l ∈ W.L) (sub : x::t ⊆ W.L) (hr : r ∈ W.L) :
    W.part b r - W.part b l = ((t.length:Int)+2) * (W.part b x - W.part b l) := by
  induction t generalizing x l with
  | nil =>
    have he := g.harmonic h hl (sub (by simp)) hr
    simp only [List.length_nil,Int.natCast_zero];omega
  | cons y ys ih =>
    rw [Chain] at h
    have hx := sub (show x ∈ x::y::ys by simp)
    have hy := sub (show y ∈ x::y::ys by simp)
    have ht := ih h.2 hx (fun _ hi => sub (List.mem_cons.mpr (Or.inr hi)))
    have he := g.harmonic h.1 hl hx hy
    have hd : W.part b y-W.part b x = W.part b x-W.part b l := by omega
    rw [hd] at ht
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,
      show (ys.length:Int)+1+2=((ys.length:Int)+2)+1 by omega,Int.add_mul,Int.one_mul]
    omega

theorem Good.flat (g : W.Good b) {l x r : V} {t : List V}
    (h : W.Chain l x t r) (hl : l ∈ W.L) (sub : x::t ⊆ W.L)
    (hs : W.part b x = W.part b l) :
    ∀ z ∈ x::t, W.part b z = W.part b x := by
  induction t generalizing x l with
  | nil => simp
  | cons y ys ih =>
    rw [Chain] at h
    have hx := sub (show x ∈ x::y::ys by simp)
    have hy := sub (show y ∈ x::y::ys by simp)
    have he := g.harmonic h.1 hl hx hy
    have hd : W.part b y=W.part b x := by omega
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · rw [e]
    exact (ih h.2 hx (fun _ hi => sub (List.mem_cons.mpr (Or.inr hi))) hd z e).trans hd

theorem Good.constant (ga : W.Good a) (gb : W.Good b) {z : V} (hz : z ∈ a.nodes) :
    W.part b z = W.q a b := by
  have hl := ga.closed.sub a.hleft
  have hr := ga.closed.sub a.hright
  have h0 : W.part b a.first = W.part b a.left := by
    by_cases e : a.path=true
    · simp [Block.left,e]
    have hs := gb.slope ga.rows hl ga.closed.sub hr
    have he : a.right=a.first := by simp [Block.right,e]
    rw [he] at hs
    let k := ((a.inner ++ [a.last]).length:Int)+1
    have hn : k≠0 := by unfold k;omega
    have mul0 : k * (W.part b a.first-W.part b a.left) = 0 := by
      have ht : ((a.inner ++ [a.last]).length:Int)+2=k+1 := by unfold k;omega
      rw [ht,Int.add_mul,Int.one_mul] at hs;omega
    have h := (Int.mul_eq_zero.mp mul0).resolve_left hn
    omega
  exact gb.flat ga.rows hl ga.closed.sub h0 z hz

theorem Good.balance (ga : W.Good a) (gb : W.Good b) :
    (a.size:Int)*W.q a b = (b.size:Int)*W.q b a := by
  have he : Z a.nodes (fun x => Z b.nodes (W.h x)) =
            Z b.nodes (fun y => Z a.nodes (W.h y)) := by
    rw [zswap a.nodes b.nodes W.h]
    exact zcongr (fun y _ => zcongr (fun x _ => W.hs x y))
  have ha : Z a.nodes (W.part b) = W.q a b * a.size := by
    rw [zcongr (fun x hx => ga.constant gb hx),zconst];rfl
  have hb : Z b.nodes (W.part a) = W.q b a * b.size := by
    rw [zcongr (fun x hx => gb.constant ga hx),zconst];rfl
  rw [Int.mul_comm,Int.mul_comm (b.size:Int),←ha,←hb]
  exact he

theorem Good.parity (gb : W.Good b) (x : V) :
    (W.part b x)%2 = ((b.size:Int) - (if x ∈ b.nodes then 1 else 0))%2 := by
  have e : Z b.nodes (I x) = if x ∈ b.nodes then 1 else 0 := by
    split
    · apply eye gb.closed.nd;assumption
    · rename_i n
      exact zzeros (fun z hz => ine (fun he => n (he.symm ▸ hz)))
  unfold part h H base w
  rw [zadd,zscale,e,zsub,zscale,zconst]
  change _ = ((b.nodes.length:Int) - _)%2
  split <;> simp only [Int.mul_one,Int.mul_zero,Int.one_mul] <;> omega

theorem Good.diagParity (g : W.Good a) :
    W.q a a%2=((a.size:Int)-1)%2 := by
  simpa [q,a.hfirst] using g.parity a.first

theorem Good.costNonneg (ga : W.Good a) (gb : W.Good b) : 0 ≤ W.cost a b := by
  have h := ga.balance gb
  have ha : 0 < (a.size:Int) := by have := a.geTwo;omega
  have hb : 0 < (b.size:Int) := by have := b.geTwo;omega
  unfold cost
  by_cases h1 : W.q a b = 0
  · rw [h1,Int.zero_mul];exact Int.le_refl _
  by_cases h2 : 0 < W.q a b
  · have h3 : 0 < W.q b a := by
      have ha' := Int.mul_pos ha h2
      rw [h] at ha'
      apply Classical.byContradiction; intro n
      have h4 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hb)
        (show W.q b a ≤ 0 by omega)
      omega
    exact Int.le_of_lt (Int.mul_pos h2 h3)
  have h3 : W.q b a ≤ 0 := by
    apply Classical.byContradiction; intro n
    have hb' := Int.mul_pos hb (show 0 < W.q b a by omega)
    rw [←h] at hb'
    have h4 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha)
        (show W.q a b ≤ 0 by omega)
    omega
  exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) h3

namespace Pack
variable {cs : List (Block V)} (p : W.Pack W.L cs)
include p

theorem parity {a b : Block V} (ha : a ∈ cs) (hb : b ∈ cs) (ne : a ≠ b) :
    W.q a b%2 = (b.size:Int)%2 := by
  have he := (p.valid b hb).parity a.first
  rw [ite_eq_right (p.apart a ha b hb ne _ a.hfirst),Int.sub_zero] at he
  exact he

theorem qsum {a : Block V} (ha : a ∈ cs) : Z cs (W.q a) = -(gap W.u:Int) := by
  have h := W.htotal (p.valid a ha).first
  rw [zperm p.cover,zflat] at h
  exact h

theorem product (ha : a ∈ cs) (hb : b ∈ cs) :
    mul cs W.q W.q a b =
      residual W.u * I a b + extra W.u * b.size := by
  have ga := p.valid a ha
  have gb := p.valid b hb
  have h1 : Z b.nodes (I a.first) = I a b := by
    by_cases same : a=b
    · subst b;rw [ieq,eye ga.closed.nd a.hfirst]
    have nn := p.apart a ha b hb same a.first a.hfirst
    rw [ine same]
    exact zzeros (fun _ h => ine (fun he => nn (he.symm ▸ h)))
  have h2 : Z b.nodes (W.p a.first) = 2 * I a b := by
    by_cases same : a=b
    · subst b;rw [ieq,ga.internalSum a.hfirst,Int.mul_one]
    have nn := p.apart a ha b hb same a.first a.hfirst
    rw [ine same,gb.externalSum ga.first nn,Int.mul_zero]
  calc
    _ = Z cs (fun c => Z c.nodes (fun z => W.h a.first z * W.part b z)) := by
      apply zcongr;intro c hc
      have gc := p.valid c hc
      rw [zcongr (l:=c.nodes) (fun z hz => congrArg (fun t => W.h a.first z*t)
        (gc.constant gb hz)), zright]
      rfl
    _ = Z W.L (fun z => W.h a.first z * W.part b z) := by
      rw [zperm p.cover,zflat]
    _ = Z b.nodes (fun y => mul W.L W.h W.h a.first y) := by
      unfold mul part
      rw [zswap b.nodes W.L (fun y z => W.h a.first z * W.h z y)]
      apply zcongr;intro z _
      rw [zscale]
    _ = Z b.nodes (fun y =>
        energy W.u * I a.first y + extra W.u - 4*W.p a.first y) := by
      exact zcongr (fun _ hy => W.sq ga.first (gb.closed.sub hy))
    _ = _ := by
      rw [zsub,zadd,zscale,zconst,zscale,h1,h2,energyGap]
      unfold Block.size
      grind

theorem norm (ha : a ∈ cs) :
    Z cs (W.cost a) = residual W.u + extra W.u * a.size := by
  have h := p.product ha ha
  rw [ieq,Int.mul_one] at h
  exact h

theorem costNonneg {a b : Block V} (ha : a ∈ cs) (hb : b ∈ cs) : 0 ≤ W.cost a b :=
  (p.valid a ha).costNonneg (p.valid b hb)

end Pack
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.World.Good.internalSum
#print axioms BiRamsey.Adaptive.World.Good.externalSum
#print axioms BiRamsey.Adaptive.World.Good.harmonic
#print axioms BiRamsey.Adaptive.World.Good.slope
#print axioms BiRamsey.Adaptive.World.Good.flat
#print axioms BiRamsey.Adaptive.World.Good.constant
#print axioms BiRamsey.Adaptive.World.Good.balance
#print axioms BiRamsey.Adaptive.World.Good.parity
#print axioms BiRamsey.Adaptive.World.Good.diagParity
#print axioms BiRamsey.Adaptive.World.Good.costNonneg
#print axioms BiRamsey.Adaptive.World.Pack.parity
#print axioms BiRamsey.Adaptive.World.Pack.qsum
#print axioms BiRamsey.Adaptive.World.Pack.product
#print axioms BiRamsey.Adaptive.World.Pack.norm
#print axioms BiRamsey.Adaptive.World.Pack.costNonneg
