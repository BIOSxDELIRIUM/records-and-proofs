import Interface

/- Coupling the number of paths and the total size of each sign class.
   Each nontrivial path has two endpoints outside the class. Counting P
   towards the class charges one incidence to each of those endpoints. -/
namespace BiRamsey.Adaptive
variable {V : Type} [DecidableEq V]

theorem costAt (G : Colour V) {L X : List V} (nd : L.Nodup)
    (nu : X.Nodup) (sub : X ⊆ L) {r d p : Nat}
    (hp : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pair G.a L i j ≤ r)
    (hd : ∀ i ∈ X, degree G.a L i = d)
    (bound : T G X X + 2*p ≤ 2*X.length) :
    localCost L.length d r X.length p := by
  let a := d*X.length - 2*(X.length-p)
  let z := a/(L.length-X.length)
  have i := incidence G nd nu sub hp hd 0 z
  rw [Nat.add_zero,Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero] at i
  have le : a ≤ d*X.length-T G X X := by unfold a;omega
  have h := Nat.mul_le_mul_left (z+z) le
  change (z+z)*a + r*X.length ≤ r*X.length*X.length + z*(z+1)*(L.length-X.length)
  omega

namespace World
variable (W : World V)
def pathCharge (e : Int) (b : Block V) : Nat := if b.path then W.unit e b else 0
def pathCount (e : Int) (cs : List (Block V)) := S cs (W.pathCharge e)
def innerCost (D : Colour V) (e : Int) (x : V) : Int :=
  if x ∈ W.cls e then (degree D.a (W.cls e) x:Int) else 0
def slack (D : Colour V) (e : Int) (x : V) :=
  Z (W.cls e) (W.p x) - W.innerCost D e x

theorem slackSum (D : Colour V) (e : Int) :
    Z W.L (W.slack D e) = 2*((W.cls e).length:Int) - T D (W.cls e) (W.cls e) := by
  have integ : Z W.L (W.innerCost D e) = (T D (W.cls e) (W.cls e):Int) := by
    rw [zrestrict W.nd (W.clsND e) (W.clsSub e)
      (show ∀ x ∈ W.L, x ∉ W.cls e → W.innerCost D e x=0 from
        fun x _ hn => by simp [innerCost,hn])]
    unfold T;rw [←zcast]
    exact zcongr (fun x hx => by simp [innerCost,hx])
  have sym : ∀ i ∈ W.cls e, Z W.L (fun x => W.p x i) = 2 := by
    intro i hi
    rw [zcongr (fun x _ => W.ps x i),W.ptotal (W.clsSub _ hi)]
  unfold slack
  rw [zsub,integ,zswap W.L (W.cls e) W.p,zcongr sym,zconst]

theorem slackNN (D : Colour V) (e : Int)
    (cmp : ∀ i ∈ W.cls e, ∀ j ∈ W.cls e, (D.a i j:Int) ≤ W.p i j)
    {x : V} (hx : x ∈ W.L) : 0≤W.slack D e x := by
  unfold slack innerCost
  split
  · rename_i h
    have ht := zlower (cmp x h)
    rw [zcast] at ht;unfold degree;omega
  have h := zlower (l:=W.cls e) (f:=fun _ => (0:Int))
    (fun _ hj => W.pn hx (W.clsSub e hj))
  rw [zconst,Int.zero_mul] at h
  rw [Int.sub_zero];exact h

theorem endpointSlack (D : Colour V) {e : Int} (he : sign e) {x y : V}
    (hx : x ∈ W.L) (h : W.s x = 0) (hy : y ∈ W.cls e)
    (hp : 0 < W.p x y) : 1 ≤ W.slack D e x := by
  have hn : x ∉ W.cls e := by
    intro hi;have := (W.memCls.mp hi).2;unfold sign at he;omega
  have hm := indicator_le (L:=W.cls e) (f:=W.p x)
    (fun _ hj => W.pn hx (W.clsSub e hj)) hp
  have hl := zlower hm
  rw [eye (W.clsND _) hy] at hl
  unfold slack innerCost;rw [ite_eq_right hn,Int.sub_zero];exact hl

variable {W} {b : Block V}

theorem Good.endpointsPay (g : W.Good b) (D : Colour V) {e : Int}
    (he : sign e) (path : b.path=true) (tint : W.tint b=e) :
    1≤W.slack D e b.first ∧ 1≤W.slack D e b.last := by
  have ne : b.body≠[] := by
    rcases g.kind with h|h
    · unfold sign at he;omega
    exact h.2
  have inner : b.inner≠[] := by simpa [Block.body,path] using ne
  have hit : b.inner ⊆ W.cls e := by
    intro i hi
    have hb : i ∈ b.body := by simpa [Block.body,path] using hi
    exact W.memCls.mpr ⟨g.closed.sub (g.bodyNodes.2 hb),
      ((g.tintBody ne).2 i hb).trans tint⟩
  have h := g.rows
  simp only [Block.left,Block.right,path,ite_true] at h
  have e0 := W.chain_split h
  obtain ⟨y,t,hy⟩ := List.exists_cons_of_ne_nil inner
  have hz : lastV b.first b.inner ∈ b.inner := by
    rw [hy,lastV];exact lastMem y t
  have hm := hit hz
  have a : W.Edge b.first b.first y := by
    rw [hy,List.cons_append,Chain] at h;exact h.1
  have hl : 0 < W.p b.last (lastV b.first b.inner) := by
    rw [e0.2 _ (W.clsSub _ hm),ieq]
    unfold I one;split <;> decide
  have hh : y ∈ W.cls e := hit (by simp [hy])
  exact ⟨W.endpointSlack D he g.first (g.pathEnds path).1 hh (W.edgeRight a (W.clsSub _ hh)),
    W.endpointSlack D he g.last (g.pathEnds path).2 hm hl⟩

theorem Good.spent (g : W.Good b) (D : Colour V) {e : Int}
    (he : sign e)
    (cmp : ∀ i ∈ W.cls e, ∀ j ∈ W.cls e, (D.a i j:Int) ≤ W.p i j) :
    2*(W.pathCharge e b:Int) ≤ Z b.nodes (W.slack D e) := by
  have zero := fun i (hi : i ∈ b.nodes) => W.slackNN D e cmp (g.closed.sub hi)
  by_cases yes : b.path=true ∧ W.tint b=e
  · have ⟨ha,hb⟩ := g.endpointsPay D he yes.1 yes.2
    have hh := zlower (l:=b.inner) (f:=fun _ => (0:Int))
      (fun i hi => zero i (by simp [Block.nodes,hi]))
    rw [zconst,Int.zero_mul] at hh
    rw [Block.nodes,zcons,zapp,zcons,znil]
    have k : W.pathCharge e b=1 := by simp [pathCharge,yes.1,unit,yes.2]
    rw [k];omega
  have k : W.pathCharge e b=0 := by
    unfold pathCharge unit
    split
    · rename_i path
      rw [ite_eq_right (fun q => yes ⟨path,q⟩)]
    rfl
  have hh := zlower (f:=fun _ => (0:Int)) zero
  rw [zconst,Int.zero_mul] at hh
  rw [k];omega

namespace Pack
variable {cs : List (Block V)} (p : W.Pack W.L cs)
include p

theorem coupled (D : Colour V) {e : Int}
    (he : sign e)
    (cmp : ∀ i ∈ W.cls e, ∀ j ∈ W.cls e, (D.a i j:Int) ≤ W.p i j) :
    T D (W.cls e) (W.cls e) + 2*W.pathCount e cs ≤ 2*(W.cls e).length := by
  have h := zlower (fun b hb => (p.valid b hb).spent D he cmp)
  rw [zscale,zcast,←zflat,←zperm p.cover,W.slackSum] at h
  unfold pathCount;omega

theorem coupledPos : W.pos.length+2*W.pathCount 1 cs ≤ W.u.f.cutA := by
  have h := p.coupled W.G.flip (show sign 1 from Or.inl rfl)
    (fun _ hi _ hj => W.posCompare hi hj)
  have c := costAt W.G.flip W.nd (W.clsND _) (W.clsSub _) (r:=capB W.u) W.g.blue
    (fun _ hi => W.posDeg hi) h
  rw [W.size] at c
  exact sharpBound (x:=(W.cls 1).length) (p:=W.pathCount 1 cs) W.u.ok.2.2.1 W.posBound (by omega) c

theorem coupledNeg : W.neg.length+2*W.pathCount (-1) cs ≤ W.u.f.cutC := by
  have h := p.coupled W.G (show sign (-1) from Or.inr rfl)
    (fun _ hi _ hj => W.negCompare hi hj)
  have c := costAt W.G W.nd (W.clsND _) (W.clsSub _) W.g.red
    (fun _ hi => W.negDeg hi) h
  rw [W.size] at c
  exact sharpBound (x:=(W.cls (-1)).length) (p:=W.pathCount (-1) cs) W.u.ok.2.2.2.1 W.negBound (by omega) c

end Pack
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.costAt
#print axioms BiRamsey.Adaptive.World.slackSum
#print axioms BiRamsey.Adaptive.World.slackNN
#print axioms BiRamsey.Adaptive.World.endpointSlack
#print axioms BiRamsey.Adaptive.World.Good.endpointsPay
#print axioms BiRamsey.Adaptive.World.Good.spent
#print axioms BiRamsey.Adaptive.World.Pack.coupled
#print axioms BiRamsey.Adaptive.World.Pack.coupledPos
#print axioms BiRamsey.Adaptive.World.Pack.coupledNeg
