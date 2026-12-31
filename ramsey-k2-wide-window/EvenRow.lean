import Budget
import Arithmetic

namespace BiRamsey.Adaptive
variable {V : Type} [DecidableEq V]
def target (u : Param) : Int :=
  signChoice (residual u) u.s (gap u)

theorem targetSign (u : Param) : sign (target u) := by unfold target signChoice;split <;> unfold sign <;> omega

namespace World

variable {W : World V} {cs : List (Block V)} {a : Block V}

theorem Good.shortPath (g : W.Good a) (path : a.path=true) (sz : a.size=2) :
    W.q a a = W.h a.first a.last ∧ sign (W.q a a) := by
  have emp : a.inner=[] := by
    apply List.length_eq_zero_iff.mp;rw [a.nsize] at sz;omega
  have he : W.q a a=W.h a.first a.last := by
    unfold q part
    simp only [Block.nodes,emp,List.nil_append,zcons,znil,W.hd,(g.pathEnds path).1]
    omega
  exact ⟨he,he.symm ▸ W.hoff g.distinct⟩

namespace Pack
variable (p : W.Pack W.L cs)
include p

theorem allEven (ha : a ∈ cs) : (a.size:Int)%2=0 := by
  have := p.even ha;omega

theorem residueTwo (ha : a ∈ cs) (sz : a.size=2) : (residual W.u + extra W.u*2 - 1 + 2*(gap W.u:Int) + 2*W.q a a)%8=0 := by
  let r := cs.erase a
  let x := fun b => W.q a b / 2
  let y := fun b => W.q b a / 2
  let t := fun b : Block V => (b.size:Int) / 2
  have hs : r ⊆ cs := List.erase_subset
  have ne : ∀ b ∈ r, a ≠ b := by
    intro b hb e;subst b;exact p.nd.not_mem_erase hb
  have hx : ∀ b ∈ r, W.q a b = 2*x b := by
    intro b hb
    have hh := p.parity ha (hs hb) (ne b hb)
    have h0 := p.allEven (hs hb)
    unfold x;omega
  have hy : ∀ b ∈ r, W.q b a = 2*y b := by
    intro b hb
    have hh := p.parity (hs hb) ha (Ne.symm (ne b hb))
    have h0 := p.allEven ha
    unfold y;omega
  have balance : ∀ b ∈ r, 1 * x b = t b * y b := by
    intro b hb
    have h := (p.valid a ha).balance (p.valid b (hs hb))
    rw [sz,hx b hb,hy b hb] at h
    have h0 : (b.size:Int) = 2*t b := by
      have := p.allEven (hs hb);unfold t;omega
    rw [h0,show 2*t b*(2*y b)=4*(t b*y b) by grind] at h
    omega
  have eq : cs.Perm (a::r) := List.perm_cons_erase ha
  have row := p.qsum ha
  rw [zperm eq,zcons,zcongr hx,zscale] at row
  have norm := p.norm ha
  have hc : ∀ b ∈ r, W.cost a b = 4 * (x b*y b) := by
    intro b hb
    rw [cost,hx b hb,hy b hb];grind
  rw [zperm eq,zcons,zcongr hc,zscale,sz] at norm
  have e := RationalMiddle.row_parity (s:=1) (by decide) balance
  change Z r (fun i => x i * y i)%2=Z r x%2 at e
  have ho := (p.valid a ha).diagParity
  rw [sz] at ho
  have hd := RationalMiddle.odd_square (x:=W.q a a) (by omega)
  unfold cost at norm
  omega

theorem pathTwo (ha : a ∈ cs) (path : a.path=true) (sz : a.size=2) :
    W.h a.first a.last = target W.u := by
  have ⟨eq,h⟩ := (p.valid a ha).shortPath path sz
  have hr := p.residueTwo ha sz
  unfold sign at h
  unfold extra at hr
  unfold target signChoice;split <;> omega

end Pack
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.targetSign
#print axioms BiRamsey.Adaptive.World.Good.shortPath
#print axioms BiRamsey.Adaptive.World.Pack.allEven
#print axioms BiRamsey.Adaptive.World.Pack.residueTwo
#print axioms BiRamsey.Adaptive.World.Pack.pathTwo
