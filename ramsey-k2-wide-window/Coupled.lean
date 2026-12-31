import Transport

namespace BiRamsey.Adaptive.World
variable {V : Type} [DecidableEq V] {W : World V} {cs : List (Block V)} {b : Block V}

theorem Good.activeCost (g : W.Good b) :
    (if b.active then b.size else 0) = W.weight 1 b + 2*W.pathCharge 1 b +
      (W.weight (-1) b + 2*W.pathCharge (-1) b) := by
  have h := g.decomp
  by_cases he : b.body=[]
  · have hn : W.tint b=0 := (g.kind.resolve_right (fun x => x.2 he)).2.2
    simp [Block.active,he,weight,pathCharge,unit,hn]
  rw [ite_eq_left (isActive.mpr he)]
  rcases (g.tintBody he).1 with hh|hh <;> cases hp : b.path <;>
    simp [Block.isPath,hp,hh,pathCharge,weight,unit] at h ⊢ <;> omega

namespace Pack
variable (p : W.Pack W.L cs)
include p

theorem activeEq :
    (activeSet cs).length = W.pos.length + 2*W.pathCount 1 cs +
      (W.neg.length + 2*W.pathCount (-1) cs) := by
  have h := congr (fun b hb => (p.valid b hb).activeCost)
  rw [add,add,add,times,times,←p.countClass (Or.inl rfl),←p.countClass (Or.inr rfl)] at h
  unfold activeSet;rw [flat_length,selected];exact h

theorem sizeActive : (activeSet cs).length ≤ link W.u.f := by
  rw [p.activeEq]
  exact Nat.add_le_add p.coupledPos p.coupledNeg

theorem sizeNoNeg (no : ¬∃ b ∈ cs, b.body≠[] ∧ b.path=true ∧ W.tint b=(-1)) :
    (activeSet cs).length ≤ W.u.f.cutA+W.u.f.neg := by
  have zero : ∀ b ∈ cs, W.pathCharge (-1) b = 0 := by
    intro b hb
    unfold pathCharge
    split
    · rename_i hp
      have n : W.tint b≠(-1) := by
        intro he
        rcases (p.valid b hb).kind with h|h
        · omega
        exact no ⟨b,hb,h.2,hp,he⟩
      simp [unit,n]
    rfl
  have h0 : W.pathCount (-1) cs=0 := by
    unfold pathCount;rw [congr zero,const,Nat.zero_mul]
  rw [p.activeEq,h0,Nat.mul_zero,Nat.add_zero]
  exact Nat.add_le_add p.coupledPos W.negBound

theorem lowerTwo (hn : ¬ narrow W.u.t W.u.r W.u.f) :
    W.u.r+W.u.t+W.u.s ≤ 2*freq cs 2+1 := by
  have bd (b : Block V) (_ : b ∈ cs) :
      b.size ≤ (if b.active then b.size else 0) + 2*b.atSize 2 := by
    by_cases h : b.body=[]
    · have hs := (offShape h).2
      simp [Block.atSize,hs]
    rw [ite_eq_left (isActive.mpr h)];omega
  have x := mono bd
  rw [p.total,add,times] at x
  have h := p.sizeActive
  unfold activeSet at h
  rw [flat_length,selected] at h
  change S cs (fun b => if b.active then b.size else 0) ≤ link W.u.f at h
  have := gapBound W.u hn
  unfold freq;unfold order at x;omega

end Pack
end BiRamsey.Adaptive.World

#print axioms BiRamsey.Adaptive.World.Good.activeCost
#print axioms BiRamsey.Adaptive.World.Pack.activeEq
#print axioms BiRamsey.Adaptive.World.Pack.sizeActive
#print axioms BiRamsey.Adaptive.World.Pack.sizeNoNeg
#print axioms BiRamsey.Adaptive.World.Pack.lowerTwo
