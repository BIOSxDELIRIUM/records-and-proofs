import Radius

namespace BiRamsey.Adaptive.World.Pack
variable {V : Type} [DecidableEq V] {W : World V} {cs : List (Block V)}
  (p : W.Pack W.L cs) {b : Block V}
include p

/-- A small active core, or one too sparse to support its required
    internal degrees, forces every component to be a two-vertex path. -/
theorem allShort (hn : narrow W.u.t W.u.r W.u.f) (hb : b ∈ cs) :
    b.path=true ∧ b.size=2 := by
  apply offShape
  apply Classical.byContradiction;intro ne
  have hs := p.cyclesOnly (fun _ h => p.noPath hn h)
  have g := p.valid b hb
  have sub := activeMem hb ne
  have xx := sub b.hfirst
  rcases hn with lo|hi
  · obtain ⟨x,hx,l,hl,r,hr,nl,nr,e⟩ := g.interior ne
    obtain ⟨z,hz,f⟩ := W.neighbour g.closed hl hx (by
      rw [W.ps,e l (g.closed.sub hl),ieq];unfold I one;split <;> decide)
    obtain ⟨t,ht,a⟩ := W.neighbour g.closed hr hx (by
      rw [W.ps];exact W.edgeRight e (g.closed.sub hr))
    have size := p.radiusLower (sub hx) (sub hl) (sub hr) (sub hz) (sub ht) nl nr e f a
    omega
  · have walk := p.coreWalk xx
    have deg : W.u.t-1 ≤ degree W.G.a (activeSet cs) b.first := by
      have := p.activeLower xx;omega
    have m := Nat.mul_le_mul_right (W.u.t-2) deg
    have l := Nat.mul_le_mul_left W.u.r hs
    omega

end BiRamsey.Adaptive.World.Pack

#print axioms BiRamsey.Adaptive.World.Pack.allShort
