import Links

namespace BiRamsey.Adaptive.World.Pack
variable {V : Type} [DecidableEq V] {W : World V} {cs : List (Block V)}
  (p : W.Pack W.L cs) {x y z : V} {b : Block V}
include p

/-- The first two commutation equations of a nontrivial path force rows
    two and three to coincide on every outside pair. -/
theorem twins (hx : x ∈ activeSet cs) (hy : y ∈ activeSet cs) (hz : z ∈ activeSet cs)
    (e : W.Edge x x y) (f : W.Edge x y z)
    {i : V} (hi : i ∈ other W.L (activeSet cs)) :
    W.G.a y i=W.G.a z i ∧ W.G.b y i=W.G.b z i := by
  obtain ⟨j,hj,ei,ej⟩ := p.outerPair hi
  have ix := p.activeSub hx
  have iy := p.activeSub hy
  have iz := p.activeSub hz
  have ii := (memOther.mp hi).1
  have ij := (memOther.mp hj).1
  have a := W.edgeComm e ej ix ix iy ii ij ij
  have c := W.edgeComm f ei ix iy iz ii ii ij
  have ht : W.h y i=W.h z i := by omega
  rw [outSign (W:=W) hy hi,outSign (W:=W) hz hi] at ht
  have n1 : i≠y := fun h => (memOther.mp hi).2 (h.symm ▸ hy)
  have n2 : i≠z := fun h => (memOther.mp hi).2 (h.symm ▸ hz)
  have h1 := W.G.split y i
  have h2 := W.G.split z i
  simp [one,n1,n2] at h1 h2
  omega

theorem twinCap (hx : x ∈ activeSet cs) (hy : y ∈ activeSet cs) (hz : z ∈ activeSet cs)
    (ne : y≠z) (e : W.Edge x x y) (f : W.Edge x y z) :
    degree W.G.a (other W.L (activeSet cs)) y ≤ W.u.r ∧
      2*(W.u.r+W.u.t)+1 ≤ (activeSet cs).length := by
  let T := other W.L (activeSet cs)
  have ha : degree W.G.a T y = pair W.G.a T y z := by
    apply congr;intro i hi
    rw [←(p.twins hx hy hz e f hi).1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval W.G y i) with he|he <;>
      rw [he] <;> decide
  have hb : degree W.G.b T y = pair W.G.b T y z := by
    apply congr;intro i hi
    rw [←(p.twins hx hy hz e f hi).2]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval W.G.flip y i) with he|he <;>
      change W.G.b y i=_ at he <;> rw [he] <;> decide
  have hs : degree W.G.a T y + degree W.G.b T y = T.length := by
    unfold degree;rw [←add]
    have h : ∀ i ∈ T, W.G.a y i + W.G.b y i = 1 := by
      intro i hi
      have n : i≠y := fun h => (memOther.mp hi).2 (h.symm ▸ hy)
      simpa [one,n] using W.G.split y i
    rw [congr h,const,Nat.one_mul]
  have h := W.g.blue _ (p.activeSub hy) _ (p.activeSub hz) ne
  unfold pair capB at h
  rw [nperm p.activePerm,napp] at h
  have hc : pair W.G.b T y z ≤ W.u.r+2*W.u.t+W.u.s := by unfold pair T;omega
  have hr : pair W.G.a T y z ≤ W.u.r := p.crossRed hy hz ne
  have hl : order W.u=(activeSet cs).length+T.length := by
    rw [←W.size];simpa only [List.length_append] using p.activePerm.length_eq
  unfold order at hl
  exact ⟨ha.symm ▸ hr,by omega⟩

theorem noPath (hn : narrow W.u.t W.u.r W.u.f) (hb : b ∈ cs) (ne : b.body≠[]) :
    b.path=false := by
  cases hp : b.path with
  | false => rfl
  | true =>
    have g := p.valid b hb
    obtain ⟨y,hy,z,hz,yz,e,f⟩ := g.initial ne hp
    have h := activeMem hb ne
    have hx := h b.hfirst
    have ⟨red,sz⟩ := p.twinCap hx (h hy) (h hz) yz e f
    have ln := p.sizeActive
    rcases hn with lo|hi
    · omega
    have wr := W.u.hr
    by_cases neg : ∃ c ∈ cs, c.body≠[] ∧ c.path=true ∧ W.tint c=(-1)
    · obtain ⟨c,hc,nc,pc,tc⟩ := neg
      have gc := p.valid c hc
      obtain ⟨u,hu,v,hv,uv,eu,ev⟩ := gc.initial nc pc
      have hs := activeMem hc nc
      have r0 := (p.twinCap (hs c.hfirst) (hs hu) (hs hv) uv eu ev).1
      rw [p.outConst hc nc hu gc.rep] at r0
      have de := W.negDeg (W.memCls.mpr ⟨gc.closed.sub gc.rep,tc⟩)
      unfold degree centre at de
      rw [nperm p.activePerm,napp] at de
      unfold degree at r0
      have d : W.u.r+W.u.t+1 ≤ degree W.G.a (activeSet cs) c.rep := by
        unfold degree;omega
      have walk := p.coreWalk (hs gc.rep)
      have mult := Nat.mul_le_mul_right (W.u.t-2) d
      have mulr := Nat.mul_le_mul_left W.u.r ln
      omega
    have tr := (g.pathEnds hp).1
    unfold s k degree centre at tr
    rw [nperm p.activePerm,napp] at tr
    rw [p.outConst hb ne hy b.hfirst] at red
    unfold degree at red
    have top : W.u.r+W.u.t ≤ degree W.G.a (activeSet cs) b.first := by
      unfold degree;omega
    have walk := p.coreWalk hx
    have mult := Nat.mul_le_mul_right (W.u.t-2) top
    have mulr := Nat.mul_le_mul_left W.u.r (p.sizeNoNeg neg)
    omega

end BiRamsey.Adaptive.World.Pack

#print axioms BiRamsey.Adaptive.World.Pack.twins
#print axioms BiRamsey.Adaptive.World.Pack.twinCap
#print axioms BiRamsey.Adaptive.World.Pack.noPath
