import Coupled

namespace BiRamsey.Adaptive
variable {V : Type} [DecidableEq V]

/-- Off-diagonal common-neighbour caps give a local two-step bound inside
    every induced subgraph. The diagonal is paid for separately. -/
theorem innerWalks (G : Colour V) {L U : List V} (nd : L.Nodup)
    (nu : U.Nodup) (sub : U ⊆ L) {r d : Nat}
    (hp : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pair G.a L i j ≤ r)
    (hd : ∀ i ∈ U, d+1 ≤ degree G.a U i)
    {x : V} (hx : x ∈ U) : degree G.a U x * d + r ≤ r*U.length := by
  have e : S U (fun z => G.a x z * degree G.a U z) =
      S U (fun y => pair G.a U x y) := by
    unfold degree pair
    rw [swap U U (fun y z => G.a x z * G.a y z)]
    apply congr;intro z _
    rw [times]
    exact congrArg (Nat.mul (G.a x z)) (congr (fun y _ => G.sym z y))
  have lo : S U (fun z => (d+1)*G.a x z) ≤ S U (fun z => G.a x z*degree G.a U z) := by
    apply mono;intro z hz
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (hd z hz)
  have up : S U (fun y => pair G.a U x y + r*one x y) ≤
      S U (fun y => r + degree G.a U x * one x y) := by
    apply mono;intro y hy
    by_cases h : x=y
    · subst y;rw [pair_diag];simp [one,Nat.add_comm]
    have h0 := hp _ (sub hx) _ (sub hy) h
    unfold pair at h0
    rw [nperm (separate nd nu sub),napp] at h0
    simp [one,Ne.symm h];unfold pair;omega
  rw [times,e] at lo
  rw [add,add,const,times,times,lone nu hx,Nat.mul_one,Nat.mul_one] at up
  change (d+1)*degree G.a U x ≤ _ at lo
  change (d+1)*degree G.a U x ≤ S U (pair G.a U x) at lo
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d] at lo
  omega

namespace World
variable {W : World V} {cs : List (Block V)} {b : Block V}

theorem Good.interior (g : W.Good b) (hn : b.body≠[]) :
    ∃ x ∈ b.nodes, ∃ l ∈ b.nodes, ∃ r ∈ b.nodes,
      l≠x ∧ r≠x ∧ W.Edge l x r := by
  let x := b.rep
  have hx : x ∈ b.nodes := g.rep
  have hd : W.p x x=0 := by
    rw [W.pd]
    have h : sign (W.s x) := (g.bodyUniform x (b.repBody hn)).1
    rcases h with h|h <;> rw [h] <;> decide
  obtain ⟨l,hl,hp⟩ := somePos (L:=b.nodes) (f:=W.p x)
    (fun _ h => W.pn (g.closed.sub hx) (g.closed.sub h)) (by rw [g.internalSum hx];decide)
  obtain ⟨r,hr,e⟩ := W.neighbour g.closed hx hl hp
  have hq := W.edgeRight e (g.closed.sub hr)
  exact ⟨x,hx,l,hl,r,hr,fun h => by rw [h,hd] at hp;omega,
    fun h => by rw [h,hd] at hq;omega,e⟩

theorem Good.initial (g : W.Good b) (hn : b.body≠[]) (path : b.path=true) :
    ∃ y ∈ b.nodes, ∃ z ∈ b.nodes, y≠z ∧ W.Edge b.first b.first y ∧ W.Edge b.first y z := by
  have h := g.rows
  have h0 := g.closed.nd
  have ne : b.inner≠[] := by simpa [Block.body,path] using hn
  obtain ⟨y,t,ht⟩ := List.exists_cons_of_ne_nil ne
  simp only [Block.left,Block.right,path,ite_true,ht,List.cons_append,Chain] at h
  simp only [Block.nodes,ht,List.cons_append] at h0 ⊢
  have ht0 : t++[b.last] ≠ [] := by simp
  obtain ⟨z,s,he⟩ := List.exists_cons_of_ne_nil ht0
  rw [he] at h0 h ⊢
  have hz : y≠z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp h0).2).1 (by simp [e])
  rw [Chain] at h
  exact ⟨y,by simp,z,by simp,hz,h.1,h.2.1⟩

namespace Pack
variable (p : W.Pack W.L cs) {x l r : V}
theorem outSign (hx : x ∈ activeSet cs) {i : V} (hi : i ∈ other W.L (activeSet cs)) :
    W.h x i = 2*(W.G.a x i:Int)-1 := by
  have ne : x≠i := fun h => (memOther.mp hi).2 (h ▸ hx)
  unfold h H base;rw [ine ne,Int.mul_zero,Int.add_zero]

theorem outDegree (hx : x ∈ activeSet cs) :
    Z (other W.L (activeSet cs)) (W.h x) =
      2*(degree W.G.a (other W.L (activeSet cs)) x:Int) -
        (other W.L (activeSet cs)).length := by
  rw [zcongr (fun i hi => outSign (W:=W) hx hi)]
  exact base_sum W.G (other W.L (activeSet cs)) x

include p

theorem outConst (hb : b ∈ cs) (hn : b.body≠[]) (hx : x ∈ b.nodes) {y : V} (hy : y ∈ b.nodes) :
    degree W.G.a (other W.L (activeSet cs)) x = degree W.G.a (other W.L (activeSet cs)) y := by
  have g := p.valid b hb
  have hi : Z (activeSet cs) (W.h x) = Z (activeSet cs) (W.h y) := by
    unfold activeSet
    rw [zflat,zflat];apply zcongr
    intro c hc
    have gc := p.valid c (List.mem_filter.mp hc).1
    exact (g.constant gc hx).trans (g.constant gc hy).symm
  have tx := W.htotal (g.closed.sub hx)
  have ty := W.htotal (g.closed.sub hy)
  rw [zperm p.activePerm,zapp,outDegree (W:=W) (activeMem hb hn hx),hi] at tx
  rw [zperm p.activePerm,zapp,outDegree (W:=W) (activeMem hb hn hy)] at ty
  omega

theorem crossRed {x y : V} (hx : x ∈ activeSet cs) (hy : y ∈ activeSet cs) (ne : x≠y) :
    pair W.G.a (other W.L (activeSet cs)) x y ≤ W.u.r := by
  have h := W.g.red _ (p.activeSub hx) _ (p.activeSub hy) ne
  unfold pair capR at h
  rw [nperm p.activePerm,napp] at h
  unfold pair;omega

theorem viaTwo (hx : x ∈ activeSet cs) (hl : l ∈ activeSet cs) (hr : r ∈ activeSet cs)
    (nl : l≠x) (nr : r≠x) (e : W.Edge l x r) :
    degree W.G.a (other W.L (activeSet cs)) x ≤ 2*W.u.r := by
  let U := other W.L (activeSet cs)
  have h0 : degree W.G.a U x ≤ pair W.G.a U x l + pair W.G.a U x r := by
    unfold degree pair;rw [←add];apply mono
    intro i hi
    obtain ⟨j,hj,ei,_⟩ := p.outerPair hi
    have h := W.edgeComm e ei (p.activeSub hl) (p.activeSub hx) (p.activeSub hr)
      (memOther.mp hi).1 (memOther.mp hi).1 (memOther.mp hj).1
    rw [outSign (W:=W) hl hi,outSign (W:=W) hr hi,outSign (W:=W) hx hi,outSign (W:=W) hx hj] at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval W.G x i) with he|he
    · simp [he]
    simp only [he,Nat.one_mul];omega
  have h1 := p.crossRed hx hl (Ne.symm nl)
  have h2 := p.crossRed hx hr (Ne.symm nr)
  unfold U at h0;omega

theorem activeLower (hx : x ∈ activeSet cs) :
    W.u.t-2+1 ≤ degree W.G.a (activeSet cs) x := by
  obtain ⟨b,hb,hn,hx'⟩ := activeWitness hx
  obtain ⟨y,hy,l,hl,r,hr,nl,nr,e⟩ := (p.valid b hb).interior hn
  have sub := activeMem hb hn
  have h := p.viaTwo (sub hy) (sub hl) (sub hr) nl nr e
  rw [p.outConst hb hn hy hx'] at h
  have h0 := (degreeWindow W.G W.L W.u W.size W.g (p.activeSub hx)).1
  unfold centre degree at *
  rw [nperm p.activePerm,napp] at h0
  have := W.u.ht;omega

theorem coreWalk (hx : x ∈ activeSet cs) :
    degree W.G.a (activeSet cs) x * (W.u.t-2) + W.u.r ≤ W.u.r*(activeSet cs).length :=
  innerWalks W.G W.nd p.activeND p.activeSub W.g.red (fun _ h => p.activeLower h) hx

end Pack
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.innerWalks
#print axioms BiRamsey.Adaptive.World.Good.interior
#print axioms BiRamsey.Adaptive.World.Good.initial
#print axioms BiRamsey.Adaptive.World.Pack.outSign
#print axioms BiRamsey.Adaptive.World.Pack.outDegree
#print axioms BiRamsey.Adaptive.World.Pack.outConst
#print axioms BiRamsey.Adaptive.World.Pack.crossRed
#print axioms BiRamsey.Adaptive.World.Pack.viaTwo
#print axioms BiRamsey.Adaptive.World.Pack.activeLower
#print axioms BiRamsey.Adaptive.World.Pack.coreWalk
