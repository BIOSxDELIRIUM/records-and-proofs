import Rank
import PathRow

namespace BiRamsey.Adaptive.World
variable {V : Type} [DecidableEq V]

/-- Matrix in the marked basis of the integer nullspace of P. -/
def action (W : World V) (u v : Slot V) := W.image (vec v) (root u)
def partTrace (W : World V) (b : Block V) := Z (family b) (fun i => W.action i i)
variable {W : World V} {cs : List (Block V)} {b : Block V}

theorem Good.entry (g : W.Good b) : ∃ y ∈ W.L, W.Edge b.left b.first y := by
  have e := g.rows
  cases h : b.inner with
  | nil =>
    rw [h] at e
    exact ⟨b.last,g.last,e.1⟩
  | cons x xs =>
    rw [h,List.cons_append] at e
    exact ⟨x,g.closed.sub (by simp [Block.nodes,h]),e.1⟩

theorem Good.exit (g : W.Good b) : ∃ y ∈ W.L, W.Edge y b.last b.right := by
  have e := (W.chain_split g.rows).2
  have hy := lastMem b.first b.inner
  have sub : b.first::b.inner ⊆ b.nodes := by
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x; exact b.hfirst
    simp [Block.nodes,hx]
  exact ⟨_,g.closed.sub (sub hy),e⟩

theorem Good.cycleRule (g : W.Good b) (cyc : b.path=false)
    {f : V → Int} {x : V} (hx : x ∈ b.nodes)
    (hz : ∀ z ∈ b.nodes, f z ≠ 0 → W.p x z = 0) :
    ∀ z ∈ b.nodes, f z ≠ 0 →
    W.h x z = W.tint b + W.tint b * I x z - 2*W.tint b*W.p x z := by
  have ne : b.body ≠ [] := by
    rw [show b.body=b.nodes by simp [Block.body,cyc]]
    intro h;have := b.hfirst;rw [h] at this;contradiction
  have he := g.tintBody ne
  rw [show b.body=b.nodes by simp [Block.body,cyc]] at he
  intro z hzb nz
  have h0 := hz z hzb nz
  rw [h0,Int.mul_zero,Int.sub_zero]
  by_cases n : x=z
  · subst z;rw [W.hd,he.2 x hx,ieq,Int.mul_one];omega
  rw [ine n,Int.mul_zero,Int.add_zero]
  exact W.equalSign he.1 (g.closed.sub hx) (g.closed.sub hzb) (he.2 x hx) (he.2 z hzb) n h0

namespace Pack
variable (p : W.Pack W.L cs)
include p

theorem actionSquare : SquareOn (marks cs) W.action (energy W.u) := by
  intro u hu v hv
  have ker := p.vecKer hv
  calc
    _ = Z (marks cs) (fun t => Z W.L (fun z =>
        W.h (root u) z * (W.image (vec v) (root t) * vec t z))) := by
      apply zcongr;intro t _
      rw [zcongr (l:=W.L) (fun z _ => Int.mul_left_comm (W.h (root u) z)
        (W.image (vec v) (root t)) (vec t z)),zscale,Int.mul_comm]
      rfl
    _ = W.image (W.image (vec v)) (root u) := by
      rw [zswap (marks cs) W.L (fun t z =>
        W.h (root u) z * (W.image (vec v) (root t) * vec t z))]
      apply zcongr;intro z hz
      rw [zscale,←p.expansion ker.stable hz]
    _ = _ := by rw [ker.resquare (p.rootInside hu),p.ownValue hv hu]

theorem pathTwoTrace (hb : b ∈ cs) (path : b.path=true) (sz : b.size=2) :
    W.partTrace b = -target W.u := by
  have g := p.valid b hb
  have empty : b.inner=[] := by
    apply List.length_eq_zero_iff.mp;rw [b.nsize] at sz;omega
  have e : W.action (b,false) (b,false)= -target W.u := by
    have h : W.action (b,false) (b,false) =
        Z b.nodes (fun z => W.h b.first z * vec (b,false) z) := by
      apply zrestrict W.nd g.closed.nd g.closed.sub
      intro z _ n
      have he : vec (b,false) z=0 := b.signalOutside n _ _
      rw [he,Int.mul_zero]
    have val : vec (b,false) b.last = -1 := by
      change b.signal _ _ b.last = _
      rw [b.signalLast g.closed.nd,sz];simp [advance,valA,valB,path]
    rw [h]
    simp only [Block.nodes,empty,List.nil_append,zcons,znil,W.hd,(g.pathEnds path).1,
       p.pathTwo hb path sz,val]
    omega
  simp [partTrace,family,path,e]

theorem longTrace (hb : b ∈ cs) (path : b.path=true) (sz : 3 ≤ b.size) :
    W.partTrace b = W.tint b := by
  have g := p.valid b hb
  have hm : (b,false) ∈ marks cs := marksMem.mpr ⟨hb, by simp [family,path]⟩
  have hv := p.vecKer hm
  have e : W.action (b,false) (b,false) = W.tint b := by
    apply hv.localValue (b:=b) g.first
    · intro z _ n;exact b.signalOutside n _ _
    · exact b.signalFirst 1 _
    · exact fun z hz _ => g.pathPattern path sz z hz
  simp [partTrace,family,path,e]

theorem cycleTrace (hb : b ∈ cs) (cyc : b.path=false) (sz : b.size%4=0) :
    W.partTrace b = 2*W.tint b := by
  have g := p.valid b hb
  have hm (j : Bool) : (b,j) ∈ marks cs := by
    apply marksMem.mpr
    exact ⟨hb,by cases j <;> simp [family,cyc,sz]⟩
  have al (j : Bool) : vec (b,j) b.last=valB (b,j) := by
    change b.signal _ _ b.last=_
    rw [b.signalLast g.closed.nd,move4 _ _ sz]
  have h1 : W.action (b,false) (b,false) = W.tint b := by
    have hv := p.vecKer (hm false)
    obtain ⟨y,hy,e⟩ := g.entry
    rw [show b.left=b.last by simp [Block.left,cyc]] at e
    apply hv.localValue (b:=b) g.first
    · intro z _ n;exact b.signalOutside n _ _
    · exact b.signalFirst 1 _
    · apply g.cycleRule cyc b.hfirst
      have h0 : vec (b,false) b.last=0 := by rw [al];simp [valB,cyc]
      exact fun _ hz h => hv.neighbourZero e g.last g.first hy (Or.inl h0)
        (g.closed.sub hz) h
  have h2 : W.action (b,true) (b,true) = W.tint b := by
    have hv := p.vecKer (hm true)
    obtain ⟨y,hy,e⟩ := g.exit
    rw [show b.right=b.first by simp [Block.right,cyc]] at e
    apply hv.localValue (b:=b) g.last
    · intro z _ n;exact b.signalOutside n _ _
    · rw [al];simp [valB]
    · apply g.cycleRule cyc b.hlast
      have h0 : vec (b,true) b.first=0 := b.signalFirst 0 _
      exact fun _ hz h => hv.neighbourZero e hy g.last g.first (Or.inr h0)
        (g.closed.sub hz) h
  simp [partTrace,family,cyc,sz,h1,h2]
  omega



theorem traceWeight (hb : b ∈ cs) :
    2*(b.isPath : Int) ≤
       (W.weight (target W.u) b : Int) + 2*(W.pathCharge (target W.u) b : Int)
       - 2*target W.u * W.partTrace b := by
  have g := p.valid b hb
  have size := p.even hb
  have len := b.lengthId
  have lo := b.geTwo
  have signT := targetSign W.u
  cases hp : b.path with
  | true =>
    have path : b.isPath=1 := by simp [Block.isPath,hp]
    rw [path] at len ⊢
    by_cases sz : b.size=2
    · rw [p.pathTwoTrace hb hp sz]
      rcases signT with q|q <;> rw [q] <;> omega
    have gt : 4≤b.size := by omega
    rw [p.longTrace hb hp (by omega)]
    have sg : sign (W.tint b) := (g.kind.resolve_left (by intro h;omega)).1
    rcases sg with ht|ht <;> rcases signT with q|q <;>
      rw [ht,q] <;> simp [weight,ht,pathCharge,hp,unit] <;> omega
  | false =>
    have cp : b.isPath=0 := by simp [Block.isPath,hp]
    rw [cp] at len ⊢
    by_cases sz : b.size%4=0
    · rw [p.cycleTrace hb hp sz]
      have gt : 4≤b.size := by omega
      have sg : sign (W.tint b) := (g.kind.resolve_left (by intro h;omega)).1
      rcases sg with ht|ht <;> rcases signT with q|q <;>
        rw [ht,q] <;> simp [weight,ht,pathCharge,hp] <;> omega
    have none : W.partTrace b=0 := by simp [partTrace,family,hp,sz]
    rw [none];omega

theorem impossibleKernel (room : kernelMargin (order W.u) (target W.u) W.u.f)
    (hn : Nonsquare (energy W.u)) : False := by
  have h0 := zeroTrace (marksND p.nd) p.actionSquare hn
  rw [marks,zflat] at h0
  change Z cs W.partTrace=0 at h0
  have he := zlower (fun b hb => p.traceWeight hb)
  rw [zscale,zsub,zadd,zscale,zscale,h0,Int.mul_zero,Int.sub_zero,zcast,zcast,zcast,
      ←p.countClass (targetSign W.u)] at he
  change 2*(paths cs : Int) ≤ ((W.cls (target W.u)).length : Int) +
    2*(W.pathCount (target W.u) cs:Int) at he
  have hm := p.minimum
  unfold kernelMargin reach at room
  rcases targetSign W.u with e|e
  · rw [e] at room he
    simp only [ite_true] at room
    change 2*(paths cs:Int) ≤ (W.pos.length:Int) + 2*(W.pathCount 1 cs:Int) at he
    have := p.coupledPos;omega
  · rw [e] at room he
    rw [ite_eq_right (show ¬ ((-1:Int)=1) by decide)] at room
    change 2*(paths cs:Int) ≤ (W.neg.length:Int) + 2*(W.pathCount (-1) cs:Int) at he
    have := p.coupledNeg;omega

omit p in
theorem halfCannotEqualGap (u : Param) : order u ≠ 2*gap u := by
  intro h
  unfold order gap at h
  have he : u.s=4*u.r+1 := by omega
  have q := u.prod
  have hr := u.hr
  rw [he] at q
  have k : (2*u.r)*(2*u.r)+u.r=u.t*u.t+1 := by grind
  by_cases h0 : u.t ≤ 2*u.r
  · have := Nat.mul_le_mul h0 h0;omega
  have h1 : 2*u.r+1 ≤ u.t := by omega
  have lo := Nat.mul_le_mul h1 h1
  have e : (2*u.r+1)*(2*u.r+1)=(2*u.r)*(2*u.r)+4*u.r+1 := by grind
  omega

theorem impossibleShort (hn : narrow W.u.t W.u.r W.u.f) : False := by
  have sz := p.total
  rw [congr (fun _ hb => (p.allShort hn hb).2),const] at sz
  have pos : 0<cs.length := by unfold order at sz;omega
  rcases nonsquareAlternative W.u with d|e
  · have tr := p.shiftedTrace d
    have diag (b : Block V) (hb : b ∈ cs) : W.q b b=target W.u := by
      obtain ⟨path,s⟩ := p.allShort hn hb
      rw [((p.valid b hb).shortPath path s).1,p.pathTwo hb path s]
    rw [zcongr diag,zconst] at tr
    apply halfCannotEqualGap W.u
    rcases targetSign W.u with h|h <;> rw [h] at tr <;> omega
  · have tr := zeroTrace (marksND p.nd) p.actionSquare e
    rw [marks,zflat] at tr
    change Z cs W.partTrace=0 at tr
    rw [zcongr (fun b hb => p.pathTwoTrace hb (p.allShort hn hb).1 (p.allShort hn hb).2),zconst] at tr
    rcases targetSign W.u with h|h <;> rw [h] at tr <;> omega

theorem impossible : False := by
  by_cases hn : narrow W.u.t W.u.r W.u.f
  · exact p.impossibleShort hn
  have alternatives : order W.u%2=1 ∨
      (kernelMargin (order W.u) (target W.u) W.u.f ∧
       between (energy W.u) W.u.f.rootE) := (W.u.ok.2.2.2.2.resolve_left hn).2
  rcases alternatives with h|⟨hk,he⟩
  · have := p.evenOrder;omega
  · exact p.impossibleKernel hk (betweenSquares (a:=(W.u.f.rootE:Int)) (by omega) he.1 he.2)

end Pack
theorem impossible (W : World V) : False := by
  obtain ⟨_,p⟩ := W.decompose
  exact p.impossible

end BiRamsey.Adaptive.World

#print axioms BiRamsey.Adaptive.World.Good.entry
#print axioms BiRamsey.Adaptive.World.Good.exit
#print axioms BiRamsey.Adaptive.World.Good.cycleRule
#print axioms BiRamsey.Adaptive.World.Pack.actionSquare
#print axioms BiRamsey.Adaptive.World.Pack.pathTwoTrace
#print axioms BiRamsey.Adaptive.World.Pack.longTrace
#print axioms BiRamsey.Adaptive.World.Pack.cycleTrace
#print axioms BiRamsey.Adaptive.World.Pack.traceWeight
#print axioms BiRamsey.Adaptive.World.Pack.impossibleKernel
#print axioms BiRamsey.Adaptive.World.Pack.halfCannotEqualGap
#print axioms BiRamsey.Adaptive.World.Pack.impossibleShort
#print axioms BiRamsey.Adaptive.World.Pack.impossible
#print axioms BiRamsey.Adaptive.World.impossible
