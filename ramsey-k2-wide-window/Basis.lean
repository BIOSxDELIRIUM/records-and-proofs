import Wave
namespace BiRamsey.Adaptive
variable {V : Type}

/-- One marker for each even path and two for every cycle of size 0 mod 4.
    The projection onto the marked vertex recovers the corresponding coefficient. -/
abbrev Slot (V : Type) := Block V × Bool

def family (b : Block V) : List (Slot V) :=
  if b.path then [(b,false)]
  else if b.size%4=0 then [(b,false),(b,true)]
  else []

def marks (cs : List (Block V)) := cs.flatMap family
def root (u : Slot V) := if u.2 then u.1.last else u.1.first
def valA (u : Slot V) : Int := if u.2 then 0 else 1
def valB (u : Slot V) : Int := if u.1.path || u.2 then 1 else 0

theorem familyND (b : Block V) : (family b).Nodup := by
  unfold family;split
  · simp
  split <;> simp

theorem familyHost {b : Block V} {u : Slot V} (h : u ∈ family b) : u.1=b := by
  unfold family at h
  split at h
  · simp at h;rw [h]
  split at h
  · simp at h;rcases h with h|h <;> rw [h]
  contradiction

theorem marksMem {cs : List (Block V)} {u : Slot V} :
    u ∈ marks cs ↔ u.1 ∈ cs ∧ u ∈ family u.1 := by
  constructor
  · intro h
    obtain ⟨b,hb,hw⟩ := List.mem_flatMap.mp h
    rw [familyHost hw]
    exact ⟨hb,hw⟩
  · rintro ⟨h,g⟩
    exact List.mem_flatMap.mpr ⟨_,h,g⟩

theorem marksND {cs : List (Block V)} (n : cs.Nodup) : (marks cs).Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons b cs ih =>
    obtain ⟨nb,nc⟩ := List.nodup_cons.mp n
    change (family b ++ marks cs).Nodup
    apply List.nodup_append.mpr
    refine ⟨familyND b,ih nc,?_⟩
    intro i hi j hj eq
    subst j
    have h := (marksMem.mp hj).1
    rw [familyHost hi] at h; contradiction

theorem rootMem (u : Slot V) : root u ∈ u.1.nodes := by
  unfold root;split
  · exact u.1.hlast
  · exact u.1.hfirst

theorem everyFour (a b : Int) (k : Nat) : advance a b (4*k)=(a,b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [advance, Int.neg_neg]
    exact ih

theorem move4 (a b : Int) {n : Nat} (h : n%4=0) :
    advance a b n = (a,b) := by
  rw [show n = 4*(n/4) by omega];exact everyFour a b _

theorem move2 (a b : Int) {n : Nat} (h : n%4=2) :
    advance a b n = (-a,-b) := by
  rw [show n = 4*(n/4)+2 by omega,advance,advance]
  exact everyFour _ _ _

variable [DecidableEq V]
def vec (u : Slot V) := u.1.signal (valA u) (valB u)

theorem signalKer {W : World V} {b : Block V} (g : W.Good b)
    (a d : Int) (hl : b.signal a d b.left = d)
    (hr : b.signal a d b.right = (advance a d b.size).1) :
    W.Kernel (b.signal a d) := by
  intro z hz
  by_cases h : z ∈ b.nodes
  · exact World.writeChain g.rows (g.closed.sub b.hleft) (g.closed.sub b.hright)
      g.closed.nd g.closed.sub a d hl hr (fun _ _ => rfl) z h
  · apply zzeros
    intro y hy
    by_cases e : y ∈ b.nodes
    · rw [W.ps,g.closed.sep y e z hz h,Int.zero_mul]
    rw [b.signalOutside e,Int.mul_zero]

theorem zeroBoth {b : Block V} {z : V} : b.signal 0 0 z=0 := by
  unfold Block.signal
  simpa using waveSelf b.first (b.inner++[b.last]) z 0

namespace World.Pack
variable {W : World V} {cs : List (Block V)} (p : W.Pack W.L cs)
  {b : Block V} {u v : Slot V}
include p

theorem vecKer (hu : u ∈ marks cs) : W.Kernel (vec u) := by
  obtain ⟨hm,ha⟩ := marksMem.mp hu
  have g := p.valid u.1 hm
  have size := p.even hm
  by_cases hp : u.1.path=true
  · have hf : u.2=false := by
      have e : u=(u.1,false) := by simpa [family,hp] using ha
      exact congrArg Prod.snd e
    apply signalKer g
    · simp [Block.left,hp,valA,valB,hf,Block.signalFirst]
    · rw [show u.1.right=u.1.last by simp [Block.right,hp],Block.signalLast _ g.closed.nd]
      by_cases h : u.1.size%4=0
      · rw [move4 _ _ h];simp [valA,valB,hp,hf]
      · rw [move2 _ _ (by omega : u.1.size%4=2)];simp [valA,valB,hp,hf]
  have len : u.1.size%4=0 := by
    apply Classical.byContradiction;intro ne
    simp [family,hp,ne] at ha
  apply signalKer g
  · rw [show u.1.left=u.1.last by simp [Block.left,hp],Block.signalLast _ g.closed.nd,move4 _ _ len]
  · rw [show u.1.right=u.1.first by simp [Block.right,hp],Block.signalFirst,move4 _ _ len]

theorem rootInside (hu : u ∈ marks cs) : root u ∈ W.L :=
  (p.valid _ (marksMem.mp hu).1).closed.sub (rootMem u)

theorem ownValue (hu : u ∈ marks cs) (hv : v ∈ marks cs) :
    vec u (root v) = I v u := by
  obtain ⟨ub,um⟩ := marksMem.mp hu
  obtain ⟨vb,vm⟩ := marksMem.mp hv
  by_cases same : u.1 = v.1
  · have g := p.valid _ ub
    obtain ⟨b,i⟩ := u
    obtain ⟨c,j⟩ := v
    change b=c at same
    subst c
    change (b,i) ∈ family b at um
    change (b,j) ∈ family b at vm
    by_cases hp : b.path = true
    · have hi : i=false := by simpa [family,hp] using um
      have hj : j=false := by simpa [family,hp] using vm
      subst i;subst j
      simp [vec,root,valA,Block.signalFirst,ieq]
    have len : b.size%4=0 := by
      apply Classical.byContradiction;intro ne;simp [family,hp,ne] at um
    cases j with
    | false =>
      cases i <;> simp [root,vec,Block.signalFirst,valA,I,one]
    | true =>
      change b.signal (valA (b,i)) (valB (b,i)) b.last = _
      rw [Block.signalLast _ g.closed.nd,move4 _ _ len]
      cases i <;> simp [valB,hp,I,one]
  have nv : v ≠ u := fun e => same (congrArg Prod.fst e.symm)
  have h0 := p.apart _ vb _ ub (Ne.symm same) _ (rootMem v)
  rw [ine nv]
  exact u.1.signalOutside h0 _ _

theorem localExpansion {f : V → Int} (hf : W.Kernel f) (hb : b ∈ cs)
    {z : V} (hz : z ∈ b.nodes) :
    f z = Z (family b) (fun u => f (root u) * vec u z) := by
  have g := p.valid b hb
  have r := readChain hf g.rows (g.closed.sub b.hleft) (g.closed.sub b.hright)
      g.closed.nd g.closed.sub
  have he : (f b.right, f b.last) = advance (f b.first) (f b.left) b.size := by
    have h := r.1
    rw [lastAppend] at h
    exact h
  have h : f z = b.signal (f b.first) (f b.left) z := r.2 z hz
  by_cases hp : b.path=true
  · rw [h,show b.left=b.first by simp [Block.left,hp]]
    simp [family,hp,root,vec,valA,valB,Block.signal]
    exact waveSelf _ _ _ _
  rw [show b.left=b.last by simp [Block.left,hp]] at h he
  rw [show b.right=b.first by simp [Block.right,hp]] at he
  by_cases h4 : b.size%4=0
  · rw [h]
    simp [family,hp,h4,root,vec,valA,valB,Block.signal]
    exact wavePair _ _ _ _ _
  have h2 : b.size%4=2 := by have := p.even hb; omega
  rw [move2 _ _ h2] at he
  have hzero : f b.first=0 ∧ f b.last=0 := by simp at he;omega
  rw [h,hzero.1,hzero.2,zeroBoth]
  simp [family,hp,h4]

theorem expansion {f : V → Int} (hf : W.Kernel f) {z : V} (hz : z ∈ W.L) :
    f z = Z (marks cs) (fun u => f (root u)*vec u z) := by
  obtain ⟨b,hb,hz'⟩ := List.mem_flatMap.mp (p.cover.mem_iff.mp hz)
  let weight := fun u : Slot V => f (root u) * vec u z
  have identity : ∀ c ∈ cs,
      Z (family c) weight = I b c * Z (family b) weight := by
    intro c hc
    by_cases same : b=c
    · subst c;rw [ieq,Int.one_mul]
    rw [ine same,Int.zero_mul]
    have hn := p.apart _ hb _ hc same _ hz'
    apply zzeros
    intro u hu
    have neu : z ∉ u.1.nodes := by rw [familyHost hu];exact hn
    unfold weight vec
    rw [Block.signalOutside _ neu,Int.mul_zero]
  change f z = Z (cs.flatMap family) weight
  rw [zflat,zcongr identity,pulse p.nd hb (fun _ => Z (family b) weight)]
  exact p.localExpansion hf hb hz'

end World.Pack
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.familyND
#print axioms BiRamsey.Adaptive.familyHost
#print axioms BiRamsey.Adaptive.marksMem
#print axioms BiRamsey.Adaptive.marksND
#print axioms BiRamsey.Adaptive.rootMem
#print axioms BiRamsey.Adaptive.everyFour
#print axioms BiRamsey.Adaptive.move4
#print axioms BiRamsey.Adaptive.move2
#print axioms BiRamsey.Adaptive.signalKer
#print axioms BiRamsey.Adaptive.zeroBoth
#print axioms BiRamsey.Adaptive.World.Pack.vecKer
#print axioms BiRamsey.Adaptive.World.Pack.rootInside
#print axioms BiRamsey.Adaptive.World.Pack.ownValue
#print axioms BiRamsey.Adaptive.World.Pack.localExpansion
#print axioms BiRamsey.Adaptive.World.Pack.expansion
