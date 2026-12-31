import Components
namespace BiRamsey.Adaptive
variable {V : Type} [DecidableEq V]
namespace World
variable (W : World V)

theorem edgeFun {l x r : V} (e : W.Edge l x r) (hl : l ∈ W.L) (hr : r ∈ W.L)
    (f : V → Int) : Z W.L (fun z => W.p x z * f z) = f l + f r := by
  have h := zcongr (l:=W.L) (fun z hz => congrArg (fun u => u*f z) (e z hz))
  simp only [Int.add_mul] at h
  rw [h,zadd,pulse W.nd hl,pulse W.nd hr]

theorem edgeComm {l x r u y v : V} (e : W.Edge l x r) (e' : W.Edge u y v)
    (hl : l ∈ W.L) (hx : x ∈ W.L) (hr : r ∈ W.L)
    (hu : u ∈ W.L) (hy : y ∈ W.L) (hv : v ∈ W.L) :
    W.h l y + W.h r y = W.h x u + W.h x v := by
  have h0 : mul W.L W.h W.p x y = Z W.L (fun z => W.p y z * W.h x z) := by
    apply zcongr
    intro z _
    rw [W.ps y z, Int.mul_comm]
  rw [← W.edgeFun e hl hr (fun z => W.h z y),
    ← W.edgeFun e' hu hv (W.h x),←h0]
  exact W.comm hx hy

theorem edgeState {l x r : V} (e : W.Edge l x r) (hx : x ∈ W.L)
    (nl : l ≠ x) (nr : r ≠ x) : sign (W.s x) := by
  have h := e x hx
  rw [W.pd,ine nl,ine nr] at h
  rcases W.srange hx with h0|h0
  · rw [h0] at h;contradiction
  exact h0

theorem edgeLoop {l x r : V} (e : W.Edge l x r) (hx : x ∈ W.L)
    (loop : l=x ∨ r=x) : W.s x = 0 := by
  have h := e x hx
  have h0 : 0 < W.p x x := by
    rw [h]
    rcases loop with hl|hr
    · rw [hl,ieq]; unfold I one;split <;> decide
    · rw [hr,ieq]; unfold I one;split <;> decide
  rw [W.pd] at h0
  rcases W.srange hx with hz|hz
  · exact hz
  rcases hz with hs|hs <;> rw [hs] at h0 <;> contradiction

theorem edgeRight {l x r : V} (e : W.Edge l x r) (hr : r ∈ W.L) :
    0 < W.p x r := by
  rw [e r hr,ieq]
  unfold I one;split <;> decide

theorem adjacent {x y : V} (hx : x ∈ W.L) (hy : y ∈ W.L)
    (sx : sign (W.s x)) (sy : sign (W.s y)) (h : 0 < W.p x y) :
    W.s x = W.s y := by
  obtain ⟨u,hu,e⟩ := W.neighbour W.entire hx hy h
  obtain ⟨v,hv,e'⟩ := W.neighbour W.entire hy hx (by rw [W.ps]; exact h)
  have he := W.edgeComm e e' hy hx hu hx hy hv
  rw [W.hd,W.hd] at he
  have hpu := e y hy
  have hpv := e' x hx
  rw [W.ps y x,ieq] at hpv
  rw [ieq] at hpu
  by_cases hey : u = y
  · subst u
    have h1 : v=x := by
      apply Classical.byContradiction;intro n
      rw [ine n] at hpv; rw [ieq] at hpu;omega
    subst v
    rw [W.hd,W.hd] at he
    omega
  have nx : v ≠ x := by
    intro eq;subst v;rw [ieq] at hpv; rw [ine hey] at hpu;omega
  have ha := W.hoff hey
  have hb := W.hoff (Ne.symm nx)
  unfold sign at *
  omega

theorem uniform {l x r : V} {t : List V} (h : W.Chain l x t r)
    (nd : (x::t).Nodup) (sub : x::t ⊆ W.L)
    (nl : l ≠ x) (nr : r ≠ lastV x t) :
    sign (W.s x) ∧ ∀ y ∈ x::t, W.s y = W.s x := by
  have hx := sub (show x ∈ x::t by simp)
  induction t generalizing l x with
  | nil => exact ⟨W.edgeState h hx nl nr,by simp⟩
  | cons z zs ih =>
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    have sz : z::zs ⊆ W.L := fun _ hg => sub (List.mem_cons.mpr (Or.inr hg))
    have hz := sz (show z ∈ z::zs by simp)
    have ne : x ≠ z := fun he => nx (by simp [he])
    rw [Chain] at h
    have h0 := W.edgeState h.1 hx nl (Ne.symm ne)
    have ht := ih h.2 nt sz ne nr hz
    have eq := W.adjacent hx hz h0 ht.1 (W.edgeRight h.1 hz)
    refine ⟨h0,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with e|e
    · rw [e]
    exact (ht.2 y e).trans eq.symm

theorem chain_split {l x y z : V} {t : List V} (h : W.Chain l x (t++[y]) z) :
    W.Chain l x t y ∧ W.Edge (lastV x t) y z := by
  induction t generalizing l x with
  | nil => exact h
  | cons u us ih =>
    rw [List.cons_append,Chain] at h
    have hs := ih h.2
    exact ⟨⟨h.1,hs.1⟩,hs.2⟩

variable {W} {b : Block V}

theorem Good.first (g : W.Good b) : b.first ∈ W.L := g.closed.sub b.hfirst
theorem Good.last (g : W.Good b) : b.last ∈ W.L := g.closed.sub b.hlast

theorem Good.distinct (g : W.Good b) : b.first ≠ b.last := by
  intro he
  have ht := (List.nodup_cons.mp g.closed.nd).1
  exact ht (by simp [he])

theorem Good.pathEnds (g : W.Good b) (h : b.path = true) :
    W.s b.first = 0 ∧ W.s b.last = 0 := by
  have e := g.rows
  simp only [Block.left,Block.right,h,ite_true] at e
  have hs := W.chain_split e
  refine ⟨?_,W.edgeLoop hs.2 g.last (Or.inr rfl)⟩
  have h0 : ∀ t : List V, W.Chain b.first b.first t b.last → W.s b.first = 0 := by
    intro t
    cases t with
    | nil => intro ht;exact W.edgeLoop ht g.first (Or.inl rfl)
    | cons y ys =>
      intro ht;rw [Chain] at ht
      exact W.edgeLoop ht.1 g.first (Or.inl rfl)
  exact h0 _ hs.1

theorem Good.bodyNodes (g : W.Good b) :
    b.body.Nodup ∧ b.body ⊆ b.nodes := by
  unfold Block.body
  split
  · have h := (List.nodup_append.mp (List.nodup_cons.mp g.closed.nd).2).1
    exact ⟨h,fun x hx => by simp [Block.nodes,hx]⟩
  · exact ⟨g.closed.nd,fun _ hx => hx⟩

theorem Good.bodyUniform (g : W.Good b) :
    ∀ x ∈ b.body, sign (W.s x) ∧ ∀ y ∈ b.body, W.s y = W.s x := by
  have e := g.rows
  by_cases h : b.path = true
  · simp only [Block.left,Block.right,h,ite_true] at e
    have hs := (W.chain_split e).1
    have hu : b.inner ⊆ W.L := by
      intro x hx;apply g.closed.sub; simp [Block.nodes,hx]
    have hnd := List.nodup_cons.mp g.closed.nd
    have hn := List.nodup_append.mp hnd.2
    simp only [Block.body,h,ite_true]
    have yno : b.last ∉ b.inner := fun hl => hn.2.2 b.last hl b.last (by simp) rfl
    have xno : b.first ∉ b.inner := fun hl => hnd.1 (by simp [hl])
    have n := hn.1
    cases hlist : b.inner with
    | nil => simp
    | cons z zs =>
      rw [hlist] at hu n hs yno xno
      rw [Chain] at hs
      have ne : b.first ≠ z := fun he => xno (by simp [he])
      have ny : b.last ≠ lastV z zs := fun he => yno (he.symm ▸ lastMem z zs)
      have h0 := W.uniform hs.2 n hu ne ny
      intro x hx
      rw [h0.2 x hx]
      exact h0
  · simp only [Block.left,Block.right,Block.body,h] at e ⊢
    have h0 := W.uniform e g.closed.nd g.closed.sub
      (Ne.symm g.distinct) (by rw [lastAppend]; exact g.distinct)
    intro x hx
    rw [h0.2 x hx]
    exact h0

end World

namespace Block
variable (b : Block V)
def rep := b.body.headD b.first
def isPath : Nat := if b.path then 1 else 0
def atSize (n : Nat) : Nat := if b.size=n then 1 else 0

omit [DecidableEq V] in
theorem repBody (h : b.body ≠ []) : b.rep ∈ b.body := by
  unfold rep
  cases e : b.body with
  | nil => contradiction
  | cons z zs => simp

omit [DecidableEq V] in
theorem lengthId : b.size = b.body.length + 2*b.isPath := by
  unfold body isPath
  split
  · rw [nsize]
  · simp [size]

omit [DecidableEq V] in
theorem geTwo : 2 ≤ b.size := by rw [nsize];omega
end Block

namespace World
variable (W : World V)
def tint (b : Block V) := W.s b.rep
def weight (e : Int) (b : Block V) : Nat := if W.tint b = e then b.body.length else 0
def unit (e : Int) (b : Block V) : Nat := if W.tint b = e then 1 else 0

variable {W} {b : Block V}

theorem Good.tintBody (g : W.Good b) (ne : b.body ≠ []) :
    sign (W.tint b) ∧ ∀ i ∈ b.body, W.s i = W.tint b := g.bodyUniform _ (b.repBody ne)

theorem Good.rep (g : W.Good b) : b.rep ∈ b.nodes := by
  by_cases he : b.body = []
  · simpa [Block.rep,he] using b.hfirst
  · exact g.bodyNodes.2 (b.repBody he)

theorem Good.kind (g : W.Good b) :
    (b.size=2 ∧ b.path=true ∧ W.tint b=0) ∨
      (sign (W.tint b) ∧ b.body ≠ []) := by
  by_cases empty : b.body=[]
  · have hp : b.path=true := by
      apply Classical.byContradiction;intro h
      have hv := b.hfirst
      simp [Block.body,h] at empty
      rw [empty] at hv;contradiction
    have hz := (g.pathEnds hp).1
    exact Or.inl ⟨by rw [b.lengthId,empty];simp [Block.isPath,hp],hp,
      by simpa [tint,Block.rep,empty] using hz⟩
  · exact Or.inr ⟨(g.tintBody empty).1,empty⟩

theorem Good.nodeSign (g : W.Good b) {i : V} (hi : i ∈ b.nodes) :
    W.s i = 0 ∨ W.s i = W.tint b := by
  by_cases hb : i ∈ b.body
  · have ne : b.body ≠ [] := by intro h; rw [h] at hb;contradiction
    exact Or.inr ((g.tintBody ne).2 i hb)
  unfold Block.body at hb
  split at hb
  · rename_i hp
    have he := g.pathEnds hp
    simp [Block.nodes] at hi
    rcases hi with h|h|h
    · exact Or.inl (h.symm ▸ he.1)
    · contradiction
    · exact Or.inl (h.symm ▸ he.2)
  · contradiction

theorem Good.weightBound (g : W.Good b) (e : Int) :
    W.weight e b ≤ (W.cls e).length := by
  unfold weight
  split
  · rename_i he
    apply g.bodyNodes.1.length_le_of_subset
    intro i hi
    have ne : b.body ≠ [] := by intro h;rw [h] at hi;contradiction
    exact W.memCls.mpr ⟨g.closed.sub (g.bodyNodes.2 hi),((g.tintBody ne).2 i hi).trans he⟩
  · exact Nat.zero_le _

theorem Good.colorCount (g : W.Good b) {e : Int} (he : sign e) :
    (b.nodes.filter fun i => W.s i == e).length = W.weight e b := by
  have nz : e ≠ 0 := by unfold sign at he;omega
  have word : ∀ i ∈ b.body, W.s i = W.tint b := by
    intro i hi
    have ne : b.body ≠ [] := by intro h;rw [h] at hi;contradiction
    exact (g.tintBody ne).2 i hi
  have hb : (b.body.filter fun i => W.s i == e).length = W.weight e b := by
    by_cases h : W.tint b = e
    · have hall : b.body.filter (fun i => W.s i == e) = b.body := by
        apply List.filter_eq_self.mpr
        intro i hi
        simp [word i hi,h]
      rw [hall]; simp [weight,h]
    · have hnone : b.body.filter (fun i => W.s i == e) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        simp [word i hi,h]
      rw [hnone];simp [weight,h]
  by_cases h : b.path=true
  · have ⟨hf,hl⟩ := g.pathEnds h
    simp only [Block.body,h,ite_true] at hb
    simpa [Block.nodes,hf,hl,Ne.symm nz] using hb
  simpa [Block.body,h] using hb

end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.World.edgeFun
#print axioms BiRamsey.Adaptive.World.edgeComm
#print axioms BiRamsey.Adaptive.World.edgeState
#print axioms BiRamsey.Adaptive.World.edgeLoop
#print axioms BiRamsey.Adaptive.World.edgeRight
#print axioms BiRamsey.Adaptive.World.adjacent
#print axioms BiRamsey.Adaptive.World.uniform
#print axioms BiRamsey.Adaptive.World.chain_split
#print axioms BiRamsey.Adaptive.World.Good.first
#print axioms BiRamsey.Adaptive.World.Good.last
#print axioms BiRamsey.Adaptive.World.Good.distinct
#print axioms BiRamsey.Adaptive.World.Good.pathEnds
#print axioms BiRamsey.Adaptive.World.Good.bodyNodes
#print axioms BiRamsey.Adaptive.World.Good.bodyUniform
#print axioms BiRamsey.Adaptive.Block.repBody
#print axioms BiRamsey.Adaptive.Block.lengthId
#print axioms BiRamsey.Adaptive.Block.geTwo
#print axioms BiRamsey.Adaptive.World.Good.tintBody
#print axioms BiRamsey.Adaptive.World.Good.rep
#print axioms BiRamsey.Adaptive.World.Good.kind
#print axioms BiRamsey.Adaptive.World.Good.nodeSign
#print axioms BiRamsey.Adaptive.World.Good.weightBound
#print axioms BiRamsey.Adaptive.World.Good.colorCount
