import Classes

namespace BiRamsey.Adaptive
variable {V : Type}

/-- A nonempty component with two distinct ends in the chosen order.
    For a cycle these ends are joined. For a path each end has a loop. -/
structure Block (V : Type) where
  first : V
  inner : List V
  last : V
  path : Bool
deriving DecidableEq

namespace Block
variable (b : Block V)
def nodes := b.first :: (b.inner ++ [b.last])
def size := b.nodes.length
def left := if b.path then b.first else b.last
def right := if b.path then b.last else b.first
def body := if b.path then b.inner else b.nodes
theorem nsize : b.size = b.inner.length + 2 := by simp [size,nodes]
theorem hfirst : b.first ∈ b.nodes := by simp [nodes]
theorem hlast : b.last ∈ b.nodes := by simp [nodes]
theorem hleft : b.left ∈ b.nodes := by unfold left;split <;> simp [nodes]
theorem hright : b.right ∈ b.nodes := by unfold right;split <;> simp [nodes]
end Block

def lastV (x : V) : List V → V
  | [] => x
  | y::ys => lastV y ys

theorem lastMem (x : V) (l : List V) : lastV x l ∈ x::l := by
  induction l generalizing x with
  | nil => simp [lastV]
  | cons y ys ih => exact List.mem_cons.mpr (Or.inr (ih y))

theorem lastAppend (x y : V) (l : List V) : lastV x (l++[y]) = y := by
  induction l generalizing x with
  | nil => rfl
  | cons z zs ih => exact ih z

variable [DecidableEq V]
theorem ieq (x : V) : I x x = 1 := by simp [I,one]
theorem ine {x y : V} (ne : x ≠ y) : I x y = 0 := by simp [I,one,Ne.symm ne]

theorem indicator_le {L : List V} {f : V → Int} (hn : ∀ i ∈ L, 0 ≤ f i)
    {a : V} (pos : 0 < f a) : ∀ i ∈ L, I a i ≤ f i := by
  intro i hi
  by_cases he : a = i
  · subst i;rw [ieq];omega
  · rw [ine he];exact hn i hi

omit [DecidableEq V] in
theorem somePos {L : List V} {f : V → Int} (hn : ∀ i ∈ L, 0 ≤ f i)
    (sum : 0 < Z L f) : ∃ i ∈ L, 0 < f i := by
  apply Classical.byContradiction;intro no
  have hd : ∀ i ∈ L, f i = 0 := by
    intro i hi
    have ht : ¬0 < f i := fun h => no ⟨i,hi,h⟩
    have hp := hn i hi
    omega
  rw [zzeros hd] at sum;omega

namespace World
variable (W : World V)

structure Closed (R : List V) : Prop where
  nd : R.Nodup
  sub : R ⊆ W.L
  sep : ∀ x ∈ R, ∀ y ∈ W.L, y ∉ R → W.p x y = 0

theorem entire : W.Closed W.L :=
  ⟨W.nd,fun _ h => h,fun _ _ _ h n => (n h).elim⟩

def Edge (l x r : V) : Prop := ∀ i ∈ W.L, W.p x i = I l i + I r i

def Chain (l x : V) : List V → V → Prop
  | [], r => W.Edge l x r
  | y::ys, r => W.Edge l x y ∧ Chain x y ys r

structure Good (b : Block V) : Prop where
  closed : W.Closed b.nodes
  rows : W.Chain b.left b.first (b.inner++[b.last]) b.right

theorem chain_append {l x y z : V} {t : List V} (h : W.Chain l x t y)
    (e : W.Edge (lastV x t) y z) : W.Chain l x (t++[y]) z := by
  induction t generalizing l x with
  | nil => exact ⟨h,e⟩
  | cons u us ih =>
    rw [Chain] at h
    exact ⟨h.1,ih h.2 e⟩

theorem chain_closed {l x r : V} {t : List V} (h : W.Chain l x t r)
    {z : V} (hz : z ∈ W.L) (nl : l ≠ z) (nr : r ≠ z) (nz : z ∉ x::t) :
    ∀ y ∈ x::t, W.p y z = 0 := by
  induction t generalizing l x with
  | nil =>
    intro y hy
    have he : y = x := by simpa using hy
    subst y
    rw [Chain] at h
    rw [h z hz,ine nl,ine nr];rfl
  | cons u us ih =>
    rw [Chain] at h
    have nn : z ≠ x ∧ z ∉ u::us := by simpa only [List.mem_cons,not_or] using nz
    have nu : u ≠ z := fun h => nn.2 (by simp [h])
    intro y hy
    rcases List.mem_cons.mp hy with rfl|ht
    · rw [h.1 z hz,ine nl,ine nu];rfl
    · exact ih h.2 (Ne.symm nn.1) nn.2 y ht

theorem good_of_chain {b : Block V} (nd : b.nodes.Nodup) (sub : b.nodes ⊆ W.L)
    (h : W.Chain b.left b.first (b.inner++[b.last]) b.right) : W.Good b := by
  refine ⟨⟨nd,sub,?_⟩,h⟩
  intro i hi j hj nj
  have l : b.left ≠ j := fun e => nj (e ▸ b.hleft)
  have r : b.right ≠ j := fun e => nj (e ▸ b.hright)
  exact W.chain_closed h hj l r nj i hi

theorem chain_exit {a x y : V} {t : List V} (h : W.Chain a x t y)
    (nd : (x::t).Nodup) (hy : y ∈ W.L) (ny : y ∉ x::t) :
    ∀ z ∈ x::t, W.p z y = I (lastV x t) z + I a y * I x z := by
  induction t generalizing a x with
  | nil =>
    intro z hz
    have hz' : z = x := by simpa using hz
    subst z
    rw [Chain] at h
    rw [h y hy,ieq,lastV,ieq,Int.mul_one,Int.add_comm]
  | cons u us ih =>
    rw [Chain] at h
    have ⟨nx,nu⟩ := List.nodup_cons.mp nd
    have nn : y ≠ x ∧ y ∉ u::us := by simpa only [List.mem_cons,not_or] using ny
    have ney : u ≠ y := fun z => nn.2 (by simp [z])
    intro z hz
    rcases List.mem_cons.mp hz with he|ht
    · subst z
      have ne : lastV u us ≠ x := fun e => nx (e ▸ lastMem u us)
      rw [h.1 y hy,ine ney,lastV,ine ne,ieq,Int.mul_one,Int.zero_add,Int.add_zero]
    · have ne : x ≠ z := fun e => nx (e.symm ▸ ht)
      rw [ih h.2 nu nn.2 z ht,ine (Ne.symm nn.1),ine ne,Int.zero_mul,Int.mul_zero,lastV]

theorem neighbour {R : List V} (cl : W.Closed R) {x a : V}
    (hx : x ∈ R) (ha : a ∈ R) (pa : 0 < W.p x a) :
    ∃ b ∈ R, W.Edge a x b := by
  have hx' := cl.sub hx
  have hl := indicator_le (fun _ hi => W.pn hx' hi) pa
  have hn : ∀ i ∈ W.L, 0 ≤ W.p x i - I a i := by
    intro i hi;have := hl i hi;omega
  have hs : Z W.L (fun i => W.p x i - I a i) = 1 := by
    rw [zsub,W.ptotal hx',eye W.nd (cl.sub ha)];rfl
  obtain ⟨b,hb,pb⟩ := somePos hn (by omega)
  have bR : b ∈ R := by
    apply Classical.byContradiction;intro nb
    have z := cl.sep x hx b hb nb
    have ne : a ≠ b := fun e => nb (e ▸ ha)
    rw [ine ne,z] at pb;omega
  refine ⟨b,bR,?_⟩
  have h0 := ztight (indicator_le hn pb) (by rw [eye W.nd hb,hs])
  intro i hi;have h := h0 i hi;omega

theorem start {R : List V} (cl : W.Closed R) (hne : R ≠ []) :
    ∃ x ∈ R, ∃ a ∈ R, ∃ y ∈ R, y ≠ x ∧ W.Edge a x y ∧
      (a = x ∨ (a ≠ x ∧ ∀ z ∈ R, W.p z z = 0)) := by
  by_cases win : ∃ x ∈ R, W.p x x > 0
  · obtain ⟨x,hx,hp⟩ := win
    obtain ⟨y,hy,h⟩ := W.neighbour cl hx hx hp
    refine ⟨x,hx,x,hx,y,hy,?_,h,Or.inl rfl⟩
    intro eq;subst y
    have hv := h x (cl.sub hx)
    rw [ieq,W.pd] at hv
    have hs := W.srange (cl.sub hx)
    unfold sign at hs
    rcases hs with h0|h0|h0 <;> rw [h0] at hv <;> contradiction
  · obtain ⟨x,hx⟩ : ∃ x, x ∈ R := by
      cases R with
      | nil => contradiction
      | cons x t => exact ⟨x, by simp⟩
    have nz : ∀ z ∈ R, W.p z z = 0 := by
      intro z hz
      have hn := W.pn (cl.sub hz) (cl.sub hz)
      have hh : ¬ W.p z z > 0 := fun h => win ⟨z,hz,h⟩
      omega
    obtain ⟨a,ha,pa⟩ := somePos (fun _ hi => W.pn (cl.sub hx) hi)
      (by rw [W.ptotal (cl.sub hx)];decide)
    have hR : a ∈ R := by
      apply Classical.byContradiction;intro n
      rw [cl.sep x hx a ha n] at pa
      omega
    have ne : a ≠ x := by
      intro e;subst a;rw [nz x hx] at pa;omega
    obtain ⟨y,hy,h⟩ := W.neighbour cl hx hR pa
    refine ⟨x,hx,a,hR,y,hy,?_,h,Or.inr ⟨ne,nz⟩⟩
    intro e;subst y
    have hh := h x (cl.sub hx)
    rw [nz x hx,ine ne,ieq] at hh;omega


theorem peel {R : List V} (cl : W.Closed R) (hne : R ≠ []) :
    ∃ b : Block V, W.Good b ∧ b.nodes ⊆ R := by
  have grow (n : Nat) :
      ∀ (a x y : V) (t : List V),
      R.length ≤ (x::t).length + n →
      (x::t).Nodup → x::t ⊆ R → y ∈ R → y ∉ x::t →
      (a = x ∨ (a ≠ x ∧ ∀ z ∈ R, W.p z z = 0)) →
      W.Chain a x t y →
      ∃ b : Block V, W.Good b ∧ b.nodes ⊆ R := by
    induction n with
    | zero =>
      intro a x y t sz nd sub hy ny _ _
      have h : (y::x::t).Nodup := List.nodup_cons.mpr ⟨ny,nd⟩
      have hsub : y::x::t ⊆ R := by
        intro u hu
        rcases List.mem_cons.mp hu with he|he
        · exact he.symm ▸ hy
        · exact sub he
      have hlen := h.length_le_of_subset hsub
      rw [List.length_cons] at hlen
      omega
    | succ n ih =>
      intro a x y t sz nd sub hy ny cond chain
      have endsub : (x::t)++[y] ⊆ R := by
        intro u hu
        rcases List.mem_append.mp hu with he|he
        · exact sub he
        · have hu' : u = y := by simpa using he
          exact hu'.symm ▸ hy
      have nd' : ((x::t)++[y]).Nodup := by
        refine List.nodup_append.mpr ⟨nd,by simp,?_⟩
        intro i hi j hj he
        have hji : j=y := by simpa using hj
        exact ny ((he.trans hji) ▸ hi)
      have sub' : (x::t)++[y] ⊆ W.L := fun _ h => cl.sub (endsub h)
      have hx := W.chain_exit chain nd (cl.sub hy) ny
      have before := sub (lastMem x t)
      have pos : 0 < W.p y (lastV x t) := by
        rw [W.ps,hx _ (lastMem x t),ieq]
        unfold I one;split <;> split <;> decide
      obtain ⟨z,hz,link⟩ := W.neighbour cl hy before pos
      have hz' (u : V) (hu : u ∈ x::t) : I z u = I a y * I x u := by
        have h0 := link u (cl.sub (sub hu))
        rw [W.ps,hx u hu] at h0
        omega
      by_cases eq : a = y
      · have ez : z = x := by
          have hv := hz' x (by simp)
          rw [eq,ieq,ieq] at hv
          by_cases h : z=x
          · exact h
          · rw [ine h] at hv;contradiction
        subst a;subst z
        exact ⟨⟨x,t,y,false⟩,W.good_of_chain nd' sub' (W.chain_append chain link),endsub⟩
      have no : z ∉ x::t := by
        intro hm
        have h := hz' z hm
        rw [ieq,ine eq,Int.zero_mul] at h; contradiction
      by_cases close : z = y
      · subst z
        have st : a = x := by
          rcases cond with h|h
          · exact h
          have h0 := link y (cl.sub hy)
          have hn : lastV x t ≠ y := fun e => ny (e ▸ lastMem x t)
          rw [h.2 y hy,ieq,ine hn] at h0;contradiction
        subst a
        exact ⟨⟨x,t,y,true⟩,W.good_of_chain nd' sub' (W.chain_append chain link),endsub⟩
      have nz : z ∉ (x::t)++[y] := by
        simp only [List.mem_append,List.mem_singleton]
        exact fun h => h.elim no close
      apply ih a x z (t++[y]) _ nd' endsub hz nz cond (W.chain_append chain link)
      simp only [List.length_append,List.length_cons,List.length_nil] at *
      omega
  obtain ⟨x,hx,a,_,y,hy,ne,he,hc⟩ := W.start cl hne
  have sub : [x] ⊆ R := by
    intro z hz; have h : z = x := by simpa using hz
    exact h.symm ▸ hx
  exact grow R.length a x y [] (by simp) (by simp) sub hy (by simp [ne]) hc he

structure Pack (R : List V) (cs : List (Block V)) : Prop where
  nd : cs.Nodup
  cover : R.Perm (cs.flatMap Block.nodes)
  valid : ∀ b ∈ cs, W.Good b
  apart : ∀ b ∈ cs, ∀ c ∈ cs, b ≠ c → ∀ x ∈ b.nodes, x ∉ c.nodes

theorem decompose : ∃ cs, W.Pack W.L cs := by
  have go (n : Nat) : ∀ R, R.length ≤ n → W.Closed R → ∃ cs, W.Pack R cs := by
    induction n with
    | zero =>
      intro R sz _
      have emp : R=[] := List.length_eq_zero_iff.mp (by omega)
      subst R
      exact ⟨[],List.nodup_nil,List.Perm.refl [],by simp,by simp⟩
    | succ n ih =>
      intro R sz cl
      by_cases he : R=[]
      · subst R;exact ⟨[], List.nodup_nil,List.Perm.refl [],by simp,by simp⟩
      obtain ⟨b,hb,sb⟩ := W.peel cl he
      let S := other R b.nodes
      have hp : R.Perm (b.nodes++S) := separate cl.nd hb.closed.nd sb
      have len := hp.length_eq
      rw [List.length_append] at len
      have small : S.length ≤ n := by
        have h1 : 0 < b.nodes.length := by simp [Block.nodes]
        omega
      have cls : W.Closed S := by
        refine ⟨unique _ _ cl.nd,fun _ hi => cl.sub (memOther.mp hi).1,?_⟩
        intro i hi j hj nj
        obtain ⟨ir,nb⟩ := memOther.mp hi
        by_cases hR : j∈R
        · have bj : j ∈ b.nodes := Classical.byContradiction (fun h => nj (memOther.mpr ⟨hR,h⟩))
          rw [W.ps]
          exact hb.closed.sep j bj i (cl.sub ir) nb
        exact cl.sep i ir j hj hR
      obtain ⟨cs,p⟩ := ih S small cls
      have dis (c : Block V) (hc : c ∈ cs) (i : V) (hi : i ∈ c.nodes) : i ∉ b.nodes := by
        have hs : i ∈ S := p.cover.mem_iff.mpr (List.mem_flatMap.mpr ⟨c,hc,hi⟩)
        exact (memOther.mp hs).2
      have nb : b ∉ cs := fun hc => dis b hc _ b.hfirst b.hfirst
      refine ⟨b::cs, List.nodup_cons.mpr ⟨nb,p.nd⟩,?_,?_,?_⟩
      · rw [List.flatMap_cons];exact hp.trans (p.cover.append_left b.nodes)
      · intro c hc
        rcases List.mem_cons.mp hc with h|h
        · subst c; exact hb
        · exact p.valid c h
      · intro d hd c hc nc i hi
        rcases List.mem_cons.mp hd with u|u <;> rcases List.mem_cons.mp hc with v|v
        · exact (nc (u.trans v.symm)).elim
        · subst d;exact fun z => dis c v i z hi
        · subst c; exact dis d u i hi
        · exact p.apart d u c v nc i hi
  exact go _ W.L (Nat.le_refl _) W.entire
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.Block.nsize
#print axioms BiRamsey.Adaptive.Block.hfirst
#print axioms BiRamsey.Adaptive.Block.hlast
#print axioms BiRamsey.Adaptive.Block.hleft
#print axioms BiRamsey.Adaptive.Block.hright
#print axioms BiRamsey.Adaptive.lastMem
#print axioms BiRamsey.Adaptive.lastAppend
#print axioms BiRamsey.Adaptive.ieq
#print axioms BiRamsey.Adaptive.ine
#print axioms BiRamsey.Adaptive.indicator_le
#print axioms BiRamsey.Adaptive.somePos
#print axioms BiRamsey.Adaptive.World.entire
#print axioms BiRamsey.Adaptive.World.chain_append
#print axioms BiRamsey.Adaptive.World.chain_closed
#print axioms BiRamsey.Adaptive.World.good_of_chain
#print axioms BiRamsey.Adaptive.World.chain_exit
#print axioms BiRamsey.Adaptive.World.neighbour
#print axioms BiRamsey.Adaptive.World.start
#print axioms BiRamsey.Adaptive.World.peel
#print axioms BiRamsey.Adaptive.World.decompose
