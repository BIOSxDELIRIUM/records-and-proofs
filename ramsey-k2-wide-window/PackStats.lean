import Signs
namespace BiRamsey.Adaptive

variable {V W : Type}

theorem flat_length (l : List V) (m : V → List W) :
    (l.flatMap m).length = S l (fun x => (m x).length) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [List.flatMap_cons,List.length_append,cons,ih]

theorem nflat (l : List V) (m : V → List W) (f : W → Nat) :
    S (l.flatMap m) f = S l (fun i => S (m i) f) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [List.flatMap_cons,napp,cons,ih]

theorem nfilter_one (l : List V) (p : V → Bool) :
    (l.filter p).length = S l (fun i => if p i then 1 else 0) := by
  simpa only [const,Nat.one_mul] using selected l p (fun _ => 1)

def paths (cs : List (Block V)) := S cs Block.isPath
def freq (cs : List (Block V)) (m : Nat) := S cs (fun b => b.atSize m)

namespace World
variable [DecidableEq V] {G : World V} {cs : List (Block V)}

theorem Good.decomp {b : Block V} (h : G.Good b) :
    b.size = G.weight 1 b + G.weight (-1) b + 2 * b.isPath := by
  rw [b.lengthId]; unfold weight
  rcases h.kind with ⟨u,v,w⟩|⟨s,_⟩
  · have eq : b.body.length=0 := by have ht := b.lengthId;rw [u,show b.isPath=1 by simp [Block.isPath,v]] at ht;omega
    simp [w,eq]
  rcases s with e|e <;> simp [e]

namespace Pack


theorem total (p : G.Pack G.L cs) : S cs Block.size = order G.u := by
  have h := p.cover.length_eq
  rw [G.size,flat_length] at h
  exact h.symm

theorem countClass (p : G.Pack G.L cs) {e : Int} (he : sign e) :
    (G.cls e).length = S cs (G.weight e) := by
  unfold cls
  rw [nfilter_one,nperm p.cover,nflat]
  apply congr; intro b hb
  rw [←nfilter_one]
  exact (p.valid b hb).colorCount he

theorem balance (p : G.Pack G.L cs) :
    G.pos.length + G.neg.length + 2 * paths cs = order G.u := by
  have he := congr (l:=cs) (fun b hb => (p.valid b hb).decomp)
  rw [p.total,add,add,times] at he
  rw [p.countClass (Or.inl rfl),p.countClass (Or.inr rfl)]; exact he.symm

theorem minimum (p : G.Pack G.L cs) : order G.u ≤ 2*paths cs + (G.u.f.pos+G.u.f.neg) := by
  have := p.balance
  have := G.posBound
  have := G.negBound
  omega

end Pack
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.flat_length
#print axioms BiRamsey.Adaptive.nflat
#print axioms BiRamsey.Adaptive.nfilter_one
#print axioms BiRamsey.Adaptive.World.Good.decomp
#print axioms BiRamsey.Adaptive.World.Pack.total
#print axioms BiRamsey.Adaptive.World.Pack.countClass
#print axioms BiRamsey.Adaptive.World.Pack.balance
#print axioms BiRamsey.Adaptive.World.Pack.minimum
