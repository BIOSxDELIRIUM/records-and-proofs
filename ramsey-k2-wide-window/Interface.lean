import Quotient

/- Remove all two-vertex paths. A cycle of size two remains in the core. -/
namespace BiRamsey.Adaptive
variable {V : Type}

def Block.active (b : Block V) := decide (b.body ≠ [])
def activeSet (cs : List (Block V)) := (cs.filter Block.active).flatMap Block.nodes

theorem activeSublist (cs : List (Block V)) :
    (activeSet cs).Sublist (cs.flatMap Block.nodes) := by
  induction cs with
  | nil => exact List.Sublist.refl _
  | cons b bs ih =>
    rw [List.flatMap_cons]
    cases h : b.active with
    | true =>
      rw [show activeSet (b::bs) = b.nodes ++ activeSet bs by simp [activeSet,h]]
      exact ih.append_left _
    | false =>
      rw [show activeSet (b::bs) = activeSet bs by simp [activeSet,h]]
      exact ih.trans (List.sublist_append_right _ _)


theorem isActive {b : Block V} : b.active = true ↔ b.body ≠ [] := by simp [Block.active]

theorem offShape {b : Block V} (he : b.body = []) : b.path=true ∧ b.size=2 := by
  have hp : b.path=true := by
    by_cases h : b.path=true
    · exact h
    have hv := b.hfirst
    simp [Block.body,h] at he
    rw [he] at hv;contradiction
  rw [b.lengthId,he];simp [Block.isPath,hp]

theorem activeMem {b : Block V} {cs : List (Block V)} (hb : b ∈ cs)
    (ne : b.body≠[]) : b.nodes ⊆ activeSet cs := by
  intro x hx
  exact List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,isActive.mpr ne⟩,hx⟩

theorem activeWitness {cs : List (Block V)} {i : V} (hi : i ∈ activeSet cs) :
    ∃ b ∈ cs, b.body≠[] ∧ i ∈ b.nodes := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hi
  exact ⟨b,(List.mem_filter.mp hb).1,isActive.mp (List.mem_filter.mp hb).2,h⟩

variable [DecidableEq V]
namespace World
variable {W : World V} {cs : List (Block V)} {b : Block V}
namespace Pack
variable (p : W.Pack W.L cs)
include p

theorem activeND : (activeSet cs).Nodup :=
  (activeSublist cs).nodup (p.cover.nodup_iff.mp W.nd)

theorem activeSub : activeSet cs ⊆ W.L := by
  intro x hx
  exact p.cover.mem_iff.mpr ((activeSublist cs).subset hx)

theorem activePerm : W.L.Perm (activeSet cs ++ other W.L (activeSet cs)) :=
  separate W.nd p.activeND p.activeSub

theorem cyclesOnly (nop : ∀ b ∈ cs, b.body≠[] → b.path=false) :
    (activeSet cs).length ≤ reach W.u.f := by
  have hs : ∀ b ∈ cs, (if b.active then b.size else 0) ≤
      W.weight 1 b + W.weight (-1) b := by
    intro b hb
    split
    · rename_i h
      have hp := nop b hb (isActive.mp h)
      have h0 : b.isPath=0 := by simp [Block.isPath,hp]
      rw [(p.valid _ hb).decomp,h0];omega
    omega
  have e := mono hs
  rw [add,←p.countClass (Or.inl rfl),←p.countClass (Or.inr rfl)] at e
  unfold activeSet
  rw [flat_length,selected]
  exact Nat.le_trans e (Nat.add_le_add W.posBound W.negBound)

theorem outerPair {i : V} (hi : i ∈ other W.L (activeSet cs)) :
    ∃ j ∈ other W.L (activeSet cs), W.Edge i i j ∧ W.Edge i j j := by
  have ⟨hil,n⟩ := memOther.mp hi
  obtain ⟨b,hb,hib⟩ := List.mem_flatMap.mp (p.cover.mem_iff.mp hil)
  have he : b.body=[] := Classical.byContradiction (fun h => n (activeMem hb h hib))
  have path := (offShape he).1
  have emp : b.inner=[] := by simpa [Block.body,path] using he
  have one : ∀ j ∈ b.nodes, j ∈ other W.L (activeSet cs) := by
    intro j hj
    refine memOther.mpr ⟨(p.valid b hb).closed.sub hj,?_⟩
    intro h
    obtain ⟨c,hc,hne,hjc⟩ := activeWitness h
    exact p.apart b hb c hc (fun e => hne (e ▸ he)) j hj hjc
  have h := (p.valid b hb).rows
  simp only [Block.left,Block.right,path,ite_true,emp,List.nil_append,Chain] at h
  rcases (show i=b.first ∨ i=b.last by simpa [Block.nodes,emp] using hib) with ei|ei
  · subst i; exact ⟨b.last,one _ b.hlast,h.1,h.2⟩
  subst i
  exact ⟨b.first,one _ b.hfirst,fun z hz => by rw [h.2 z hz,Int.add_comm],
    fun z hz => by rw [h.1 z hz,Int.add_comm]⟩

end Pack
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.activeSublist
#print axioms BiRamsey.Adaptive.isActive
#print axioms BiRamsey.Adaptive.offShape
#print axioms BiRamsey.Adaptive.activeMem
#print axioms BiRamsey.Adaptive.activeWitness
#print axioms BiRamsey.Adaptive.World.Pack.activeND
#print axioms BiRamsey.Adaptive.World.Pack.activeSub
#print axioms BiRamsey.Adaptive.World.Pack.activePerm
#print axioms BiRamsey.Adaptive.World.Pack.cyclesOnly
#print axioms BiRamsey.Adaptive.World.Pack.outerPair
