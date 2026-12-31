import Moments

namespace BiRamsey
variable {V : Type} [DecidableEq V]

/-- Non-induced K₂,t: two distinct vertices and a disjoint list of t distinct leaves.
    There are no requirements on edges inside either part. -/
def HasK2 (a : V → V → Nat) (L : List V) (t : Nat) :=
  ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧
    ∃ W : List V, W.Nodup ∧ W.length = t ∧
      ∀ z ∈ W, z ∈ L ∧ z ≠ i ∧ z ≠ j ∧ a i z = 1 ∧ a j z = 1

def common (G : Colour V) (L : List V) (i j : V) :=
  L.filter (fun z => G.a i z == 1 && G.a j z == 1)

theorem common_length (G : Colour V) (L : List V) (i j : V) :
    (common G L i j).length = pair G.a L i j := by
  have h : S (common G L i j) (fun _ => 1) = pair G.a L i j := by
    unfold common; rw [selected]; apply congr; intro z _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G i z) with hi|hi <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G j z) with hj|hj <;>
    simp [hi,hj]
  simpa only [const,Nat.one_mul] using h

theorem different (G : Colour V) {i z : V} (h : G.a i z = 1) : z ≠ i := by
  intro he
  have h1 := G.split i z
  have ho : one i z = 1 := by simp [one,he]
  omega

theorem hasK2_iff (G : Colour V) (L : List V) (nd : L.Nodup) (t : Nat) :
    HasK2 G.a L t ↔ ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ t ≤ pair G.a L i j := by
  constructor
  · rintro ⟨i,hi,j,hj,ne,W,wn,wl,edge⟩
    refine ⟨i,hi,j,hj,ne,?_⟩
    rw [← common_length, ← wl]
    apply wn.length_le_of_subset
    intro z hz
    have ⟨hl,_,_,a,b⟩ := edge z hz
    simp [common,hl,a,b]
  · rintro ⟨i,hi,j,hj,ne,h⟩
    rw [← common_length] at h
    have nu : (common G L i j).Nodup := unique L _ nd
    refine ⟨i,hi,j,hj,ne,(common G L i j).take t,nu.take,by rw [List.length_take];omega,?_⟩
    intro z hz
    have hz' := List.mem_of_mem_take hz
    simp [common] at hz'
    have ⟨hl,a,b⟩ := hz'
    exact ⟨hl,different G a,different G b,a,b⟩

theorem avoid_iff (G : Colour V) (L : List V) (nd : L.Nodup) (r : Nat) :
    (¬ HasK2 G.a L (r+1)) ↔ ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pair G.a L i j ≤ r := by
  rw [hasK2_iff G L nd]
  constructor
  · intro no i hi j hj ne
    exact Nat.le_of_not_lt (fun h => no ⟨i,hi,j,hj,ne,h⟩)
  · rintro bounds ⟨i,hi,j,hj,ne,h⟩
    have h' := bounds i hi j hj ne
    omega

theorem caps_iff (G : Colour V) (L : List V) (nd : L.Nodup) (r b : Nat) :
    Caps G L r b ↔ ¬ HasK2 G.a L (r+1) ∧ ¬ HasK2 G.b L (b+1) := by
  change Caps G L r b ↔ ¬ HasK2 G.a L (r+1) ∧ ¬ HasK2 G.flip.a L (b+1)
  rw [avoid_iff G L nd,avoid_iff G.flip L nd]
  exact ⟨fun h => ⟨h.red,h.blue⟩,fun h => ⟨nd,h.1,h.2⟩⟩

end BiRamsey

#print axioms BiRamsey.common_length
#print axioms BiRamsey.different
#print axioms BiRamsey.hasK2_iff
#print axioms BiRamsey.avoid_iff
#print axioms BiRamsey.caps_iff
