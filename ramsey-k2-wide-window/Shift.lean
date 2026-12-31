import Moments

namespace BiRamsey

def rotateAt (w bound x : Nat) : Nat :=
  if bound≤x then x else if x%w+1=w then x+1-w else x+1

def Ready (G : Colour Nat) (L : List Nat) (r b x : Nat) :=
  ∀ y ∈ L, x≠y → pair G.a L x y ≤ r ∧ pair G.b L x y ≤ b

def keeps (G : Colour Nat) (f : Nat → Nat) (x y : Nat) : Bool :=
  decide (G.a (f x) (f y)=G.a x y ∧ G.b (f x) (f y)=G.b x y)

theorem stepRow {G : Colour Nat} {L : List Nat} {r b x : Nat} {f : Nat → Nat}
    (perm : (L.map f).Perm L)
    (eq : L.all (fun i => L.all (keeps G f i)) = true)
    (hx : x ∈ L) (row : Ready G L r b x) : Ready G L r b (f x) := by
  have val (i : Nat) (hi : i ∈ L) (j : Nat) (hj : j ∈ L) :
      G.a (f i) (f j)=G.a i j ∧ G.b (f i) (f j)=G.b i j := by
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp eq i hi) j hj)
  intro z hz nz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hz)
  have h := row y hy (fun he => nz (congrArg f he))
  have mov (a : Nat → Nat → Nat) (hp : ∀ i ∈ L, ∀ j ∈ L, a (f i) (f j)=a i j) :
      pair a L (f x) (f y) = pair a L x y := by
    unfold pair S
    have h0 := (perm.symm.map (fun z => a (f x) z * a (f y) z)).sum_nat
    rw [h0,List.map_map]
    apply congr;intro j hj
    simp only [Function.comp_apply,hp x hx j hj,hp y hy j hj]
  rw [mov G.a (fun _ hi _ hj => (val _ hi _ hj).1),
      mov G.b (fun _ hi _ hj => (val _ hi _ hj).2)]
  exact h

end BiRamsey

#print axioms BiRamsey.stepRow
