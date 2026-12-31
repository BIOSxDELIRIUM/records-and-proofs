import Reduction

/- At order r+b+2m, colourings with the two consecutive red degrees
   r+m-1 and r+m correspond to square symmetric packing matrices. -/
namespace BiRamsey.Completion
variable {V : Type} [DecidableEq V]

def Band (G : Colour V) (L : List V) (k : Nat) :=
  ∀ i ∈ L, degree G.a L i ≤ k ∧ k ≤ degree G.a L i+1

structure Packing (M : V → V → Nat) (L : List V) (k r : Nat) : Prop where
  nd : L.Nodup
  binary : ∀ i j, M i j ≤ 1
  symmetric : ∀ i j, M i j=M j i
  rows : ∀ i ∈ L, degree M L i=k
  cols : ∀ i ∈ L, ∀ j ∈ L, i≠j → pair M L i j ≤ r

def fill (G : Colour V) (L : List V) (k : Nat) (i : V) := min 1 (k-degree G.a L i)
def pad (G : Colour V) (L : List V) (k : Nat) (i j : V) :=
  G.a i j + fill G L k i * one i j

variable {G : Colour V} {L : List V} {k r b m : Nat} {i j : V}

theorem padBinary (G : Colour V) (L : List V) (k : Nat) (i j : V) :
    pad G L k i j ≤ 1 := by
  have h := G.split i j
  by_cases e : j=i
  · subst j;unfold pad fill;simp [one] at h ⊢;omega
  simp [pad,one,e];omega

theorem padSym (G : Colour V) (L : List V) (k : Nat) (i j : V) :
    pad G L k i j=pad G L k j i := by
  by_cases e : i=j
  · subst j;rfl
  simp [pad,one,e,Ne.symm e,G.sym i j]

theorem padRow (nd : L.Nodup) (hi : i ∈ L) (G : Colour V) (k : Nat) :
    degree (pad G L k) L i = degree G.a L i + fill G L k i := by
  unfold degree pad;rw [add,times,lone nd hi,Nat.mul_one]

theorem padPair (nd : L.Nodup) (hi : i ∈ L) (hj : j ∈ L) (ne : i≠j)
    (G : Colour V) (k : Nat) :
    pair (pad G L k) L i j = pair G.a L i j +
      (fill G L k i + fill G L k j)*G.a i j := by
  have h (z : V) (_ : z ∈ L) :
      pad G L k i z * pad G L k j z = G.a i z*G.a j z +
      (fill G L k i * G.a i j)*one i z + (fill G L k j * G.a i j)*one j z := by
    by_cases e : z=i
    · subst z;simp [pad,one,ne,G.sym j i];grind
    by_cases f : z=j
    · subst z;simp [pad,one,Ne.symm ne];grind
    simp [pad,one,e,f]
  unfold pair
  rw [congr h,add,add,times,times,lone nd hi,lone nd hj];grind

theorem pairEquivalence (size : L.length=r+b+2*m) (nd : L.Nodup)
    (band : Band G L (r+m)) (hi : i ∈ L) (hj : j ∈ L) (ne : i≠j) :
    pair (pad G L (r+m)) L i j ≤ r ↔
      pair G.a L i j ≤ r ∧ pair G.b L i j ≤ b := by
  have h := Adaptive.pairTotal G L nd hi hj ne
  rw [G.sym j i] at h
  have di := band i hi
  have dj := band j hj
  rw [padPair nd hi hj ne]
  unfold fill
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G i j) with e|e <;>
    rw [e] at h ⊢ <;> omega

theorem completion_iff (size : L.length=r+b+2*m) :
    (Caps G L r b ∧ Band G L (r+m)) ↔ Packing (pad G L (r+m)) L (r+m) r := by
  constructor
  · rintro ⟨h,d⟩
    refine ⟨h.nd,padBinary _ _ _,padSym _ _ _,?_,?_⟩
    · intro i hi;rw [padRow h.nd hi];unfold fill;have := d i hi;omega
    intro i hi j hj ne
    exact (pairEquivalence size h.nd d hi hj ne).mpr ⟨h.red _ hi _ hj ne,h.blue _ hi _ hj ne⟩
  intro p
  have band : Band G L (r+m) := by
    intro i hi
    have h := p.rows i hi
    rw [padRow p.nd hi] at h
    unfold fill at h;omega
  have all := fun i hi j hj ne =>
    (pairEquivalence size p.nd band hi hj ne).mp (p.cols i hi j hj ne)
  exact ⟨⟨p.nd,fun i hi j hj ne => (all i hi j hj ne).1,
    fun i hi j hj ne => (all i hi j hj ne).2⟩,band⟩

variable {M : V → V → Nat}

def Packing.erase (p : Packing M L k r) : Colour V where
  a := fun x y => if y=x then 0 else M x y
  b := fun x y => if y=x then 0 else 1-M x y
  sym := by
    intro x y;by_cases e : x=y
    · subst y;rfl
    rw [ite_eq_right e,ite_eq_right (Ne.symm e),p.symmetric x y]
  split := by
    intro x y;unfold one
    have := p.binary x y;split <;> omega

theorem Packing.restore (p : Packing M L k r) (hi : i ∈ L) :
    pad p.erase L k i = M i := by
  have eq (x : V) (_ : x ∈ L) : M i x=p.erase.a i x + M i i*one i x := by
    by_cases e : x=i
    · subst x;simp [erase,one]
    simp [erase,one,e]
  have h := p.rows i hi
  unfold degree at h
  rw [congr eq,add,times,lone p.nd hi,Nat.mul_one] at h
  have le := p.binary i i
  have hv : fill p.erase L k i=M i i := by unfold fill degree;omega
  funext y
  unfold pad;rw [hv]
  by_cases e : y=i
  · subst y;simp [erase,one]
  simp [erase,one,e]

theorem existence (size : L.length=r+b+2*m) :
    (∃ G : Colour V, Caps G L r b ∧ Band G L (r+m)) ↔
    (∃ M : V → V → Nat, Packing M L (r+m) r) := by
  constructor
  · rintro ⟨G,h⟩;exact ⟨_,(completion_iff size).mp h⟩
  rintro ⟨M,p⟩
  refine ⟨p.erase,(completion_iff size).mpr ?_⟩
  refine ⟨p.nd,padBinary _ _ _,padSym _ _ _,?_,?_⟩
  · intro i hi;unfold degree;rw [p.restore hi];exact p.rows _ hi
  intro i hi j hj ne;unfold pair;rw [p.restore hi,p.restore hj];exact p.cols _ hi _ hj ne

def defect (M : V → V → Nat) (L : List V) (r : Nat) (i j : V) :=
  if j=i then 0 else r-pair M L i j

theorem Packing.defectTotal (p : Packing M L (r+m) r)
    (size : L.length=r+b+2*m) (prod : r*b=m^2+1) (hi : i ∈ L) :
    S L (defect M L r i)=m+1 := by
  have row : S L (pair M L i)=(r+m)*(r+m) := by
    unfold pair
    rw [swap]
    have h (x : V) (hx : x ∈ L) :
        S L (fun j => M i x*M j x) = (r+m)*M i x := by
      rw [times]
      have z : S L (fun j => M j x)=r+m := by
        rw [congr (fun j _ => p.symmetric j x)];exact p.rows _ hx
      rw [z,Nat.mul_comm]
    rw [congr h,times]
    exact congrArg (Nat.mul (r+m)) (p.rows i hi)
  have diag : pair M L i i=r+m := by
    unfold pair
    have eq (x : V) (_ : x ∈ L) : M i x*M i x=M i x := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (p.binary i x) with h|h <;> rw [h] <;> decide
    rw [congr eq];exact p.rows i hi
  have e (j : V) (hj : j ∈ L) :
      defect M L r i j + pair M L i j = r + m*one i j := by
    by_cases h : j=i
    · subst j;simp [defect,one,diag]
    have := p.cols i hi j hj (Ne.symm h)
    simp [defect,one,h];omega
  have eq := congr e
  rw [add,add,times,lone p.nd hi,const,Nat.mul_one] at eq
  have id : r*L.length = (r+m)*(r+m)+1 := by
    rw [Nat.pow_two] at prod;rw [size];grind
  change S L (defect M L r i) + S L (pair M L i) = r*L.length+m at eq
  omega

end BiRamsey.Completion

#print axioms BiRamsey.Completion.padBinary
#print axioms BiRamsey.Completion.padSym
#print axioms BiRamsey.Completion.padRow
#print axioms BiRamsey.Completion.padPair
#print axioms BiRamsey.Completion.pairEquivalence
#print axioms BiRamsey.Completion.completion_iff
#print axioms BiRamsey.Completion.Packing.restore
#print axioms BiRamsey.Completion.existence
#print axioms BiRamsey.Completion.Packing.defectTotal
