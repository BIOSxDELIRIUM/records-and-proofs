import Latin
import Cyclic

namespace BiRamsey.Completion
variable {V : Type} [DecidableEq V] {L : List V}

theorem regularCeiling (G : Colour V) (nd : L.Nodup) {r b m d : Nat} (lo : 3≤r)
    (size : L.length=r+b+2*m) (prod : r*b=m^2+1)
    (hp : ∀ i ∈ L, ∀ j ∈ L, i≠j → pair G.a L i j ≤ r)
    (reg : ∀ i ∈ L, degree G.a L i=d) : d≤r+m := by
  have q := (counts G nd hp).1
  unfold Q T at q
  rw [congr (fun i hi => show degree G.a L i * degree G.a L i=d*d by rw [reg i hi]),
     const,congr reg,const] at q
  have h : d*d+r ≤ d+r*L.length := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L.length by omega)
    rw [Nat.add_mul,Nat.add_mul d]
    exact q
  rw [Nat.pow_two] at prod
  have eq : r*L.length = (r+m)*(r+m)+1 := by rw [size];grind
  apply Nat.le_of_not_lt;intro bad
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show r+m+1 ≤ d by omega)
  have e : d*d = d + (r+m)*(r+m) + (r+m) + (2*(r+m)+1)*v + v*v := by
    rw [hv];grind
  omega

theorem regularBand (G : Colour V) {r b m d : Nat} (lo : 3≤r) (hi : 3≤b)
    (size : L.length=r+b+2*m) (prod : r*b=m^2+1) (p : Caps G L r b)
    (reg : ∀ i ∈ L, degree G.a L i=d) : Band G L (r+m) := by
  have regB : ∀ i ∈ L, degree G.flip.a L i=L.length-1-d := by
    intro i h
    have sum := rowSum G L i
    rw [lone p.nd h,reg i h] at sum
    change degree G.b L i=_;omega
  have a := regularCeiling G p.nd lo size prod p.red reg
  have c := regularCeiling G.flip p.nd hi (show L.length=b+r+2*m by omega)
    (by rw [Nat.mul_comm b,prod]) p.blue regB
  intro i h;rw [reg i h];omega

namespace Table
variable (t : Table L) {G : Colour V} {r b m : Nat}

theorem regular (h : t.Pattern G.a) :
    ∀ i ∈ L, degree G.a L i=degree G.a L t.o := by
  intro i hi
  unfold degree
  rw [←t.mapTotal hi (G.a i)]
  apply congr;intro j hj
  rw [G.sym,h i hi j hj]

theorem invert (h : t.Pattern G.a) : t.Pattern G.flip.a := by
  intro i hi j hj
  have a := G.split (t.op i j) i
  have b := G.split t.o j
  rw [h i hi j hj] at a
  have eq : one (t.op i j) i=one t.o j := by
    have e := t.axis i hi j hj
    have h0 : i=t.op i j ↔ j=t.o := eq_comm.trans e
    simp only [one,h0]
  change G.b (t.op i j) i=G.b t.o j
  omega

theorem completed (h : t.Pattern G.a) (k : Nat) : t.Pattern (pad G L k) := by
  intro i hi j hj
  have eq : one (t.op i j) i=one t.o j := by
    have e := t.axis i hi j hj
    have h0 : i=t.op i j ↔ j=t.o := eq_comm.trans e
    simp only [one,h0]
  unfold pad fill
  rw [eq,h i hi j hj,t.regular h _ (t.closed hi hj)]

theorem oddColour (lo : 3≤r) (hi : 3≤b)
    (size : L.length=r+b+2*m) (prod : r*b=m^2+1) (odd : r%2=1)
    (p : Caps G L r b) (h : t.Pattern G.a) : False := by
  have d := regularBand G lo hi size prod p (t.regular h)
  exact t.impossibleOdd size prod hi odd ((completion_iff size).mp ⟨p,d⟩)
    (t.completed h _)

theorem oddChoice {r b m : Nat} (prod : r*b=m^2+1) : r%2=1 ∨ b%2=1 := by
  by_cases a : r%2=1
  · exact Or.inl a
  by_cases c : b%2=1
  · exact Or.inr c
  have hr : r=2*(r/2) := by omega
  have hb : b=2*(b/2) := by omega
  rw [Nat.pow_two] at prod
  have d : r*b=4*((r/2)*(b/2)) := by grind
  let k:=m/2
  rcases (show m=2*k ∨ m=2*k+1 by unfold k;omega) with h|h
  · have e : m*m=4*(k*k) := by rw [h];grind
    omega
  have e : m*m=4*(k*k+k)+1 := by rw [h];grind
  omega

/-- No avoiding graph of order one below the product bound has this
    translation symmetry. This includes any abelian Cayley colouring. -/
theorem noPattern (lo : 3≤r) (hi : 3≤b)
    (size : L.length=r+b+2*m) (prod : r*b=m^2+1) (p : Caps G L r b) :
    ¬t.Pattern G.a := by
  intro h
  rcases oddChoice prod with q|q
  · exact t.oddColour lo hi size prod q p h
  have blue : Caps G.flip L b r := ⟨p.nd,p.blue,p.red⟩
  exact t.oddColour hi lo (show L.length=b+r+2*m by omega)
    (by rw [Nat.mul_comm b,prod]) q blue (t.invert h)

end Table

def circle (n : Nat) (hn : 0<n) : Table (List.range n) where
  o:=0
  origin:=List.mem_range.mpr hn
  op:=SumColour.shift n
  comm:=fun _ _ _ _ => SumColour.shiftSym _ _ _
  perm:=fun _ h => SumColour.permutation (List.mem_range.mp h)
  axis:=by
    intro x hx y hy
    have a := List.mem_range.mp hx
    have b := List.mem_range.mp hy
    unfold SumColour.shift;split <;> omega

theorem noCirculant (G : Colour Nat) {r b m n : Nat} (lo : 3≤r) (hi : 3≤b)
    (size : n=r+b+2*m) (prod : r*b=m^2+1) (p : Caps G (List.range n) r b) :
    ¬(∀ x<n, ∀ y<n, G.a (SumColour.shift n x y) x=G.a 0 y) := by
  intro h
  exact (circle n (by omega)).noPattern lo hi (by rw [List.length_range,size]) prod p
    (fun x hx y hy => h x (List.mem_range.mp hx) y (List.mem_range.mp hy))

end BiRamsey.Completion

#print axioms BiRamsey.Completion.regularCeiling
#print axioms BiRamsey.Completion.regularBand
#print axioms BiRamsey.Completion.Table.regular
#print axioms BiRamsey.Completion.Table.invert
#print axioms BiRamsey.Completion.Table.completed
#print axioms BiRamsey.Completion.Table.oddColour
#print axioms BiRamsey.Completion.Table.oddChoice
#print axioms BiRamsey.Completion.Table.noPattern
#print axioms BiRamsey.Completion.noCirculant
