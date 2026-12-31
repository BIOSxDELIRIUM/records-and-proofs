import Product

namespace BiRamsey.Ordinary
variable {n : Nat}

/-- An ordinary complete bipartite subgraph in the indicated colour.
    Its two centres are distinct and all t leaves are distinct from one another
    and from the centres. -/
def Copy (paint : Fin n → Fin n → Bool) (color : Bool) (t : Nat) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧
    ∃ leaves : List (Fin n), leaves.Nodup ∧ leaves.length = t ∧
      ∀ z ∈ leaves, z ≠ i ∧ z ≠ j ∧ paint i z = color ∧ paint j z = color

def adj (paint : Fin n → Fin n → Bool) (color : Bool) (i j : Fin n) : Nat :=
  if j = i then 0 else if paint i j = color then 1 else 0

def matrix (paint : Fin n → Fin n → Bool) (sym : ∀ i j, paint i j = paint j i) :
    Colour (Fin n) where
  a := adj paint true
  b := adj paint false
  sym := by
    intro i j
    by_cases h : i = j
    · subst j; rfl
    · unfold adj
      rw [ite_eq_right (Ne.symm h), ite_eq_right h, sym i j]
  split := by
    intro i j
    by_cases h : j = i
    · simp [adj, one, h]
    · cases a : paint i j <;> simp [one,adj,h,a]

theorem read_copy {U : List (Fin n)} (paint : Fin n → Fin n → Bool) (color : Bool) (t : Nat) :
    HasK2 (adj paint color) U t → Copy paint color t := by
  rintro ⟨i,_,j,_,ne,w,nd,size,ok⟩
  refine ⟨i,j,ne,w,nd,size,?_⟩
  intro z hz
  obtain ⟨_,hi,hj,li,lj⟩ := ok z hz
  exact ⟨hi,hj,by simpa [adj,hi] using li,by simpa [adj,hj] using lj⟩

/-- A forced two-colour copy in the undirected complete graph. The colours
    on loops play no role and can be assigned arbitrarily. -/
def Forced (n r b : Nat) : Prop :=
  ∀ paint : Fin n → Fin n → Bool, (∀ i j, paint i j = paint j i) →
    Copy paint true r ∨ Copy paint false b

/-- A list-based upper bound is sufficient at every larger finite order. -/
theorem upper {t r b : Nat}
    (known : ∀ (V : Type) [DecidableEq V] (G : Colour V) (L : List V),
      L.Nodup → L.length = t → HasK2 G.a L r ∨ HasK2 G.b L b)
    (large : t ≤ n) : Forced n r b := by
  intro paint sym
  have nd : ((List.finRange n).take t).Nodup := (List.nodup_finRange n).take
  have eq : ((List.finRange n).take t).length = t := by
    rw [List.length_take,List.length_finRange];omega
  exact (known _ (matrix paint sym) _ nd eq).imp (read_copy paint true r) (read_copy paint false b)

/-- For every symmetric Boolean colouring and arbitrary loop values, there
    is a red K₂,r+1 or a blue K₂,b+1 at this and every larger order. -/
theorem square_plus_one (r b m n : Nat) (lo : 3≤r) (ord : r≤b)
    (prod : r*b=m^2+1) (large : r+b+2*m+1≤n) :
    ∀ paint : Fin n → Fin n → Bool, (∀ i j, paint i j = paint j i) →
      Copy paint true (r+1) ∨ Copy paint false (b+1) :=
  upper (squarePlusOne r b m lo ord prod) large

end BiRamsey.Ordinary

#print axioms BiRamsey.Ordinary.read_copy
#print axioms BiRamsey.Ordinary.upper
#print axioms BiRamsey.Ordinary.square_plus_one
