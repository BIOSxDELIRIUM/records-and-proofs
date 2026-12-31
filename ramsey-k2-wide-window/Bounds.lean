/- Finite double counting in Lean's core. A graph is a list of distinct vertices,
   with two symmetric complementary edge indicators on this list. -/
namespace BiRamsey

variable {V : Type}

def S (l : List V) (f : V → Nat) : Nat := (l.map f).sum

@[simp] theorem nil (f : V → Nat) : S [] f = 0 := rfl
@[simp] theorem cons (z : V) (l : List V) (f : V → Nat) :
    S (z :: l) f = f z + S l f := by simp [S]

theorem add (l : List V) (f g : V → Nat) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [cons, ih]; omega

theorem times (l : List V) (k : Nat) (f : V → Nat) :
    S l (fun i => k * f i) = k * S l f := by
  induction l with
  | nil => simp
  | cons z l ih => simp only [cons, ih, Nat.mul_add]

theorem const (l : List V) (k : Nat) : S l (fun _ => k) = k * l.length := by
  induction l with
  | nil => simp
  | cons z l ih => simp only [cons, ih, List.length_cons, Nat.mul_succ]; omega

theorem mono {l : List V} {f g : V → Nat}
    (h : ∀ i ∈ l, f i ≤ g i) : S l f ≤ S l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons z l ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h z (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem congr {l : List V} {f g : V → Nat}
    (h : ∀ i ∈ l, f i = g i) : S l f = S l g :=
  Nat.le_antisymm (mono fun i hi => by rw [h i hi]; exact Nat.le_refl _) (mono fun i hi => by rw [h i hi]; exact Nat.le_refl _)

theorem tight {l : List V} {f g : V → Nat}
    (h : ∀ i ∈ l, f i ≤ g i) (he : S l f = S l g) :
    ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [cons,cons] at he
    have hz := h z (by simp)
    have hs : ∀ i ∈ l, f i ≤ g i := fun i hi => h i (by simp [hi])
    have hm := mono hs
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h'
    · omega
    · exact ih hs (by omega) i h'

theorem swap {W : Type} (l : List V) (r : List W) (f : V → W → Nat) :
    S l (fun i => S r (f i)) = S r (fun j => S l (fun i => f i j)) := by
  induction l with
  | nil => simp [const]
  | cons z l ih => simp only [cons, ih, add]

theorem selected (l : List V) (get : V → Bool) (f : V → Nat) :
    S (l.filter get) f = S l (fun i => if get i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    cases h : get z <;> simp [h,ih]

theorem unique (l : List V) (p : V → Bool) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons z l ih =>
    have ⟨hn,ht⟩ := List.nodup_cons.mp h
    cases hz : p z
    · simpa [List.filter_cons,hz] using ih ht
    · simp only [List.filter_cons,hz,ite_true]
      exact List.nodup_cons.mpr ⟨fun hg => hn (List.mem_filter.mp hg).1, ih ht⟩

variable [DecidableEq V]

def one (i j : V) := if j = i then 1 else 0

theorem lone {l : List V} (h : l.Nodup) {x : V} (hx : x ∈ l) :
    S l (one x) = 1 := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rw [cons]
    have ⟨hn,ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|hi
    · have h0 : S l (one x) = S l (fun _ => 0) := by
        apply congr
        intro i h
        have hi : i ≠ x := by intro he; exact hn (he ▸ h)
        simp [one,hi]
      rw [h0,const];simp [one]
    · have hz : z ≠ x := by intro he; exact hn (he.symm ▸ hi)
      rw [ih ht hi];simp [one,hz]

def degree (a : V → V → Nat) (l : List V) (x : V) := S l (a x)
def pair (a : V → V → Nat) (l : List V) (x y : V) := S l (fun z => a x z * a y z)

structure Colour (V : Type) [DecidableEq V] where
  a : V → V → Nat
  b : V → V → Nat
  sym : ∀ i j, a i j = a j i
  split : ∀ i j, one i j + (a i j + b i j) = 1

variable (G : Colour V)

theorem edgeval (i j : V) : G.a i j ≤ 1 := by
  have h := G.split i j
  omega

theorem sum_degree (X Y : List V) : S X (degree G.a Y) = S Y (degree G.a X) := by
  unfold degree
  rw [swap]
  apply congr
  intro i _
  exact congr (fun j _ => G.sym j i)

theorem pair_diag (l : List V) (i : V) : pair G.a l i i = degree G.a l i := by
  apply congr
  intro j _
  have h := edgeval G i j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h <;> simp [h]

theorem squares (X Y : List V) :
    S X (fun i => S X (pair G.a Y i)) =
    S Y (fun y => degree G.a X y * degree G.a X y) := by
  unfold pair
  have single (i : V) :
      S X (fun j => S Y (fun y => G.a i y * G.a j y)) =
      S Y (fun y => G.a i y * degree G.a X y) := by
    rw [swap X Y (fun j y => G.a i y * G.a j y)]
    apply congr; intro y _
    rw [times]
    have h : S X (fun j => G.a j y) = degree G.a X y :=
      congr (fun j _ => G.sym j y)
    rw [h]
  rw [congr (l:=X) (fun i _ => single i)]
  rw [swap X Y (fun i y => G.a i y * degree G.a X y)]
  apply congr; intro y _
  calc
    _ = S X (fun i => degree G.a X y * G.a y i) := by
      apply congr; intro i _
      rw [G.sym i y,Nat.mul_comm]
    _ = _ := times X (degree G.a X y) (G.a y)


omit [DecidableEq V] in
theorem lower {l : List V} {f : V → Nat} {k : Nat}
    (h : ∀ i ∈ l, k ≤ f i) : k * l.length ≤ S l f := by
  rw [← const]
  exact mono h

omit [DecidableEq V] in
theorem upper {l : List V} {f : V → Nat} {k : Nat}
    (h : ∀ i ∈ l, f i ≤ k) : S l f ≤ k * l.length := by
  rw [← const]
  exact mono h

def Q (X Y : List V) := S Y (fun y => degree G.a X y * degree G.a X y)
def T (X Y : List V) := S X (degree G.a Y)

theorem counts {X Y : List V} {c : Nat} (nd : X.Nodup)
    (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → pair G.a Y i j ≤ c) :
    Q G X Y + c * X.length ≤ T G X Y + c * X.length * X.length ∧
    (Q G X Y + c * X.length = T G X Y + c * X.length * X.length →
     ∀ i ∈ X, ∀ j ∈ X, i ≠ j → pair G.a Y i j = c) := by
  have row (i : V) (hi : i ∈ X) :
      S X (pair G.a Y i) + c ≤ degree G.a Y i + c * X.length ∧
      (S X (pair G.a Y i) + c = degree G.a Y i + c * X.length →
       ∀ j ∈ X, i ≠ j → pair G.a Y i j = c) := by
    have cmp : ∀ j ∈ X, pair G.a Y i j + c * one i j ≤ degree G.a Y i * one i j + c := by
      intro j hj
      by_cases he : j = i
      · subst j; simp [one,pair_diag]
      · simpa [one, he] using h i hi j hj (Ne.symm he)
    have hm := mono cmp
    simp only [add, times, const, lone nd hi, Nat.mul_one] at hm
    refine ⟨hm, ?_⟩
    intro eq j hj ne
    have hs := tight cmp (by simp only [add, times, const, lone nd hi, Nat.mul_one]; exact eq) j hj
    simpa [one, Ne.symm ne] using hs
  have cmp : ∀ i ∈ X, S X (pair G.a Y i) + c ≤ degree G.a Y i + c * X.length :=
    fun i hi => (row i hi).1
  have hm := mono cmp
  simp only [add, const, squares] at hm
  refine ⟨hm, ?_⟩
  intro eq i hi
  exact (row i hi).2 (tight cmp (by simp only [add, const, squares]; exact eq) i hi)

theorem measure {X Y : List V} {u v : Nat}
    (h : ∀ y ∈ Y, u * degree G.a X y ≤
     degree G.a X y * degree G.a X y + v) :
    u * T G X Y ≤ Q G X Y + v * Y.length := by
  have hm := mono h
  rw [times,add,const,← sum_degree G X Y] at hm
  exact hm

def X (l : List V) (x : V) := l.filter (fun i => G.a x i == 1)
def Y (l : List V) (x : V) := l.filter (fun i => G.b x i == 1)

theorem memX {l : List V} {x i : V} (h : i ∈ X G l x) :
    i ∈ l ∧ G.a x i = 1 ∧ i ≠ x := by
  simp [X] at h
  refine ⟨h.1,h.2,?_⟩
  intro he
  have hs := G.split x i
  simp [one,he] at hs
  subst i
  omega

theorem memY {l : List V} {x i : V} (h : i ∈ Y G l x) :
    i ∈ l ∧ G.b x i = 1 ∧ i ≠ x := by
  simp [Y] at h
  refine ⟨h.1,h.2,?_⟩
  intro he
  have hs := G.split x i
  have ho : one x i = 1 := by simp [one,he]
  omega

theorem outside {l : List V} {x i : V} (h : i ∈ X G l x) :
    i ∉ Y G l x := by
  intro h'
  have h1 := (memX G h).2.1
  have h2 := (memY G h').2.1
  have hs := G.split x i
  omega

theorem partition {l : List V} (nd : l.Nodup) {x : V} (hx : x ∈ l) (f : V → Nat) :
    S l f = f x + S (X G l x) f + S (Y G l x) f := by
  have h : S l f = S l (fun z =>
      f x * one x z + (if G.a x z == 1 then f z else 0) +
        (if G.b x z == 1 then f z else 0)) := by
    apply congr
    intro z _
    have hs := G.split x z
    by_cases he : z = x
    · subst z; simp [one] at hs; simp [one,hs]
    · simp [one,he] at hs
      rcases (show (G.a x z = 0 ∧ G.b x z = 1) ∨ (G.a x z = 1 ∧ G.b x z = 0) by omega)
        with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [one, he, ha, hb]
  unfold X Y
  rw [selected,selected,h,add,add,times,lone nd hx,Nat.mul_one]

theorem sizes {l : List V} (nd : l.Nodup) {x : V} (hx : x ∈ l) :
    l.length = 1 + (X G l x).length + (Y G l x).length := by
  simpa only [const,Nat.one_mul] using partition G nd hx (fun _ => 1)

theorem redAt {l : List V} {x : V} (i : V) :
    pair G.a l x i = degree G.a (X G l x) i := by
  unfold degree X
  rw [selected]
  apply congr; intro z _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G x z) with h|h <;> simp [h]

theorem blueAt {l : List V} {x : V} (i : V) :
    pair G.b l x i = degree G.b (Y G l x) i := by
  unfold degree Y
  rw [selected]
  apply congr; intro z _
  have hs := G.split x z
  have hb : G.b x z ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h|h <;> simp [h]

theorem redDegree (l : List V) (x : V) :
    degree G.a l x = (X G l x).length := by
  have h : S (X G l x) (fun _ => 1) = degree G.a l x := by
    unfold X; rw [selected]; apply congr
    intro z _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G x z) with h|h <;> simp [h]
  rw [const,Nat.one_mul] at h
  exact h.symm

theorem rowSum (l : List V) (x : V) :
    S l (one x) + (degree G.a l x + degree G.b l x) = l.length := by
  have h := congr (l:=l) (fun z _ => G.split x z)
  rw [add,add,const,Nat.one_mul] at h
  exact h

theorem noneHere {l : List V} {x : V} (h : x ∉ l) :
    S l (one x) = 0 := by
  have h0 : S l (one x) = S l (fun _ => 0) := by
    apply congr
    intro i hi
    have hne : i ≠ x := fun he => h (he ▸ hi)
    simp [one,hne]
  rw [h0,const,Nat.zero_mul]


theorem tangent (k r : Nat) : (k + k + 1) * r ≤ r*r + k*(k+1) := by
  by_cases h : r ≤ k
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm z r]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ r by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm z k]
    omega

theorem plane (X Y : List V) (k : Nat) :
    (k + k + 1) * T G X Y ≤ Q G X Y + k*(k+1)*Y.length :=
  measure G (fun _ _ => tangent k _)

omit [DecidableEq V] in
theorem zeroAt {l : List V} {f : V → Nat} (h : S l f = 0) :
    ∀ i ∈ l, f i = 0 := by
  have h0 : S l (fun _ => 0) = S l f := by rw [const, Nat.zero_mul, h]
  exact fun i hi => (tight (fun _ _ => Nat.zero_le _) h0 i hi).symm

end BiRamsey

#print axioms BiRamsey.nil
#print axioms BiRamsey.cons
#print axioms BiRamsey.add
#print axioms BiRamsey.times
#print axioms BiRamsey.const
#print axioms BiRamsey.mono
#print axioms BiRamsey.congr
#print axioms BiRamsey.tight
#print axioms BiRamsey.swap
#print axioms BiRamsey.selected
#print axioms BiRamsey.unique
#print axioms BiRamsey.lone
#print axioms BiRamsey.edgeval
#print axioms BiRamsey.sum_degree
#print axioms BiRamsey.pair_diag
#print axioms BiRamsey.squares
#print axioms BiRamsey.lower
#print axioms BiRamsey.upper
#print axioms BiRamsey.counts
#print axioms BiRamsey.measure
#print axioms BiRamsey.memX
#print axioms BiRamsey.memY
#print axioms BiRamsey.outside
#print axioms BiRamsey.partition
#print axioms BiRamsey.sizes
#print axioms BiRamsey.redAt
#print axioms BiRamsey.blueAt
#print axioms BiRamsey.redDegree
#print axioms BiRamsey.rowSum
#print axioms BiRamsey.noneHere
#print axioms BiRamsey.tangent
#print axioms BiRamsey.plane
#print axioms BiRamsey.zeroAt
