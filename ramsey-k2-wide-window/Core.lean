import Reduction
/- Finite sums on disjoint sublists. -/
namespace BiRamsey.Adaptive
variable {V W : Type}

theorem zlower {l : List V} {f g : V → Int} (h : ∀ i ∈ l, f i ≤ g i) :
    Z l f ≤ Z l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons z l ih =>
    rw [zcons,zcons]
    exact Int.add_le_add (h z (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem ztight {l : List V} {f g : V → Int} (h : ∀ i ∈ l, f i ≤ g i)
    (eq : Z l f = Z l g) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz := h z (by simp)
    have ht : ∀ i ∈ l, f i ≤ g i := fun i hi => h i (by simp [hi])
    have hm := zlower ht
    rw [zcons,zcons] at eq
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h'
    · omega
    · exact ih ht (by omega) i h'

theorem zperm {l l' : List V} (hp : l.Perm l') (f : V → Int) :
    Z l f = Z l' f := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [zcons,ih]
  | swap => simp only [zcons];omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem zapp (l r : List V) (f : V → Int) :
    Z (l++r) f = Z l f + Z r f := by simp [Z,List.sum_append]

theorem zmap (l : List V) (m : V → W) (f : W → Int) :
    Z (l.map m) f = Z l (fun i => f (m i)) := by simp [Z,Function.comp_def]

theorem zflat (l : List V) (m : V → List W) (f : W → Int) :
    Z (l.flatMap m) f = Z l (fun i => Z (m i) f) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons,zapp,zcons,ih]

theorem zzeros {l : List V} {f : V → Int} (h : ∀ i ∈ l, f i = 0) :
    Z l f = 0 := by rw [zcongr h, zconst, Int.zero_mul]

theorem zfilter (l : List V) (p : V → Bool) (f : V → Int) :
    Z (l.filter p) f = Z l (fun i => if p i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons z l ih => cases h : p z <;> simp [h,ih]

theorem zright (l : List V) (f : V → Int) (k : Int) :
    Z l (fun i => f i * k) = Z l f * k := by
  rw [zcongr (l:=l) (fun i _ => Int.mul_comm (f i) k),zscale,Int.mul_comm]

theorem napp (l r : List V) (f : V → Nat) :
    S (l++r) f = S l f + S r f := by simp [S,List.sum_append]

theorem nperm {l l' : List V} (hp : l.Perm l') (f : V → Nat) :
    S l f = S l' f := (hp.map f).sum_nat

variable [DecidableEq V]
def other (l u : List V) := l.filter (fun x => !(u.contains x))

theorem memOther {l u : List V} {x : V} :
    x ∈ other l u ↔ x ∈ l ∧ x ∉ u := by simp [other]

theorem separate {l u : List V} (nd : l.Nodup) (nu : u.Nodup) (sub : u ⊆ l) :
    l.Perm (u ++ other l u) := by
  have nn : (u ++ other l u).Nodup := by
    refine List.nodup_append.mpr ⟨nu,unique _ _ nd,?_⟩
    intro a ha b hb he
    subst b
    exact (memOther.mp hb).2 ha
  apply (List.perm_ext_iff_of_nodup nd nn).mpr
  intro x
  rw [List.mem_append,memOther]
  constructor
  · intro h; by_cases hx : x ∈ u
    · exact Or.inl hx
    · exact Or.inr ⟨h,hx⟩
  · rintro (h|h)
    · exact sub h
    · exact h.1

theorem zrestrict {l u : List V} (nd : l.Nodup) (nu : u.Nodup) (sub : u ⊆ l)
    {f : V → Int} (zero : ∀ i ∈ l, i ∉ u → f i = 0) : Z l f = Z u f := by
  have h : Z (other l u) f = 0 := by
    apply zzeros; intro i hi
    obtain ⟨h1,h2⟩ := memOther.mp hi
    exact zero i h1 h2
  rw [zperm (separate nd nu sub),zapp,h,Int.add_zero]

theorem incidence (G : Colour V) {L U : List V} (nd : L.Nodup)
    (nu : U.Nodup) (sub : U ⊆ L) {r d : Nat}
    (hp : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pair G.a L i j ≤ r)
    (hd : ∀ i ∈ U, degree G.a L i = d) (k t : Nat) :
    (k+k)*T G U U + (t+t)*(d*U.length-T G U U) + r*U.length ≤
       r*U.length*U.length + k*(k+1)*U.length + t*(t+1)*(L.length-U.length) := by
  let W := other L U
  have eq := separate nd nu sub
  have sz : L.length = U.length + W.length := by
    simpa only [List.length_append] using eq.length_eq
  have ht : T G U U + T G U W = d*U.length := by
    have direct (i : V) (hi : i ∈ U) : degree G.a U i + degree G.a W i = d := by
      unfold degree; rw [←napp,←nperm eq];exact hd i hi
    unfold T; rw [←const U d,← add]
    exact congr direct
  have hq : Q G U L = Q G U U + Q G U W := by
    unfold Q; rw [nperm eq,napp]
  have hs : T G U L = d*U.length := by
    unfold T; rw [congr hd,const]
  have m1 := plane G U U k
  have m2 := plane G U W t
  have hc := (counts G nu (fun i hi j hj ne => hp i (sub hi) j (sub hj) ne)).1
  rw [Nat.add_mul _ 1] at m1 m2
  rw [hs,hq] at hc
  rw [show L.length-U.length=W.length by omega,
    show d*U.length-T G U U=T G U W by omega]
  omega


theorem feasibleInside (G : Colour V) {L U : List V} (nd : L.Nodup)
    (nu : U.Nodup) (sub : U ⊆ L) {r d l : Nat}
    (hp : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pair G.a L i j ≤ r)
    (hd : ∀ i ∈ U, degree G.a L i = d)
    (bound : ∀ i ∈ U, degree G.a U i ≤ l) (z : Nat) :
    feasible L.length d r U.length l z := by
  have hl := incidence G nd nu sub hp hd 0 z
  have ht : T G U U ≤ l*U.length := upper bound
  have sz := nu.length_le_of_subset sub
  have hd' : d*U.length ≤ d*U.length-T G U U + l*U.length := by omega
  have ha := Nat.mul_le_mul_left (z+z) hd'
  rw [Nat.mul_add (z+z)] at ha
  have hs := congrArg (fun m => z*(z+1)*m)
      (show L.length-U.length+U.length=L.length by omega)
  change z*(z+1)*(L.length-U.length+U.length)=z*(z+1)*L.length at hs
  rw [Nat.mul_add] at hs
  unfold feasible
  omega

end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.zlower
#print axioms BiRamsey.Adaptive.ztight
#print axioms BiRamsey.Adaptive.zperm
#print axioms BiRamsey.Adaptive.zapp
#print axioms BiRamsey.Adaptive.zmap
#print axioms BiRamsey.Adaptive.zflat
#print axioms BiRamsey.Adaptive.zzeros
#print axioms BiRamsey.Adaptive.zfilter
#print axioms BiRamsey.Adaptive.zright
#print axioms BiRamsey.Adaptive.napp
#print axioms BiRamsey.Adaptive.nperm
#print axioms BiRamsey.Adaptive.memOther
#print axioms BiRamsey.Adaptive.separate
#print axioms BiRamsey.Adaptive.zrestrict
#print axioms BiRamsey.Adaptive.incidence
#print axioms BiRamsey.Adaptive.feasibleInside
