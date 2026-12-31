import Core

namespace BiRamsey.Adaptive
variable {V : Type} [DecidableEq V]

theorem rejectSubset (G : Colour V) {L U : List V} (nd : L.Nodup) (nu : U.Nodup)
    (sub : U ⊆ L) {r d m l z : Nat}
    (hp : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pair G.a L i j ≤ r)
    (hd : ∀ i ∈ U, degree G.a L i = d)
    (bound : ∀ i ∈ U, degree G.a U i ≤ l)
    (no : ¬feasible L.length d r m l z) : U.length < m := by
  apply Nat.lt_of_not_ge; intro he
  have sl : U.take m ⊆ U := fun _ h => List.mem_of_mem_take h
  have hi : ∀ i ∈ U.take m, degree G.a (U.take m) i ≤ l := by
    intro i h
    have h0 := bound i (sl h)
    have h1 : degree G.a U i =
         degree G.a (U.take m) i + degree G.a (U.drop m) i := by
      unfold degree
      conv => lhs;rw [← List.take_append_drop m U,napp]
    omega
  have h := feasibleInside G nd nu.take (fun _ hw => sub (sl hw)) hp
    (fun _ hw => hd _ (sl hw)) hi z
  rw [List.length_take, Nat.min_eq_left he] at h
  exact no h

structure World (V : Type) [DecidableEq V] where
  u : Param
  G : Colour V
  L : List V
  size : L.length = order u
  g : Caps G L (capR u) (capB u)

abbrev sign (v : Int) := v = 1 ∨ v = -1

namespace World
variable (W : World V)

abbrev s (i : V) := k W.G W.L W.u i
abbrev p (i j : V) := P W.G W.L W.u i j
abbrev h (i j : V) := H W.G W.L W.u i j
def cls (e : Int) := W.L.filter fun i => W.s i == e
abbrev pos := W.cls 1
abbrev neg := W.cls (-1)

theorem nd : W.L.Nodup := W.g.nd
theorem clsND (e : Int) : (W.cls e).Nodup := unique _ _ W.nd

theorem memCls {i : V} {e : Int} : i ∈ W.cls e ↔ i ∈ W.L ∧ W.s i = e := by
  simp [cls]

theorem clsSub (e : Int) : W.cls e ⊆ W.L := fun _ hi => (W.memCls.mp hi).1

theorem srange {i : V} (hi : i ∈ W.L) : W.s i = 0 ∨ sign (W.s i) := by
  rcases krange W.G W.L W.u W.size W.g hi with q|q|q
  · exact Or.inr (Or.inr q)
  · exact Or.inl q
  · exact Or.inr (Or.inl q)

theorem ps (i j : V) : W.p i j = W.p j i := symP W.G W.L W.u i j
theorem hs (i j : V) : W.h i j = W.h j i := symH W.G W.L W.u i j
theorem hd (i : V) : W.h i i = 2 * W.s i := diagH W.G W.L W.u i
theorem hoff {i j : V} (ne : i ≠ j) : sign (W.h i j) := offH W.G W.L W.u ne
theorem pn {i j : V} (hi : i ∈ W.L) (hj : j ∈ W.L) : 0 ≤ W.p i j :=
  p_nonneg W.G W.L W.u W.size W.g hi hj
theorem pd (i : V) : W.p i i = 1 - W.s i * W.s i := by simp [p,P,s]
theorem ptotal {i : V} (hi : i ∈ W.L) : Z W.L (W.p i) = 2 :=
  p_sum W.G W.L W.u W.size W.nd hi
theorem htotal {i : V} (hi : i ∈ W.L) : Z W.L (W.h i) = -(gap W.u:Int) :=
  h_sum W.G W.L W.u W.size W.nd hi
theorem sq {i j : V} (hi : i ∈ W.L) (hj : j ∈ W.L) :
    mul W.L W.h W.h i j = energy W.u * I i j + extra W.u - 4 * W.p i j :=
  square W.G W.L W.u W.size W.nd hi hj
theorem comm {i j : V} (hi : i ∈ W.L) (hj : j ∈ W.L) :
    mul W.L W.p W.h i j = mul W.L W.h W.p i j :=
  commute W.G W.L W.u W.size W.nd hi hj

theorem equalSign {i j : V} {e : Int} (he : sign e)
    (hi : i ∈ W.L) (hj : j ∈ W.L) (si : W.s i = e) (sj : W.s j = e)
    (ne : i ≠ j) (zero : W.p i j = 0) : W.h i j = e := by
  rcases he with rfl|rfl
  · exact same_pos W.G W.L W.u W.nd W.size W.g.blue hi hj ne si sj zero
  · exact same_neg W.G W.L W.u W.g.red hi hj ne si sj zero

theorem negDeg {i : V} (hi : i ∈ W.neg) : degree W.G.a W.L i = centre W.u + 1 := by
  have hk := (W.memCls.mp hi).2
  unfold s k at hk;omega
theorem posDeg {i : V} (hi : i ∈ W.pos) : degree W.G.b W.L i = centre W.u + gap W.u + 1 := by
  obtain ⟨hil,hk⟩ := W.memCls.mp hi
  have h := rowSum W.G W.L i
  rw [lone W.nd hil,W.size,splitOrder] at h
  unfold s k at hk;omega

theorem negCompare {i j : V} (hi : i ∈ W.neg) (hj : j ∈ W.neg) :
    (W.G.a i j : Int) ≤ W.p i j := by
  have ⟨hil,si⟩ := W.memCls.mp hi
  have ⟨hjl,sj⟩ := W.memCls.mp hj
  have pn := W.pn hil hjl
  have he := W.G.split i j
  by_cases ne : i = j
  · subst j; simp [one] at he; omega
  by_cases h0 : W.p i j = 0
  · have hu := W.equalSign (Or.inr rfl) hil hjl si sj ne h0
    simp [h,H,base,I,one,Ne.symm ne] at hu
    omega
  omega

theorem posCompare {i j : V} (hi : i ∈ W.pos) (hj : j ∈ W.pos) :
    (W.G.b i j : Int) ≤ W.p i j := by
  have ⟨hil,si⟩ := W.memCls.mp hi
  have ⟨hjl,sj⟩ := W.memCls.mp hj
  have pn := W.pn hil hjl
  have he := W.G.split i j
  by_cases ne : i = j
  · subst j; simp [one] at he; omega
  by_cases h0 : W.p i j = 0
  · have hu := W.equalSign (Or.inl rfl) hil hjl si sj ne h0
    simp [h,H,base,I,one,Ne.symm ne] at hu
    omega
  omega

theorem rowBound {i : V} {U : List V} (nu : U.Nodup) (sub : U ⊆ W.L)
    (hi : i ∈ W.L) (f : V → Nat) (cmp : ∀ j ∈ U, (f j : Int) ≤ W.p i j) :
    S U f ≤ 2 ∧ (S U f = 2 → ∀ z ∈ W.L, z ∉ U → W.p i z = 0) := by
  let v := fun j => if j ∈ U then (f j : Int) else 0
  have hv : ∀ j ∈ W.L, v j ≤ W.p i j := by
    intro j hj
    unfold v
    split
    · apply cmp; assumption
    · exact W.pn hi hj
  have cut : Z W.L v = (S U f : Int) := by
    rw [zrestrict W.nd nu sub (show ∀ j ∈ W.L, j ∉ U → v j = 0 from
      fun j _ nj => by simp [v,nj]),←zcast]
    exact zcongr (fun j hj => by simp [v,hj])
  have hl := zlower hv
  have ht := W.ptotal hi
  refine ⟨by omega,?_⟩
  intro eq z hz n
  have he := ztight hv (by omega) z hz
  simpa [v,n] using he.symm

theorem negRow {i : V} (hi : i ∈ W.neg) :
    degree W.G.a W.neg i ≤ 2 ∧
    (degree W.G.a W.neg i = 2 → ∀ z ∈ W.L, z ∉ W.neg → W.p i z = 0) :=
  W.rowBound (W.clsND _) (W.clsSub _) (W.clsSub _ hi) (W.G.a i)
    (fun _ hj => W.negCompare hi hj)

theorem posRow {i : V} (hi : i ∈ W.pos) : degree W.G.b W.pos i ≤ 2 :=
  (W.rowBound (W.clsND _) (W.clsSub _) (W.clsSub _ hi) (W.G.b i)
    (fun _ hj => W.posCompare hi hj)).1

theorem posBound : W.pos.length ≤ W.u.f.pos := by
  have no := forbidPos W.u
  rw [← W.size] at no
  exact Nat.le_of_lt_succ (rejectSubset W.G.flip W.nd (W.clsND _) (W.clsSub _)
    (r:=capB W.u) W.g.blue (fun _ h => W.posDeg h) (fun _ h => W.posRow h) no)

theorem negBound : W.neg.length ≤ W.u.f.neg := by
  have no := forbidNeg W.u
  rw [← W.size] at no
  exact Nat.le_of_lt_succ (rejectSubset W.G W.nd (W.clsND _) (W.clsSub _)
    W.g.red (fun _ h => W.negDeg h) (fun _ h => (W.negRow h).1) no)

end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.rejectSubset
#print axioms BiRamsey.Adaptive.World.nd
#print axioms BiRamsey.Adaptive.World.clsND
#print axioms BiRamsey.Adaptive.World.memCls
#print axioms BiRamsey.Adaptive.World.clsSub
#print axioms BiRamsey.Adaptive.World.srange
#print axioms BiRamsey.Adaptive.World.ps
#print axioms BiRamsey.Adaptive.World.hs
#print axioms BiRamsey.Adaptive.World.hd
#print axioms BiRamsey.Adaptive.World.hoff
#print axioms BiRamsey.Adaptive.World.pn
#print axioms BiRamsey.Adaptive.World.pd
#print axioms BiRamsey.Adaptive.World.ptotal
#print axioms BiRamsey.Adaptive.World.htotal
#print axioms BiRamsey.Adaptive.World.sq
#print axioms BiRamsey.Adaptive.World.comm
#print axioms BiRamsey.Adaptive.World.equalSign
#print axioms BiRamsey.Adaptive.World.negDeg
#print axioms BiRamsey.Adaptive.World.posDeg
#print axioms BiRamsey.Adaptive.World.negCompare
#print axioms BiRamsey.Adaptive.World.posCompare
#print axioms BiRamsey.Adaptive.World.rowBound
#print axioms BiRamsey.Adaptive.World.negRow
#print axioms BiRamsey.Adaptive.World.posRow
#print axioms BiRamsey.Adaptive.World.posBound
#print axioms BiRamsey.Adaptive.World.negBound
