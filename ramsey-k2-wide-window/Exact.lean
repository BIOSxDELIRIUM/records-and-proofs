import Paint
import Lower29

/- Ordinary two-colour Ramsey numbers of K₂,₆ and K₂,₁₁.
   Only edges between the parts of the copy are prescribed. -/
namespace BiRamsey

theorem pair_take {V : Type} (a : V → V → Nat) (L : List V) (i j : V) (n : Nat) :
    pair a (L.take n) i j ≤ pair a L i j := by
  have he : pair a L i j = pair a (L.take n) i j + pair a (L.drop n) i j := by
    unfold pair S
    conv => lhs; rw [← List.take_append_drop n L,List.map_append,List.sum_append]
  omega

theorem Caps.restrict {V : Type} [DecidableEq V] {G : Colour V} {L : List V} {r b : Nat}
    (h : Caps G L r b) (n : Nat) : Caps G (L.take n) r b := by
  refine ⟨h.nd.take, ?_, ?_⟩
  · intro i hi j hj ne
    exact Nat.le_trans (pair_take _ _ _ _ _)
      (h.red i (List.mem_of_mem_take hi) j (List.mem_of_mem_take hj) ne)
  · intro i hi j hj ne
    exact Nat.le_trans (pair_take _ _ _ _ _)
      (h.blue i (List.mem_of_mem_take hi) j (List.mem_of_mem_take hj) ne)

theorem upper30 :
    ∀ (V : Type) [DecidableEq V] (G : Colour V) (L : List V),
      L.Nodup → L.length = 30 → HasK2 G.a L 6 ∨ HasK2 G.b L 11 := by
  exact squarePlusOne 5 10 7 (by decide) (by decide) (by decide)

theorem atMost29 {V : Type} [DecidableEq V] (G : Colour V) (L : List V)
    (nd : L.Nodup) (h : ¬ HasK2 G.a L 6 ∧ ¬ HasK2 G.b L 11) :
    L.length < 30 := by
  have g := (caps_iff G L nd 5 10).mpr h
  have t := g.restrict 30
  have ht := (caps_iff _ _ t.nd 5 10).mp t
  apply Nat.lt_of_not_ge
  intro hn
  have q := upper30 V G (L.take 30) t.nd (by rw [List.length_take];omega)
  exact q.elim ht.1 ht.2

/-- Exactly the sizes strictly less than 30 admit such a colouring. -/
theorem ordinary_26_211 (n : Nat) :
    (∃ (G : Colour Nat) (L : List Nat), L.Nodup ∧ L.length = n ∧
      ¬ HasK2 G.a L 6 ∧ ¬ HasK2 G.b L 11) ↔ n < 30 := by
  constructor
  · rintro ⟨G,L,nd,size,avoid⟩
    have h := atMost29 G L nd avoid
    omega
  · intro small
    obtain ⟨G,L,nd,size,avoid⟩ := lower29
    have g := (caps_iff G L nd 5 10).mpr avoid
    have t := g.restrict n
    exact ⟨G,L.take n,t.nd,by rw [List.length_take];omega,(caps_iff _ _ t.nd 5 10).mp t⟩

namespace Ordinary
variable {n : Nat}

theorem lift_distinct {w : List (Fin n)} (nd : w.Nodup) :
    (w.map Fin.val).Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih b⟩
    intro hx
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hx
    have h : y = x := Fin.ext e
    exact a (h ▸ hy)


def paintOf (G : Colour Nat) (i j : Fin n) : Bool := decide (G.a i.val j.val = 1)

theorem transfer (G : Colour Nat) {m t : Nat} {f : Nat → Nat → Nat} {color : Bool} (small : n ≤ m)
    (lift : ∀ i j : Fin n, j ≠ i → (paintOf G) i j = color → f i.val j.val = 1)
    (bad : Copy (n := n) (paintOf G) color t) :
    HasK2 f (List.range m) t := by
  have in_range (i : Fin n) : i.val ∈ List.range m :=
    List.mem_range.mpr (by omega)
  have inj {i j : Fin n} (h : i ≠ j) : i.val ≠ j.val := fun e => h (Fin.ext e)
  obtain ⟨i,j,ne,w,nd,size,ok⟩ := bad
  refine ⟨i.val,in_range i,j.val,in_range j,inj ne,w.map Fin.val,lift_distinct nd,?_,?_⟩
  · rw [List.length_map,size]
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨zi,zj,a,b⟩ := ok z hz
    exact ⟨in_range z,inj zi,inj zj,lift i z zi a,lift j z zj b⟩


theorem lower {m r b : Nat} (G : Colour Nat) (ok : Caps G (List.range m) r b)
    (small : n ≤ m) : ¬ Forced n (r+1) (b+1) := by
  intro forced
  have sym : ∀ i j : Fin n, paintOf G i j = paintOf G j i := by
    intro i j
    unfold paintOf
    rw [G.sym]
  have avoid := (caps_iff G _ List.nodup_range r b).mp ok
  rcases forced (paintOf G) sym with bad|bad
  · apply avoid.1
    refine transfer G small ?_ bad
    intro i j _ h
    simpa [paintOf] using h
  · apply avoid.2
    refine transfer G small ?_ bad
    intro i j ne h
    have e : j.val ≠ i.val := fun eq => ne (Fin.ext eq)
    have t := G.split i.val j.val
    simp [one,e] at t
    simp [paintOf] at h
    omega

theorem lowerFirst (small : n < 30) : ¬ Forced n 6 11 :=
  lower (m := 29) (r := 5) (b := 10) Zarco29.graph Zarco29.certified (by omega)


/-- The first instance of the product theorem is sharp. -/
theorem exact30 (n : Nat) : Forced n 6 11 ↔ 30≤n := by
  constructor
  · intro h;exact Nat.le_of_not_lt (fun small => lowerFirst small h)
  exact fun h => upper upper30 h

end Ordinary
end BiRamsey

#print axioms BiRamsey.pair_take
#print axioms BiRamsey.Caps.restrict
#print axioms BiRamsey.upper30
#print axioms BiRamsey.atMost29
#print axioms BiRamsey.ordinary_26_211
#print axioms BiRamsey.Ordinary.lift_distinct
#print axioms BiRamsey.Ordinary.transfer
#print axioms BiRamsey.Ordinary.lower
#print axioms BiRamsey.Ordinary.lowerFirst
#print axioms BiRamsey.Ordinary.exact30
