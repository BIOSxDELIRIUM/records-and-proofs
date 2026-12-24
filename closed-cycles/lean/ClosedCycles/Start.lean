module

public import ClosedCycles.Check

/-! # What is known at the start of the search -/

@[expose] public section

namespace ClosedCycles

variable {G : Type*} [AddCommGroup G] {x : Fin 14 → G}


/-- The two indices of an edge. -/
def edge (i : Fin 14) : Nat := 2 ^ i.val ^^^ 2 ^ (i + 1).val

/-- The vectors whose sums are not 0 because the labels are distinct and not 0. -/
def distinct : List Nat :=
  (List.finRange 14).flatMap fun i => 2 ^ i.val :: (List.finRange 14).flatMap fun k =>
    if i = k then [] else [2 ^ i.val ^^^ 2 ^ k.val, edge i ^^^ edge k]

/-- The set of the members of a list. -/
def setOf : List Nat → Nat
  | [] => 0
  | v :: l => 2 ^ v ||| setOf l

theorem setOf_spec {l : List Nat} {v : Nat} (h : (setOf l).testBit v = true) : v ∈ l := by
  induction l with
  | nil => simp [setOf] at h
  | cons u l ih =>
    rw [setOf, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem start_eq : start = setOf (distinct ++ distinct.map (· ^^^ 16383)) := by decide +kernel

theorem eq_of_add (h : Closed x) {a b : G} (hab : a + b = 0) : a = b :=
  add_right_cancel (hab.trans (h.two b).symm)

theorem edge_inj (h : Closed x) : Function.Injective fun i => x i + x (i + 1) := by
  have h1 : ∀ i, ∃ q, x q = x i + x (i + 1) := fun i => by
    have : x i + x (i + 1) ∈ Set.range x := h.range ▸ ⟨i, rfl⟩
    exact this
  choose p hp using h1
  have h2 : Function.Surjective p := by
    intro q
    have : x q ∈ Set.range fun i => x i + x (i + 1) := h.range ▸ ⟨q, rfl⟩
    obtain ⟨i, hi⟩ := this
    exact ⟨i, h.inj ((hp i).trans hi)⟩
  intro i j hij
  have h3 := Finite.injective_iff_surjective.2 h2
  exact h3 (h.inj ((hp i).trans (hij.trans (hp j).symm)))

theorem ne_zero (h : Closed x) (i : Fin 14) : x i ≠ 0 := by
  intro h0
  have : x i ∈ Set.range fun i => x i + x (i + 1) := h.range ▸ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := this
  have h1 := h.inj (eq_of_add h (hj.trans h0))
  have h2 : ∀ j : Fin 14, j ≠ j + 1 := by decide
  exact h2 j h1

theorem sum_eq_of_range {ι M : Type*} [Fintype ι] [AddCommMonoid M] {f g : ι → M}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : Set.range f = Set.range g) :
    ∑ i, f i = ∑ i, g i := by
  classical
  have e : Finset.univ.image f = Finset.univ.image g := by
    apply Finset.coe_injective
    simpa using h
  have e1 : ∑ y ∈ Finset.univ.image f, y = ∑ i, f i := Finset.sum_image fun i _ j _ hij => hf hij
  have e2 : ∑ y ∈ Finset.univ.image g, y = ∑ i, g i := Finset.sum_image fun i _ j _ hij => hg hij
  rw [← e1, ← e2, e]

theorem sum_zero (h : Closed x) : ev x 16383 = 0 := by
  have e : ev x 16383 = ∑ i, x i := by
    unfold ev
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (16383 : Nat).testBit i = true := by revert i; decide
    rw [this]; rfl
  have h1 : ∑ i, (x i + x (i + 1)) = ∑ i, x i := sum_eq_of_range (edge_inj h) h.inj h.range
  have h2 : ∑ i, x (i + 1) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight (1 : Fin 14)) x
  rw [Finset.sum_add_distrib, h2, h.two] at h1
  rw [e, ← h1]

theorem Closed.start_ok (h : Closed x) : Inv x start := by
  have hd : ∀ v ∈ distinct, ev x v ≠ 0 := by
    intro v hv
    simp only [distinct, List.mem_flatMap, List.mem_cons, List.mem_finRange, true_and] at hv
    obtain ⟨i, rfl | ⟨k, hk⟩⟩ := hv
    · rw [ev_two_pow]; exact ne_zero h i
    · by_cases hik : i = k
      · simp [hik] at hk
      · rw [ite_eq_right hik] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · rw [ev_xor h, ev_two_pow, ev_two_pow]
          exact fun h0 => hik (h.inj (eq_of_add h h0))
        · unfold edge
          rw [ev_xor h, ev_xor h, ev_xor h, ev_two_pow, ev_two_pow, ev_two_pow, ev_two_pow]
          exact fun h0 => hik (edge_inj h (eq_of_add h h0))
  intro v hv
  rw [start_eq] at hv
  rcases List.mem_append.1 (setOf_spec hv) with h1 | h1
  · exact hd v h1
  · obtain ⟨u, h2, rfl⟩ := List.mem_map.1 h1
    rw [ev_xor h, sum_zero h, add_zero]
    exact hd u h2

end ClosedCycles
