import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat

/-!
# The Ramsey numbers `R(C₄, K_{3,n})`: definitions

`Arrows N n` says: every graph on `N` labelled vertices (a symmetric irreflexive relation `adj`)
contains a `C₄`, or its complement contains a `K_{3,n}`.
`ramseyC4K3 n` is the least `N` with this property.

The property is monotone in `N` (`Arrows.mono`), so that `ramseyC4K3 n` is the usual Ramsey number:
it holds for all `N ≥ ramseyC4K3 n` and for no `N < ramseyC4K3 n`.
-/

/-- Every graph on `N` vertices contains a 4-cycle `a b c d`, or three vertices `a, b, c` and a set
`S` of `n` further vertices, none of which is adjacent to `a`, `b` or `c`
(a `K_{3,n}` in the complement). -/
def Arrows (N n : ℕ) : Prop :=
  ∀ adj : Fin N → Fin N → Prop, (∀ x y, adj x y → adj y x) → (∀ x, ¬ adj x x) →
    (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b ∧ adj b c ∧ adj c d ∧ adj d a) ∨
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin N), S.card = n ∧
      ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ adj a x ∧ ¬ adj b x ∧ ¬ adj c x)

/-- The Ramsey number `R(C₄, K_{3,n})`: the least `N` such that every graph on `N` vertices
contains a `C₄` or has a `K_{3,n}` in its complement. -/
noncomputable def ramseyC4K3 (n : ℕ) : ℕ := sInf {N | Arrows N n}

/-- If `Arrows N n`, then every graph on any finite vertex set with at least `N` elements has a
`C₄`, or a `K_{3,n}` in the complement. -/
theorem Arrows.transfer {N n : ℕ} (h : Arrows N n) {V : Type*} [Fintype V]
    (hV : N ≤ Fintype.card V) (adj : V → V → Prop)
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x) :
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b ∧ adj b c ∧ adj c d ∧ adj d a) ∨
    (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset V, S.card = n ∧
      ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ adj a x ∧ ¬ adj b x ∧ ¬ adj c x) := by
  obtain ⟨f⟩ : Nonempty (Fin N ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  rcases h (fun x y => adj (f x) (f y)) (fun x y => hsymm _ _) (fun x => hirr _) with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩ |
    ⟨a, b, c, hab, hac, hbc, S, hS, hS'⟩
  · exact Or.inl ⟨f a, f b, f c, f d, f.injective.ne hab, f.injective.ne hac, f.injective.ne had,
      f.injective.ne hbc, f.injective.ne hbd, f.injective.ne hcd, h1, h2, h3, h4⟩
  · refine Or.inr ⟨f a, f b, f c, f.injective.ne hab, f.injective.ne hac, f.injective.ne hbc,
      S.map f, by rw [Finset.card_map, hS], ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS' x hx
    exact ⟨f.injective.ne h1, f.injective.ne h2, f.injective.ne h3, h4, h5, h6⟩

/-- Monotonicity in the number of vertices. -/
theorem Arrows.mono {N N' n : ℕ} (h : Arrows N n) (hN : N ≤ N') : Arrows N' n :=
  fun adj hs hi => h.transfer (V := Fin N') (by simpa using hN) adj hs hi

/-- To pin down `ramseyC4K3 n = N + 1` it is enough that the property holds at `N + 1` and fails
at `N`. -/
theorem ramseyC4K3_eq {N n : ℕ} (h1 : Arrows (N + 1) n) (h0 : ¬ Arrows N n) :
    ramseyC4K3 n = N + 1 := by
  apply le_antisymm
  · exact Nat.sInf_le h1
  · by_contra hlt
    have hmem : Arrows (ramseyC4K3 n) n := Nat.sInf_mem (s := {N | Arrows N n}) ⟨_, h1⟩
    exact h0 (hmem.mono (by omega))
