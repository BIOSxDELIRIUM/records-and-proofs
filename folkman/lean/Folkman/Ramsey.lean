module

public import Folkman.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic

/-!
# The Ramsey numbers R(2,5) ≤ 5, R(3,4) ≤ 9, R(3,3) ≤ 6 and every vertex is of one colour to a pentagon
-/

@[expose] public section

namespace Folkman

open Finset

variable {V : Type} [DecidableEq V]

/-- All pairs in `s` have the colour `x`. -/
def Mono (c : Sym2 V → Bool) (x : Bool) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → c s(u, v) = x

omit [DecidableEq V] in
theorem Mono.subset {c : Sym2 V → Bool} {x : Bool} {s t : Finset V} (h : Mono c x t) (hs : s ⊆ t) :
    Mono c x s := fun u hu v hv => h u (hs hu) v (hs hv)

theorem Mono.insert {c : Sym2 V → Bool} {x : Bool} {s : Finset V} {v : V} (h : Mono c x s)
    (hv : ∀ u ∈ s, c s(v, u) = x) : Mono c x (insert v s) := by
  intro u hu w hw hne
  rw [mem_insert] at hu hw
  rcases hu with rfl | hu <;> rcases hw with rfl | hw
  · exact absurd rfl hne
  · exact hv w hw
  · rw [Sym2.eq_swap]; exact hv u hu
  · exact h u hu w hw hne

/-- `R(r, s) ≤ N`. -/
def Ram (r s N : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (c : Sym2 V → Bool) (S : Finset V), N ≤ #S →
    (∃ t ⊆ S, #t = r ∧ Mono c true t) ∨ (∃ t ⊆ S, #t = s ∧ Mono c false t)

theorem Ram.symm {r s N : ℕ} (h : Ram r s N) : Ram s r N := by
  intro V _ c S hS
  have key : ∀ (x : Bool) (t : Finset V), Mono (fun e => !c e) x t → Mono c (!x) t := by
    intro x t ht u hu v hv hne
    have := ht u hu v hv hne
    simp only at this
    rw [← this, Bool.not_not]
  rcases h V (fun e => !c e) S hS with ⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩
  · exact Or.inr ⟨t, h1, h2, key _ t h3⟩
  · exact Or.inl ⟨t, h1, h2, key _ t h3⟩

theorem ram_two (s : ℕ) : Ram 2 s s := by
  intro V _ c S hS
  by_cases h : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ c s(u, v) = true
  · obtain ⟨u, hu, v, hv, hne, hc⟩ := h
    refine Or.inl ⟨{u, v}, by simp [insert_subset_iff, hu, hv], card_pair hne, ?_⟩
    have h1 : Mono c true {v} := by
      intro x hx y hy hxy
      rw [mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    exact h1.insert (by simpa using hc)
  · obtain ⟨t, h1, h2⟩ := exists_subset_card_eq hS
    refine Or.inr ⟨t, h1, h2, fun u hu v hv hne => ?_⟩
    by_contra h3
    exact h ⟨u, h1 hu, v, h1 hv, hne, by simpa using h3⟩

/-- If a vertex has enough neighbours of one colour, we are done. -/
theorem Ram.red {r s N : ℕ} (h : Ram r s N) {c : Sym2 V → Bool} {S : Finset V} {v : V} (hv : v ∈ S)
    (hN : N ≤ #{u ∈ S.erase v | c s(v, u) = true}) :
    (∃ t ⊆ S, #t = r + 1 ∧ Mono c true t) ∨ (∃ t ⊆ S, #t = s ∧ Mono c false t) := by
  have hsub : {u ∈ S.erase v | c s(v, u) = true} ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  rcases h V c _ hN with ⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩
  · refine Or.inl ⟨insert v t, insert_subset hv (h1.trans hsub), ?_, h3.insert ?_⟩
    · rw [card_insert_of_notMem, h2]
      intro hvt
      have := h1 hvt
      simp at this
    · intro u hu; exact (mem_filter.1 (h1 hu)).2
  · exact Or.inr ⟨t, h1.trans hsub, h2, h3⟩

theorem Ram.blue {r s N : ℕ} (h : Ram r s N) {c : Sym2 V → Bool} {S : Finset V} {v : V} (hv : v ∈ S)
    (hN : N ≤ #{u ∈ S.erase v | c s(v, u) = false}) :
    (∃ t ⊆ S, #t = r ∧ Mono c true t) ∨ (∃ t ⊆ S, #t = s + 1 ∧ Mono c false t) := by
  have hsub : {u ∈ S.erase v | c s(v, u) = false} ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  rcases h V c _ hN with ⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩
  · exact Or.inl ⟨t, h1.trans hsub, h2, h3⟩
  · refine Or.inr ⟨insert v t, insert_subset hv (h1.trans hsub), ?_, h3.insert ?_⟩
    · rw [card_insert_of_notMem, h2]
      intro hvt
      have := h1 hvt
      simp at this
    · intro u hu; exact (mem_filter.1 (h1 hu)).2

omit [DecidableEq V] in
theorem card_split (c : Sym2 V → Bool) (S : Finset V) (v : V) :
    #{u ∈ S | c s(v, u) = true} + #{u ∈ S | c s(v, u) = false} = #S := by
  have := card_filter_add_card_filter_not (s := S) (fun u => c s(v, u) = true)
  simpa using this

theorem ram_33 : Ram 3 3 6 := by
  intro V _ c S hS
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  have h1 := card_split c (S.erase v) v
  rw [card_erase_of_mem hv] at h1
  rcases Nat.lt_or_ge #{u ∈ S.erase v | c s(v, u) = true} 3 with h2 | h2
  · exact (ram_two 3).symm.blue hv (by omega)
  · exact (ram_two 3).red hv h2

theorem ram_34 : Ram 3 4 9 := by
  intro V _ c S hS
  by_contra hno
  obtain ⟨T, hT, hT9⟩ := exists_subset_card_eq hS
  have hno' : ¬ ((∃ t ⊆ T, #t = 3 ∧ Mono c true t) ∨ (∃ t ⊆ T, #t = 4 ∧ Mono c false t)) := by
    rintro (⟨t, h1, h2⟩ | ⟨t, h1, h2⟩)
    · exact hno (Or.inl ⟨t, h1.trans hT, h2⟩)
    · exact hno (Or.inr ⟨t, h1.trans hT, h2⟩)
  have hdeg : ∀ v ∈ T, #{u ∈ T.erase v | c s(v, u) = true} = 3 := by
    intro v hv
    have h1 := card_split c (T.erase v) v
    rw [card_erase_of_mem hv, hT9] at h1
    have h2 : #{u ∈ T.erase v | c s(v, u) = true} < 4 := by
      by_contra h; exact hno' ((ram_two 4).red hv (by omega))
    have h3 : #{u ∈ T.erase v | c s(v, u) = false} < 6 := by
      by_contra h; exact hno' (ram_33.blue hv (by omega))
    omega
  let G : SimpleGraph T :=
    { Adj := fun x y => x ≠ y ∧ c s(x.1, y.1) = true
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  classical
  have hd : ∀ v : T, G.degree v = 3 := by
    intro v
    rw [← hdeg v.1 v.2, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun x _ => x.1) ?_ (fun x _ y _ h => Subtype.ext h) ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      simp only [mem_filter, mem_erase]
      exact ⟨⟨fun h => hx.1 (Subtype.ext h.symm), x.2⟩, hx.2⟩
    · intro y hy
      simp only [mem_filter, mem_erase] at hy
      refine ⟨⟨y, hy.1.2⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => hy.1.1 (congrArg Subtype.val h).symm, hy.2⟩
  have h1 := G.sum_degrees_eq_twice_card_edges
  simp only [hd, sum_const, card_univ, Fintype.card_coe, hT9, smul_eq_mul] at h1
  omega

/-- A colouring of the graph without a red `K_a` and without a blue `K_b`. -/
def GoodC (G : SimpleGraph V) (a b : ℕ) (c : Sym2 V → Bool) : Prop :=
  (∀ s, G.IsNClique a s → ¬ Mono c true s) ∧ ∀ s, G.IsNClique b s → ¬ Mono c false s

omit [DecidableEq V] in
theorem arrows_of_not_good {G : SimpleGraph V} {a b : ℕ} (h : ∀ c, ¬ GoodC G a b c) :
    Arrows G a b := by
  intro c
  by_contra hc
  rw [not_or] at hc
  exact h c ⟨fun s hs hm => hc.1 ⟨s, hs, hm⟩, fun s hs hm => hc.2 ⟨s, hs, hm⟩⟩

theorem pentagon_split : ∀ f : Fin 5 → Bool, (∃ i, f i = true) → (∃ i, f i = false) →
    ∃ x y z, (SimpleGraph.cycleGraph 5).Adj x y ∧ f x = f y ∧ f z ≠ f x := by
  decide +kernel

/-- Lemma 1: every vertex of `K_m` sends one colour to all vertices of some pentagon. -/
theorem exists_label {a b m k N₁ N₂ : ℕ} (h₁ : Ram a (b + 1) N₁) (h₂ : Ram (a + 1) b N₂)
    (hN : N₁ + N₂ = m + 3 * k) {c : Sym2 (Fin m ⊕ Fin k × Fin 5) → Bool}
    (hc : GoodC (pentagonJoin m k) (a + 1) (b + 1) c) (v : Fin m) :
    ∃ q : Fin k × Bool, ∀ j, c s(.inl v, .inr (q.1, j)) = q.2 := by
  by_contra hno
  push Not at hno
  have h3 : ∀ p : Fin k, ∃ x y z : Fin 5, (SimpleGraph.cycleGraph 5).Adj x y ∧
      c s(.inl v, .inr (p, x)) = c s(.inl v, .inr (p, y)) ∧
      c s(.inl v, .inr (p, z)) ≠ c s(.inl v, .inr (p, x)) := by
    intro p
    refine pentagon_split (fun j => c s(.inl v, .inr (p, j))) ?_ ?_
    · obtain ⟨j, hj⟩ := hno (p, false); exact ⟨j, by simpa using hj⟩
    · obtain ⟨j, hj⟩ := hno (p, true); exact ⟨j, by simpa using hj⟩
  choose x y z hxy hc1 hc2 using h3
  have hxz : ∀ p, z p ≠ x p := fun p h => hc2 p (by rw [h])
  have hyz : ∀ p, z p ≠ y p := fun p h => hc2 p (by rw [h, hc1])
  have hne : ∀ p, x p ≠ y p := fun p => (hxy p).ne
  let D : Finset (Fin k × Fin 5) := {q | q.2 = x q.1 ∨ q.2 = y q.1 ∨ q.2 = z q.1}
  have hD : #D = 3 * k := by
    have h4 : ∀ p : Fin k, #{j : Fin 5 | j = x p ∨ j = y p ∨ j = z p} = 3 := by
      intro p
      have : ({j : Fin 5 | j = x p ∨ j = y p ∨ j = z p} : Finset (Fin 5)) = {x p, y p, z p} := by
        ext j; simp
      rw [this, card_insert_of_notMem, card_pair (hyz p).symm]
      simp [hne p, (hxz p).symm]
    rw [card_filter, Fintype.sum_prod_type]
    simp only [← card_filter, h4, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  let Q : Finset (Fin m ⊕ Fin k × Fin 5) := (univ.erase v).disjSum D
  have hm : 0 < m := v.pos
  have hQ : #Q = m - 1 + 3 * k := by
    rw [card_disjSum, hD, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hv : ∀ u ∈ Q, (pentagonJoin m k).Adj (.inl v) u := by
    rintro (u | u) hu
    · have : u ≠ v := by simpa [Q] using hu
      exact this.symm
    · trivial
  -- vertices of one colour in `Q` are adjacent to each other
  have hcl : ∀ col : Bool, (pentagonJoin m k).IsClique ({u ∈ Q | c s(.inl v, u) = col} : Finset _) := by
    rintro col (u | ⟨p, i⟩) hu (w | ⟨q, j⟩) hw huw
    · exact fun h => huw (by rw [h])
    · trivial
    · trivial
    · by_cases hpq : p = q
      · subst hpq
        right
        simp only [coe_filter, Set.mem_ofPred_eq, Q, inr_mem_disjSum, D, mem_filter, mem_univ,
          true_and] at hu hw
        have hij : i ≠ j := fun h => huw (by rw [h])
        obtain ⟨hu1, hu2⟩ := hu
        obtain ⟨hw1, hw2⟩ := hw
        have key := hc2 p
        have key' := hc1 p
        rcases hu1 with rfl | rfl | rfl <;> rcases hw1 with rfl | rfl | rfl
        · exact absurd rfl hij
        · exact hxy p
        · exact absurd (hw2.trans hu2.symm) key
        · exact (hxy p).symm
        · exact absurd rfl hij
        · exact absurd (hw2.trans (hu2.symm.trans key'.symm)) key
        · exact absurd (hu2.trans hw2.symm) key
        · exact absurd (hu2.trans (hw2.symm.trans key'.symm)) key
        · exact absurd rfl hij
      · exact Or.inl hpq
  have hins : ∀ (col : Bool) (n : ℕ) (t : Finset _), t ⊆ {u ∈ Q | c s(.inl v, u) = col} → #t = n →
      Mono c col t → (pentagonJoin m k).IsNClique (n + 1) (insert (.inl v) t) ∧
        Mono c col (insert (.inl v) t) := by
    intro col n t h4 h5 h6
    refine ⟨SimpleGraph.IsNClique.insert ⟨(hcl col).subset (by exact_mod_cast h4), h5⟩ ?_, h6.insert ?_⟩
    · intro u hu; exact hv u (mem_filter.1 (h4 hu)).1
    · intro u hu; exact (mem_filter.1 (h4 hu)).2
  have hsp := card_split c Q (.inl v)
  rcases Nat.lt_or_ge #{u ∈ Q | c s(.inl v, u) = true} N₁ with h4 | h4
  · rcases h₂ _ c _ (show N₂ ≤ #{u ∈ Q | c s(.inl v, u) = false} by omega) with
      ⟨t, h5, h6, h7⟩ | ⟨t, h5, h6, h7⟩
    · exact hc.1 t ⟨(hcl false).subset (by exact_mod_cast h5), h6⟩ h7
    · exact hc.2 _ (hins false b t h5 h6 h7).1 (hins false b t h5 h6 h7).2
  · rcases h₁ _ c _ h4 with ⟨t, h5, h6, h7⟩ | ⟨t, h5, h6, h7⟩
    · exact hc.1 _ (hins true a t h5 h6 h7).1 (hins true a t h5 h6 h7).2
    · exact hc.2 t ⟨(hcl true).subset (by exact_mod_cast h5), h6⟩ h7

end Folkman
