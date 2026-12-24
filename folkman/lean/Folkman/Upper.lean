module

public import Folkman.Lower

/-!
# From the refutations to the arrow property

The class sizes are a function `f` on the classes; `f (p, true)` vertices are red and `f (p, false)`
vertices are blue to pentagon `p`.
-/

@[expose] public section

namespace Folkman

open Finset

/-- There is a good colouring with the class sizes `f`. -/
def HasSizes (a b m k : ℕ) (f : Fin k × Bool → ℕ) : Prop :=
  ∃ c l, Labelled a b m k c l ∧ ∀ q, #{v | l v = q} = f q

/-- Exchanging the pentagons. -/
theorem HasSizes.perm {a b m k : ℕ} {f : Fin k × Bool → ℕ} (h : HasSizes a b m k f)
    (σ : Equiv.Perm (Fin k)) : HasSizes a b m k (fun q => f (σ q.1, q.2)) := by
  obtain ⟨c, l, hc, hf⟩ := h
  let ρ : Fin m ⊕ Fin k × Fin 5 → Fin m ⊕ Fin k × Fin 5 := Sum.map id fun x => (σ x.1, x.2)
  refine ⟨fun e => c (e.map ρ), fun v => (σ.symm (l v).1, (l v).2), ⟨hc.good.comap ρ ?_, ?_⟩, ?_⟩
  · rintro (u | ⟨p, i⟩) (w | ⟨q, j⟩) huw
    · exact huw
    · trivial
    · trivial
    · rcases huw with huw | huw
      · exact Or.inl fun h => huw (σ.injective h)
      · exact Or.inr huw
  · intro v j
    simp only [Sym2.map_mk, ρ, Sum.map_inl, Sum.map_inr, id, Equiv.apply_symm_apply]
    exact hc.lab v j
  · intro q
    dsimp only
    rw [← hf]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, Prod.ext_iff, Equiv.symm_apply_eq]

/-- Exchanging the colours. -/
theorem HasSizes.flip {a m k : ℕ} {f : Fin k × Bool → ℕ} (h : HasSizes a a m k f) :
    HasSizes a a m k (fun q => f (q.1, !q.2)) := by
  obtain ⟨c, l, hc, hf⟩ := h
  have key : ∀ (x : Bool) s, Mono (fun e => !c e) x s → Mono c (!x) s := by
    intro x s hs u hu v hv hne
    have := hs u hu v hv hne
    simp only at this
    rw [← this, Bool.not_not]
  refine ⟨fun e => !c e, fun v => ((l v).1, !(l v).2), ⟨⟨fun s hs hm => ?_, fun s hs hm => ?_⟩, ?_⟩, ?_⟩
  · exact hc.good.2 s hs (key _ s hm)
  · exact hc.good.1 s hs (key _ s hm)
  · intro v j
    simp only [hc.lab v j]
  · intro q
    dsimp only
    rw [← hf]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
    cases (l v).2 <;> cases q.2 <;> simp

/-- The class sizes as a list. -/
def sizes {k : ℕ} (f : Fin k × Bool → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (2 * k) => f (⟨i.val / 2, by omega⟩, Nat.beq (i.val % 2) 0)

theorem HasSizes.exists_NF {a b m k : ℕ} (hm : 0 < m) {f : Fin k × Bool → ℕ}
    (h : HasSizes a b m k f) : ∃ e, NF ⟨a, b, m, k⟩ (sizes f) e := by
  obtain ⟨c, l, hc, hf⟩ := h
  refine Folkman.exists_NF hm hc (by simp [sizes]) ?_
  intro q hq
  have h1 : (sizes f).getD q 0 = f (⟨q / 2, by omega⟩, Nat.beq (q % 2) 0) := by
    simp [sizes, List.getD_eq_getElem?_getD, hq]
  rw [h1, ← hf]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have h2 := qn_div (l v)
    have h3 := qn_mod (l v)
    have h4 : qn (l v) = q := by
      rw [h] at h2 h3 ⊢
      unfold qn
      have h5 : q % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases h6 : q % 2
      · simp; omega
      · have : Nat.beq 1 0 = false := rfl
        simp only [this, Bool.false_eq_true, ite_false]; omega
    exact h4
  · intro h
    apply Prod.ext
    · apply Fin.ext
      rw [← qn_div, h]
    · rw [← qn_mod, h]

theorem HasSizes.sum {a b m k : ℕ} {f : Fin k × Bool → ℕ} (h : HasSizes a b m k f) :
    ∑ q, f q = m := by
  obtain ⟨c, l, _, hf⟩ := h
  simp only [← hf]
  rw [← card_eq_sum_card_fiberwise (fun v _ => mem_univ _), card_univ, Fintype.card_fin]

theorem hasSizes_of_good {a b m k N₁ N₂ : ℕ} (h₁ : Ram a (b + 1) N₁) (h₂ : Ram (a + 1) b N₂)
    (hN : N₁ + N₂ = m + 3 * k) {c : Sym2 (Fin m ⊕ Fin k × Fin 5) → Bool}
    (hc : GoodC (pentagonJoin m k) (a + 1) (b + 1) c) : ∃ f, HasSizes (a + 1) (b + 1) m k f := by
  choose l hl using exists_label h₁ h₂ hN hc
  exact ⟨_, c, l, ⟨hc, hl⟩, fun _ => rfl⟩

/-! ### Two pentagons -/

/-- Up to exchanging the pentagons, and the colours if `fl`, all class sizes are in `R`. -/
def cover₂ (m : ℕ) (fl : Bool) (R : List (List ℕ)) : Bool :=
  (List.range (m + 1)).all fun x => (List.range (m + 1)).all fun y => (List.range (m + 1)).all fun z =>
    Nat.blt m (x + y + z) || R.contains [x, y, z, m - (x + y + z)] ||
      R.contains [z, m - (x + y + z), x, y] ||
      (fl && (R.contains [y, x, m - (x + y + z), z] || R.contains [m - (x + y + z), z, y, x]))

theorem arrows₂ {a b m N₁ N₂ : ℕ} (hm : 0 < m) (h₁ : Ram a (b + 1) N₁) (h₂ : Ram (a + 1) b N₂)
    (hN : N₁ + N₂ = m + 3 * 2) {fl : Bool} (hfl : fl = true → a = b) {R : List (List ℕ)}
    (hR : ∀ t ∈ R, ∀ e, ¬ NF ⟨a + 1, b + 1, m, 2⟩ t e) (hcov : cover₂ m fl R = true) :
    Arrows (pentagonJoin m 2) (a + 1) (b + 1) := by
  refine arrows_of_not_good fun c hc => ?_
  obtain ⟨f, hf⟩ := hasSizes_of_good h₁ h₂ hN hc
  have hsz : ∀ g : Fin 2 × Bool → ℕ, sizes g = [g (0, true), g (0, false), g (1, true), g (1, false)] :=
    fun g => rfl
  have key : ∀ g, HasSizes (a + 1) (b + 1) m 2 g →
      R.contains [g (0, true), g (0, false), g (1, true), g (1, false)] = false := by
    intro g hg
    by_contra h
    rw [Bool.not_eq_false, List.contains_iff_mem, ← hsz] at h
    obtain ⟨e, he⟩ := hg.exists_NF hm
    exact hR _ h e he
  have hsum := hf.sum
  rw [Fintype.sum_prod_type] at hsum
  simp only [Fin.sum_univ_two, Fintype.sum_bool] at hsum
  have k1 := key f hf
  have k2 := key _ (hf.perm (Equiv.swap 0 1))
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at k2
  set x := f (0, true)
  set y := f (0, false)
  set z := f (1, true)
  have hw : f (1, false) = m - (x + y + z) := by omega
  rw [hw] at k1 k2
  simp only [cover₂, List.all_eq_true, List.mem_range] at hcov
  have h3 := hcov x (by omega) y (by omega) z (by omega)
  have h4 : Nat.blt m (x + y + z) = false := by
    rw [← Bool.not_eq_true, Nat.blt_eq]; omega
  rw [h4, k1, k2] at h3
  simp only [Bool.false_or, Bool.and_eq_true] at h3
  obtain rfl := hfl h3.1
  have k3 := key _ hf.flip
  have k4 := key _ (hf.flip.perm (Equiv.swap 0 1))
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Bool.not_true, Bool.not_false] at k3 k4
  change R.contains [y, x, f (1, false), z] = false at k3
  change R.contains [f (1, false), z, y, x] = false at k4
  rw [hw] at k3 k4
  rw [k3, k4] at h3
  simp at h3

/-! ### Three pentagons -/

/-- Up to exchanging the pentagons, all class sizes are in `R`. -/
def cover₃ (m : ℕ) (R : List (List ℕ)) : Bool :=
  (List.range (m + 1)).all fun x => (List.range (m + 1)).all fun y => (List.range (m + 1)).all fun z =>
  (List.range (m + 1)).all fun u => (List.range (m + 1)).all fun v =>
    Nat.blt m (x + y + z + u + v) ||
      let w := m - (x + y + z + u + v)
      R.contains [x, y, z, u, v, w] || R.contains [x, y, v, w, z, u] ||
      R.contains [z, u, x, y, v, w] || R.contains [z, u, v, w, x, y] ||
      R.contains [v, w, x, y, z, u] || R.contains [v, w, z, u, x, y]

theorem arrows₃ {a b m N₁ N₂ : ℕ} (hm : 0 < m) (h₁ : Ram a (b + 1) N₁) (h₂ : Ram (a + 1) b N₂)
    (hN : N₁ + N₂ = m + 3 * 3) {R : List (List ℕ)}
    (hR : ∀ t ∈ R, ∀ e, ¬ NF ⟨a + 1, b + 1, m, 3⟩ t e) (hcov : cover₃ m R = true) :
    Arrows (pentagonJoin m 3) (a + 1) (b + 1) := by
  refine arrows_of_not_good fun c hc => ?_
  obtain ⟨f, hf⟩ := hasSizes_of_good h₁ h₂ hN hc
  have hsz : ∀ g : Fin 3 × Bool → ℕ, sizes g =
      [g (0, true), g (0, false), g (1, true), g (1, false), g (2, true), g (2, false)] :=
    fun g => rfl
  have key : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r →
      R.contains [f (p, true), f (p, false), f (q, true), f (q, false), f (r, true), f (r, false)] =
        false := by
    intro p q r hpq hpr hqr
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![p, q, r] (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
    have hg := hf.perm σ
    by_contra h
    obtain ⟨e, he⟩ := hg.exists_NF hm
    rw [hsz] at he
    rw [Bool.not_eq_false, List.contains_iff_mem] at h
    exact hR _ h e he
  have hsum := hf.sum
  rw [Fintype.sum_prod_type] at hsum
  simp only [Fin.sum_univ_three, Fintype.sum_bool] at hsum
  have k1 := key 0 1 2 (by decide) (by decide) (by decide)
  have k2 := key 0 2 1 (by decide) (by decide) (by decide)
  have k3 := key 1 0 2 (by decide) (by decide) (by decide)
  have k4 := key 1 2 0 (by decide) (by decide) (by decide)
  have k5 := key 2 0 1 (by decide) (by decide) (by decide)
  have k6 := key 2 1 0 (by decide) (by decide) (by decide)
  set x := f (0, true)
  set y := f (0, false)
  set z := f (1, true)
  set u := f (1, false)
  set v := f (2, true)
  have hw : f (2, false) = m - (x + y + z + u + v) := by omega
  rw [hw] at k1 k2 k3 k4 k5 k6
  simp only [cover₃, List.all_eq_true, List.mem_range] at hcov
  have h3 := hcov x (by omega) y (by omega) z (by omega) u (by omega) v (by omega)
  have h4 : Nat.blt m (x + y + z + u + v) = false := by
    rw [← Bool.not_eq_true, Nat.blt_eq]; omega
  rw [h4, k1, k2, k3, k4, k5, k6] at h3
  simp at h3

/-! ### The clique number and the number of vertices -/

theorem no_triangle : ∀ x y z : Fin 5, (SimpleGraph.cycleGraph 5).Adj x y →
    (SimpleGraph.cycleGraph 5).Adj x z → ¬ (SimpleGraph.cycleGraph 5).Adj y z := by decide +kernel

/-- `K_m` and `k` pentagons have no clique with more than `m + 2 * k` vertices. -/
theorem cliqueFree_pentagonJoin (m k : ℕ) : (pentagonJoin m k).CliqueFree (m + 2 * k + 1) := by
  intro s hs
  have h1 : #s.toLeft + #s.toRight = #s := card_toLeft_add_card_toRight
  have h2 : #s.toLeft ≤ m := (card_le_univ _).trans (by simp)
  have h3 : #s.toRight ≤ 2 * k := by
    have h4 : #s.toRight ≤ 2 * #(univ : Finset (Fin k)) := by
      refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _) 2 ?_
      intro p _
      by_contra h5
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 (not_le.1 h5)
      have adj : ∀ x y, x ∈ s.toRight.filter (fun q => q.1 = p) →
          y ∈ s.toRight.filter (fun q => q.1 = p) → x ≠ y →
          (SimpleGraph.cycleGraph 5).Adj x.2 y.2 := by
        intro x y hx hy hne
        rw [mem_filter, mem_toRight] at hx hy
        have h6 : (pentagonJoin m k).Adj (.inr x) (.inr y) :=
          hs.1 hx.1 hy.1 fun h => hne (Sum.inr.inj h)
        rcases h6 with h6 | h6
        · exact absurd (hx.2.trans hy.2.symm) h6
        · exact h6
      exact no_triangle _ _ _ (adj x y hx hy hxy) (adj x z hx hz hxz) (adj y z hy hz hyz)
    simpa using h4
  have := hs.2
  omega

/-- The properties do not depend on the names of the vertices. -/
theorem exists_fin {V : Type} [Fintype V] {G : SimpleGraph V} {a b q n : ℕ}
    (hn : Fintype.card V = n) (hq : G.CliqueFree q) (h : Arrows G a b) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree q ∧ Arrows G a b := by
  let φ : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  have hcl : ∀ (r : ℕ) (s : Finset V), G.IsNClique r s →
      (G.comap φ).IsNClique r (s.map φ.symm.toEmbedding) := by
    intro r s hs
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hne
    simp only [coe_map, Set.mem_image, mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, SimpleGraph.comap_adj, Equiv.apply_symm_apply]
    exact hs.1 hu hv fun h => hne (by rw [h])
  refine ⟨G.comap φ, ?_, ?_⟩
  · intro s hs
    refine hq (s.map φ.toEmbedding) ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hne
    simp only [coe_map, Set.mem_image, mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact hs.1 hu hv fun h => hne (by rw [h])
  · intro c
    have key : ∀ (x : Bool) (s : Finset V),
        (∀ u ∈ s, ∀ v ∈ s, u ≠ v → c (s(u, v).map φ.symm) = x) →
        ∀ u ∈ s.map φ.symm.toEmbedding, ∀ v ∈ s.map φ.symm.toEmbedding, u ≠ v → c s(u, v) = x := by
      intro x s hs u hu v hv hne
      simp only [mem_map] at hu hv
      obtain ⟨u, hu, rfl⟩ := hu
      obtain ⟨v, hv, rfl⟩ := hv
      exact hs u hu v hv fun h => hne (by rw [h])
    rcases h (fun e => c (e.map φ.symm)) with ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
    · exact Or.inl ⟨_, hcl a s h1, key true s h2⟩
    · exact Or.inr ⟨_, hcl b s h1, key false s h2⟩

theorem card_pentagonJoin (m k : ℕ) : Fintype.card (Fin m ⊕ Fin k × Fin 5) = m + 5 * k := by
  simp [mul_comm]

/-- An upper bound for a Folkman number. -/
theorem edgeFolkman_le {V : Type} [Fintype V] {G : SimpleGraph V} {a b q n : ℕ}
    (hn : Fintype.card V = n) (hq : G.CliqueFree q) (h : Arrows G a b) : edgeFolkman a b q ≤ n :=
  Nat.sInf_le (exists_fin hn hq h)

/-- The value of a Folkman number. -/
theorem edgeFolkman_eq {V : Type} [Fintype V] {G : SimpleGraph V} {a b r : ℕ}
    (hn : Fintype.card V = r + 5) (hq : G.CliqueFree r) (h : Arrows G a b)
    {d : Sym2 (Fin r) → Bool} (hd : GoodC (⊤ : SimpleGraph (Fin r)) a b d) :
    edgeFolkman a b r = r + 5 := by
  refine le_antisymm (edgeFolkman_le hn hq h) (le_csInf ⟨_, exists_fin hn hq h⟩ ?_)
  rintro n ⟨G, h1, h2⟩
  exact lower hd h1 h2

end Folkman
