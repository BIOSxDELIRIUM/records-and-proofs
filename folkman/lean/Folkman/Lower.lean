module

public import Folkman.Ramsey
public import Folkman.Exists
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Lower bounds

If `G → (a, b)` and `K_r` has a colouring without a red `K_a` and a blue `K_b`, then `G` has no
proper colouring with `r` colours (Lin 1972). A graph with at most `r + 4` vertices and without a
proper colouring with `r` colours contains `K_r` (Nenov 1983).
-/

@[expose] public section

namespace Folkman

open Finset

/-! ### Search for cliques -/

section search
variable {V : Type} (r : V → V → Bool)

/-- One step of the search: `g` holds for the later neighbours of some member of the list. -/
def anyTail (g : List V → Bool) : List V → Bool
  | [] => false
  | x :: l => g (l.filter (r x)) || anyTail g l

/-- There are `n` members of the list which are related to each other. -/
def hasMono : ℕ → List V → Bool
  | 0, _ => true
  | n + 1, l => anyTail r (hasMono n) l

variable [DecidableEq V]

theorem hasMono_of (n : ℕ) : ∀ (l : List V) (s : Finset V), (∀ v ∈ s, v ∈ l) → #s = n →
    (∀ u ∈ s, ∀ v ∈ s, u ≠ v → r u v = true) → hasMono r n l = true := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro l
    induction l with
    | nil =>
      intro s h1 h2 _
      obtain ⟨v, hv⟩ : s.Nonempty := card_pos.1 (by omega)
      simpa using h1 v hv
    | cons x l ihl =>
      intro s h1 h2 h3
      change (hasMono r n (l.filter (r x)) || hasMono r (n + 1) l) = true
      rw [Bool.or_eq_true]
      by_cases hx : x ∈ s
      · refine Or.inl (ih _ (s.erase x) ?_ (by rw [card_erase_of_mem hx, h2]; rfl) ?_)
        · intro v hv
          rw [mem_erase] at hv
          rw [List.mem_filter]
          refine ⟨?_, h3 x hx v hv.2 hv.1.symm⟩
          rcases List.mem_cons.1 (h1 v hv.2) with h | h
          · exact absurd h hv.1
          · exact h
        · exact fun u hu v hv => h3 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
      · refine Or.inr (ihl s ?_ h2 h3)
        intro v hv
        rcases List.mem_cons.1 (h1 v hv) with h | h
        · exact absurd (h ▸ hv) hx
        · exact h

end search

/-- A colouring is good if the search finds nothing. -/
theorem goodC_of_search {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} {c : Sym2 V → Bool} (l : List V) (hl : ∀ v, v ∈ l)
    (h1 : hasMono (fun u v => decide (G.Adj u v) && c s(u, v)) a l = false)
    (h2 : hasMono (fun u v => decide (G.Adj u v) && !c s(u, v)) b l = false) : GoodC G a b c := by
  constructor
  · intro s hs hm
    have := hasMono_of (fun u v => decide (G.Adj u v) && c s(u, v)) a l s (fun v _ => hl v) hs.2
      (fun u hu v hv hne => by simp [hs.1 hu hv hne, hm u hu v hv hne])
    rw [h1] at this; simp at this
  · intro s hs hm
    have := hasMono_of (fun u v => decide (G.Adj u v) && !c s(u, v)) b l s (fun v _ => hl v) hs.2
      (fun u hu v hv hne => by simp [hs.1 hu hv hne, hm u hu v hv hne])
    rw [h2] at this; simp at this

theorem not_arrows_of_good {V : Type} {G : SimpleGraph V} {a b : ℕ} {c : Sym2 V → Bool}
    (h : GoodC G a b c) : ¬ Arrows G a b := by
  intro hA
  rcases hA c with ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
  · exact h.1 s h1 h2
  · exact h.2 s h1 h2

/-- The colour of a pair by the difference of its members. -/
def diffColour (n mask : ℕ) (e : Sym2 (Fin n)) : Bool :=
  e.lift ⟨fun i j => mask.testBit ((i.val + n - j.val) % n) || mask.testBit ((j.val + n - i.val) % n),
    fun _ _ => Bool.or_comm _ _⟩

/-- `K_13` has a colouring without a red triangle and a blue `K_5`: red are the differences
1, 5, 8, 12. -/
theorem good_13 : GoodC (⊤ : SimpleGraph (Fin 13)) 3 5 (diffColour 13 0x1122) :=
  goodC_of_search (List.finRange 13) (List.mem_finRange) (by decide +kernel) (by decide +kernel)

/-- `K_17` has a colouring without a `K_4` of one colour: red are the squares modulo 17. -/
theorem good_17 : GoodC (⊤ : SimpleGraph (Fin 17)) 4 4 (diffColour 17 0x1A316) :=
  goodC_of_search (List.finRange 17) (List.mem_finRange) (by decide +kernel) (by decide +kernel)

/-- Lin 1972. -/
theorem not_colorable {V : Type} {G : SimpleGraph V} {a b r : ℕ} {d : Sym2 (Fin r) → Bool}
    (hd : GoodC (⊤ : SimpleGraph (Fin r)) a b d) (h : Arrows G a b) : ¬ G.Colorable r := by
  rintro ⟨C⟩
  exact not_arrows_of_good (hd.comap C fun x y hxy => C.valid hxy) h

/-! ### Nenov's inequality -/

section nenov
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : ℕ}

omit [Fintype V] in
/-- The last step of the proof: `S` gets one class, `u₀` a class of its own, the other vertices
outside `T` go to classes of `T`. One of the three classes `i₁`, `i₂`, `i₃` is not used. -/
theorem nenov_merge (hsurj : ∀ C : G.Coloring (Fin c), Function.Surjective C) (C : G.Coloring (Fin c))
    {T S : Finset V} (hT : ∀ t ∈ T, ∀ v, C v = C t → v = t) (hST : Disjoint S T)
    (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) {i₁ i₂ i₃ : Fin c} (h₁ : ∀ t ∈ T, C t ≠ i₁)
    (h₂ : ∀ t ∈ T, C t ≠ i₂) (h₃ : ∀ t ∈ T, C t ≠ i₃) (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃)
    (u₀ : V) (hu₀ : u₀ ∉ T) (τ : V → V)
    (hτ : ∀ v, v ∉ T → v ∉ S → v ≠ u₀ → τ v ∈ T ∧ ¬ G.Adj v (τ v))
    (hτ' : ∀ v w, v ∉ T → v ∉ S → v ≠ u₀ → w ∉ T → w ∉ S → w ≠ u₀ → G.Adj v w → τ v ≠ τ w) :
    False := by
  let f : V → Fin c := fun v =>
    if v ∈ S then i₁ else if v = u₀ then i₂ else if v ∈ T then C v else C (τ v)
  have key : ∀ v w, G.Adj v w → (v ∈ T ∨ v ∈ S ∨ v = u₀) → f v ≠ f w := by
    intro v w hvw hv
    simp only [f]
    have hTS : ∀ x, x ∈ T → x ∉ S := fun x hx hx' => (disjoint_left.1 hST hx') hx
    have hTu : ∀ x, x ∈ T → x ≠ u₀ := fun x hx h => hu₀ (h ▸ hx)
    by_cases hwS : w ∈ S
    · rw [ite_eq_left hwS]
      by_cases hvS : v ∈ S
      · exact absurd hvw (hS v hvS w hwS)
      · rw [ite_eq_right hvS]
        by_cases hvu : v = u₀
        · rw [ite_eq_left hvu]; exact h₁₂.symm
        · have hvT : v ∈ T := by tauto
          rw [ite_eq_right hvu, ite_eq_left hvT]; exact h₁ v hvT
    · rw [ite_eq_right hwS]
      by_cases hwu : w = u₀
      · rw [ite_eq_left hwu]
        by_cases hvS : v ∈ S
        · rw [ite_eq_left hvS]; exact h₁₂
        · have hvu : v ≠ u₀ := by rintro rfl; exact G.irrefl (hwu ▸ hvw)
          have hvT : v ∈ T := by tauto
          rw [ite_eq_right hvS, ite_eq_right hvu, ite_eq_left hvT]; exact h₂ v hvT
      · rw [ite_eq_right hwu]
        by_cases hwT : w ∈ T
        · rw [ite_eq_left hwT]
          by_cases hvS : v ∈ S
          · rw [ite_eq_left hvS]; exact (h₁ w hwT).symm
          · by_cases hvu : v = u₀
            · rw [ite_eq_right hvS, ite_eq_left hvu]; exact (h₂ w hwT).symm
            · have hvT : v ∈ T := by tauto
              rw [ite_eq_right hvS, ite_eq_right hvu, ite_eq_left hvT]; exact C.valid hvw
        · rw [ite_eq_right hwT]
          obtain ⟨h4, h5⟩ := hτ w hwT hwS hwu
          by_cases hvS : v ∈ S
          · rw [ite_eq_left hvS]; exact (h₁ _ h4).symm
          · by_cases hvu : v = u₀
            · rw [ite_eq_right hvS, ite_eq_left hvu]; exact (h₂ _ h4).symm
            · have hvT : v ∈ T := by tauto
              rw [ite_eq_right hvS, ite_eq_right hvu, ite_eq_left hvT]
              intro h6
              have := hT _ h4 v h6
              rw [← this] at h5
              exact h5 hvw.symm
  have hf : ∀ {v w}, G.Adj v w → f v ≠ f w := by
    intro v w hvw
    by_cases hv : v ∈ T ∨ v ∈ S ∨ v = u₀
    · exact key v w hvw hv
    · by_cases hw : w ∈ T ∨ w ∈ S ∨ w = u₀
      · exact (key w v hvw.symm hw).symm
      · push Not at hv hw
        simp only [f]
        rw [ite_eq_right hv.2.1, ite_eq_right hv.2.2, ite_eq_right hv.1, ite_eq_right hw.2.1,
          ite_eq_right hw.2.2, ite_eq_right hw.1]
        intro h6
        exact hτ' v w hv.1 hv.2.1 hv.2.2 hw.1 hw.2.1 hw.2.2 hvw
          (hT _ (hτ w hw.1 hw.2.1 hw.2.2).1 _ h6)
  obtain ⟨v, hv⟩ := hsurj (SimpleGraph.Coloring.mk f hf) i₃
  have hv : f v = i₃ := hv
  simp only [f] at hv
  by_cases hvS : v ∈ S
  · rw [ite_eq_left hvS] at hv; exact h₁₃ hv
  · rw [ite_eq_right hvS] at hv
    by_cases hvu : v = u₀
    · rw [ite_eq_left hvu] at hv; exact h₂₃ hv
    · rw [ite_eq_right hvu] at hv
      by_cases hvT : v ∈ T
      · rw [ite_eq_left hvT] at hv; exact h₃ v hvT hv
      · rw [ite_eq_right hvT] at hv; exact h₃ _ (hτ v hvT hvS hvu).1 hv

theorem nenov_aux (hsurj : ∀ C : G.Coloring (Fin c), Function.Surjective C) (C : G.Coloring (Fin c))
    (hV : Fintype.card V ≤ c + 3) : ∃ s : Finset V, G.IsClique s ∧ c ≤ #s + 1 := by
  classical
  let T : Finset V := {v | ∀ w, C w = C v → w = v}
  have hT : ∀ t ∈ T, ∀ v, C v = C t → v = t := fun t ht => (mem_filter.1 ht).2
  let P : Finset (Fin c) := (T.image C)ᶜ
  have hTc : #T + #P = c := by
    have h1 : #(T.image C) = #T := card_image_of_injOn fun u _ v hv h => hT v hv u h
    have h2 := card_add_card_compl (T.image C)
    rw [Fintype.card_fin, h1] at h2
    exact h2
  have hPT : ∀ i ∈ P, ∀ t ∈ T, C t ≠ i := by
    intro i hi t ht h
    exact (mem_compl.1 hi) (h ▸ mem_image_of_mem C ht)
  -- every class contains a vertex which is adjacent to all of `T` outside the class
  have hex : ∀ i, ∃ x, C x = i ∧ ∀ t ∈ T, C t ≠ i → G.Adj x t := by
    intro i
    by_contra hno
    push Not at hno
    choose! t ht1 ht2 ht3 using hno
    let f : V → Fin c := fun v => if C v = i then C (t v) else C v
    have key : ∀ v w, G.Adj v w → C v = i → f v ≠ f w := by
      intro v w hvw hv
      have hw : C w ≠ i := fun h => C.valid hvw (hv.trans h.symm)
      simp only [f]
      rw [ite_eq_left hv, ite_eq_right hw]
      intro h
      have := hT _ (ht1 v hv) w h.symm
      exact ht3 v hv (this ▸ hvw)
    have hf : ∀ {v w}, G.Adj v w → f v ≠ f w := by
      intro v w hvw
      by_cases hv : C v = i
      · exact key v w hvw hv
      · by_cases hw : C w = i
        · exact (key w v hvw.symm hw).symm
        · simp only [f]; rw [ite_eq_right hv, ite_eq_right hw]; exact C.valid hvw
    obtain ⟨v, hv⟩ := hsurj (SimpleGraph.Coloring.mk f hf) i
    have hv : f v = i := hv
    simp only [f] at hv
    by_cases h : C v = i
    · rw [ite_eq_left h] at hv; exact ht2 v h hv
    · rw [ite_eq_right h] at hv; exact h hv
  have hTcl : G.IsClique (T : Set V) := by
    intro x hx y hy hne
    obtain ⟨x', h1, h2⟩ := hex (C x)
    obtain rfl := hT x hx x' h1
    exact h2 y hy fun h => hne (hT x' hx y h).symm
  have hsum : #T + #Tᶜ = Fintype.card V := card_add_card_compl T
  have hPc : 2 * #P ≤ #Tᶜ := by
    have hmap : ∀ v ∈ Tᶜ.filter (fun v => C v ∈ P), C v ∈ P := fun v hv => (mem_filter.1 hv).2
    have h1 := card_eq_sum_card_fiberwise (f := C) hmap
    have h2 : ∀ i ∈ P, 2 ≤ #{v ∈ Tᶜ.filter (fun v => C v ∈ P) | C v = i} := by
      intro i hi
      obtain ⟨x, hx⟩ := hsurj C i
      have hxT : x ∉ T := fun h => hPT i hi x h hx
      obtain ⟨w, hw1, hw2⟩ : ∃ w, C w = C x ∧ w ≠ x := by
        by_contra hno
        push Not at hno
        exact hxT (mem_filter.2 ⟨mem_univ _, hno⟩)
      have hwT : w ∉ T := fun h => hPT i hi w h (hw1.trans hx)
      refine one_lt_card.2 ⟨x, ?_, w, ?_, hw2.symm⟩
      · simp only [mem_filter, mem_compl]; exact ⟨⟨hxT, hx ▸ hi⟩, hx⟩
      · simp only [mem_filter, mem_compl]; exact ⟨⟨hwT, (hw1.trans hx) ▸ hi⟩, hw1.trans hx⟩
    have h3 := card_nsmul_le_sum P _ 2 h2
    rw [← h1, smul_eq_mul, mul_comm] at h3
    exact h3.trans (card_filter_le _ _)
  have hP3 : #P ≤ 3 := by omega
  have hout : ∀ i ∈ P, ∃ x, C x = i ∧ x ∉ T ∧ ∀ t ∈ T, G.Adj x t := by
    intro i hi
    obtain ⟨x, h1, h2⟩ := hex i
    exact ⟨x, h1, fun h => hPT i hi x h h1, fun t ht => h2 t ht (hPT i hi t ht)⟩
  have hins : ∀ x, x ∉ T → (∀ t ∈ T, G.Adj x t) → G.IsClique (insert x T : Finset V) := by
    intro x _ h2
    rw [coe_insert]
    exact hTcl.insert fun t ht _ => h2 t ht
  rcases Nat.lt_or_ge #P 3 with hP | hP
  · rcases P.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · exact ⟨T, hTcl, by rw [h0, card_empty] at hTc; omega⟩
    · obtain ⟨x, _, h2, h3⟩ := hout i hi
      exact ⟨insert x T, hins x h2 h3, by rw [card_insert_of_notMem h2]; omega⟩
  -- three classes with more than one vertex
  obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, hPe⟩ := card_eq_three.1 (le_antisymm hP3 hP)
  have hi₁ : i₁ ∈ P := by rw [hPe]; simp
  have hi₂ : i₂ ∈ P := by rw [hPe]; simp
  have hi₃ : i₃ ∈ P := by rw [hPe]; simp
  let S : Finset V := {v | v ∉ T ∧ ∀ t ∈ T, G.Adj v t}
  have hSm : ∀ v, v ∈ S ↔ v ∉ T ∧ ∀ t ∈ T, G.Adj v t := fun v => by simp [S]
  have hST : Disjoint S T := disjoint_left.2 fun v hv => ((hSm v).1 hv).1
  by_cases hSi : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  swap
  · push Not at hSi
    obtain ⟨u, hu, v, hv, huv⟩ := hSi
    obtain ⟨hu1, hu2⟩ := (hSm u).1 hu
    obtain ⟨hv1, hv2⟩ := (hSm v).1 hv
    refine ⟨insert u (insert v T), ?_, ?_⟩
    · rw [coe_insert]
      refine (hins v hv1 hv2).insert fun t ht _ => ?_
      rw [mem_coe, mem_insert] at ht
      rcases ht with rfl | ht
      · exact huv
      · exact hu2 t ht
    · rw [card_insert_of_notMem, card_insert_of_notMem hv1]
      · omega
      · rw [mem_insert, not_or]; exact ⟨huv.ne, hu1⟩
  let U : Finset V := (S ∪ T)ᶜ
  have hUm : ∀ v, v ∈ U ↔ v ∉ T ∧ v ∉ S := fun v => by simp [U]; tauto
  have hUc : #U ≤ 3 := by
    have h1 : 3 ≤ #S := by
      have h2 : P ⊆ S.image C := by
        intro i hi
        obtain ⟨x, h3, h4, h5⟩ := hout i hi
        exact mem_image.2 ⟨x, (hSm x).2 ⟨h4, h5⟩, h3⟩
      exact (hP.trans (card_le_card h2)).trans card_image_le
    have h2 : #(S ∪ T) = #S + #T := card_union_of_disjoint hST
    have h3 : #(S ∪ T) + #U = Fintype.card V := card_add_card_compl _
    omega
  have hUt : ∀ v, ∃ t, v ∈ U → t ∈ T ∧ ¬ G.Adj v t := by
    intro v
    by_cases hv : v ∈ U
    · obtain ⟨h1, h2⟩ := (hUm v).1 hv
      rw [hSm] at h2
      push Not at h2
      obtain ⟨t, h3, h4⟩ := h2 h1
      exact ⟨t, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose τ hτ using hUt
  have hmerge : ∀ u₀ ∉ T, ∀ τ : V → V, (∀ v ∈ U, v ≠ u₀ → τ v ∈ T ∧ ¬ G.Adj v (τ v)) →
      (∀ v ∈ U, ∀ w ∈ U, v ≠ u₀ → w ≠ u₀ → G.Adj v w → τ v ≠ τ w) → False := by
    intro u₀ hu₀ τ h1 h2
    exact nenov_merge hsurj C hT hST hSi (hPT i₁ hi₁) (hPT i₂ hi₂) (hPT i₃ hi₃) h₁₂ h₁₃ h₂₃ u₀ hu₀ τ
      (fun v hv hv' => h1 v ((hUm v).2 ⟨hv, hv'⟩))
      (fun v w hv hv' hvu hw hw' hwu => h2 v ((hUm v).2 ⟨hv, hv'⟩) w ((hUm w).2 ⟨hw, hw'⟩) hvu hwu)
  -- any two members of `U` are adjacent and are not adjacent to the same single vertex of `T`
  have hpair : ∀ v ∈ U, ∀ w ∈ U, v ≠ w → G.Adj v w ∧
      ∀ t ∈ T, ∀ t' ∈ T, ¬ G.Adj v t → ¬ G.Adj w t' → t = t' := by
    intro v hv w hw hne
    by_contra hno
    obtain ⟨t, ht, t', ht', h1, h2, h3⟩ : ∃ t ∈ T, ∃ t' ∈ T, ¬ G.Adj v t ∧ ¬ G.Adj w t' ∧
        (G.Adj v w → t ≠ t') := by
      by_cases hvw : G.Adj v w
      · have : ¬ ∀ t ∈ T, ∀ t' ∈ T, ¬ G.Adj v t → ¬ G.Adj w t' → t = t' := fun h => hno ⟨hvw, h⟩
        push Not at this
        obtain ⟨t, ht, t', ht', h1, h2, h3⟩ := this
        exact ⟨t, ht, t', ht', h1, h2, fun _ => h3⟩
      · exact ⟨τ v, (hτ v hv).1, τ w, (hτ w hw).1, (hτ v hv).2, (hτ w hw).2, fun h => absurd h hvw⟩
    -- the third vertex gets its own class
    obtain ⟨u₀, hu₀, hu₀'⟩ : ∃ u₀ ∉ T, ∀ x ∈ U, x ≠ u₀ → x = v ∨ x = w := by
      by_cases h4 : ∃ x ∈ U, x ≠ v ∧ x ≠ w
      · obtain ⟨x, hx, hxv, hxw⟩ := h4
        refine ⟨x, ((hUm x).1 hx).1, fun y hy hyx => ?_⟩
        by_contra h5
        rw [not_or] at h5
        have h6 : ({y, x, v, w} : Finset V) ⊆ U := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have h7 := card_le_card h6
        rw [card_insert_of_notMem (by simp [hyx, h5.1, h5.2]),
          card_insert_of_notMem (by simp [hxv, hxw]), card_pair hne] at h7
        omega
      · push Not at h4
        obtain ⟨x, _, h5, _⟩ := hout i₁ hi₁
        refine ⟨x, h5, fun y hy _ => ?_⟩
        by_cases hyv : y = v
        · exact Or.inl hyv
        · exact Or.inr (h4 y hy hyv)
    refine hmerge u₀ hu₀ (fun x => if x = v then t else t') ?_ ?_
    · intro x hx hxu
      by_cases hxv : x = v
      · simp only [ite_eq_left hxv]; subst hxv; exact ⟨ht, h1⟩
      · simp only [ite_eq_right hxv]
        obtain rfl := (hu₀' x hx hxu).resolve_left hxv
        exact ⟨ht', h2⟩
    · intro x hx y hy hxu hyu hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · subst hxv; subst hyv; exact absurd hxy G.irrefl
      · simp only [ite_eq_left hxv, ite_eq_right hyv]
        obtain rfl := (hu₀' y hy hyu).resolve_left hyv
        subst hxv; exact h3 hxy
      · simp only [ite_eq_right hxv, ite_eq_left hyv]
        obtain rfl := (hu₀' x hx hxu).resolve_left hxv
        subst hyv; exact (h3 hxy.symm).symm
      · obtain rfl := (hu₀' x hx hxu).resolve_left hxv
        obtain rfl := (hu₀' y hy hyu).resolve_left hyv
        exact absurd hxy G.irrefl
  have hU3 : #U = 3 := by
    by_contra hne
    have hU2 : #U ≤ 2 := by omega
    obtain ⟨x, _, hx, _⟩ := hout i₁ hi₁
    rcases U.eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
    · exact hmerge x hx τ (fun v hv => by rw [h0] at hv; simp at hv)
        (fun v hv => by rw [h0] at hv; simp at hv)
    · refine hmerge u₀ ((hUm u₀).1 hu₀).1 τ (fun v hv _ => hτ v hv) ?_
      intro v hv w hw hvu hwu hvw
      have h6 : ({u₀, v, w} : Finset V) ⊆ U := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h7 := card_le_card h6
      rw [card_insert_of_notMem (by simp [hvu.symm, hwu.symm]), card_pair hvw.ne] at h7
      omega
  obtain ⟨x, hx⟩ : U.Nonempty := card_pos.1 (by omega)
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ U, y ≠ x := by
    have : 1 < #U := by omega
    exact exists_mem_ne this x
  have hTU : Disjoint (T.erase (τ x)) U :=
    disjoint_left.2 fun v hv hv' => ((hUm v).1 hv').1 (mem_of_mem_erase hv)
  -- the only vertex of `T` which is not adjacent to a member of `U`
  have hone : ∀ u ∈ U, ∀ t ∈ T, ¬ G.Adj u t → t = τ x := by
    intro u hu t ht hut
    by_cases hux : u = x
    · subst hux
      exact ((hpair u hu y hy hxy.symm).2 t ht (τ y) (hτ y hy).1 hut (hτ y hy).2).trans
        ((hpair u hu y hy hxy.symm).2 (τ u) (hτ u hu).1 (τ y) (hτ y hy).1 (hτ u hu).2 (hτ y hy).2).symm
    · exact (hpair u hu x hx hux).2 t ht (τ x) (hτ x hx).1 hut (hτ x hx).2
  refine ⟨T.erase (τ x) ∪ U, ?_, ?_⟩
  · have hTU' : ∀ t ∈ T.erase (τ x), ∀ u ∈ U, G.Adj u t := by
      intro t ht u hu
      by_contra h
      exact (mem_erase.1 ht).1 (hone u hu t (mem_erase.1 ht).2 h)
    intro v hv w hw hne
    simp only [coe_union, Set.mem_union, mem_coe] at hv hw
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact hTcl (mem_of_mem_erase hv) (mem_of_mem_erase hw) hne
    · exact (hTU' v hv w hw).symm
    · exact hTU' w hw v hv
    · exact (hpair v hv w hw hne).1
  · rw [card_union_of_disjoint hTU, card_erase_of_mem (hτ x hx).1, hU3]
    omega

/-- Nenov 1983: a graph with at most `r + 4` vertices which has no proper colouring with `r` colours
contains a clique with `r` vertices. -/
theorem nenov {r : ℕ} (h : ¬ G.Colorable r) (hV : Fintype.card V ≤ r + 4) :
    ∃ s : Finset V, G.IsNClique r s := by
  classical
  have hex : ∃ c, G.Colorable c := ⟨_, G.colorable_of_fintype⟩
  let c := Nat.find hex
  obtain ⟨C⟩ : G.Colorable c := Nat.find_spec hex
  have hrc : r < c := by
    by_contra h1
    exact h ((Nat.find_spec hex).mono (by omega))
  have hsurj : ∀ C : G.Coloring (Fin c), Function.Surjective C := by
    intro C i
    by_contra hno
    push Not at hno
    let C' : G.Coloring {j : Fin c // j ≠ i} :=
      SimpleGraph.Coloring.mk (fun v => ⟨C v, hno v⟩) fun hvw h => C.valid hvw (congrArg Subtype.val h)
    have h1 := C'.colorable
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique] at h1
    exact Nat.find_min hex (show c - 1 < c by omega) h1
  obtain ⟨s, h1, h2⟩ := nenov_aux hsurj C (by omega)
  obtain ⟨t, h3, h4⟩ := exists_subset_card_eq (show r ≤ #s by omega)
  exact ⟨t, h1.subset (by exact_mod_cast h3), h4⟩

end nenov

/-- The lower bound for the edge Folkman numbers. -/
theorem lower {a b r n : ℕ} {d : Sym2 (Fin r) → Bool}
    (hd : GoodC (⊤ : SimpleGraph (Fin r)) a b d) {G : SimpleGraph (Fin n)} (hq : G.CliqueFree r)
    (h : Arrows G a b) : r + 5 ≤ n := by
  by_contra hn
  obtain ⟨s, hs⟩ := nenov (not_colorable hd h) (by rw [Fintype.card_fin]; omega)
  exact hq s hs

end Folkman
