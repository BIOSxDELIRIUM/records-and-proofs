module

public import Folkman.Ramsey
public import Folkman.Normal
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Every good colouring can be brought to normal form
-/

@[expose] public section

namespace Folkman

open Finset

/-! ### Good colourings and homomorphisms -/

theorem GoodC.comap {V V' : Type} [DecidableEq V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (φ : V → V') (hφ : ∀ x y, G.Adj x y → G'.Adj (φ x) (φ y)) {a b : ℕ}
    {c : Sym2 V' → Bool} (h : GoodC G' a b c) : GoodC G a b (fun e => c (e.map φ)) := by
  have key : ∀ (n : ℕ) (x : Bool) (s : Finset V), G.IsNClique n s →
      Mono (fun e => c (e.map φ)) x s → G'.IsNClique n (s.image φ) ∧ Mono c x (s.image φ) := by
    intro n x s hs hm
    have hinj : Set.InjOn φ s := by
      intro u hu v hv huv
      by_contra hne
      have := hφ _ _ (hs.1 hu hv hne)
      rw [huv] at this
      exact G'.irrefl this
    refine ⟨⟨?_, by rw [card_image_of_injOn hinj, hs.2]⟩, ?_⟩
    · intro u hu v hv hne
      simp only [coe_image, Set.mem_image, mem_coe] at hu hv
      obtain ⟨u, hu, rfl⟩ := hu
      obtain ⟨v, hv, rfl⟩ := hv
      exact hφ _ _ (hs.1 hu hv fun h => hne (by rw [h]))
    · intro u hu v hv hne
      simp only [mem_image] at hu hv
      obtain ⟨u, hu, rfl⟩ := hu
      obtain ⟨v, hv, rfl⟩ := hv
      exact hm u hu v hv fun h => hne (by rw [h])
  exact ⟨fun s hs hm => h.1 _ (key a true s hs hm).1 (key a true s hs hm).2,
    fun s hs hm => h.2 _ (key b false s hs hm).1 (key b false s hs hm).2⟩

/-! ### Rows as numbers -/

theorem keyv_lt_two_pow (L : ℕ) (f : ℕ → Bool) : keyv L f < 2 ^ L := by
  induction L with
  | zero => simp [keyv]
  | succ L ih =>
    simp only [keyv]
    have := Bool.toNat_lt (f L)
    rw [pow_succ]; omega

theorem keyv_prefix {L' L : ℕ} (hL : L' ≤ L) {f g : ℕ → Bool} (h : keyv L f ≤ keyv L g) :
    keyv L' f ≤ keyv L' g := by
  induction L, hL using Nat.le_induction with
  | base => exact h
  | succ L _ ih =>
    apply ih
    simp only [keyv] at h
    have h1 := Bool.toNat_lt (f L)
    have h2 := Bool.toNat_lt (g L)
    omega

/-! ### Class sizes -/

theorem cls_le_iff (t : List ℕ) : ∀ (v q : ℕ), q < t.length →
    (cls t v ≤ q ↔ v < (t.take (q + 1)).sum) := by
  induction t with
  | nil => intro v q h; simp at h
  | cons x t ih =>
    intro v q h
    simp only [cls, List.take_succ_cons, List.sum_cons]
    split_ifs with h1
    · exact ⟨fun _ => by omega, fun _ => by omega⟩
    · cases q with
      | zero => simp; omega
      | succ q =>
        have := ih (v - x) q (by simpa using h)
        rw [Nat.add_le_add_iff_right, this]; omega

section
variable {m : ℕ} {f : Fin m → ℕ} {t : List ℕ}

theorem take_sum (ht : ∀ q < t.length, t.getD q 0 = #{v | f v = q}) :
    ∀ q < t.length, (t.take (q + 1)).sum = #{v | f v ≤ q} := by
  intro q
  induction q with
  | zero =>
    intro hq
    rw [List.take_add_one, List.take_zero, List.nil_append]
    have := ht 0 hq
    rw [List.getD_eq_getElem?_getD] at this
    rw [List.getElem?_eq_getElem hq] at this ⊢
    simp only [Option.getD_some] at this
    simp [this]
  | succ q ih =>
    intro hq
    rw [List.take_add_one, List.sum_append, ih (by omega)]
    have := ht (q + 1) hq
    rw [List.getD_eq_getElem?_getD] at this
    rw [List.getElem?_eq_getElem hq] at this ⊢
    simp only [Option.getD_some] at this
    simp only [Option.toList_some, List.sum_singleton, this]
    rw [← card_union_of_disjoint]
    · congr 1; ext v; simp; omega
    · rw [disjoint_left]; intro v; simp; omega

theorem cls_eq (hf : Monotone f) (hlt : ∀ v, f v < t.length)
    (ht : ∀ q < t.length, t.getD q 0 = #{v | f v = q}) (v : Fin m) : cls t v = f v := by
  have key : ∀ q < t.length, (cls t v ≤ q ↔ f v ≤ q) := by
    intro q hq
    rw [cls_le_iff t v q hq, take_sum ht q hq]
    exact Tuple.lt_card_le_iff_apply_le_of_monotone hf
  have h1 := (key _ (hlt v)).2 le_rfl
  have h2 := (key (cls t v) (lt_of_le_of_lt h1 (hlt v))).1 le_rfl
  omega

theorem sum_eq (hlt : ∀ v, f v < t.length) (h0 : 0 < t.length)
    (ht : ∀ q < t.length, t.getD q 0 = #{v | f v = q}) : t.sum = m := by
  have := take_sum ht (t.length - 1) (by omega)
  rw [show t.length - 1 + 1 = t.length by omega, List.take_length] at this
  rw [this, filter_true_of_mem, card_univ, Fintype.card_fin]
  intro v _; have := hlt v; omega

end

/-! ### The vertices as numbers -/

theorem ofNat_mod (i : ℕ) : Fin.ofNat 5 (i % 5) = Fin.ofNat 5 i := Fin.ext (Nat.mod_mod _ _)

/-- Vertex number `n`, after `K_m` was sorted by `π`. -/
noncomputable def vtx {m k : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m)) (n : ℕ) :
    Fin m ⊕ Fin k × Fin 5 :=
  if h : n < m then .inl (π ⟨n, h⟩)
  else if h' : (n - m) / 5 < k then .inr (⟨(n - m) / 5, h'⟩, Fin.ofNat 5 (n - m))
  else .inl ⟨0, hm⟩

section
variable {m k : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m))

theorem vtx_lo {n : ℕ} (h : n < m) : vtx (k := k) hm π n = .inl (π ⟨n, h⟩) := by
  unfold vtx; rw [dite_eq_left h]

theorem vtx_hi {p j : ℕ} (hp : p < k) (hj : j < 5) :
    vtx (k := k) hm π (m + 5 * p + j) = .inr (⟨p, hp⟩, Fin.ofNat 5 j) := by
  unfold vtx
  have h1 : (m + 5 * p + j - m) / 5 = p := by omega
  have h2 : (m + 5 * p + j - m) % 5 = j % 5 := by omega
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  congr 2
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem cycle_adj : ∀ i j : Fin 5, (j.val = i.val + 1 ∨ j.val = i.val + 4) →
    (SimpleGraph.cycleGraph 5).Adj i j := by decide +kernel

theorem vtx_adj {u w : ℕ} (huw : u < w) (hw : w < m + 5 * k) (h : adjB m u w = true) :
    (pentagonJoin m k).Adj (vtx hm π u) (vtx hm π w) := by
  by_cases hwm : w < m
  · rw [vtx_lo hm π hwm, vtx_lo hm π (huw.trans hwm)]
    intro h1
    have := congrArg Fin.val (π.injective h1)
    simp at this; omega
  · obtain ⟨q, j, hq, hj, rfl⟩ : ∃ q j, q < k ∧ j < 5 ∧ w = m + 5 * q + j :=
      ⟨(w - m) / 5, (w - m) % 5, by omega, by omega, by omega⟩
    rw [vtx_hi hm π hq hj]
    by_cases hum : u < m
    · rw [vtx_lo hm π hum]; trivial
    · obtain ⟨p, i, hp, hi, rfl⟩ : ∃ p i, p < k ∧ i < 5 ∧ u = m + 5 * p + i :=
        ⟨(u - m) / 5, (u - m) % 5, by omega, by omega, by omega⟩
      rw [vtx_hi hm π hp hi]
      by_cases hpq : p = q
      · subst hpq
        right
        apply cycle_adj
        simp only [adjB, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
        have h1 : (m + 5 * p + i - m) / 5 = p := by omega
        have h2 : (m + 5 * p + j - m) / 5 = p := by omega
        rw [h1, h2] at h
        simp only [Fin.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
        have h3 : Nat.beq p p = true := Nat.beq_refl p
        rw [h3] at h
        simp at h
        omega
      · exact Or.inl fun h1 => hpq (congrArg Fin.val h1)

end

theorem mem_pairs {n m : ℕ} {vs : List ℕ} (h : okClique n m vs = true) {u w : ℕ} (hu : u ∈ vs)
    (hw : w ∈ vs) (huw : u < w) : (u, w) ∈ pairs vs ∧ adjB m u w = true ∧ w < n := by
  induction vs with
  | nil => simp at hu
  | cons x l ih =>
    simp only [okClique, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hlt : ∀ y ∈ l, y < n := by
      clear ih h2 h1 hu hw
      induction l with
      | nil => simp
      | cons z l ih =>
        simp only [okClique, Bool.and_eq_true, Nat.blt_eq] at h3
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h3.1.1
        · exact ih h3.2 y hy
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hw with rfl | hw'
    · omega
    · exact ⟨Or.inl ⟨w, hw', rfl, rfl⟩, (h2 w hw').2, hlt w hw'⟩
    · have := (h2 u hu').1; omega
    · obtain ⟨h4, h5⟩ := ih h3 hu' hw'
      exact ⟨Or.inr h4, h5⟩

theorem okClique_nodup {n m : ℕ} {vs : List ℕ} (h : okClique n m vs = true) : vs.Nodup := by
  induction vs with
  | nil => simp
  | cons x l ih =>
    simp only [okClique, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, ih h.2⟩
    have := (h.1.2 x hx).1; omega

/-! ### The normal form -/

/-- The number of the class "colour `q.2` to pentagon `q.1`". -/
def qn {k : ℕ} (q : Fin k × Bool) : ℕ := 2 * q.1.val + (if q.2 then 0 else 1)

theorem qn_div {k : ℕ} (q : Fin k × Bool) : qn q / 2 = q.1.val := by
  unfold qn; split_ifs <;> omega

theorem qn_mod {k : ℕ} (q : Fin k × Bool) : Nat.beq (qn q % 2) 0 = q.2 := by
  unfold qn; cases q.2
  · have : (2 * q.1.val + 1) % 2 = 1 := by omega
    simp only [Bool.false_eq_true, ite_false, this]; rfl
  · simp

theorem qn_lt {k : ℕ} (q : Fin k × Bool) : qn q < 2 * k := by
  have := q.1.isLt; unfold qn; split_ifs <;> omega

theorem dih_lt (g j : ℕ) : dih g j < 5 := by unfold dih; split_ifs <;> omega

theorem dih_adj : ∀ g : Fin 10, ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j →
    (SimpleGraph.cycleGraph 5).Adj (Fin.ofNat 5 (dih g i)) (Fin.ofNat 5 (dih g j)) := by
  decide +kernel

theorem dih_comp : ∀ g h : Fin 10, ∃ g' : Fin 10, ∀ j : Fin 5,
    dih g (dih h j) = dih g' j := by
  decide +kernel

/-- What is needed of a colouring: it is good, and vertex `v` of `K_m` has the colour `(l v).2` to
all vertices of the pentagon `(l v).1`. -/
structure Labelled (a b m k : ℕ) (c : Sym2 (Fin m ⊕ Fin k × Fin 5) → Bool)
    (l : Fin m → Fin k × Bool) : Prop where
  good : GoodC (pentagonJoin m k) a b c
  lab : ∀ v j, c s(.inl v, .inr ((l v).1, j)) = (l v).2

/-- Turning the pentagons. -/
theorem exists_turn {a b m k : ℕ} {c : Sym2 (Fin m ⊕ Fin k × Fin 5) → Bool}
    {l : Fin m → Fin k × Bool} (h : Labelled a b m k c l) {t : List ℕ}
    (ht : ∀ q < 2 * k, t.getD q 0 = #{v | qn (l v) = q}) :
    ∃ c', Labelled a b m k c' l ∧ ∀ p : Fin k, ∀ J, turner k t p = some J →
      ∃ v₀, qn (l v₀) = J ∧ ∀ v, qn (l v) = J → ∀ g < 10,
        keyv 5 (fun j => c' s(.inl v, .inr (p, Fin.ofNat 5 (dih g j)))) ≤
          keyv 5 (fun j => c' s(.inl v₀, .inr (p, Fin.ofNat 5 j))) := by
  have h1 : ∀ p : Fin k, ∃ g : Fin 10, ∀ J, turner k t p = some J →
      ∃ v₀, qn (l v₀) = J ∧ ∀ v, qn (l v) = J → ∀ g' : Fin 10,
        keyv 5 (fun j => c s(.inl v, .inr (p, Fin.ofNat 5 (dih g' j)))) ≤
          keyv 5 (fun j => c s(.inl v₀, .inr (p, Fin.ofNat 5 (dih g j)))) := by
    intro p
    rcases hJ : turner k t p with _ | J
    · exact ⟨0, fun J h => by simp at h⟩
    · have hk : 0 < k := p.pos
      have hpk : (p.val + k - 1) % k < k := Nat.mod_lt _ hk
      have hpos : ∃ v, qn (l v) = J := by
        have h2 : J < 2 * k ∧ 0 < t.getD J 0 := by
          unfold turner at hJ
          split_ifs at hJ with h3 h4
          · obtain rfl := Option.some.inj hJ; exact ⟨by omega, h3⟩
          · obtain rfl := Option.some.inj hJ; exact ⟨by omega, h4⟩
        rw [ht J h2.1, card_pos] at h2
        obtain ⟨v, hv⟩ := h2.2
        exact ⟨v, (mem_filter.1 hv).2⟩
      obtain ⟨v, hv⟩ := hpos
      obtain ⟨⟨v₀, g⟩, h2, h3⟩ := exists_max_image
        ({x : Fin m × Fin 10 | qn (l x.1) = J} : Finset _)
        (fun x => keyv 5 (fun j => c s(.inl x.1, .inr (p, Fin.ofNat 5 (dih x.2 j)))))
        ⟨(v, 0), by simpa using hv⟩
      refine ⟨g, fun J' hJ' => ?_⟩
      obtain rfl := Option.some.inj hJ'
      exact ⟨v₀, by simpa using h2, fun v hv g' => h3 (v, g') (by simpa using hv)⟩
  choose g hg using h1
  let ρ : Fin m ⊕ Fin k × Fin 5 → Fin m ⊕ Fin k × Fin 5 :=
    Sum.map id fun x => (x.1, Fin.ofNat 5 (dih (g x.1) x.2))
  refine ⟨fun e => c (e.map ρ), ⟨h.good.comap ρ ?_, fun v j => h.lab v _⟩, ?_⟩
  · rintro (u | ⟨p, i⟩) (w | ⟨q, j⟩) huw
    · exact huw
    · trivial
    · trivial
    · by_cases hpq : p = q
      · subst hpq
        rcases huw with huw | huw
        · exact absurd rfl huw
        · exact Or.inr (dih_adj (g p) i j huw)
      · exact Or.inl hpq
  · intro p J hJ
    obtain ⟨v₀, h2, h3⟩ := hg p J hJ
    refine ⟨v₀, h2, fun v hv g' hg' => ?_⟩
    obtain ⟨g'', h4⟩ := dih_comp (g p) ⟨g', hg'⟩
    have h5 := h3 v hv g''
    have e1 : keyv 5 (fun j => c (Sym2.map ρ s(.inl v, .inr (p, Fin.ofNat 5 (dih g' j))))) =
        keyv 5 (fun j => c s(.inl v, .inr (p, Fin.ofNat 5 (dih g'' j)))) := by
      apply keyv_congr
      intro j hj
      have h6 := h4 ⟨j, hj⟩
      have h7 : ((Fin.ofNat 5 (dih g' j)).val) = dih g' j := Nat.mod_eq_of_lt (dih_lt _ _)
      simp only [Sym2.map_mk, ρ, Sum.map_inl, Sum.map_inr, id, h7]
      simp only at h6
      rw [h6]
    have e2 : keyv 5 (fun j => c (Sym2.map ρ s(.inl v₀, .inr (p, Fin.ofNat 5 j)))) =
        keyv 5 (fun j => c s(.inl v₀, .inr (p, Fin.ofNat 5 (dih (g p) j)))) := by
      apply keyv_congr
      intro j hj
      have h7 : ((Fin.ofNat 5 j).val) = j := Nat.mod_eq_of_lt hj
      simp only [Sym2.map_mk, ρ, Sum.map_inl, Sum.map_inr, id, h7]
    rw [e1, e2]
    exact h5

/-- Every labelled colouring has a normal form. -/
theorem exists_NF {a b m k : ℕ} (hm : 0 < m) {c : Sym2 (Fin m ⊕ Fin k × Fin 5) → Bool}
    {l : Fin m → Fin k × Bool} (h₀ : Labelled a b m k c l) {t : List ℕ} (htl : t.length = 2 * k)
    (ht : ∀ q < 2 * k, t.getD q 0 = #{v | qn (l v) = q}) : ∃ e, NF ⟨a, b, m, k⟩ t e := by
  obtain ⟨c, h, hturn⟩ := exists_turn h₀ ht
  have hk : 0 < k := (l ⟨0, hm⟩).1.pos
  -- the key by which the vertices are sorted
  let row : Fin m → ℕ → Bool := fun v i =>
    c s(.inl v, .inr (⟨(qn (l v) / 2 + 1 + i / 5) % k, Nat.mod_lt _ hk⟩, Fin.ofNat 5 i))
  let K : Fin m → ℕ := fun v => qn (l v) * 2 ^ (5 * k) + keyv (5 * k) (row v)
  let π : Equiv.Perm (Fin m) := Tuple.sort K
  have hK : Monotone (K ∘ π) := Tuple.monotone_sort K
  have hK1 : ∀ u w, u ≤ w → qn (l (π u)) ≤ qn (l (π w)) := by
    intro u w huw
    have h1 : K (π u) ≤ K (π w) := hK huw
    have h2 := keyv_lt_two_pow (5 * k) (row (π w))
    by_contra h3
    have h4 : (qn (l (π w)) + 1) * 2 ^ (5 * k) ≤ qn (l (π u)) * 2 ^ (5 * k) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [K] at h1
    rw [add_mul] at h4
    omega
  have hK2 : ∀ u w, u ≤ w → qn (l (π u)) = qn (l (π w)) →
      keyv (5 * k) (row (π u)) ≤ keyv (5 * k) (row (π w)) := by
    intro u w huw heq
    have h1 : K (π u) ≤ K (π w) := hK huw
    simp only [K, heq] at h1
    omega
  have ht' : ∀ q < t.length, t.getD q 0 = #{v | qn (l (π v)) = q} := by
    intro q hq
    rw [ht q (by omega)]
    refine (card_bij (fun v _ => π v) ?_ (fun _ _ _ _ h => π.injective h) ?_).symm
    · intro v hv; simpa using hv
    · intro v hv; exact ⟨π.symm v, by simpa using hv, by simp⟩
  have hcls : ∀ v : Fin m, cls t v = qn (l (π v)) :=
    cls_eq (f := fun v => qn (l (π v))) (fun u w huw => hK1 u w huw)
      (fun v => by rw [htl]; exact qn_lt _) ht'
  let e : ℕ → ℕ → Bool := fun u w => c s(vtx hm π u, vtx hm π w)
  have he : ∀ (v : ℕ) (hv : v < m) (p : ℕ) (hp : p < k) (j : ℕ), j < 5 →
      e v (m + 5 * p + j) = c s(.inl (π ⟨v, hv⟩), .inr (⟨p, hp⟩, Fin.ofNat 5 j)) := by
    intro v hv p hp j hj
    simp only [e]
    rw [vtx_lo hm π hv, vtx_hi hm π hp hj]
  have hcq : ∀ (n : ℕ) (x : Bool) (vs : List ℕ), vs.length = n → okClique (m + 5 * k) m vs = true →
      (∀ q ∈ pairs vs, e q.1 q.2 = x) → ∃ s, (pentagonJoin m k).IsNClique n s ∧ Mono c x s := by
    intro n x vs hn hok hx
    have hadj : ∀ u ∈ vs, ∀ w ∈ vs, u ≠ w →
        (pentagonJoin m k).Adj (vtx hm π u) (vtx hm π w) ∧ e u w = x := by
      intro u hu w hw hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h1
      · obtain ⟨h2, h3, h4⟩ := mem_pairs hok hu hw h1
        exact ⟨vtx_adj hm π h1 h4 h3, hx _ h2⟩
      · obtain ⟨h2, h3, h4⟩ := mem_pairs hok hw hu h1
        refine ⟨(vtx_adj hm π h1 h4 h3).symm, ?_⟩
        have := hx _ h2
        simp only [e] at this ⊢
        rw [Sym2.eq_swap]; exact this
    have hinj : ∀ u ∈ vs, ∀ w ∈ vs, vtx (k := k) hm π u = vtx hm π w → u = w := by
      intro u hu w hw huw
      by_contra hne
      have := (hadj u hu w hw hne).1
      rw [huw] at this
      exact SimpleGraph.irrefl _ this
    refine ⟨vs.toFinset.image (vtx hm π), ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hne
      simp only [coe_image, Set.mem_image, mem_coe, List.mem_toFinset] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      exact (hadj u hu w hw fun h => hne (by rw [h])).1
    · rw [card_image_of_injOn, List.toFinset_card_of_nodup (okClique_nodup hok), hn]
      intro u hu w hw huw
      exact hinj u (by simpa using hu) w (by simpa using hw) huw
    · intro x hx y hy hne
      simp only [mem_image, List.mem_toFinset] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      exact (hadj u hu w hw fun h => hne (by rw [h])).2
  refine ⟨e, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro vs hn hok
    by_contra hno
    push Not at hno
    obtain ⟨s, h1, h2⟩ := hcq a true vs hn hok (fun q hq => by simpa using hno q hq)
    exact h.good.1 s h1 h2
  · intro vs hn hok
    by_contra hno
    push Not at hno
    obtain ⟨s, h1, h2⟩ := hcq b false vs hn hok (fun q hq => by simpa using hno q hq)
    exact h.good.2 s h1 h2
  · intro v hv j hj
    have hv' : v < m := hv
    have h1 := hcls ⟨v, hv'⟩
    simp only at h1
    change e v (m + 5 * (cls t v / 2) + j) = _
    rw [h1, qn_mod, qn_div, he v hv' _ (l (π ⟨v, hv'⟩)).1.isLt j hj]
    exact h.lab _ _
  · intro x hx heq
    have hx' : x + 1 < m := hx
    have hx0 : x < m := by omega
    have h1 := hcls ⟨x, hx0⟩
    have h2 := hcls ⟨x + 1, hx'⟩
    simp only at h1 h2
    have h3 := hK2 ⟨x, hx0⟩ ⟨x + 1, hx'⟩ (by simp [Fin.le_def]) (by rw [← h1, ← h2, heq])
    have h4 := keyv_prefix (show 5 * (k - 1) ≤ 5 * k by omega) h3
    have e1 : ∀ i, e x (colv ⟨a, b, m, k⟩ (cls t x) i) = row (π ⟨x, hx0⟩) i := by
      intro i
      unfold colv
      simp only
      rw [he x hx0 _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ (by norm_num))]
      simp only [row, h1]
      rw [ofNat_mod]
    have e2 : ∀ i, e (x + 1) (colv ⟨a, b, m, k⟩ (cls t x) i) = row (π ⟨x + 1, hx'⟩) i := by
      intro i
      unfold colv
      simp only
      rw [he (x + 1) hx' _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ (by norm_num))]
      simp only [row, ← heq, h2]
      rw [ofNat_mod]
    simp only [e1, e2]
    exact h4
  · intro p hp J hJ g hg
    have hp : p < k := hp
    have hJ : turner k t p = some J := hJ
    obtain ⟨v₀, h1, h2⟩ := hturn ⟨p, hp⟩ J hJ
    have hJ2 : J < 2 * k ∧ (J / 2 + 1) % k = p := by
      have h3 : (p + k - 1) % k < k := Nat.mod_lt _ hk
      have h4 : ((p + k - 1) % k + 1) % k = p := by
        rcases Nat.eq_zero_or_pos p with rfl | h5
        · rw [Nat.mod_eq_of_lt (show 0 + k - 1 < k by omega), show 0 + k - 1 + 1 = k by omega,
            Nat.mod_self]
        · rw [show p + k - 1 = p - 1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show p - 1 < k by omega), show p - 1 + 1 = p by omega,
            Nat.mod_eq_of_lt hp]
      unfold turner at hJ
      split_ifs at hJ
      · obtain rfl := Option.some.inj hJ
        refine ⟨by omega, ?_⟩
        rw [show 2 * ((p + k - 1) % k) / 2 = (p + k - 1) % k by omega, h4]
      · obtain rfl := Option.some.inj hJ
        refine ⟨by omega, ?_⟩
        rw [show (2 * ((p + k - 1) % k) + 1) / 2 = (p + k - 1) % k by omega, h4]
    let w₀ : Fin m := π.symm v₀
    have hw₀ : cls t w₀ = J := by rw [hcls]; simp [w₀, h1]
    have hle : w₀.val ≤ lastOf t J := by
      have := (cls_le_iff t w₀ J (by omega)).1 hw₀.le
      unfold lastOf; omega
    have hsum : (t.take (J + 1)).sum ≤ m := by
      rw [take_sum ht' J (by omega)]
      exact (card_le_univ _).trans (by simp)
    have hLm : lastOf t J < m := by
      have := (cls_le_iff t w₀ J (by omega)).1 hw₀.le
      unfold lastOf; omega
    have hL : cls t (lastOf t J) = J := by
      apply le_antisymm
      · rw [cls_le_iff t _ J (by omega)]
        have := (cls_le_iff t w₀ J (by omega)).1 hw₀.le
        unfold lastOf; omega
      · have h3 := hK1 w₀ ⟨lastOf t J, hLm⟩ hle
        rw [← hcls, ← hcls, hw₀] at h3
        exact h3
    have hLq : qn (l (π ⟨lastOf t J, hLm⟩)) = J := by rw [← hcls]; exact hL
    have h3 := h2 (π ⟨lastOf t J, hLm⟩) hLq g hg
    have h4 := hK2 w₀ ⟨lastOf t J, hLm⟩ hle (by rw [hLq]; simp [w₀, h1])
    have h5 := keyv_prefix (show 5 ≤ 5 * k by omega) h4
    have hrow : ∀ v, qn (l v) = J → ∀ i < 5,
        row v i = c s(.inl v, .inr (⟨p, hp⟩, Fin.ofNat 5 i)) := by
      intro v hv i hi
      simp only [row]
      congr 5
      simp only [hv, Nat.div_eq_of_lt hi, Nat.add_zero]
      exact hJ2.2
    rw [keyv_congr (hrow _ (by simp [w₀, h1])), keyv_congr (hrow _ hLq)] at h5
    have e1 : keyv 5 (fun j => e (lastOf t J) (m + 5 * p + dih g j)) =
        keyv 5 (fun j => c s(.inl (π ⟨lastOf t J, hLm⟩), .inr (⟨p, hp⟩, Fin.ofNat 5 (dih g j)))) :=
      keyv_congr fun j _ => he _ hLm p hp _ (dih_lt _ _)
    have e2 : keyv 5 (fun j => e (lastOf t J) (m + 5 * p + j)) =
        keyv 5 (fun j => c s(.inl (π ⟨lastOf t J, hLm⟩), .inr (⟨p, hp⟩, Fin.ofNat 5 j))) :=
      keyv_congr fun j hj => he _ hLm p hp _ hj
    change keyv 5 (fun j => e (lastOf t J) (m + 5 * p + dih g j)) ≤
      keyv 5 (fun j => e (lastOf t J) (m + 5 * p + j))
    rw [e1, e2]
    refine h3.trans ?_
    simpa [w₀] using h5

end Folkman
