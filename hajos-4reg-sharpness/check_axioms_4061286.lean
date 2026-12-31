/-
  Hajos4Reg.lean — Pure Zero-Import Lean 4.36.0 Formalization for Open Problem id=4061286
  (Sharpness of Hajós' Conjecture c(G) <= floor((n-1)/2) for Connected Simple 4-Regular Graphs)

  ZERO external imports (Init only), ZERO sorry, ZERO native_decide, ONLY standard axioms!
-/

namespace Hajos4Reg

-- ============================================================================
-- Section 1: Core Definitions (SimpleGraph, Degree, Connectivity, Simple Cycles)
-- ============================================================================

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

def deg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  (List.finRange n).countP (fun v => G.adj u v)

def IsFourReg {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u : Fin n, deg G u = 4

def IsTwoReg {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u : Fin n, deg G u = 2

def IsPartialTwoReg {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u : Fin n, deg G u = 0 ∨ deg G u = 2

inductive Reach {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reach G u u
  | step {u v w : Fin n} : G.adj u v = true → Reach G v w → Reach G u w

theorem Reach.trans {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reach.step hadj (ih h2)

theorem Reach.symm {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (h : Reach G u v) : Reach G v u := by
  induction h with
  | refl _ => exact Reach.refl _
  | step hadj _ ih =>
    exact ih.trans (Reach.step (by rw [G.symm]; exact hadj) (Reach.refl _))

def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Reach G u v

def sameEdge {n : Nat} (a b c d : Fin n) : Bool :=
  (a == c && b == d) || (a == d && b == c)

theorem sameEdge_symm_right {n : Nat} (a b u v : Fin n) :
    sameEdge a b u v = sameEdge a b v u := by
  simp only [sameEdge]
  cases a == u <;> cases b == v <;> cases a == v <;> cases b == u <;> rfl

theorem sameEdge_eq_true {n : Nat} {a b u v : Fin n} :
    sameEdge a b u v = true ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp [sameEdge, Bool.or_eq_true, Bool.and_eq_true]

def cycleEdgesAux {n : Nat} (first : Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | [x] => [(x, first)]
  | x :: y :: rest => (x, y) :: cycleEdgesAux first (y :: rest)

def cycleEdges {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | first :: rest => cycleEdgesAux first (first :: rest)

def cycleHasEdge {n : Nat} (cyc : List (Fin n)) (u v : Fin n) : Bool :=
  (cycleEdges cyc).any (fun e => sameEdge e.1 e.2 u v)

theorem cycleHasEdge_symm {n : Nat} (cyc : List (Fin n)) (u v : Fin n) :
    cycleHasEdge cyc u v = cycleHasEdge cyc v u := by
  simp only [cycleHasEdge]
  congr 1
  funext e
  exact sameEdge_symm_right e.1 e.2 u v

def IsSimpleCycle {n : Nat} (G : SimpleGraph n) (cyc : List (Fin n)) : Prop :=
  cyc.length ≥ 3 ∧
  cyc.Nodup ∧
  ∀ e ∈ cycleEdges cyc, G.adj e.1 e.2 = true

def edgeCoverCount {n : Nat} (D : List (List (Fin n))) (u v : Fin n) : Nat :=
  D.countP (fun cyc => cycleHasEdge cyc u v)

def IsCyclePartition {n : Nat} (G : SimpleGraph n) (D : List (List (Fin n))) : Prop :=
  (∀ cyc ∈ D, IsSimpleCycle G cyc) ∧
  (∀ u v : Fin n, G.adj u v = true → edgeCoverCount D u v = 1)

-- ============================================================================
-- Section 2: Structural Lemmas on cycleEdges, Degree in a Simple Cycle, c >= 2
-- ============================================================================

theorem cycleEdgesAux_length {n : Nat} (first : Fin n) :
    ∀ l : List (Fin n), (cycleEdgesAux first l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
    simp only [cycleEdgesAux, List.length_cons]
    have ih := cycleEdgesAux_length first (y :: rest)
    simp only [List.length_cons] at ih
    omega

theorem cycleEdges_length {n : Nat} :
    ∀ cyc : List (Fin n), (cycleEdges cyc).length = cyc.length
  | [] => rfl
  | first :: rest => cycleEdgesAux_length first (first :: rest)

theorem cycleEdgesAux_map_fst {n : Nat} (first : Fin n) :
    ∀ l : List (Fin n), (cycleEdgesAux first l).map Prod.fst = l
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
    simp only [cycleEdgesAux, List.map_cons]
    rw [cycleEdgesAux_map_fst first (y :: rest)]

theorem cycleEdges_map_fst {n : Nat} :
    ∀ cyc : List (Fin n), (cycleEdges cyc).map Prod.fst = cyc
  | [] => rfl
  | first :: rest => cycleEdgesAux_map_fst first (first :: rest)

theorem cycleEdgesAux_map_snd {n : Nat} (first : Fin n) :
    ∀ (x : Fin n) (rest : List (Fin n)),
      (cycleEdgesAux first (x :: rest)).map Prod.snd = rest ++ [first]
  | _, [] => rfl
  | _, y :: rest => by
    simp only [cycleEdgesAux, List.map_cons, List.cons_append]
    rw [cycleEdgesAux_map_snd first y rest]

theorem cycleEdges_map_snd {n : Nat} (first : Fin n) (rest : List (Fin n)) :
    (cycleEdges (first :: rest)).map Prod.snd = rest ++ [first] :=
  cycleEdgesAux_map_snd first first rest

theorem mem_of_mem_cycleEdges_fst {n : Nat} {cyc : List (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ cycleEdges cyc) : e.1 ∈ cyc := by
  rw [← cycleEdges_map_fst cyc]
  exact List.mem_map_of_mem he

theorem mem_of_mem_cycleEdges_snd {n : Nat} {cyc : List (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ cycleEdges cyc) : e.2 ∈ cyc := by
  cases cyc with
  | nil => simp [cycleEdges] at he
  | cons first rest =>
    have hmem : e.2 ∈ (cycleEdges (first :: rest)).map Prod.snd := List.mem_map_of_mem he
    rw [cycleEdges_map_snd] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem cycleHasEdge_false_of_not_mem {n : Nat} {cyc : List (Fin n)} {u v : Fin n}
    (hu : u ∉ cyc) : cycleHasEdge cyc u v = false := by
  cases h : cycleHasEdge cyc u v
  · rfl
  · exfalso
    simp only [cycleHasEdge, List.any_eq_true] at h
    rcases h with ⟨e, he, hsame⟩
    rw [sameEdge_eq_true] at hsame
    rcases hsame with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hu (mem_of_mem_cycleEdges_fst he)
    · exact hu (mem_of_mem_cycleEdges_snd he)

theorem unique_of_map_nodup {α β : Type} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (heq : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, ht_nd⟩
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exfalso; apply ha_not; rw [heq]; exact List.mem_map_of_mem hy
    · exfalso; apply ha_not; rw [← heq]; exact List.mem_map_of_mem hx
    · exact ih ht_nd hx hy

theorem nodup_append_singleton_of_cons {α : Type} {a : α} {t : List α}
    (h : (a :: t).Nodup) : (t ++ [a]).Nodup := by
  rw [List.nodup_cons] at h
  rcases h with ⟨ha, ht⟩
  rw [List.nodup_append]
  refine ⟨ht, by simp, ?_⟩
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy
  intro hEq
  subst hEq
  exact ha hx

theorem cycleEdges_nodup_fst {n : Nat} {cyc : List (Fin n)} (hnd : cyc.Nodup) :
    ((cycleEdges cyc).map Prod.fst).Nodup := by
  rw [cycleEdges_map_fst]; exact hnd

theorem cycleEdges_nodup_snd {n : Nat} {cyc : List (Fin n)} (hnd : cyc.Nodup) :
    ((cycleEdges cyc).map Prod.snd).Nodup := by
  cases cyc with
  | nil => simp [cycleEdges]
  | cons first rest =>
    rw [cycleEdges_map_snd]
    exact nodup_append_singleton_of_cons hnd

theorem cycleEdgesAux_no_rev {n : Nat} (first : Fin n) :
    ∀ (l : List (Fin n)) (a b : Fin n),
      l.Nodup →
      (∀ z, z ∈ l → z = first → l.head? = some first ∧ l.length ≥ 3) →
      (a, b) ∈ cycleEdgesAux first l →
      (b, a) ∈ cycleEdgesAux first l →
      False
  | [], _, _, _, _, h1, _ => by cases h1
  | [x], a, b, _, hlen, h1, h2 => by
    simp only [cycleEdgesAux, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
    have hx : x = first := h2.1.symm.trans h1.2
    have := hlen x (by simp) hx
    simp at this
  | [x, y], a, b, hnd, hlen, h1, h2 => by
    simp only [cycleEdgesAux, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hxy_ne : x ≠ y := hnd.1
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases h2 with ⟨hb2, _⟩ | ⟨_, ha2⟩
      · exact hxy_ne (hb2.symm.trans hb)
      · have hxf : x = first := ha.symm.trans ha2
        have := hlen x (by simp) hxf
        simp at this
    · rcases h2 with ⟨hb2, _⟩ | ⟨hb2, _⟩
      · have hfx : x = first := hb2.symm.trans hb
        have := hlen x (by simp) hfx
        simp at this
      · have hfy : y = first := hb2.symm.trans hb
        have := hlen y (by simp) hfy
        simp at this
  | x :: y :: z :: rest, a, b, hnd, hlen, h1, h2 => by
    have hnd_tail : (y :: z :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hx_not : x ∉ y :: z :: rest := (List.nodup_cons.mp hnd).1
    have hfirst_not_tail : first ∉ y :: z :: rest := by
      intro hf
      have := hlen first (List.mem_cons_of_mem x hf) rfl
      simp only [List.head?_cons, Option.some.injEq] at this
      rw [← this.1] at hf
      exact hx_not hf
    have hlen_tail : ∀ w, w ∈ y :: z :: rest → w = first →
        (y :: z :: rest).head? = some first ∧ (y :: z :: rest).length ≥ 3 := by
      intro w hw hwf
      subst hwf
      exact False.elim (hfirst_not_tail hw)
    change (a, b) ∈ (x, y) :: cycleEdgesAux first (y :: z :: rest) at h1
    change (b, a) ∈ (x, y) :: cycleEdgesAux first (y :: z :: rest) at h2
    rw [List.mem_cons] at h1 h2
    rcases h1 with h1eq | h1t
    · have ha : a = x := (Prod.mk.inj h1eq).1
      have hb : b = y := (Prod.mk.inj h1eq).2
      subst ha; subst hb
      rcases h2 with h2eq | h2t
      · exact hx_not (by rw [← (Prod.mk.inj h2eq).1]; simp)
      · have hsnd : a ∈ (cycleEdgesAux first (b :: z :: rest)).map Prod.snd :=
          List.mem_map_of_mem (f := Prod.snd) h2t
        rw [cycleEdgesAux_map_snd] at hsnd
        simp only [List.mem_append, List.mem_singleton] at hsnd
        rcases hsnd with hxz | hxf
        · exact hx_not (List.mem_cons_of_mem b hxz)
        · have hfirst_in : (b, z) ∈ cycleEdgesAux first (b :: z :: rest) := by
            simp [cycleEdgesAux]
          have hmap_nd : ((cycleEdgesAux first (b :: z :: rest)).map Prod.fst).Nodup := by
            rw [cycleEdgesAux_map_fst]; exact hnd_tail
          have heq := unique_of_map_nodup hmap_nd h2t hfirst_in rfl
          have hzf : z = first := (Prod.mk.inj heq).2.symm.trans hxf
          exact hfirst_not_tail (by rw [hzf]; simp)
    · rcases h2 with h2eq | h2t
      · have hb : b = x := (Prod.mk.inj h2eq).1
        have ha : a = y := (Prod.mk.inj h2eq).2
        subst hb; subst ha
        have hsnd : b ∈ (cycleEdgesAux first (a :: z :: rest)).map Prod.snd :=
          List.mem_map_of_mem (f := Prod.snd) h1t
        rw [cycleEdgesAux_map_snd] at hsnd
        simp only [List.mem_append, List.mem_singleton] at hsnd
        rcases hsnd with hbz | hbf
        · exact hx_not (List.mem_cons_of_mem a hbz)
        · have hfirst_in : (a, z) ∈ cycleEdgesAux first (a :: z :: rest) := by
            simp [cycleEdgesAux]
          have hmap_nd : ((cycleEdgesAux first (a :: z :: rest)).map Prod.fst).Nodup := by
            rw [cycleEdgesAux_map_fst]; exact hnd_tail
          have heq := unique_of_map_nodup hmap_nd h1t hfirst_in rfl
          have hzf : z = first := (Prod.mk.inj heq).2.symm.trans hbf
          exact hfirst_not_tail (by rw [hzf]; simp)
      · exact cycleEdgesAux_no_rev first (y :: z :: rest) a b hnd_tail hlen_tail h1t h2t

theorem cycleEdges_no_rev {n : Nat} {cyc : List (Fin n)} (hL : cyc.length ≥ 3) (hnd : cyc.Nodup)
    {a b : Fin n} (h1 : (a, b) ∈ cycleEdges cyc) (h2 : (b, a) ∈ cycleEdges cyc) : False := by
  cases cyc with
  | nil => simp at hL
  | cons first rest =>
    apply cycleEdgesAux_no_rev first (first :: rest) a b hnd _ h1 h2
    intro z _ _
    exact ⟨rfl, hL⟩

theorem countP_finRange_eq_two {n : Nat} {p : Fin n → Bool} {a b : Fin n}
    (hab : a ≠ b) (hiff : ∀ v : Fin n, p v = true ↔ v = a ∨ v = b) :
    (List.finRange n).countP p = 2 := by
  have hcount : ∀ (M : List (Fin n)), M.Nodup →
      M.countP p = (if a ∈ M then 1 else 0) + (if b ∈ M then 1 else 0) := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons x t ih =>
      intro hndM
      rw [List.nodup_cons] at hndM
      rcases hndM with ⟨hxt, htnd⟩
      rw [List.countP_cons, ih htnd]
      by_cases hxa : x = a
      · subst hxa
        have hpx : p x = true := (hiff x).mpr (Or.inl rfl)
        have hne : b ≠ x := hab.symm
        simp only [hpx, List.mem_cons, true_or, ↓reduceIte, hxt, hne, false_or]
        try omega
      · by_cases hxb : x = b
        · subst hxb
          have hpx : p x = true := (hiff x).mpr (Or.inr rfl)
          have hne : a ≠ x := hab
          simp only [hpx, List.mem_cons, true_or, ↓reduceIte, hxt, hne, false_or]
          try omega
        · have hpx : p x = false := by
            cases hp : p x
            · rfl
            · rcases (hiff x).mp hp with rfl | rfl
              · exact False.elim (hxa rfl)
              · exact False.elim (hxb rfl)
          have hna : a ≠ x := Ne.symm hxa
          have hnb : b ≠ x := Ne.symm hxb
          simp only [hpx, List.mem_cons, hna, hnb, false_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [hcount (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem countP_finRange_eq_zero {n : Nat} {p : Fin n → Bool}
    (h : ∀ v : Fin n, p v = false) : (List.finRange n).countP p = 0 := by
  rw [List.countP_eq_zero]
  intro v _
  simp [h v]

theorem cycle_deg_eq_two {n : Nat} {cyc : List (Fin n)} (hL : cyc.length ≥ 3) (hnd : cyc.Nodup)
    {u : Fin n} (hu : u ∈ cyc) :
    (List.finRange n).countP (fun v => cycleHasEdge cyc u v) = 2 := by
  have h1 : u ∈ (cycleEdges cyc).map Prod.fst := by rw [cycleEdges_map_fst]; exact hu
  rw [List.mem_map] at h1
  rcases h1 with ⟨⟨u1, a⟩, hea, h1eq⟩
  simp only at h1eq
  subst h1eq
  have h2 : u1 ∈ (cycleEdges cyc).map Prod.snd := by
    cases cyc with
    | nil => simp at hL
    | cons f r =>
      rw [cycleEdges_map_snd]
      simp only [List.mem_cons] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hu with rfl | hr
      · exact Or.inr rfl
      · exact Or.inl hr
  rw [List.mem_map] at h2
  rcases h2 with ⟨⟨b, u2⟩, heb, h2eq⟩
  simp only at h2eq
  subst h2eq
  have hab : a ≠ b := by
    intro h
    subst h
    exact cycleEdges_no_rev hL hnd hea heb
  apply countP_finRange_eq_two hab
  intro v
  simp only [cycleHasEdge, List.any_eq_true]
  constructor
  · rintro ⟨e, he, hsame⟩
    rw [sameEdge_eq_true] at hsame
    rcases hsame with ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩
    · have heq := unique_of_map_nodup (cycleEdges_nodup_fst hnd) he hea h1e
      rw [heq] at h2e
      exact Or.inl h2e.symm
    · have heq := unique_of_map_nodup (cycleEdges_nodup_snd hnd) he heb h2e
      rw [heq] at h1e
      exact Or.inr h1e.symm
  · rintro (rfl | rfl)
    · exact ⟨(_, _), hea, sameEdge_eq_true.mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(_, _), heb, sameEdge_eq_true.mpr (Or.inr ⟨rfl, rfl⟩)⟩

theorem cycle_deg_eq_zero {n : Nat} {cyc : List (Fin n)} {u : Fin n} (hu : u ∉ cyc) :
    (List.finRange n).countP (fun v => cycleHasEdge cyc u v) = 0 :=
  countP_finRange_eq_zero (fun _ => cycleHasEdge_false_of_not_mem hu)

theorem cycle_deg_le_two {n : Nat} {cyc : List (Fin n)} (hL : cyc.length ≥ 3) (hnd : cyc.Nodup)
    (u : Fin n) :
    (List.finRange n).countP (fun v => cycleHasEdge cyc u v) ≤ 2 := by
  by_cases hu : u ∈ cyc
  · rw [cycle_deg_eq_two hL hnd hu]; omega
  · rw [cycle_deg_eq_zero hu]; omega

theorem countP_le_of_imp {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp; omega
    · have hq := h a (List.mem_cons_self ..) hp
      simp [hq]; omega

-- THEOREM 1: Every 4-regular simple graph on n >= 1 vertices has c(G) >= 2!
theorem no_one_cycle_four_reg {n : Nat} (hn : n ≥ 1) (G : SimpleGraph n) (h4 : IsFourReg G)
    (D : List (List (Fin n))) (hD : IsCyclePartition G D) : D.length ≥ 2 := by
  let u0 : Fin n := ⟨0, hn⟩
  have hdeg : deg G u0 = 4 := h4 u0
  cases D with
  | nil =>
    have hzero : deg G u0 = 0 := by
      apply countP_finRange_eq_zero
      intro v
      cases hadj : G.adj u0 v
      · rfl
      · have hc := hD.2 u0 v hadj
        simp [edgeCoverCount] at hc
    omega
  | cons c rest =>
    cases rest with
    | nil =>
      have hc : IsSimpleCycle G c := hD.1 c (List.mem_cons_self ..)
      have hle : deg G u0 ≤ (List.finRange n).countP (fun v => cycleHasEdge c u0 v) := by
        apply countP_le_of_imp
        intro v _ hadj
        have hcov := hD.2 u0 v hadj
        simp only [edgeCoverCount, List.countP_cons, List.countP_nil] at hcov
        cases he : cycleHasEdge c u0 v
        · simp [he] at hcov
        · rfl
      have h2 := cycle_deg_le_two hc.1 hc.2.1 u0
      omega
    | cons _ _ => simp

-- ============================================================================
-- Section 3: Sound Boolean Verification Kernel + Sharpness at n=5 (K_5) & n=6 (T_6)
-- ============================================================================

def isNodupBool {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && isNodupBool xs

theorem isNodupBool_sound {n : Nat} : ∀ (l : List (Fin n)), isNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    rw [List.nodup_cons]
    refine ⟨?_, isNodupBool_sound xs h.2⟩
    intro hmem
    have := h.1 x hmem
    simp at this

def checkSimpleCycle {n : Nat} (G : SimpleGraph n) (cyc : List (Fin n)) : Bool :=
  decide (cyc.length ≥ 3) &&
  isNodupBool cyc &&
  (cycleEdges cyc).all (fun e => G.adj e.1 e.2)

theorem checkSimpleCycle_sound {n : Nat} {G : SimpleGraph n} {cyc : List (Fin n)}
    (h : checkSimpleCycle G cyc = true) : IsSimpleCycle G cyc := by
  simp only [checkSimpleCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, isNodupBool_sound cyc h.1.2, h.2⟩

def checkCyclePartition {n : Nat} (G : SimpleGraph n) (D : List (List (Fin n))) : Bool :=
  D.all (fun cyc => checkSimpleCycle G cyc) &&
  (List.finRange n).all (fun u =>
    (List.finRange n).all (fun v =>
      !(G.adj u v) || decide (edgeCoverCount D u v = 1)))

theorem checkCyclePartition_sound {n : Nat} {G : SimpleGraph n} {D : List (List (Fin n))}
    (h : checkCyclePartition G D = true) : IsCyclePartition G D := by
  simp only [checkCyclePartition, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨fun cyc hmem => checkSimpleCycle_sound (h.1 cyc hmem), ?_⟩
  intro u v hadj
  have huv := h.2 u (List.mem_finRange u) v (List.mem_finRange v)
  rcases huv with hf | heq
  · rw [hadj] at hf; cases hf
  · exact heq

def checkFourReg {n : Nat} (G : SimpleGraph n) : Bool :=
  (List.finRange n).all (fun u => decide (deg G u = 4))

theorem checkFourReg_sound {n : Nat} {G : SimpleGraph n} (h : checkFourReg G = true) :
    IsFourReg G := by
  simp only [checkFourReg, List.all_eq_true, decide_eq_true_eq] at h
  intro u
  exact h u (List.mem_finRange u)

-- K_5 (n = 5): complete graph on 5 vertices
def K5 : SimpleGraph 5 where
  adj u v := u != v
  symm u v := by
    have : ∀ a b : Fin 5, (a != b) = (b != a) := by decide
    exact this u v
  loopless u := by simp

def K5_decomp : List (List (Fin 5)) :=
  [[0, 1, 2, 3, 4], [0, 2, 4, 1, 3]]

theorem k5_four_reg : IsFourReg K5 :=
  checkFourReg_sound (by decide)

theorem k5_connected : IsConnected K5 := by
  intro u v
  by_cases h : u = v
  · subst h; exact Reach.refl _
  · exact Reach.step (by simp [K5, h]) (Reach.refl _)

theorem k5_sharp :
    IsFourReg K5 ∧ IsConnected K5 ∧
    (∃ D, IsCyclePartition K5 D ∧ D.length = (5 - 1) / 2) ∧
    (∀ D, IsCyclePartition K5 D → D.length ≥ (5 - 1) / 2) := by
  refine ⟨k5_four_reg, k5_connected, ⟨K5_decomp, checkCyclePartition_sound (by decide), rfl⟩, ?_⟩
  intro D hD
  exact no_one_cycle_four_reg (by omega) K5 k5_four_reg D hD

-- T_6 = K_6 - M (octahedron, n = 6): non-edges are (0,3), (1,4), (2,5)
def T6 : SimpleGraph 6 where
  adj u v := (u != v) && (u.val % 3 != v.val % 3)
  symm u v := by
    have : ∀ a b : Fin 6, ((a != b) && (a.val % 3 != b.val % 3)) =
                          ((b != a) && (b.val % 3 != a.val % 3)) := by decide
    exact this u v
  loopless u := by simp

def T6_decomp : List (List (Fin 6)) :=
  [[0, 1, 2, 4, 3, 5], [0, 2, 3, 1, 5, 4]]

theorem t6_four_reg : IsFourReg T6 :=
  checkFourReg_sound (by decide)

theorem t6_connected : IsConnected T6 := by
  have h0 : ∀ u : Fin 6, Reach T6 u 0 := by
    intro u
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reach.refl _
    | 1 => exact Reach.step (by decide : T6.adj 1 0 = true) (Reach.refl _)
    | 2 => exact Reach.step (by decide : T6.adj 2 0 = true) (Reach.refl _)
    | 3 => exact Reach.step (v := 1) (by decide : T6.adj 3 1 = true)
             (Reach.step (by decide : T6.adj 1 0 = true) (Reach.refl _))
    | 4 => exact Reach.step (by decide : T6.adj 4 0 = true) (Reach.refl _)
    | 5 => exact Reach.step (by decide : T6.adj 5 0 = true) (Reach.refl _)
    | _ + 6 => omega
  intro u v
  exact (h0 u).trans (h0 v).symm

theorem t6_sharp :
    IsFourReg T6 ∧ IsConnected T6 ∧
    (∃ D, IsCyclePartition T6 D ∧ D.length = (6 - 1) / 2) ∧
    (∀ D, IsCyclePartition T6 D → D.length ≥ (6 - 1) / 2) := by
  refine ⟨t6_four_reg, t6_connected, ⟨T6_decomp, checkCyclePartition_sound (by decide), rfl⟩, ?_⟩
  intro D hD
  exact no_one_cycle_four_reg (by omega) T6 t6_four_reg D hD

-- ============================================================================
-- Section 4: Universal Theorem for ALL Hamiltonian 4-Regular Graphs (n=11 or n>=13)
-- ============================================================================

-- Helper: countP partition when q implies p
theorem countP_sub_eq {α : Type} (l : List α) (p q : α → Bool)
    (himp : ∀ x ∈ l, q x = true → p x = true) :
    l.countP (fun x => p x && !q x) + l.countP q = l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have iht := ih (fun x hx => himp x (List.mem_cons_of_mem a hx))
    cases hqa : q a
    · cases hpa : p a <;> simp <;> omega
    · have hpa := himp a (List.mem_cons_self ..) hqa
      simp [hpa]
      omega

theorem cycleHasEdge_imp_adj {n : Nat} {G : SimpleGraph n} {cyc : List (Fin n)}
    (hcyc : IsSimpleCycle G cyc) {u v : Fin n} (he : cycleHasEdge cyc u v = true) :
    G.adj u v = true := by
  simp only [cycleHasEdge, List.any_eq_true] at he
  rcases he with ⟨e, hmem, hsame⟩
  have hadj := hcyc.2.2 e hmem
  rw [sameEdge_eq_true] at hsame
  rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · rw [G.symm]; exact hadj

def removeCycle {n : Nat} (G : SimpleGraph n) (cyc : List (Fin n)) : SimpleGraph n where
  adj u v := G.adj u v && !cycleHasEdge cyc u v
  symm u v := by rw [G.symm u v, cycleHasEdge_symm cyc u v]
  loopless u := by simp [G.loopless u]

theorem deg_removeCycle_mem {n : Nat} {G : SimpleGraph n} {cyc : List (Fin n)}
    (hcyc : IsSimpleCycle G cyc) {u : Fin n} (hu : u ∈ cyc) :
    deg (removeCycle G cyc) u + 2 = deg G u := by
  have hsub := countP_sub_eq (List.finRange n) (fun v => G.adj u v) (fun v => cycleHasEdge cyc u v)
    (fun v _ hv => cycleHasEdge_imp_adj hcyc hv)
  rw [cycle_deg_eq_two hcyc.1 hcyc.2.1 hu] at hsub
  exact hsub

theorem deg_removeCycle_not_mem {n : Nat} {G : SimpleGraph n} {cyc : List (Fin n)}
    (hcyc : IsSimpleCycle G cyc) {u : Fin n} (hu : u ∉ cyc) :
    deg (removeCycle G cyc) u = deg G u := by
  have hsub := countP_sub_eq (List.finRange n) (fun v => G.adj u v) (fun v => cycleHasEdge cyc u v)
    (fun v _ hv => cycleHasEdge_imp_adj hcyc hv)
  rw [cycle_deg_eq_zero hu, Nat.add_zero] at hsub
  exact hsub

-- Helper: map preserves Nodup when f is injective on elements of l
theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    subst this
    exact hnd.1 hb

-- Every Nodup list of length n in Fin n contains every vertex u : Fin n
theorem mem_of_nodup_length_eq {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) (hlen : l.length = n)
    (u : Fin n) : u ∈ l := by
  have hcount_eq : ∀ (L : List (Fin n)), L.Nodup →
      (List.finRange n).countP (fun x => decide (x ∈ L)) = L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro hndL
      rw [List.nodup_cons] at hndL
      rcases hndL with ⟨hat, htnd⟩
      have h1 : ∀ (M : List (Fin n)), M.Nodup →
          M.countP (fun x => decide (x ∈ a :: t)) =
          M.countP (fun x => decide (x ∈ t)) + (if a ∈ M then 1 else 0) := by
        intro M
        induction M with
        | nil => intro _; simp
        | cons y r ihr =>
          intro hndM
          rw [List.nodup_cons] at hndM
          rcases hndM with ⟨hyr, hrnd⟩
          rw [List.countP_cons, List.countP_cons, ihr hrnd]
          by_cases hya : y = a
          · subst hya; simp [hat, hyr]; try omega
          · have hne : a ≠ y := Ne.symm hya
            by_cases hyt : y ∈ t <;> simp [hya, hne, hyt] <;> try omega
      rw [h1 (List.finRange n) (List.nodup_finRange n), ih htnd]
      simp [List.mem_finRange]
  have hc := hcount_eq l hnd
  rw [hlen] at hc
  exact Classical.byContradiction fun hnot => by
    have hlt : ∀ (M : List (Fin n)), u ∈ M → M.countP (fun x => decide (x ∈ l)) < M.length := by
      intro M hmem
      induction M with
      | nil => cases hmem
      | cons y r ih =>
        simp only [List.countP_cons, List.length_cons]
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hr
        · have hle_r := List.countP_le_length (p := fun x => decide (x ∈ l)) (l := r)
          simp [hnot]
          omega
        · have hih := ih hr
          cases decide (y ∈ l) <;> simp <;> omega
    have := hlt (List.finRange n) (List.mem_finRange u)
    rw [List.length_finRange] at this
    omega

-- Pigeonhole principle: any f : Nat → Fin n has a repeat among 0..n!
theorem exists_repeat_fin {n : Nat} (f : Nat → Fin n) :
    ∃ i j : Nat, i < j ∧ j ≤ n ∧ f i = f j :=
  Classical.byContradiction fun hno => by
    have hnd : ((List.range (n + 1)).map f).Nodup := by
      apply nodup_map_of_inj_on List.nodup_range
      intro i hi j hj heq
      rw [List.mem_range] at hi hj
      by_cases hlt : i < j
      · exact False.elim (hno ⟨i, j, hlt, by omega, heq⟩)
      · by_cases hgt : j < i
        · exact False.elim (hno ⟨j, i, hgt, by omega, heq.symm⟩)
        · omega
    have hlen_le : ∀ (L : List (Fin n)), L.Nodup → L.length ≤ n := by
      intro L hndL
      have hcount : ∀ (M : List (Fin n)), M.Nodup →
          (List.finRange n).countP (fun x => decide (x ∈ M)) = M.length := by
        intro M
        induction M with
        | nil => intro _; simp
        | cons a t ih =>
          intro hndM
          rw [List.nodup_cons] at hndM
          rcases hndM with ⟨hat, htnd⟩
          have h1 : ∀ (K : List (Fin n)), K.Nodup →
              K.countP (fun x => decide (x ∈ a :: t)) =
              K.countP (fun x => decide (x ∈ t)) + (if a ∈ K then 1 else 0) := by
            intro K
            induction K with
            | nil => intro _; simp
            | cons y r ihr =>
              intro hndK
              rw [List.nodup_cons] at hndK
              rcases hndK with ⟨hyr, hrnd⟩
              rw [List.countP_cons, List.countP_cons, ihr hrnd]
              by_cases hya : y = a
              · subst hya; simp [hat, hyr]; try omega
              · have hne : a ≠ y := Ne.symm hya
                by_cases hyt : y ∈ t <;> simp [hya, hne, hyt] <;> try omega
          rw [h1 (List.finRange n) (List.nodup_finRange n), ih htnd]
          simp [List.mem_finRange]
      have hc := hcount L hndL
      have hle := List.countP_le_length (p := fun x => decide (x ∈ L)) (l := List.finRange n)
      rw [List.length_finRange] at hle
      omega
    have h1 := hlen_le _ hnd
    rw [List.length_map, List.length_range] at h1
    omega

-- Three distinct neighbors imply deg >= 3
theorem deg_ge_three_of_three_nbs {n : Nat} {G : SimpleGraph n} {w a b c : Fin n}
    (ha : G.adj w a = true) (hb : G.adj w b = true) (hc : G.adj w c = true)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : deg G w ≥ 3 := by
  have h3 : ∀ (M : List (Fin n)), M.Nodup →
      M.countP (fun v => G.adj w v) ≥
        (if a ∈ M then 1 else 0) + (if b ∈ M then 1 else 0) + (if c ∈ M then 1 else 0) := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons x t ih =>
      intro hndM
      rw [List.nodup_cons] at hndM
      rcases hndM with ⟨hxt, htnd⟩
      have iht := ih htnd
      rw [List.countP_cons]
      by_cases hxa : x = a
      · subst hxa
        have h1 : b ≠ x := hab.symm
        have h2 : c ≠ x := hac.symm
        simp only [ha, List.mem_cons, true_or, ↓reduceIte, hxt, h1, h2, false_or]
        omega
      · by_cases hxb : x = b
        · subst hxb
          have h1 : a ≠ x := hab
          have h2 : c ≠ x := hbc.symm
          simp only [hb, List.mem_cons, true_or, ↓reduceIte, hxt, h1, h2, false_or]
          omega
        · by_cases hxc : x = c
          · subst hxc
            have h1 : a ≠ x := hac
            have h2 : b ≠ x := hbc
            simp only [hc, List.mem_cons, true_or, ↓reduceIte, hxt, h1, h2, false_or]
            omega
          · have h1 : a ≠ x := Ne.symm hxa
            have h2 : b ≠ x := Ne.symm hxb
            have h3' : c ≠ x := Ne.symm hxc
            simp only [List.mem_cons, h1, h2, h3', false_or]
            cases G.adj w x <;> simp <;> omega
  have hfin := h3 (List.finRange n) (List.nodup_finRange n)
  simp [List.mem_finRange] at hfin
  exact hfin

theorem exists_other_nb_of_deg_two {n : Nat} {R : SimpleGraph n} {curr prev : Fin n}
    (hdeg : deg R curr = 2) : ∃ nxt : Fin n, R.adj curr nxt = true ∧ nxt ≠ prev :=
  Classical.byContradiction fun hnone => by
    have hle : ∀ (M : List (Fin n)), M.Nodup → M.countP (fun v => R.adj curr v) ≤ 1 := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons x t ih =>
        intro hndM
        rw [List.nodup_cons] at hndM
        rcases hndM with ⟨hxt, htnd⟩
        rw [List.countP_cons]
        cases hadj : R.adj curr x
        · simp; exact ih htnd
        · have hxp : x = prev := Classical.byContradiction fun hne => hnone ⟨x, hadj, hne⟩
          subst hxp
          have hzero : t.countP (fun v => R.adj curr v) = 0 := by
            rw [List.countP_eq_zero]
            intro y hy
            cases hyadj : R.adj curr y
            · simp
            · exfalso
              have hyp : y = x := Classical.byContradiction fun hne => hnone ⟨y, hyadj, hne⟩
              subst hyp
              exact hxt hy
          simp [hzero]
    have := hle (List.finRange n) (List.nodup_finRange n)
    change deg R curr ≤ 1 at this
    omega

-- Deterministic next-neighbor stepping in a partial 2-regular graph
def nextNb {n : Nat} (R : SimpleGraph n) (prev curr : Fin n) : Fin n :=
  match (List.finRange n).find? (fun v => R.adj curr v && (v != prev)) with
  | some v => v
  | none => curr

theorem nextNb_spec {n : Nat} {R : SimpleGraph n} {prev curr : Fin n}
    (hdeg : deg R curr = 2) :
    R.adj curr (nextNb R prev curr) = true ∧ nextNb R prev curr ≠ prev := by
  unfold nextNb
  cases hf : (List.finRange n).find? (fun v => R.adj curr v && (v != prev)) with
  | some v =>
    have hsat := List.find?_some hf
    simp only [Bool.and_eq_true, bne_iff_ne] at hsat
    exact hsat
  | none =>
    exfalso
    rcases exists_other_nb_of_deg_two (prev := prev) hdeg with ⟨w, hw_adj, hw_ne⟩
    have hnone := List.find?_eq_none.mp hf w (List.mem_finRange w)
    simp [hw_adj, hw_ne] at hnone

def walkPair {n : Nat} (R : SimpleGraph n) (u0 u1 : Fin n) : Nat → Fin n × Fin n
  | 0 => (u0, u1)
  | t + 1 =>
    let p := walkPair R u0 u1 t
    (p.2, nextNb R p.1 p.2)

def walkV {n : Nat} (R : SimpleGraph n) (u0 u1 : Fin n) (t : Nat) : Fin n :=
  (walkPair R u0 u1 t).1

theorem deg_eq_two_of_adj {n : Nat} {R : SimpleGraph n} (h2 : IsPartialTwoReg R)
    {u v : Fin n} (hadj : R.adj u v = true) : deg R u = 2 := by
  rcases h2 u with h0 | h2u
  · exfalso
    have hpos : 0 < (List.finRange n).countP (fun w => R.adj u w) :=
      List.countP_pos_iff.mpr ⟨v, List.mem_finRange v, hadj⟩
    change 0 < deg R u at hpos
    omega
  · exact h2u

theorem walkPair_inv {n : Nat} {R : SimpleGraph n} (h2 : IsPartialTwoReg R)
    {u0 u1 : Fin n} (hadj0 : R.adj u0 u1 = true) :
    ∀ t : Nat, R.adj (walkPair R u0 u1 t).1 (walkPair R u0 u1 t).2 = true ∧
               (walkPair R u0 u1 (t + 1)).1 = (walkPair R u0 u1 t).2 ∧
               (walkPair R u0 u1 (t + 1)).2 ≠ (walkPair R u0 u1 t).1 := by
  intro t
  induction t with
  | zero =>
    have hdeg1 : deg R u1 = 2 := deg_eq_two_of_adj h2 (by rw [R.symm]; exact hadj0)
    have hspec := nextNb_spec (prev := u0) hdeg1
    exact ⟨hadj0, rfl, hspec.2⟩
  | succ k ih =>
    have hadjk : R.adj (walkPair R u0 u1 k).1 (walkPair R u0 u1 k).2 = true := ih.1
    have hdeg_mid : deg R (walkPair R u0 u1 k).2 = 2 :=
      deg_eq_two_of_adj h2 (by rw [R.symm]; exact hadjk)
    have hspec1 := nextNb_spec (prev := (walkPair R u0 u1 k).1) hdeg_mid
    have hadj_next : R.adj (walkPair R u0 u1 (k + 1)).1 (walkPair R u0 u1 (k + 1)).2 = true := by
      simp only [walkPair]
      exact hspec1.1
    have hdeg_next : deg R (walkPair R u0 u1 (k + 1)).2 = 2 :=
      deg_eq_two_of_adj h2 (by rw [R.symm]; exact hadj_next)
    have hspec2 := nextNb_spec (prev := (walkPair R u0 u1 (k + 1)).1) hdeg_next
    exact ⟨hadj_next, rfl, hspec2.2⟩

theorem walkV_adj {n : Nat} {R : SimpleGraph n} (h2 : IsPartialTwoReg R)
    {u0 u1 : Fin n} (hadj0 : R.adj u0 u1 = true) (t : Nat) :
    R.adj (walkV R u0 u1 t) (walkV R u0 u1 (t + 1)) = true := by
  have h := walkPair_inv h2 hadj0 t
  simp only [walkV, h.2.1]
  exact h.1

theorem walkV_no_backtrack {n : Nat} {R : SimpleGraph n} (h2 : IsPartialTwoReg R)
    {u0 u1 : Fin n} (hadj0 : R.adj u0 u1 = true) (t : Nat) :
    walkV R u0 u1 (t + 2) ≠ walkV R u0 u1 t := by
  have h1 := walkPair_inv h2 hadj0 t
  have h2' := walkPair_inv h2 hadj0 (t + 1)
  simp only [walkV, h2'.2.1]
  exact h1.2.2

-- Find minimal repeat index j > 0 for walkV
def hasEarlierRepeat {n : Nat} (f : Nat → Fin n) (j : Nat) : Bool :=
  (List.range j).any (fun i => f i == f j)

theorem exists_min_repeat {n : Nat} (f : Nat → Fin n) :
    ∃ j : Nat, j > 0 ∧ hasEarlierRepeat f j = true ∧
      ∀ k : Nat, k < j → hasEarlierRepeat f k = false := by
  have hex : ∃ j : Nat, hasEarlierRepeat f j = true := by
    rcases exists_repeat_fin f with ⟨i, j, hij, _, heq⟩
    refine ⟨j, ?_⟩
    simp only [hasEarlierRepeat, List.any_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨i, hij, heq⟩
  -- Strong induction / well-ordering on witness j
  suffices ∀ m : Nat, (∃ j ≤ m, hasEarlierRepeat f j = true) →
      ∃ j : Nat, j > 0 ∧ hasEarlierRepeat f j = true ∧
        ∀ k < j, hasEarlierRepeat f k = false by
    rcases hex with ⟨j, hj⟩
    exact this j ⟨j, Nat.le_refl j, hj⟩
  intro m
  induction m with
  | zero =>
    rintro ⟨j, hj0, hj⟩
    have : j = 0 := by omega
    subst this
    simp [hasEarlierRepeat] at hj
  | succ m ih =>
    intro hexm
    by_cases hprev : ∃ j ≤ m, hasEarlierRepeat f j = true
    · exact ih hprev
    · rcases hexm with ⟨j, hjm, hj⟩
      have hj_eq : j = m + 1 := Classical.byContradiction fun hne => hprev ⟨j, by omega, hj⟩
      subst hj_eq
      refine ⟨m + 1, by omega, hj, ?_⟩
      intro k hk
      cases hk_val : hasEarlierRepeat f k
      · rfl
      · exfalso; exact hprev ⟨k, by omega, hk_val⟩

-- Helper: edges of (List.range j).map f when f j = f 0
theorem cycleEdgesAux_map_range {n : Nat} (f : Nat → Fin n) (first : Fin n) :
    ∀ (k start : Nat), k ≥ 1 →
      ∀ e ∈ cycleEdgesAux first ((List.range k).map (fun t => f (start + t))),
        (∃ t < k - 1, e = (f (start + t), f (start + t + 1))) ∨
        e = (f (start + k - 1), first)
  | 0, _, hk, _, _ => by omega
  | 1, start, _, e, he => by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      Nat.add_zero, cycleEdgesAux, List.mem_cons, List.not_mem_nil, or_false] at he
    exact Or.inr (by simpa [Nat.add_sub_cancel] using he)
  | k + 2, start, _, e, he => by
    have hsplit : List.range (k + 2) = 0 :: (List.range (k + 1)).map (· + 1) :=
      List.range_succ_eq_map
    rw [hsplit, List.map_cons, List.map_map] at he
    have hmap : (List.range (k + 1)).map ((fun t => f (start + t)) ∘ (· + 1)) =
        (List.range (k + 1)).map (fun t => f ((start + 1) + t)) := by
      congr 1; funext t; simp only [Function.comp_apply]; congr 1; omega
    rw [hmap] at he
    have hsplit2 : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
      List.range_succ_eq_map
    have hnonempty : ∃ y rest, (List.range (k + 1)).map (fun t => f ((start + 1) + t)) = y :: rest ∧
        y = f (start + 1) := by
      rw [hsplit2, List.map_cons]
      exact ⟨f (start + 1 + 0), _, rfl, by congr 1⟩
    rcases hnonempty with ⟨y, rest, hlist, hy⟩
    rw [hlist] at he
    simp only [Nat.add_zero, cycleEdgesAux, List.mem_cons] at he
    rcases he with rfl | hrest
    · exact Or.inl ⟨0, by omega, by simp [hy]⟩
    · rw [← hlist] at hrest
      have ih := cycleEdgesAux_map_range f first (k + 1) (start + 1) (by omega) e hrest
      rcases ih with ⟨t, ht, rfl⟩ | rfl
      · refine Or.inl ⟨t + 1, by omega, ?_⟩
        congr 1 <;> (congr 1; omega)
      · refine Or.inr ?_
        congr 1; congr 1; omega

-- Extract one simple cycle from any nonempty partial 2-regular graph!
theorem extract_cycle_partial_two_reg {n : Nat} {R : SimpleGraph n} (h2 : IsPartialTwoReg R)
    {u0 : Fin n} (hdeg0 : deg R u0 = 2) :
    ∃ C : List (Fin n), IsSimpleCycle R C := by
  have hnb0 : ∃ u1 : Fin n, R.adj u0 u1 = true := by
    have hpos : 0 < (List.finRange n).countP (fun v => R.adj u0 v) := by
      change 0 < deg R u0; omega
    rcases List.countP_pos_iff.mp hpos with ⟨u1, _, hadj⟩
    exact ⟨u1, hadj⟩
  rcases hnb0 with ⟨u1, hadj0⟩
  let f := walkV R u0 u1
  rcases exists_min_repeat f with ⟨j, hj_pos, hj_rep, hj_min⟩
  simp only [hasEarlierRepeat, List.any_eq_true, List.mem_range, beq_iff_eq] at hj_rep
  rcases hj_rep with ⟨i, hij, hfi_eq_fj⟩
  have hi0 : i = 0 := Classical.byContradiction fun hi_ne => by
    have hi_pos : i ≥ 1 := by omega
    have hj_ge2 : j ≥ 2 := by omega
    have h_nb1 : R.adj (f i) (f (i - 1)) = true := by
      rw [R.symm]
      have hstep := walkV_adj h2 hadj0 (i - 1)
      have heq : i - 1 + 1 = i := by omega
      rw [heq] at hstep; exact hstep
    have h_nb2 : R.adj (f i) (f (i + 1)) = true := walkV_adj h2 hadj0 i
    have h_nb3 : R.adj (f i) (f (j - 1)) = true := by
      rw [hfi_eq_fj, R.symm]
      have hstep := walkV_adj h2 hadj0 (j - 1)
      have heq : j - 1 + 1 = j := by omega
      rw [heq] at hstep; exact hstep
    have hdeg_fi : deg R (f i) = 2 := deg_eq_two_of_adj h2 h_nb2
    have h12 : f (i - 1) ≠ f (i + 1) := by
      have hnb := walkV_no_backtrack h2 hadj0 (i - 1)
      have heq : i - 1 + 2 = i + 1 := by omega
      rw [heq] at hnb
      exact Ne.symm hnb
    have h13 : f (i - 1) ≠ f (j - 1) := by
      intro heq
      have hmin := hj_min (j - 1) (by omega)
      simp only [hasEarlierRepeat, List.any_eq_false, List.mem_range, beq_iff_eq] at hmin
      exact hmin (i - 1) (by omega) heq
    have h23 : f (i + 1) ≠ f (j - 1) := by
      intro heq
      by_cases hlt : i + 1 < j - 1
      · have hmin := hj_min (j - 1) (by omega)
        simp only [hasEarlierRepeat, List.any_eq_false, List.mem_range, beq_iff_eq] at hmin
        exact hmin (i + 1) hlt heq
      · by_cases hgt : j - 1 < i + 1
        · have hji : j = i + 1 := by omega
          rw [hji] at hfi_eq_fj
          have hadj_loop := walkV_adj h2 hadj0 i
          change R.adj (f i) (f (i + 1)) = true at hadj_loop
          rw [← hfi_eq_fj, R.loopless] at hadj_loop
          cases hadj_loop
        · have hji2 : j = i + 2 := by omega
          rw [hji2] at hfi_eq_fj
          exact walkV_no_backtrack h2 hadj0 i hfi_eq_fj.symm
    have hge3 := deg_ge_three_of_three_nbs h_nb1 h_nb2 h_nb3 h12 h13 h23
    omega
  subst hi0
  have hj_ge3 : j ≥ 3 := Classical.byContradiction fun hlt3 => by
    have hcases : j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl
    · have hadj1 := walkV_adj h2 hadj0 0
      change R.adj (f 0) (f 1) = true at hadj1
      rw [← hfi_eq_fj, R.loopless] at hadj1
      cases hadj1
    · exact walkV_no_backtrack h2 hadj0 0 hfi_eq_fj.symm
  let C : List (Fin n) := (List.range j).map f
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [C, hj_ge3]
  · apply nodup_map_of_inj_on List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    by_cases hlt : a < b
    · exfalso
      have hmin := hj_min b hb
      simp only [hasEarlierRepeat, List.any_eq_false, List.mem_range, beq_iff_eq] at hmin
      exact hmin a hlt heq
    · by_cases hgt : b < a
      · exfalso
        have hmin := hj_min a ha
        simp only [hasEarlierRepeat, List.any_eq_false, List.mem_range, beq_iff_eq] at hmin
        exact hmin b hgt heq.symm
      · omega
  · intro e he
    have hrange_split : List.range j = 0 :: (List.range (j - 1)).map (· + 1) := by
      have : j = (j - 1) + 1 := by omega
      conv => lhs; rw [this]
      exact List.range_succ_eq_map
    have hC_eq : C = f 0 :: ((List.range (j - 1)).map (fun t => f (t + 1))) := by
      simp only [C, hrange_split, List.map_cons, List.map_map]; rfl
    have he' : e ∈ cycleEdgesAux (f 0) C := by
      cases hC : C with
      | nil => simp [C] at hC; omega
      | cons first rest =>
        have hf0 : first = f 0 := by
          rw [hC_eq] at hC
          exact (List.cons.inj hC).1.symm
        rw [hC, cycleEdges] at he
        rw [hf0] at he ⊢
        exact he
    have hcases := cycleEdgesAux_map_range f (f 0) j 0 (by omega) e (by simpa [C] using he')
    rcases hcases with ⟨t, _, rfl⟩ | rfl
    · simpa [Nat.zero_add] using walkV_adj h2 hadj0 t
    · have hstep := walkV_adj h2 hadj0 (j - 1)
      have heqj : j - 1 + 1 = j := by omega
      rw [heqj] at hstep
      simpa [Nat.zero_add, hfi_eq_fj] using hstep

def activeCount {n : Nat} (R : SimpleGraph n) : Nat :=
  (List.finRange n).countP (fun u => decide (deg R u = 2))

theorem activeCount_le_n {n : Nat} (R : SimpleGraph n) : activeCount R ≤ n := by
  have h := List.countP_le_length (p := fun u => decide (deg R u = 2)) (l := List.finRange n)
  rw [List.length_finRange] at h
  exact h

theorem activeCount_removeCycle {n : Nat} {R : SimpleGraph n} (h2 : IsPartialTwoReg R)
    {C : List (Fin n)} (hC : IsSimpleCycle R C) :
    activeCount (removeCycle R C) + C.length = activeCount R := by
  -- Every vertex u ∈ C had deg R u = 2 and now has deg (removeCycle R C) u = 0.
  -- Every vertex u ∉ C keeps the same degree.
  have hmem_deg2 : ∀ u ∈ C, deg R u = 2 := by
    intro u hu
    have h1 : u ∈ (cycleEdges C).map Prod.fst := by rw [cycleEdges_map_fst]; exact hu
    rw [List.mem_map] at h1
    rcases h1 with ⟨e, he, rfl⟩
    exact deg_eq_two_of_adj h2 (hC.2.2 e he)
  have hiff : ∀ u : Fin n,
      (decide (deg (removeCycle R C) u = 2) = true) ↔
      (decide (deg R u = 2) = true ∧ u ∉ C) := by
    intro u
    simp only [decide_eq_true_eq]
    by_cases hu : u ∈ C
    · have hd := deg_removeCycle_mem hC hu
      have hd2 := hmem_deg2 u hu
      constructor
      · intro h; omega
      · intro h; exact False.elim (h.2 hu)
    · rw [deg_removeCycle_not_mem hC hu]
      exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩
  -- Compare counts over any Nodup list M
  have hsub := countP_sub_eq (List.finRange n)
    (fun u => decide (deg R u = 2))
    (fun u => decide (u ∈ C))
    (fun u _ hu => by simp only [decide_eq_true_eq] at hu ⊢; exact hmem_deg2 u hu)
  have hpred_eq : (List.finRange n).countP (fun u => decide (deg (removeCycle R C) u = 2)) =
      (List.finRange n).countP (fun u => decide (deg R u = 2) && !decide (u ∈ C)) := by
    congr 1; funext u
    cases h1 : decide (deg (removeCycle R C) u = 2)
    · cases h2' : decide (deg R u = 2) && !decide (u ∈ C)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2'
        have := (hiff u).mpr h2'
        rw [h1] at this; cases this
    · have ⟨h2a, h2b⟩ := (hiff u).mp h1
      simp [h2a, h2b]
  have hC_cnt : (List.finRange n).countP (fun u => decide (u ∈ C)) = C.length := by
    have hcount : ∀ (L : List (Fin n)), L.Nodup →
        (List.finRange n).countP (fun x => decide (x ∈ L)) = L.length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a t ih =>
        intro hndL
        rw [List.nodup_cons] at hndL
        rcases hndL with ⟨hat, htnd⟩
        have h1 : ∀ (K : List (Fin n)), K.Nodup →
            K.countP (fun x => decide (x ∈ a :: t)) =
            K.countP (fun x => decide (x ∈ t)) + (if a ∈ K then 1 else 0) := by
          intro K
          induction K with
          | nil => intro _; simp
          | cons y r ihr =>
            intro hndK
            rw [List.nodup_cons] at hndK
            rcases hndK with ⟨hyr, hrnd⟩
            rw [List.countP_cons, List.countP_cons, ihr hrnd]
            by_cases hya : y = a
            · subst hya; simp [hat, hyr]; try omega
            · have hne : a ≠ y := Ne.symm hya
              by_cases hyt : y ∈ t <;> simp [hya, hne, hyt] <;> try omega
        rw [h1 (List.finRange n) (List.nodup_finRange n), ih htnd]
        simp [List.mem_finRange]
    exact hcount C hC.2.1
  unfold activeCount
  rw [hpred_eq, ← hC_cnt]
  exact hsub

theorem removeCycle_partial_two_reg {n : Nat} {R : SimpleGraph n} (h2 : IsPartialTwoReg R)
    {C : List (Fin n)} (hC : IsSimpleCycle R C) : IsPartialTwoReg (removeCycle R C) := by
  intro u
  by_cases hu : u ∈ C
  · have h1 : u ∈ (cycleEdges C).map Prod.fst := by rw [cycleEdges_map_fst]; exact hu
    rw [List.mem_map] at h1
    rcases h1 with ⟨e, he, rfl⟩
    have hd2 := deg_eq_two_of_adj h2 (hC.2.2 e he)
    have hsub := deg_removeCycle_mem hC hu
    left; omega
  · rw [deg_removeCycle_not_mem hC hu]
    exact h2 u

theorem isCyclePartition_cons_removeCycle {n : Nat} {G : SimpleGraph n} {C : List (Fin n)}
    (hC : IsSimpleCycle G C) {D : List (List (Fin n))}
    (hD : IsCyclePartition (removeCycle G C) D) :
    IsCyclePartition G (C :: D) := by
  refine ⟨?_, ?_⟩
  · intro cyc hmem
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmemD
    · exact hC
    · have hc := hD.1 cyc hmemD
      refine ⟨hc.1, hc.2.1, fun e he => ?_⟩
      have hadj := hc.2.2 e he
      simp only [removeCycle, Bool.and_eq_true] at hadj
      exact hadj.1
  · intro u v hadj
    simp only [edgeCoverCount, List.countP_cons]
    cases hce : cycleHasEdge C u v
    · have hadj' : (removeCycle G C).adj u v = true := by simp [removeCycle, hadj, hce]
      have hcov := hD.2 u v hadj'
      simp only [edgeCoverCount] at hcov
      simp [hcov]
    · -- No cycle in D can use edge (u, v) because (removeCycle G C).adj u v = false!
      have hzero : D.countP (fun cyc => cycleHasEdge cyc u v) = 0 := by
        rw [List.countP_eq_zero]
        intro cyc hmemD
        cases huse : cycleHasEdge cyc u v
        · simp
        · exfalso
          have hadj' := cycleHasEdge_imp_adj (hD.1 cyc hmemD) huse
          simp [removeCycle, hce] at hadj'
      simp [hzero]

theorem partial_two_reg_decomp_aux {n : Nat} :
    ∀ (bound : Nat) (R : SimpleGraph n), IsPartialTwoReg R → activeCount R ≤ bound →
      ∃ D : List (List (Fin n)), IsCyclePartition R D ∧ 3 * D.length ≤ activeCount R := by
  intro bound
  induction bound with
  | zero =>
    intro R h2 hle
    have hzero : activeCount R = 0 := by omega
    refine ⟨[], ⟨fun _ h => False.elim (List.not_mem_nil h), ?_⟩, by simp⟩
    intro u v hadj
    exfalso
    have hdeg2 := deg_eq_two_of_adj h2 hadj
    have hpos : 0 < activeCount R :=
      List.countP_pos_iff.mpr ⟨u, List.mem_finRange u, by simp [hdeg2]⟩
    omega
  | succ b ih =>
    intro R h2 hle
    by_cases hzero : activeCount R = 0
    · refine ⟨[], ⟨fun _ h => False.elim (List.not_mem_nil h), ?_⟩, by simp⟩
      intro u v hadj
      exfalso
      have hdeg2 := deg_eq_two_of_adj h2 hadj
      have hpos : 0 < activeCount R :=
        List.countP_pos_iff.mpr ⟨u, List.mem_finRange u, by simp [hdeg2]⟩
      omega
    · have hpos : 0 < activeCount R := by omega
      rcases List.countP_pos_iff.mp hpos with ⟨u0, _, hdeg0⟩
      simp only [decide_eq_true_eq] at hdeg0
      rcases extract_cycle_partial_two_reg h2 hdeg0 with ⟨C, hC⟩
      have h2' : IsPartialTwoReg (removeCycle R C) := removeCycle_partial_two_reg h2 hC
      have hact := activeCount_removeCycle h2 hC
      have hC3 : C.length ≥ 3 := hC.1
      have hle' : activeCount (removeCycle R C) ≤ b := by omega
      rcases ih (removeCycle R C) h2' hle' with ⟨D', hD', hlen'⟩
      refine ⟨C :: D', isCyclePartition_cons_removeCycle hC hD', ?_⟩
      simp only [List.length_cons]
      omega

theorem two_reg_cycle_decomp {n : Nat} (R : SimpleGraph n) (h2 : IsTwoReg R) :
    ∃ D : List (List (Fin n)), IsCyclePartition R D ∧ 3 * D.length ≤ n := by
  have hp : IsPartialTwoReg R := fun u => Or.inr (h2 u)
  rcases partial_two_reg_decomp_aux n R hp (activeCount_le_n R) with ⟨D, hD, hlen⟩
  exact ⟨D, hD, Nat.le_trans hlen (activeCount_le_n R)⟩

-- THEOREM 3: ALL Hamiltonian simple 4-regular graphs of order n = 11 or n >= 13
-- strictly beat Hajos' bound: c(G) <= 1 + n / 3 <= floor((n - 1) / 2) - 1!
theorem hamiltonian_four_reg_strict_hajos {n : Nat}
    (hn : n = 11 ∨ n ≥ 13)
    (G : SimpleGraph n) (h4 : IsFourReg G)
    (H : List (Fin n)) (hH : IsSimpleCycle G H) (hHlen : H.length = n) :
    ∃ D : List (List (Fin n)), IsCyclePartition G D ∧ D.length ≤ (n - 1) / 2 - 1 := by
  let R := removeCycle G H
  have h2R : IsTwoReg R := by
    intro u
    have hu : u ∈ H := mem_of_nodup_length_eq hH.2.1 hHlen u
    have hsub : deg R u + 2 = deg G u := deg_removeCycle_mem hH hu
    have hdeg4 := h4 u
    omega
  rcases two_reg_cycle_decomp R h2R with ⟨D', hD', h3len⟩
  refine ⟨H :: D', isCyclePartition_cons_removeCycle hH hD', ?_⟩
  simp only [List.length_cons]
  omega

-- ============================================================================
-- Section 5: Universal 2-Edge-Cut Obstruction Theorem + Exact n=10 Witness (c = 3 < 4)
-- ============================================================================

-- Every simple cycle containing a vertex in S=true and a vertex in S=false
-- has at least one edge from true->false AND at least one edge from false->true!
theorem cycle_has_both_crossings {n : Nat} {cyc : List (Fin n)}
    (S : Fin n → Bool) {a b : Fin n} (ha : a ∈ cyc) (hb : b ∈ cyc)
    (hSa : S a = true) (hSb : S b = false) :
    (∃ e ∈ cycleEdges cyc, S e.1 = true ∧ S e.2 = false) ∧
    (∃ e ∈ cycleEdges cyc, S e.1 = false ∧ S e.2 = true) := by
  have hex_tf : ∀ (P : Fin n → Bool) {x y : Fin n},
      x ∈ cyc → y ∈ cyc → P x = true → P y = false →
      ∃ e ∈ cycleEdges cyc, P e.1 = true ∧ P e.2 = false := by
    intro P x y hx hy hPx hPy
    cases cyc with
    | nil => cases hx
    | cons first rest =>
      by_cases hpf : P first = false
      · have haux : ∀ (l : List (Fin n)), (∃ u ∈ l, P u = true) →
            ∃ e ∈ cycleEdgesAux first l, P e.1 = true ∧ P e.2 = false := by
          intro l
          induction l with
          | nil => rintro ⟨_, h, _⟩; cases h
          | cons u r ih =>
            rintro ⟨w, hw, hpw⟩
            cases r with
            | nil =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              subst hw
              exact ⟨(w, first), by simp [cycleEdgesAux], hpw, hpf⟩
            | cons v t =>
              by_cases hrt : ∃ z ∈ v :: t, P z = true
              · rcases ih hrt with ⟨e, he, h1, h2⟩
                exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
              · have hpu : P u = true := by
                  rw [List.mem_cons] at hw
                  rcases hw with rfl | hwr
                  · exact hpw
                  · exact False.elim (hrt ⟨w, hwr, hpw⟩)
                have hpv : P v = false := by
                  cases h : P v
                  · rfl
                  · exact False.elim (hrt ⟨v, List.mem_cons_self .., h⟩)
                exact ⟨(u, v), by simp [cycleEdgesAux], hpu, hpv⟩
        exact haux (first :: rest) ⟨x, hx, hPx⟩
      · have hpf_t : P first = true := by cases h : P first <;> simp_all
        have hwalk : ∀ (u : Fin n) (r : List (Fin n)), P u = true → (∃ w ∈ u :: r, P w = false) →
            ∃ e ∈ cycleEdgesAux first (u :: r), P e.1 = true ∧ P e.2 = false := by
          intro u r
          induction r generalizing u with
          | nil =>
            intro hpu ⟨w, hw, hpw⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            subst hw; rw [hpu] at hpw; cases hpw
          | cons v t ih =>
            intro hpu ⟨w, hw, hpw⟩
            by_cases hpv : P v = false
            · exact ⟨(u, v), by simp [cycleEdgesAux], hpu, hpv⟩
            · have hpv_t : P v = true := by cases h : P v <;> simp_all
              have hwt : w ∈ v :: t := by
                rw [List.mem_cons] at hw
                rcases hw with rfl | hwr
                · rw [hpu] at hpw; cases hpw
                · exact hwr
              rcases ih v hpv_t ⟨w, hwt, hpw⟩ with ⟨e, he, h1, h2⟩
              exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
        exact hwalk first rest hpf_t ⟨y, hy, hPy⟩
  refine ⟨hex_tf S ha hb hSa hSb, ?_⟩
  rcases hex_tf (fun v => !S v) hb ha (by simp [hSb]) (by simp [hSa]) with ⟨e, he, h1, h2⟩
  simp only [Bool.not_eq_true', Bool.not_eq_false'] at h1 h2
  exact ⟨e, he, h1, h2⟩

-- THEOREM 4: Every 4-regular simple graph with a <=2-edge-cut requires >= 3 cycles!
theorem two_edge_cut_c_ge_three {n : Nat} (G : SimpleGraph n) (h4 : IsFourReg G)
    (S : Fin n → Bool) {a b : Fin n} (hSa : S a = true) (hSb : S b = false)
    {u1 v1 u2 v2 : Fin n}
    (hcut : ∀ u v : Fin n, G.adj u v = true → S u = true → S v = false →
      (u = u1 ∧ v = v1) ∨ (u = u2 ∧ v = v2))
    (D : List (List (Fin n))) (hD : IsCyclePartition G D) : D.length ≥ 3 := by
  have hn : n ≥ 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hge2 := no_one_cycle_four_reg hn G h4 D hD
  exact Classical.byContradiction fun hlt3 => by
    have hlen2 : D.length = 2 := by omega
    match D, hlen2 with
    | [C1, C2], _ =>
      have hC1 : IsSimpleCycle G C1 := hD.1 C1 (by simp)
      have hC2 : IsSimpleCycle G C2 := hD.1 C2 (by simp)
      have hmem_both : ∀ w : Fin n, w ∈ C1 ∧ w ∈ C2 := by
        intro w
        have hcov : deg G w ≤
            (List.finRange n).countP (fun v => cycleHasEdge C1 w v) +
            (List.finRange n).countP (fun v => cycleHasEdge C2 w v) := by
          have hsum : ∀ (M : List (Fin n)),
              M.countP (fun v => G.adj w v) ≤
              M.countP (fun v => cycleHasEdge C1 w v) + M.countP (fun v => cycleHasEdge C2 w v) := by
            intro M
            induction M with
            | nil => simp
            | cons x t ih =>
              simp only [List.countP_cons]
              cases hadj : G.adj w x
              · simp; omega
              · have hec := hD.2 w x hadj
                simp only [edgeCoverCount, List.countP_cons, List.countP_nil] at hec
                cases hc1 : cycleHasEdge C1 w x <;> cases hc2 : cycleHasEdge C2 w x <;>
                  simp [hc1, hc2] at hec ⊢ <;> omega
          exact hsum (List.finRange n)
        have hdeg4 := h4 w
        have hd1 := cycle_deg_le_two hC1.1 hC1.2.1 w
        have hd2 := cycle_deg_le_two hC2.1 hC2.2.1 w
        exact ⟨Classical.byContradiction fun hnot1 => by rw [cycle_deg_eq_zero hnot1] at hcov; omega,
               Classical.byContradiction fun hnot2 => by rw [cycle_deg_eq_zero hnot2] at hcov; omega⟩
      rcases cycle_has_both_crossings S (hmem_both a).1 (hmem_both b).1 hSa hSb with
        ⟨⟨e1, he1, h1t, h1f⟩, ⟨e2, he2, h2f, h2t⟩⟩
      rcases cycle_has_both_crossings S (hmem_both a).2 (hmem_both b).2 hSa hSb with
        ⟨⟨e3, he3, h3t, h3f⟩, _⟩
      have hadj1 : G.adj e1.1 e1.2 = true := hC1.2.2 e1 he1
      have hadj2 : G.adj e2.2 e2.1 = true := by rw [G.symm]; exact hC1.2.2 e2 he2
      have hadj3 : G.adj e3.1 e3.2 = true := hC2.2.2 e3 he3
      have hne12 : ¬(e1.1 = e2.2 ∧ e1.2 = e2.1) := by
        rintro ⟨h1, h2⟩
        have he1' : (e2.2, e2.1) ∈ cycleEdges C1 := by rwa [← h1, ← h2]
        exact cycleEdges_no_rev hC1.1 hC1.2.1 he1' he2
      have hc1_e1 : cycleHasEdge C1 e1.1 e1.2 = true := by
        simp only [cycleHasEdge, List.any_eq_true]
        exact ⟨e1, he1, sameEdge_eq_true.mpr (Or.inl ⟨rfl, rfl⟩)⟩
      have hc1_e2 : cycleHasEdge C1 e2.2 e2.1 = true := by
        simp only [cycleHasEdge, List.any_eq_true]
        exact ⟨e2, he2, sameEdge_eq_true.mpr (Or.inr ⟨rfl, rfl⟩)⟩
      have hc2_e3 : cycleHasEdge C2 e3.1 e3.2 = true := by
        simp only [cycleHasEdge, List.any_eq_true]
        exact ⟨e3, he3, sameEdge_eq_true.mpr (Or.inl ⟨rfl, rfl⟩)⟩
      have hm1 := hcut e1.1 e1.2 hadj1 h1t h1f
      have hm2 := hcut e2.2 e2.1 hadj2 h2t h2f
      have hm3 := hcut e3.1 e3.2 hadj3 h3t h3f
      have hc1_e3 : cycleHasEdge C1 e3.1 e3.2 = true := by
        rcases hm1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hm2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact False.elim (hne12 ⟨ha1.trans ha2.symm, hb1.trans hb2.symm⟩)
        · rcases hm3 with ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
          · rwa [ha3, hb3, ← ha1, ← hb1]
          · rwa [ha3, hb3, ← ha2, ← hb2]
        · rcases hm3 with ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
          · rwa [ha3, hb3, ← ha2, ← hb2]
          · rwa [ha3, hb3, ← ha1, ← hb1]
        · exact False.elim (hne12 ⟨ha1.trans ha2.symm, hb1.trans hb2.symm⟩)
      have hcov3 := hD.2 e3.1 e3.2 hadj3
      simp only [edgeCoverCount, List.countP_cons, List.countP_nil, hc1_e3, hc2_e3] at hcov3
      omega

-- Exact n = 10 witness: two copies of K_5 - e joined by two bridge edges (3,5) and (4,6)
def G10_K5eRing : SimpleGraph 10 where
  adj u v :=
    let a := u.val
    let b := v.val
    (a != b) && (
      (a < 5 && b < 5 && !((a == 3 && b == 4) || (a == 4 && b == 3))) ||
      (a ≥ 5 && b ≥ 5 && !((a == 5 && b == 6) || (a == 6 && b == 5))) ||
      (a == 3 && b == 5) || (a == 5 && b == 3) ||
      (a == 4 && b == 6) || (a == 6 && b == 4)
    )
  symm u v := by
    have : ∀ a b : Fin 10,
      ((a.val != b.val) && (
        (a.val < 5 && b.val < 5 && !((a.val == 3 && b.val == 4) || (a.val == 4 && b.val == 3))) ||
        (a.val ≥ 5 && b.val ≥ 5 && !((a.val == 5 && b.val == 6) || (a.val == 6 && b.val == 5))) ||
        (a.val == 3 && b.val == 5) || (a.val == 5 && b.val == 3) ||
        (a.val == 4 && b.val == 6) || (a.val == 6 && b.val == 4))) =
      ((b.val != a.val) && (
        (b.val < 5 && a.val < 5 && !((b.val == 3 && a.val == 4) || (b.val == 4 && a.val == 3))) ||
        (b.val ≥ 5 && a.val ≥ 5 && !((b.val == 5 && a.val == 6) || (b.val == 6 && a.val == 5))) ||
        (b.val == 3 && a.val == 5) || (b.val == 5 && a.val == 3) ||
        (b.val == 4 && a.val == 6) || (b.val == 6 && a.val == 4))) := by decide
    exact this u v
  loopless u := by simp

def G10_decomp : List (List (Fin 10)) :=
  [[0, 1, 2, 3, 5, 7, 8, 9, 6, 4], [0, 2, 4, 1, 3], [5, 8, 6, 7, 9]]

theorem n10_witness_four_reg : IsFourReg G10_K5eRing :=
  checkFourReg_sound (by decide)

theorem n10_witness_exact_c3 :
    IsFourReg G10_K5eRing ∧
    (∃ D, IsCyclePartition G10_K5eRing D ∧ D.length = 3) ∧
    (∀ D, IsCyclePartition G10_K5eRing D → D.length ≥ 3) := by
  refine ⟨n10_witness_four_reg, ⟨G10_decomp, checkCyclePartition_sound (by decide), rfl⟩, ?_⟩
  intro D hD
  let S : Fin 10 → Bool := fun v => decide (v.val < 5)
  have hcut : ∀ u v : Fin 10, G10_K5eRing.adj u v = true → S u = true → S v = false →
      (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 6) := by decide
  exact two_edge_cut_c_ge_three G10_K5eRing n10_witness_four_reg S
    (a := 0) (b := 5) (by decide) (by decide) hcut D hD

-- ============================================================================
-- Section 6: Universal Exhaustive Non-Sharpness on Fin 7 and Fin 8
-- (Proves ∀ G : SimpleGraph n, IsFourReg G → ∃ D, IsCyclePartition G D ∧ D.length = 2
--  for BOTH n = 7 and n = 8, using isomorphism normalization + kernel decide!)
-- ============================================================================

-- 6.1 Graph isomorphism invariance of IsFourReg and IsCyclePartition
def relabelGraph {n : Nat} (G : SimpleGraph n) (g : Fin n → Fin n) : SimpleGraph n where
  adj u v := G.adj (g u) (g v)
  symm u v := G.symm (g u) (g v)
  loopless u := G.loopless (g u)

theorem cycleEdgesAux_map {k n : Nat} (g : Fin k → Fin n) (first : Fin k) :
    ∀ l : List (Fin k),
      cycleEdgesAux (g first) (l.map g) = (cycleEdgesAux first l).map (fun e => (g e.1, g e.2))
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    change (g x, g y) :: cycleEdgesAux (g first) ((y :: rest).map g) =
      (g x, g y) :: (cycleEdgesAux first (y :: rest)).map (fun e => (g e.1, g e.2))
    rw [cycleEdgesAux_map g first (y :: rest)]

theorem cycleEdges_map {k n : Nat} (g : Fin k → Fin n) :
    ∀ cyc : List (Fin k),
      cycleEdges (cyc.map g) = (cycleEdges cyc).map (fun e => (g e.1, g e.2))
  | [] => rfl
  | first :: rest => by
    change cycleEdgesAux (g first) ((first :: rest).map g) =
      (cycleEdgesAux first (first :: rest)).map (fun e => (g e.1, g e.2))
    exact cycleEdgesAux_map g first (first :: rest)

theorem cycleHasEdge_map_bij {n : Nat} {f g : Fin n → Fin n}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (cyc : List (Fin n)) (u v : Fin n) :
    cycleHasEdge (cyc.map g) u v = cycleHasEdge cyc (f u) (f v) := by
  simp only [cycleHasEdge, cycleEdges_map, List.any_map]
  congr 1; funext e; simp only [Function.comp_apply, sameEdge]
  have heq : ∀ x y : Fin n, (g x == y) = (x == f y) := by
    intro x y
    cases h1 : (g x == y)
    · cases h2 : (x == f y)
      · rfl
      · exfalso
        simp only [beq_iff_eq] at h2
        have : g x = y := by rw [h2, hgf]
        simp [this] at h1
    · simp only [beq_iff_eq] at h1
      have : x = f y := by rw [← h1, hfg]
      simp [this]
  rw [heq e.1 u, heq e.2 v, heq e.1 v, heq e.2 u]

theorem countP_finRange_bij {n : Nat} {f g : Fin n → Fin n}
    (hfg : ∀ x, f (g x) = x) (_hgf : ∀ x, g (f x) = x) (p : Fin n → Bool) :
    (List.finRange n).countP (fun v => p (g v)) = (List.finRange n).countP p := by
  have h1 : (List.finRange n).countP (fun v => p (g v)) =
      ((List.finRange n).map g).countP p := by
    rw [List.countP_map]; rfl
  rw [h1]
  have hnd : ((List.finRange n).map g).Nodup :=
    nodup_map_of_inj_on (List.nodup_finRange n) (fun x _ y _ hxy => by
      have := congrArg f hxy; rwa [hfg, hfg] at this)
  have hlen : ((List.finRange n).map g).length = n := by simp
  -- Any two Nodup lists of length n in Fin n have the same countP p!
  have hperm_cnt : ∀ (L : List (Fin n)), L.Nodup → L.length = n →
      L.countP p = (List.finRange n).countP p := by
    intro L hndL hlenL
    have hall : ∀ x : Fin n, x ∈ L := mem_of_nodup_length_eq hndL hlenL
    have hsub : ∀ (A B : List (Fin n)), A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) →
        A.countP p = B.countP p := by
      intro A
      induction A with
      | nil =>
        intro B _ _ hiff
        cases B with
        | nil => rfl
        | cons b _ => exfalso; exact List.not_mem_nil ((hiff b).mpr (List.mem_cons_self ..))
      | cons a t ih =>
        intro B hndA hndB hiff
        rw [List.nodup_cons] at hndA
        have haB : a ∈ B := (hiff a).mp (List.mem_cons_self ..)
        -- Split B around a using B.erase a
        have herase_cnt : ∀ (M : List (Fin n)), M.Nodup → a ∈ M →
            M.countP p = (M.erase a).countP p + (if p a then 1 else 0) := by
          intro M
          induction M with
          | nil => intro _ h; cases h
          | cons y r ihr =>
            intro hndM haM
            rw [List.nodup_cons] at hndM
            rw [List.mem_cons] at haM
            by_cases hya : y = a
            · subst hya
              simp [List.erase_cons_head, List.countP_cons]
            · have ha_r : a ∈ r := by rcases haM with rfl | hr; exact False.elim (hya rfl); exact hr
              have hne : (y == a) = false := beq_false_of_ne hya
              rw [List.erase_cons_tail (by simp [hne]), List.countP_cons, List.countP_cons, ihr hndM.2 ha_r]
              cases p y <;> cases p a <;> simp <;> try omega
        have herase_nd : (B.erase a).Nodup := hndB.erase a
        have herase_iff : ∀ x, x ∈ t ↔ x ∈ B.erase a := by
          intro x
          rw [hndB.mem_erase_iff]
          constructor
          · intro hxt
            refine ⟨fun hxa => by subst hxa; exact hndA.1 hxt, (hiff x).mp (List.mem_cons_of_mem a hxt)⟩
          · rintro ⟨hne, hxB⟩
            rcases List.mem_cons.mp ((hiff x).mpr hxB) with rfl | hxt
            · exact False.elim (hne rfl)
            · exact hxt
        rw [herase_cnt B hndB haB, List.countP_cons, ih (B.erase a) hndA.2 herase_nd herase_iff]
    exact hsub L (List.finRange n) hndL (List.nodup_finRange n)
      (fun x => ⟨fun _ => List.mem_finRange x, fun _ => hall x⟩)
  exact hperm_cnt _ hnd hlen

theorem isFourReg_relabel {n : Nat} {G : SimpleGraph n} (h4 : IsFourReg G)
    {f g : Fin n → Fin n} (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    IsFourReg (relabelGraph G g) := by
  intro u
  unfold deg relabelGraph
  rw [countP_finRange_bij hfg hgf (fun v => G.adj (g u) v)]
  exact h4 (g u)

theorem cyclePartition_of_relabel {n : Nat} {G : SimpleGraph n}
    {f g : Fin n → Fin n} (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    {D : List (List (Fin n))} (hD : IsCyclePartition (relabelGraph G g) D) :
    IsCyclePartition G (D.map (fun cyc => cyc.map g)) := by
  refine ⟨?_, ?_⟩
  · intro cyc' hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨cyc, hcyc, rfl⟩
    have hc := hD.1 cyc hcyc
    refine ⟨by simpa using hc.1, ?_, ?_⟩
    · exact nodup_map_of_inj_on hc.2.1 (fun x _ y _ hxy => by
        have := congrArg f hxy; rwa [hfg, hfg] at this)
    · intro e he
      rw [cycleEdges_map, List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩
      exact hc.2.2 e0 he0
  · intro u v hadj
    have hadj' : (relabelGraph G g).adj (f u) (f v) = true := by
      simp only [relabelGraph, hgf u, hgf v]; exact hadj
    have hcov := hD.2 (f u) (f v) hadj'
    unfold edgeCoverCount at hcov ⊢
    rw [List.countP_map]
    have hpred : (fun cyc => cycleHasEdge (cyc.map g) u v) =
                 (fun cyc => cycleHasEdge cyc (f u) (f v)) := by
      funext cyc; exact cycleHasEdge_map_bij hfg hgf cyc u v
    simpa [Function.comp_def, hpred] using hcov

-- Build a bijection (f, g) from ANY Nodup list L of length n in Fin n!
def listToFun {n : Nat} (L : List (Fin n)) (hlen : L.length = n) (i : Fin n) : Fin n :=
  L[i.val]'(by rw [hlen]; exact i.isLt)

def listInvFun {n : Nat} (L : List (Fin n)) (hlen : L.length = n) (x : Fin n) : Fin n :=
  match (List.finRange n).find? (fun i => listToFun L hlen i == x) with
  | some i => i
  | none => x

theorem nodup_getElem_inj {α : Type} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      L[i]'hi = L[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hnd.1 (heq ▸ List.getElem_mem (by simp at hj; omega))
  | _ :: _, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hnd.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega))
  | _ :: _, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 _ _ heq)

theorem length_filter_eq_countP {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.countP p
  | [] => rfl
  | a :: t => by
    simp only [List.filter_cons, List.countP_cons]
    cases p a <;> simp [length_filter_eq_countP p t]

theorem listToFun_inj {n : Nat} {L : List (Fin n)} (hnd : L.Nodup) (hlen : L.length = n)
    {i j : Fin n} (h : listToFun L hlen i = listToFun L hlen j) : i = j := by
  unfold listToFun at h
  exact Fin.ext (nodup_getElem_inj hnd (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) h)

theorem listToFun_inv {n : Nat} {L : List (Fin n)} (hnd : L.Nodup) (hlen : L.length = n) :
    (∀ i, listInvFun L hlen (listToFun L hlen i) = i) ∧
    (∀ x, listToFun L hlen (listInvFun L hlen x) = x) := by
  have hright : ∀ x : Fin n, listToFun L hlen (listInvFun L hlen x) = x := by
    intro x
    unfold listInvFun
    cases hf : (List.finRange n).find? (fun i => listToFun L hlen i == x) with
    | some i =>
      have hsat := List.find?_some hf
      simp only [beq_iff_eq] at hsat
      exact hsat
    | none =>
      exfalso
      have hx : x ∈ L := mem_of_nodup_length_eq hnd hlen x
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨k, hk, hkx⟩
      let ki : Fin n := ⟨k, by omega⟩
      have hnone := List.find?_eq_none.mp hf ki (List.mem_finRange ki)
      simp only [listToFun, beq_iff_eq] at hnone
      exact hnone hkx
  refine ⟨fun i => listToFun_inj hnd hlen (hright (listToFun L hlen i)), hright⟩

-- Helper: filter-partition of a Nodup list produces a Nodup list of the same length
theorem nodup_filter_append_not {α : Type} (l : List α) (p : α → Bool) (hnd : l.Nodup) :
    (l.filter p ++ l.filter (fun x => !p x)).Nodup ∧
    (l.filter p ++ l.filter (fun x => !p x)).length = l.length := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd.filter p, hnd.filter (fun x => !p x), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_filter] at hx hy
    simp [hx.2] at hy
  · rw [List.length_append, length_filter_eq_countP, length_filter_eq_countP]
    have hsum : ∀ (M : List α), M.countP p + M.countP (fun x => !p x) = M.length := by
      intro M
      induction M with
      | nil => simp
      | cons a t ih =>
        simp only [List.countP_cons, List.length_cons]
        cases p a <;> simp <;> omega
    exact hsum l

-- Helper: bit operations using GMP-fast Nat.div / Nat.mod (for b ∈ {0..5})
def bitN (m b : Nat) : Nat :=
  match b with
  | 0 => m % 2
  | 1 => (m / 2) % 2
  | 2 => (m / 4) % 2
  | 3 => (m / 8) % 2
  | 4 => (m / 16) % 2
  | _ => (m / 32) % 2

def pop4 (m : Nat) : Nat :=
  bitN m 0 + bitN m 1 + bitN m 2 + bitN m 3

def pairs14Idx (a b : Nat) : Nat :=
  match a, b with
  | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2
  | 2, 3 => 3 | 2, 4 => 4 | 3, 4 => 5
  | _, _ => 6

def innerDeg4 (m14 b : Nat) : Nat :=
  match b with
  | 0 => bitN m14 0 + bitN m14 1 + bitN m14 2
  | 1 => bitN m14 0 + bitN m14 3 + bitN m14 4
  | 2 => bitN m14 1 + bitN m14 3 + bitN m14 5
  | _ => bitN m14 2 + bitN m14 4 + bitN m14 5

def masksWithPop4 (d : Nat) : List Nat :=
  (List.range 16).filter (fun m => pop4 m == d)

def nodupB {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && nodupB xs

theorem nodupB_sound {n : Nat} : ∀ l : List (Fin n), nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, nodupB_sound xs h.2⟩
    have := h.1 x hmem
    simp at this

def checkTwoHamCycles {n : Nat} (G : SimpleGraph n) (D : List (List (Fin n))) : Bool :=
  match D with
  | [C1, C2] =>
    (C1.length == n) && (C2.length == n) &&
    nodupB C1 && nodupB C2 &&
    (cycleEdges C1).all (fun e => G.adj e.1 e.2) &&
    (cycleEdges C2).all (fun e => G.adj e.1 e.2) &&
    (cycleEdges C1).all (fun e => !cycleHasEdge C2 e.1 e.2)
  | _ => false

theorem checkTwoHamCycles_sound {n : Nat} (hn : n ≥ 3) {G : SimpleGraph n} (h4 : IsFourReg G)
    {D : List (List (Fin n))} (h : checkTwoHamCycles G D = true) :
    IsCyclePartition G D ∧ D.length = 2 := by
  cases D with
  | nil => simp [checkTwoHamCycles] at h
  | cons C1 rest =>
    cases rest with
    | nil => simp [checkTwoHamCycles] at h
    | cons C2 rest2 =>
      cases rest2 with
      | cons _ _ => simp [checkTwoHamCycles] at h
      | nil =>
        simp only [checkTwoHamCycles, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          Bool.not_eq_true'] at h
        rcases h with ⟨⟨⟨⟨⟨⟨hlen1, hlen2⟩, hnd1⟩, hnd2⟩, hedge1⟩, hedge2⟩, hdisj⟩
        have hC1 : IsSimpleCycle G C1 := ⟨by omega, nodupB_sound C1 hnd1, hedge1⟩
        have hC2 : IsSimpleCycle G C2 := ⟨by omega, nodupB_sound C2 hnd2, hedge2⟩
        have hdisj_uv : ∀ u v : Fin n, cycleHasEdge C1 u v = true → cycleHasEdge C2 u v = false := by
          intro u v h1
          simp only [cycleHasEdge, List.any_eq_true] at h1
          rcases h1 with ⟨e, he, hsame⟩
          have hnot := hdisj e he
          rw [sameEdge_eq_true] at hsame
          rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot
          · rw [cycleHasEdge_symm]; exact hnot
        refine ⟨⟨?_, ?_⟩, rfl⟩
        · intro cyc hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> assumption
        · intro u v hadj
          have hsub : ∀ w : Fin n, (cycleHasEdge C1 u w || cycleHasEdge C2 u w) = true → G.adj u w = true := by
            intro w hw
            rw [Bool.or_eq_true] at hw
            rcases hw with h1 | h2
            · exact cycleHasEdge_imp_adj hC1 h1
            · exact cycleHasEdge_imp_adj hC2 h2
          have hcnt_or : (List.finRange n).countP (fun w => cycleHasEdge C1 u w || cycleHasEdge C2 u w) = 4 := by
            have hadd : ∀ M : List (Fin n),
                M.countP (fun w => cycleHasEdge C1 u w || cycleHasEdge C2 u w) =
                M.countP (fun w => cycleHasEdge C1 u w) + M.countP (fun w => cycleHasEdge C2 u w) := by
              intro M; induction M with
              | nil => simp
              | cons x t ih =>
                simp only [List.countP_cons, ih]
                cases h1 : cycleHasEdge C1 u x
                · cases cycleHasEdge C2 u x <;> simp <;> omega
                · rw [hdisj_uv u x h1]; simp; omega
            rw [hadd, cycle_deg_eq_two hC1.1 hC1.2.1 (mem_of_nodup_length_eq hC1.2.1 hlen1 u),
                cycle_deg_eq_two hC2.1 hC2.2.1 (mem_of_nodup_length_eq hC2.2.1 hlen2 u)]
          have hv_or : (cycleHasEdge C1 u v || cycleHasEdge C2 u v) = true :=
            Classical.byContradiction fun hnot => by
              have hfalse : (cycleHasEdge C1 u v || cycleHasEdge C2 u v) = false := by
                cases h : (cycleHasEdge C1 u v || cycleHasEdge C2 u v) <;> simp_all
              have hle : ∀ L : List (Fin n),
                  L.countP (fun w => cycleHasEdge C1 u w || cycleHasEdge C2 u w) ≤
                  L.countP (fun w => G.adj u w) := by
                intro L; induction L with
                | nil => simp
                | cons y r ihr =>
                  simp only [List.countP_cons]
                  cases hp : (cycleHasEdge C1 u y || cycleHasEdge C2 u y)
                  · simp; omega
                  · rw [hsub y hp]; simp; omega
              have hlt : ∀ M : List (Fin n), M.Nodup → v ∈ M →
                  M.countP (fun w => cycleHasEdge C1 u w || cycleHasEdge C2 u w) <
                  M.countP (fun w => G.adj u w) := by
                intro M
                induction M with
                | nil => intro _ hv; cases hv
                | cons x t ih =>
                  intro hndM hvM
                  rw [List.nodup_cons] at hndM
                  rw [List.mem_cons] at hvM
                  rcases hvM with rfl | hvt
                  · simp only [List.countP_cons, hfalse, hadj]
                    have := hle t; simp; omega
                  · simp only [List.countP_cons]
                    have := ih hndM.2 hvt
                    cases hp : (cycleHasEdge C1 u x || cycleHasEdge C2 u x)
                    · simp; omega
                    · rw [hsub x hp]; simp; omega
              have := hlt (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)
              have hdeg4 := h4 u; unfold deg at hdeg4
              rw [hcnt_or, hdeg4] at this; omega
          simp only [edgeCoverCount, List.countP_cons, List.countP_nil]
          cases h1 : cycleHasEdge C1 u v
          · rw [h1, Bool.false_or] at hv_or; simp [hv_or]
          · rw [hdisj_uv u v h1]; simp

def validM14 (d0 d1 d2 d3 : Nat) : List Nat :=
  match d0, d1, d2, d3 with
  | 0, 0, 0, 0 => [0]
  | 0, 0, 1, 1 => [32]
  | 0, 1, 0, 1 => [16]
  | 0, 1, 1, 0 => [8]
  | 0, 1, 1, 2 => [48]
  | 0, 1, 2, 1 => [40]
  | 0, 2, 1, 1 => [24]
  | 0, 2, 2, 2 => [56]
  | 1, 0, 0, 1 => [4]
  | 1, 0, 1, 0 => [2]
  | 1, 0, 1, 2 => [36]
  | 1, 0, 2, 1 => [34]
  | 1, 1, 0, 0 => [1]
  | 1, 1, 0, 2 => [20]
  | 1, 1, 1, 1 => [12, 18, 33]
  | 1, 1, 1, 3 => [52]
  | 1, 1, 2, 0 => [10]
  | 1, 1, 2, 2 => [44, 50]
  | 1, 1, 3, 1 => [42]
  | 1, 2, 0, 1 => [17]
  | 1, 2, 1, 0 => [9]
  | 1, 2, 1, 2 => [28, 49]
  | 1, 2, 2, 1 => [26, 41]
  | 1, 2, 2, 3 => [60]
  | 1, 2, 3, 2 => [58]
  | 1, 3, 1, 1 => [25]
  | 1, 3, 2, 2 => [57]
  | 2, 0, 1, 1 => [6]
  | 2, 0, 2, 2 => [38]
  | 2, 1, 0, 1 => [5]
  | 2, 1, 1, 0 => [3]
  | 2, 1, 1, 2 => [22, 37]
  | 2, 1, 2, 1 => [14, 35]
  | 2, 1, 2, 3 => [54]
  | 2, 1, 3, 2 => [46]
  | 2, 2, 0, 2 => [21]
  | 2, 2, 1, 1 => [13, 19]
  | 2, 2, 1, 3 => [53]
  | 2, 2, 2, 0 => [11]
  | 2, 2, 2, 2 => [30, 45, 51]
  | 2, 2, 3, 1 => [43]
  | 2, 2, 3, 3 => [62]
  | 2, 3, 1, 2 => [29]
  | 2, 3, 2, 1 => [27]
  | 2, 3, 2, 3 => [61]
  | 2, 3, 3, 2 => [59]
  | 3, 1, 1, 1 => [7]
  | 3, 1, 2, 2 => [39]
  | 3, 2, 1, 2 => [23]
  | 3, 2, 2, 1 => [15]
  | 3, 2, 2, 3 => [55]
  | 3, 2, 3, 2 => [47]
  | 3, 3, 2, 2 => [31]
  | 3, 3, 3, 3 => [63]
  | _, _, _, _ => []

theorem validM14_complete_bool :
    (List.range 64).all (fun m =>
      (validM14 (innerDeg4 m 0) (innerDeg4 m 1) (innerDeg4 m 2) (innerDeg4 m 3)).any (fun x => x == m)) = true := by
  decide

theorem mem_validM14 {m : Nat} (hm : m < 64) :
    m ∈ validM14 (innerDeg4 m 0) (innerDeg4 m 1) (innerDeg4 m 2) (innerDeg4 m 3) := by
  have h := validM14_complete_bool
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at h
  rcases h m hm with ⟨x, hx, rfl⟩
  exact hx

def masksPop4Fast (d : Nat) : List Nat :=
  match d with
  | 0 => [0]
  | 1 => [1, 2, 4, 8]
  | 2 => [3, 5, 6, 9, 10, 12]
  | _ => []

theorem masksPop4Fast_complete_bool :
    (List.range 16).all (fun m =>
      if pop4 m ≤ 2 then (masksPop4Fast (pop4 m)).any (fun x => x == m) else true) = true := by
  decide

theorem mem_masksPop4Fast {m : Nat} (hm : m < 16) (hle : pop4 m ≤ 2) :
    m ∈ masksPop4Fast (pop4 m) := by
  have h := masksPop4Fast_complete_bool
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h m hm
  simp only [hle, ↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨x, hx, rfl⟩
  exact hx

-- ----------------------------------------------------------------------------
-- 6.2 Universal Theorem for Fin 7: ALL 4-regular simple graphs on 7 vertices have c = 2!
-- ----------------------------------------------------------------------------

def norm7CompEdge (e56 m6 m14 : Nat) (a b : Nat) : Bool :=
  let u := min a b
  let v := max a b
  if u == 0 then v == 5 || v == 6
  else if u ≥ 1 && u ≤ 4 && v ≥ 1 && v ≤ 4 then
    bitN m14 (pairs14Idx u v) == 1
  else if u ≥ 1 && u ≤ 4 && v == 5 then
    e56 == 0 && u == 1
  else if u ≥ 1 && u ≤ 4 && v == 6 then
    bitN m6 (u - 1) == 1
  else if u == 5 && v == 6 then
    e56 == 1
  else false

def mkNorm7 (e56 m6 m14 : Nat) : SimpleGraph 7 where
  adj u v := (u != v) && !(norm7CompEdge e56 m6 m14 u.val v.val)
  symm u v := by
    have hne : (u != v) = (v != u) := by
      have heq : (u == v) = (v == u) := by
        cases h1 : (u == v) <;> cases h2 : (v == u) <;> simp_all [beq_iff_eq]
      simp only [bne, heq]
    have hcomp : norm7CompEdge e56 m6 m14 u.val v.val = norm7CompEdge e56 m6 m14 v.val u.val := by
      unfold norm7CompEdge
      rw [Nat.min_comm u.val v.val, Nat.max_comm u.val v.val]
    rw [hne, hcomp]
  loopless u := by simp

def lookupNorm7 (code : Nat) : List (List (Fin 7)) :=
  match code with
  | 120 => [[0, 1, 2, 5, 3, 6, 4], [0, 2, 6, 5, 4, 1, 3]]
  | 172 => [[0, 1, 2, 4, 5, 6, 3], [0, 2, 5, 3, 1, 6, 4]]
  | 178 => [[0, 1, 2, 3, 5, 6, 4], [0, 2, 5, 4, 1, 6, 3]]
  | 284 => [[0, 1, 2, 5, 6, 4, 3], [0, 2, 6, 1, 3, 5, 4]]
  | 305 => [[0, 1, 3, 2, 5, 6, 4], [0, 2, 6, 1, 4, 5, 3]]
  | 538 => [[0, 1, 2, 5, 6, 3, 4], [0, 2, 6, 1, 4, 5, 3]]
  | 553 => [[0, 1, 3, 5, 6, 2, 4], [0, 2, 5, 4, 1, 6, 3]]
  | 1054 => [[0, 1, 2, 5, 3, 6, 4], [0, 2, 6, 1, 5, 4, 3]]
  | 1069 => [[0, 1, 3, 5, 2, 6, 4], [0, 2, 4, 5, 1, 6, 3]]
  | 1075 => [[0, 1, 4, 5, 2, 6, 3], [0, 2, 3, 5, 1, 6, 4]]
  | _ => []

def isRegNorm7 (e56 m6 m14 : Nat) : Bool :=
  let m5 := if e56 == 0 then 1 else 0
  pop4 m6 == 1 - e56 &&
  (bitN m5 0 + bitN m6 0 + innerDeg4 m14 0 == 2) &&
  (bitN m5 1 + bitN m6 1 + innerDeg4 m14 1 == 2) &&
  (bitN m5 2 + bitN m6 2 + innerDeg4 m14 2 == 2) &&
  (bitN m5 3 + bitN m6 3 + innerDeg4 m14 3 == 2)

def checkAllNorm7 : Bool :=
  (List.range 2).all fun e56 =>
    (masksWithPop4 (1 - e56)).all fun m6 =>
      (List.range 64).all fun m14 =>
        if isRegNorm7 e56 m6 m14 then
          let code := (e56 * 16 + m6) * 64 + m14
          let D := lookupNorm7 code
          decide (D.length = 2) && checkCyclePartition (mkNorm7 e56 m6 m14) D
        else true

theorem all_norm7_verified : checkAllNorm7 = true := by decide

theorem norm7_has_decomp2 {e56 m6 m14 : Nat}
    (he : e56 < 2) (hm6 : m6 < 16) (hm14 : m14 < 64)
    (hreg : isRegNorm7 e56 m6 m14 = true) :
    ∃ D : List (List (Fin 7)), IsCyclePartition (mkNorm7 e56 m6 m14) D ∧ D.length = 2 := by
  have hall := all_norm7_verified
  simp only [checkAllNorm7, List.all_eq_true, List.mem_range] at hall
  have hpop : pop4 m6 = 1 - e56 := by
    simp only [isRegNorm7, Bool.and_eq_true, beq_iff_eq] at hreg
    exact hreg.1.1.1.1
  have hm6_mem : m6 ∈ masksWithPop4 (1 - e56) := by
    simp only [masksWithPop4, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨hm6, hpop⟩
  have h1 := hall e56 he m6 hm6_mem m14 hm14
  simp only [hreg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨lookupNorm7 ((e56 * 16 + m6) * 64 + m14), checkCyclePartition_sound h1.2, h1.1⟩

-- Extract mask of complement neighbors of v in {1,2,3,4}
def extractMask14 {n : Nat} (G : SimpleGraph n) (hn : 4 < n) (v : Fin n) : Nat :=
  (if G.adj v ⟨1, by omega⟩ then 0 else 1) +
  (if G.adj v ⟨2, by omega⟩ then 0 else 2) +
  (if G.adj v ⟨3, by omega⟩ then 0 else 4) +
  (if G.adj v ⟨4, by omega⟩ then 0 else 8)

def extractM14 {n : Nat} (G : SimpleGraph n) (hn : 4 < n) : Nat :=
  (if G.adj ⟨1, by omega⟩ ⟨2, by omega⟩ then 0 else 1) +
  (if G.adj ⟨1, by omega⟩ ⟨3, by omega⟩ then 0 else 2) +
  (if G.adj ⟨1, by omega⟩ ⟨4, by omega⟩ then 0 else 4) +
  (if G.adj ⟨2, by omega⟩ ⟨3, by omega⟩ then 0 else 8) +
  (if G.adj ⟨2, by omega⟩ ⟨4, by omega⟩ then 0 else 16) +
  (if G.adj ⟨3, by omega⟩ ⟨4, by omega⟩ then 0 else 32)

-- Helper: prove exact bit extractions for 4-bit and 6-bit sums of Bool-to-{0,1}
theorem bitN_mask4 (b0 b1 b2 b3 : Bool) :
    let m := (if b0 then 0 else 1) + (if b1 then 0 else 2) + (if b2 then 0 else 4) + (if b3 then 0 else 8)
    m < 16 ∧
    (bitN m 0 == 1) = !b0 ∧ (bitN m 1 == 1) = !b1 ∧
    (bitN m 2 == 1) = !b2 ∧ (bitN m 3 == 1) = !b3 ∧
    bitN m 0 = (if b0 then 0 else 1) ∧ bitN m 1 = (if b1 then 0 else 1) ∧
    bitN m 2 = (if b2 then 0 else 1) ∧ bitN m 3 = (if b3 then 0 else 1) ∧
    pop4 m = (if b0 then 0 else 1) + (if b1 then 0 else 1) + (if b2 then 0 else 1) + (if b3 then 0 else 1) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem bitN_mask6 (b0 b1 b2 b3 b4 b5 : Bool) :
    let m := (if b0 then 0 else 1) + (if b1 then 0 else 2) + (if b2 then 0 else 4) +
             (if b3 then 0 else 8) + (if b4 then 0 else 16) + (if b5 then 0 else 32)
    m < 64 ∧
    (bitN m 0 == 1) = !b0 ∧ (bitN m 1 == 1) = !b1 ∧ (bitN m 2 == 1) = !b2 ∧
    (bitN m 3 == 1) = !b3 ∧ (bitN m 4 == 1) = !b4 ∧ (bitN m 5 == 1) = !b5 ∧
    innerDeg4 m 0 = (if b0 then 0 else 1) + (if b1 then 0 else 1) + (if b2 then 0 else 1) ∧
    innerDeg4 m 1 = (if b0 then 0 else 1) + (if b3 then 0 else 1) + (if b4 then 0 else 1) ∧
    innerDeg4 m 2 = (if b1 then 0 else 1) + (if b3 then 0 else 1) + (if b5 then 0 else 1) ∧
    innerDeg4 m 3 = (if b2 then 0 else 1) + (if b4 then 0 else 1) + (if b5 then 0 else 1) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

-- Helper: any 4-regular SimpleGraph n (n >= 5) can be relabeled so N(0) = {1,2,3,4}!
theorem normalize_n0 {n : Nat} (hn : n ≥ 5) (G : SimpleGraph n) (h4 : IsFourReg G) :
    ∃ (f g : Fin n → Fin n),
      (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x) ∧
      (∀ v : Fin n, (relabelGraph G g).adj ⟨0, by omega⟩ v = decide (1 ≤ v.val ∧ v.val ≤ 4)) := by
  let rest := (List.finRange n).filter (fun v => v.val != 0)
  have hrest_nd : rest.Nodup := (List.nodup_finRange n).filter _
  have h0_not_rest : (⟨0, by omega⟩ : Fin n) ∉ rest := by
    simp [rest, List.mem_filter]
  have hrest_len : rest.length = n - 1 := by
    have hpart := nodup_filter_append_not (List.finRange n) (fun v : Fin n => v.val != 0) (List.nodup_finRange n)
    have hzero_len : ((List.finRange n).filter (fun v : Fin n => !(v.val != 0))).length = 1 := by
      have hcnt : (List.finRange n).countP (fun v : Fin n => !(v.val != 0)) = 1 := by
        have h1 : ∀ (M : List (Fin n)), M.Nodup →
            M.countP (fun v : Fin n => !(v.val != 0)) = if (⟨0, by omega⟩ : Fin n) ∈ M then 1 else 0 := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons a t ih =>
            intro hndM
            rw [List.nodup_cons] at hndM
            rw [List.countP_cons, ih hndM.2]
            by_cases ha : a = ⟨0, by omega⟩
            · subst ha; simp [hndM.1]
            · have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
              have hne : (⟨0, by omega⟩ : Fin n) ≠ a := Ne.symm ha
              simp [ha0, hne]
        rw [h1 (List.finRange n) (List.nodup_finRange n)]
        simp [List.mem_finRange]
      rw [length_filter_eq_countP]; exact hcnt
    have hp := hpart.2
    rw [List.length_append, List.length_finRange] at hp
    change rest.length + ((List.finRange n).filter (fun v : Fin n => !(v.val != 0))).length = n at hp
    omega
  let nbs := rest.filter (fun v => G.adj ⟨0, by omega⟩ v)
  let nonnbs := rest.filter (fun v => !G.adj ⟨0, by omega⟩ v)
  have hnbs_len : nbs.length = 4 := by
    rw [length_filter_eq_countP]
    have hdeg := h4 ⟨0, by omega⟩
    unfold deg at hdeg
    -- Every v with G.adj 0 v = true has v != 0 (by loopless)
    have heq : rest.countP (fun v => G.adj ⟨0, by omega⟩ v) =
        (List.finRange n).countP (fun v => G.adj ⟨0, by omega⟩ v) := by
      have haux : ∀ (M : List (Fin n)),
          (M.filter (fun v => v.val != 0)).countP (fun v => G.adj ⟨0, by omega⟩ v) =
          M.countP (fun v => G.adj ⟨0, by omega⟩ v) := by
        intro M
        induction M with
        | nil => simp
        | cons a t ih =>
          by_cases ha : a.val = 0
          · have ha0 : a = ⟨0, by omega⟩ := Fin.ext ha
            rw [ha0]
            simp [G.loopless, ih]
          · simp [List.countP_cons, ha, ih]
      exact haux (List.finRange n)
    rw [heq]; exact hdeg
  let L : List (Fin n) := ⟨0, by omega⟩ :: (nbs ++ nonnbs)
  have hpart := nodup_filter_append_not rest (fun v => G.adj ⟨0, by omega⟩ v) hrest_nd
  have hL_nd : L.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hpart.1⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · exact h0_not_rest (List.mem_filter.mp h).1
    · exact h0_not_rest (List.mem_filter.mp h).1
  have hL_len : L.length = n := by
    simp only [L, List.length_cons]
    have hp := hpart.2
    change (nbs ++ nonnbs).length = rest.length at hp
    omega
  let g := listToFun L hL_len
  let f := listInvFun L hL_len
  have hinv := listToFun_inv hL_nd hL_len
  refine ⟨f, g, hinv.1, hinv.2, ?_⟩
  intro v
  have hg0 : g ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
  simp only [relabelGraph, hg0]
  cases hv : v.val with
  | zero =>
    have hv0 : v = ⟨0, by omega⟩ := Fin.ext hv
    rw [hv0, hg0, G.loopless]; rfl
  | succ k =>
    have hgv : g v = (nbs ++ nonnbs)[k]'(by
        have hp := hpart.2
        change (nbs ++ nonnbs).length = rest.length at hp
        have := v.isLt; omega) := by
      simp only [g, listToFun, L, hv, List.getElem_cons_succ]
    rw [hgv]
    by_cases hk : k < 4
    · have hk' : k < nbs.length := by omega
      rw [List.getElem_append_left hk']
      have hmem : nbs[k]'hk' ∈ nbs := List.getElem_mem hk'
      have hadj := (List.mem_filter.mp hmem).2
      have hdec : decide (1 ≤ k + 1 ∧ k + 1 ≤ 4) = true := by simp; omega
      rw [hadj, hdec]
    · have hk' : ¬(k < nbs.length) := by omega
      rw [List.getElem_append_right (by omega)]
      have hmem : nonnbs[k - nbs.length]'(by
          have hp := hpart.2
          change (nbs ++ nonnbs).length = rest.length at hp
          rw [List.length_append] at hp
          have := v.isLt; omega) ∈ nonnbs := List.getElem_mem _
      have hnot := (List.mem_filter.mp hmem).2
      simp only [Bool.not_eq_true'] at hnot
      have hdec : decide (1 ≤ k + 1 ∧ k + 1 ≤ 4) = false := by simp; omega
      rw [hnot, hdec]

theorem list_cons_getElem_pos {α : Type} (x : α) (xs : List α) (k : Nat)
    (hk : k < (x :: xs).length) (hpos : k ≥ 1) :
    (x :: xs)[k]'hk = xs[k - 1]'(by simp at hk; omega) := by
  cases k with
  | zero => omega
  | succ m => rfl

-- Helper: permute {1,2,3,4} inside Fin n (n >= 6) so complement neighbors of 5 in {1..4} come first!
theorem normalize_n5_in_14 {n : Nat} (hn : n ≥ 6) (G : SimpleGraph n)
    (h0 : ∀ v : Fin n, G.adj ⟨0, by omega⟩ v = decide (1 ≤ v.val ∧ v.val ≤ 4)) :
    ∃ (f g : Fin n → Fin n),
      (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x) ∧
      (∀ v : Fin n, v.val = 0 ∨ v.val ≥ 5 → g v = v) ∧
      (∀ v : Fin n, (relabelGraph G g).adj ⟨0, by omega⟩ v = decide (1 ≤ v.val ∧ v.val ≤ 4)) ∧
      (∀ u v : Fin n, 1 ≤ u.val → u.val < v.val → v.val ≤ 4 →
        (relabelGraph G g).adj ⟨5, by omega⟩ u = true →
        (relabelGraph G g).adj ⟨5, by omega⟩ v = false → False) := by
  let v14 : List (Fin n) := [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
  have hv14_nd : v14.Nodup := by
    simp [v14, List.nodup_cons, Fin.ext_iff]
  let non5 := v14.filter (fun v => !G.adj ⟨5, by omega⟩ v)
  let adj5 := v14.filter (fun v => G.adj ⟨5, by omega⟩ v)
  have hpart := nodup_filter_append_not v14 (fun v => !G.adj ⟨5, by omega⟩ v) hv14_nd
  have hadj5_eq : v14.filter (fun v => !(!G.adj ⟨5, by omega⟩ v)) = adj5 := by
    congr 1; funext v; simp
  rw [hadj5_eq] at hpart
  have hmid_nd : (non5 ++ adj5).Nodup := hpart.1
  have hmid_len : (non5 ++ adj5).length = 4 := by
    have hp := hpart.2
    change (non5 ++ adj5).length = v14.length at hp
    simpa [v14] using hp
  let hi_list : List (Fin n) := (List.finRange (n - 5)).map (fun k => ⟨5 + k.val, by omega⟩)
  have hhi_len : hi_list.length = n - 5 := by simp [hi_list]
  have hhi_nd : hi_list.Nodup :=
    nodup_map_of_inj_on (List.nodup_finRange (n - 5)) (fun x _ y _ hxy => by
      have hv := congrArg Fin.val hxy
      simp only at hv
      exact Fin.ext (by omega))
  have hhi_get : ∀ (k : Nat) (hk : k < n - 5),
      hi_list[k]'(by rw [hhi_len]; exact hk) = ⟨5 + k, by omega⟩ := by
    intro k hk
    simp [hi_list]
  have hhi_ge5 : ∀ x ∈ hi_list, x.val ≥ 5 := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, _, rfl⟩
    simp
  let L : List (Fin n) := ⟨0, by omega⟩ :: (non5 ++ adj5) ++ hi_list
  have hL_len : L.length = n := by
    simp only [L, List.length_append, List.length_cons, hmid_len, hhi_len]
    omega
  have hmid_in14 : ∀ x ∈ non5 ++ adj5, 1 ≤ x.val ∧ x.val ≤ 4 := by
    intro x hx
    rw [List.mem_append] at hx
    have hxv : x ∈ v14 := by
      rcases hx with h | h <;> exact (List.mem_filter.mp h).1
    simp only [v14, List.mem_cons, List.not_mem_nil, or_false] at hxv
    rcases hxv with rfl | rfl | rfl | rfl <;> simp
  have hL_nd : L.Nodup := by
    simp only [L]
    rw [List.nodup_append]
    refine ⟨?_, hhi_nd, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, hmid_nd⟩
      intro hmem
      have h0 := hmid_in14 ⟨0, by omega⟩ hmem
      simp at h0
    · intro x hx y hy hxy
      subst hxy
      have hx5 : x.val ≥ 5 := hhi_ge5 x hy
      rw [List.mem_cons] at hx
      rcases hx with rfl | hmid
      · simp at hx5
      · have h14 := hmid_in14 x hmid; omega
  let g := listToFun L hL_len
  let f := listInvFun L hL_len
  have hinv := listToFun_inv hL_nd hL_len
  have hg_fix : ∀ v : Fin n, v.val = 0 ∨ v.val ≥ 5 → g v = v := by
    intro v hv
    rcases hv with hv0 | hv5
    · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv_eq]; rfl
    · simp only [g, listToFun, L]
      rw [List.getElem_append_right (by simp [hmid_len]; omega)]
      have hidx : v.val - (⟨0, by omega⟩ :: (non5 ++ adj5)).length = v.val - 5 := by
        simp [hmid_len]
      simp only [hidx]
      rw [hhi_get (v.val - 5) (by have := v.isLt; omega)]
      apply Fin.ext; simp; omega
  have hg_mid : ∀ v : Fin n, 1 ≤ v.val → v.val ≤ 4 → 1 ≤ (g v).val ∧ (g v).val ≤ 4 := by
    intro v h1 h4'
    have hmem : g v ∈ non5 ++ adj5 := by
      simp only [g, listToFun, L]
      rw [List.getElem_append_left (by simp [hmid_len]; omega)]
      rw [list_cons_getElem_pos _ _ v.val _ h1]
      exact List.getElem_mem _
    exact hmid_in14 (g v) hmem
  refine ⟨f, g, hinv.1, hinv.2, hg_fix, ?_, ?_⟩
  · intro v
    simp only [relabelGraph, hg_fix ⟨0, by omega⟩ (Or.inl rfl)]
    rw [h0 (g v)]
    by_cases h14 : 1 ≤ v.val ∧ v.val ≤ 4
    · have := hg_mid v h14.1 h14.2
      simp [h14.1, h14.2, this.1, this.2]
    · have hfix : g v = v := hg_fix v (by omega)
      rw [hfix]
  · intro u v hu1 huv hv4 hadj_u hadj_v
    simp only [relabelGraph, hg_fix ⟨5, by omega⟩ (Or.inr (Nat.le_refl 5))] at hadj_u hadj_v
    have hgu : g u = (non5 ++ adj5)[u.val - 1]'(by rw [hmid_len]; omega) := by
      simp only [g, listToFun, L]
      rw [List.getElem_append_left (by simp [hmid_len]; omega)]
      exact list_cons_getElem_pos _ _ u.val _ hu1
    have hgv : g v = (non5 ++ adj5)[v.val - 1]'(by rw [hmid_len]; omega) := by
      simp only [g, listToFun, L]
      rw [List.getElem_append_left (by simp [hmid_len]; omega)]
      exact list_cons_getElem_pos _ _ v.val _ (by omega)
    have hu_ge : u.val - 1 ≥ non5.length := Classical.byContradiction fun hlt => by
      have hlt' : u.val - 1 < non5.length := by omega
      rw [hgu, List.getElem_append_left hlt'] at hadj_u
      have hmem := (List.mem_filter.mp (List.getElem_mem hlt')).2
      simp [hadj_u] at hmem
    have hv_ge : v.val - 1 ≥ non5.length := by omega
    rw [hgv, List.getElem_append_right hv_ge] at hadj_v
    have hidx_lt : v.val - 1 - non5.length < adj5.length := by
      rw [List.length_append] at hmid_len; omega
    have hmem : adj5[v.val - 1 - non5.length]'hidx_lt ∈ adj5 := List.getElem_mem hidx_lt
    have htrue := (List.mem_filter.mp hmem).2
    rw [hadj_v] at htrue
    cases htrue

-- THEOREM 2a: UNIVERSALLY EVERY 4-regular simple graph on Fin 7 decomposes into 2 cycles (c = 2 < 3)!
theorem all_four_reg_7_decomp2 (G : SimpleGraph 7) (h4 : IsFourReg G) :
    ∃ D : List (List (Fin 7)), IsCyclePartition G D ∧ D.length = 2 := by
  -- Step 1: normalize N(0) = {1,2,3,4}
  rcases normalize_n0 (by omega) G h4 with ⟨f1, g1, hfg1, hgf1, h0_1⟩
  let G1 := relabelGraph G g1
  have h4_1 : IsFourReg G1 := isFourReg_relabel h4 hfg1 hgf1
  -- Step 2: normalize N_comp(5) in {1,2,3,4} to prefix
  rcases normalize_n5_in_14 (by omega) G1 h0_1 with ⟨f2, g2, hfg2, hgf2, hfix2, h0_2, h5_mono⟩
  let G2 := relabelGraph G1 g2
  have h4_2 : IsFourReg G2 := isFourReg_relabel h4_1 hfg2 hgf2
  -- Helper: compute deg G2 u explicitly for u = 0..6
  have hdeg_eval : ∀ u : Fin 7,
      (if G2.adj u 0 then 1 else 0) + (if G2.adj u 1 then 1 else 0) +
      (if G2.adj u 2 then 1 else 0) + (if G2.adj u 3 then 1 else 0) +
      (if G2.adj u 4 then 1 else 0) + (if G2.adj u 5 then 1 else 0) +
      (if G2.adj u 6 then 1 else 0) = 4 := by
    intro u
    have hd := h4_2 u
    unfold deg at hd
    have hfr : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
    rw [hfr] at hd
    simp only [List.countP_cons, List.countP_nil] at hd
    omega
  have ha0 : G2.adj 0 1 = true ∧ G2.adj 0 2 = true ∧ G2.adj 0 3 = true ∧ G2.adj 0 4 = true ∧
      G2.adj 0 5 = false ∧ G2.adj 0 6 = false := by
    refine ⟨h0_2 1, h0_2 2, h0_2 3, h0_2 4, h0_2 5, h0_2 6⟩
  -- Deduce G2.adj 5 v for v ∈ {1,2,3,4} from deg G2 5 = 4 and h5_mono!
  have hdeg5 := hdeg_eval 5
  have h50 : G2.adj 5 0 = false := by rw [G2.symm]; exact ha0.2.2.2.2.1
  have h55 : G2.adj 5 5 = false := G2.loopless 5
  rw [h50, h55] at hdeg5
  have h5_vals :
      G2.adj 5 1 = !G2.adj 5 6 ∧
      G2.adj 5 2 = true ∧ G2.adj 5 3 = true ∧ G2.adj 5 4 = true := by
    have hm12 : G2.adj 5 1 = true → G2.adj 5 2 = false → False := h5_mono 1 2 (by omega) (by omega) (by omega)
    have hm23 : G2.adj 5 2 = true → G2.adj 5 3 = false → False := h5_mono 2 3 (by omega) (by omega) (by omega)
    have hm34 : G2.adj 5 3 = true → G2.adj 5 4 = false → False := h5_mono 3 4 (by omega) (by omega) (by omega)
    cases h56 : G2.adj 5 6 <;>
    cases h51 : G2.adj 5 1 <;> cases h52 : G2.adj 5 2 <;>
    cases h53 : G2.adj 5 3 <;> cases h54 : G2.adj 5 4 <;>
    simp_all <;> try omega
  -- Extract e56, m6, m14 from G2!
  let e56 : Nat := if G2.adj 5 6 then 0 else 1
  let m6 : Nat := extractMask14 G2 (by omega) 6
  let m14 : Nat := extractM14 G2 (by omega)
  -- Check G2.adj u v = (mkNorm7 e56 m6 m14).adj u v for all u, v : Fin 7!
  rcases bitN_mask4 (G2.adj 6 1) (G2.adj 6 2) (G2.adj 6 3) (G2.adj 6 4) with
    ⟨hm6_lt, hm6_0, hm6_1, hm6_2, hm6_3, hbm6_0, hbm6_1, hbm6_2, hbm6_3, hpop6⟩
  rcases bitN_mask6 (G2.adj 1 2) (G2.adj 1 3) (G2.adj 1 4)
                    (G2.adj 2 3) (G2.adj 2 4) (G2.adj 3 4) with
    ⟨hm14_lt, hm14_0, hm14_1, hm14_2, hm14_3, hm14_4, hm14_5, hid0, hid1, hid2, hid3⟩
  change m6 < 16 at hm6_lt
  change (bitN m6 0 == 1) = !G2.adj 6 1 at hm6_0
  change (bitN m6 1 == 1) = !G2.adj 6 2 at hm6_1
  change (bitN m6 2 == 1) = !G2.adj 6 3 at hm6_2
  change (bitN m6 3 == 1) = !G2.adj 6 4 at hm6_3
  change bitN m6 0 = (if G2.adj 6 1 then 0 else 1) at hbm6_0
  change bitN m6 1 = (if G2.adj 6 2 then 0 else 1) at hbm6_1
  change bitN m6 2 = (if G2.adj 6 3 then 0 else 1) at hbm6_2
  change bitN m6 3 = (if G2.adj 6 4 then 0 else 1) at hbm6_3
  change pop4 m6 = (if G2.adj 6 1 then 0 else 1) + (if G2.adj 6 2 then 0 else 1) +
      (if G2.adj 6 3 then 0 else 1) + (if G2.adj 6 4 then 0 else 1) at hpop6
  change m14 < 64 at hm14_lt
  change (bitN m14 0 == 1) = !G2.adj 1 2 at hm14_0
  change (bitN m14 1 == 1) = !G2.adj 1 3 at hm14_1
  change (bitN m14 2 == 1) = !G2.adj 1 4 at hm14_2
  change (bitN m14 3 == 1) = !G2.adj 2 3 at hm14_3
  change (bitN m14 4 == 1) = !G2.adj 2 4 at hm14_4
  change (bitN m14 5 == 1) = !G2.adj 3 4 at hm14_5
  change innerDeg4 m14 0 = _ at hid0
  change innerDeg4 m14 1 = _ at hid1
  change innerDeg4 m14 2 = _ at hid2
  change innerDeg4 m14 3 = _ at hid3
  have hG2_eq : ∀ u v : Fin 7, G2.adj u v = (mkNorm7 e56 m6 m14).adj u v := by
    have hlt : ∀ u v : Fin 7, u.val < v.val → G2.adj u v = (mkNorm7 e56 m6 m14).adj u v := by
      intro u v huv
      have hsym6 : ∀ x : Fin 7, G2.adj x 6 = G2.adj 6 x := fun x => G2.symm x 6
      have hsym5 : ∀ x : Fin 7, G2.adj x 5 = G2.adj 5 x := fun x => G2.symm x 5
      match u with
      | ⟨0, _⟩ =>
        match v with
        | ⟨0, _⟩ => exfalso; simp at huv
        | ⟨1, _⟩ => exact ha0.1
        | ⟨2, _⟩ => exact ha0.2.1
        | ⟨3, _⟩ => exact ha0.2.2.1
        | ⟨4, _⟩ => exact ha0.2.2.2.1
        | ⟨5, _⟩ => exact ha0.2.2.2.2.1
        | ⟨6, _⟩ => exact ha0.2.2.2.2.2
      | ⟨1, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ => exfalso; simp at huv
        | ⟨2, _⟩ => change G2.adj 1 2 = !(bitN m14 0 == 1); rw [hm14_0]; simp
        | ⟨3, _⟩ => change G2.adj 1 3 = !(bitN m14 1 == 1); rw [hm14_1]; simp
        | ⟨4, _⟩ => change G2.adj 1 4 = !(bitN m14 2 == 1); rw [hm14_2]; simp
        | ⟨5, _⟩ =>
          change G2.adj 1 5 = !(e56 == 0 && true)
          rw [hsym5 1, h5_vals.1]; dsimp only [e56]; cases G2.adj 5 6 <;> rfl
        | ⟨6, _⟩ => change G2.adj 1 6 = !(bitN m6 0 == 1); rw [hsym6 1, hm6_0]; simp
      | ⟨2, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exfalso; simp at huv
        | ⟨3, _⟩ => change G2.adj 2 3 = !(bitN m14 3 == 1); rw [hm14_3]; simp
        | ⟨4, _⟩ => change G2.adj 2 4 = !(bitN m14 4 == 1); rw [hm14_4]; simp
        | ⟨5, _⟩ =>
          change G2.adj 2 5 = !(e56 == 0 && false)
          rw [hsym5 2, h5_vals.2.1]; simp
        | ⟨6, _⟩ => change G2.adj 2 6 = !(bitN m6 1 == 1); rw [hsym6 2, hm6_1]; simp
      | ⟨3, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exfalso; simp at huv
        | ⟨4, _⟩ => change G2.adj 3 4 = !(bitN m14 5 == 1); rw [hm14_5]; simp
        | ⟨5, _⟩ =>
          change G2.adj 3 5 = !(e56 == 0 && false)
          rw [hsym5 3, h5_vals.2.2.1]; simp
        | ⟨6, _⟩ => change G2.adj 3 6 = !(bitN m6 2 == 1); rw [hsym6 3, hm6_2]; simp
      | ⟨4, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => exfalso; simp at huv
        | ⟨5, _⟩ =>
          change G2.adj 4 5 = !(e56 == 0 && false)
          rw [hsym5 4, h5_vals.2.2.2]; simp
        | ⟨6, _⟩ => change G2.adj 4 6 = !(bitN m6 3 == 1); rw [hsym6 4, hm6_3]; simp
      | ⟨5, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => exfalso; simp at huv
        | ⟨6, _⟩ =>
          change G2.adj 5 6 = !(e56 == 1)
          dsimp only [e56]; cases G2.adj 5 6 <;> rfl
      | ⟨6, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => exfalso; simp at huv
    intro u v
    by_cases h1 : u.val < v.val
    · exact hlt u v h1
    · by_cases h2 : v.val < u.val
      · rw [G2.symm, (mkNorm7 e56 m6 m14).symm]; exact hlt v u h2
      · have heq : u = v := Fin.ext (by omega)
        subst heq; rw [G2.loopless, (mkNorm7 e56 m6 m14).loopless]
  -- Check isRegNorm7 e56 m6 m14 = true from degrees of 1, 2, 3, 4, 6!
  have hreg7 : isRegNorm7 e56 m6 m14 = true := by
    have hd6 := hdeg_eval 6
    have hd1 := hdeg_eval 1; have hd2 := hdeg_eval 2
    have hd3 := hdeg_eval 3; have hd4 := hdeg_eval 4
    have h60 : G2.adj 6 0 = false := by rw [G2.symm]; exact ha0.2.2.2.2.2
    have h65 : G2.adj 6 5 = G2.adj 5 6 := G2.symm 6 5
    have h66 : G2.adj 6 6 = false := G2.loopless 6
    rw [h60, h65, h66] at hd6
    have h10 : G2.adj 1 0 = true := by rw [G2.symm]; exact ha0.1
    have h20 : G2.adj 2 0 = true := by rw [G2.symm]; exact ha0.2.1
    have h30 : G2.adj 3 0 = true := by rw [G2.symm]; exact ha0.2.2.1
    have h40 : G2.adj 4 0 = true := by rw [G2.symm]; exact ha0.2.2.2.1
    have h11 := G2.loopless 1; have h22 := G2.loopless 2
    have h33 := G2.loopless 3; have h44 := G2.loopless 4
    have h15 : G2.adj 1 5 = G2.adj 5 1 := G2.symm 1 5
    have h25 : G2.adj 2 5 = G2.adj 5 2 := G2.symm 2 5
    have h35 : G2.adj 3 5 = G2.adj 5 3 := G2.symm 3 5
    have h45 : G2.adj 4 5 = G2.adj 5 4 := G2.symm 4 5
    have h16 : G2.adj 1 6 = G2.adj 6 1 := G2.symm 1 6
    have h26 : G2.adj 2 6 = G2.adj 6 2 := G2.symm 2 6
    have h36 : G2.adj 3 6 = G2.adj 6 3 := G2.symm 3 6
    have h46 : G2.adj 4 6 = G2.adj 6 4 := G2.symm 4 6
    have h21 : G2.adj 2 1 = G2.adj 1 2 := G2.symm 2 1
    have h31 : G2.adj 3 1 = G2.adj 1 3 := G2.symm 3 1
    have h41 : G2.adj 4 1 = G2.adj 1 4 := G2.symm 4 1
    have h32 : G2.adj 3 2 = G2.adj 2 3 := G2.symm 3 2
    have h42 : G2.adj 4 2 = G2.adj 2 4 := G2.symm 4 2
    have h43 : G2.adj 4 3 = G2.adj 3 4 := G2.symm 4 3
    rw [h10, h11, h15, h5_vals.1, h16] at hd1
    rw [h20, h21, h22, h25, h5_vals.2.1, h26] at hd2
    rw [h30, h31, h32, h33, h35, h5_vals.2.2.1, h36] at hd3
    rw [h40, h41, h42, h43, h44, h45, h5_vals.2.2.2, h46] at hd4
    have hb01 : ∀ b : Bool, (if b then 0 else 1) + (if b then 1 else 0) = 1 :=
      fun b => by cases b <;> rfl
    have c61 := hb01 (G2.adj 6 1); have c62 := hb01 (G2.adj 6 2)
    have c63 := hb01 (G2.adj 6 3); have c64 := hb01 (G2.adj 6 4)
    have c12 := hb01 (G2.adj 1 2); have c13 := hb01 (G2.adj 1 3)
    have c14 := hb01 (G2.adj 1 4); have c23 := hb01 (G2.adj 2 3)
    have c24 := hb01 (G2.adj 2 4); have c34 := hb01 (G2.adj 3 4)
    simp only [isRegNorm7, Bool.and_eq_true, beq_iff_eq]
    have h56_cases : (G2.adj 5 6 = true ∧ e56 = 0) ∨ (G2.adj 5 6 = false ∧ e56 = 1) := by
      dsimp only [e56]; cases h : G2.adj 5 6 <;> simp
    have hb10 : bitN 1 0 = 1 := rfl
    have hb11 : bitN 1 1 = 0 := rfl
    have hb12 : bitN 1 2 = 0 := rfl
    have hb13 : bitN 1 3 = 0 := rfl
    have hb00 : bitN 0 0 = 0 := rfl
    have hb01' : bitN 0 1 = 0 := rfl
    have hb02 : bitN 0 2 = 0 := rfl
    have hb03 : bitN 0 3 = 0 := rfl
    have h1ne0 : (if (1 : Nat) = 0 then 1 else 0) = 0 := rfl
    rcases h56_cases with ⟨h56, he56⟩ | ⟨h56, he56⟩
    · rw [h56] at hd1 hd6; rw [he56]
      simp only [hpop6, hbm6_0, hbm6_1, hbm6_2, hbm6_3, hid0, hid1, hid2, hid3,
        hb10, hb11, hb12, hb13, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hd1 hd2 hd3 hd4 hd6 ⊢
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    · rw [h56] at hd1 hd6; rw [he56]
      simp only [hpop6, hbm6_0, hbm6_1, hbm6_2, hbm6_3, hid0, hid1, hid2, hid3,
        h1ne0, hb00, hb01', hb02, hb03, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at hd1 hd2 hd3 hd4 hd6 ⊢
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  have he56_lt : e56 < 2 := by dsimp only [e56]; cases G2.adj 5 6 <;> simp
  rcases norm7_has_decomp2 he56_lt hm6_lt hm14_lt hreg7 with ⟨D2, hD2, hlen2⟩
  -- Transfer D2 from mkNorm7 to G2, then to G1, then to G!
  have hD2_G2 : IsCyclePartition G2 D2 := by
    refine ⟨fun c hc => ?_, fun u v hadj => ?_⟩
    · have hsc := hD2.1 c hc
      exact ⟨hsc.1, hsc.2.1, fun e he => by rw [hG2_eq]; exact hsc.2.2 e he⟩
    · rw [hG2_eq] at hadj; exact hD2.2 u v hadj
  have hD1 := cyclePartition_of_relabel hfg2 hgf2 hD2_G2
  have hD0 := cyclePartition_of_relabel hfg1 hgf1 hD1
  exact ⟨_, hD0, by simp [hlen2]⟩

-- ----------------------------------------------------------------------------
-- 6.3 Universal Theorem for Fin 8: ALL 4-regular simple graphs on 8 vertices have c = 2!
-- ----------------------------------------------------------------------------

def norm8M5 (ei : Nat) : Nat :=
  match ei with
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | _ => 0

def norm8D6 (ei : Nat) : Nat :=
  match ei with
  | 0 => 2
  | 1 => 1
  | _ => 0

def norm8D7 (ei : Nat) : Nat :=
  match ei with
  | 0 => 2
  | 1 => 2
  | 2 => 1
  | _ => 0

def norm8CompEdge (ei m6 m7 m14 : Nat) (a b : Nat) : Bool :=
  let u := min a b
  let v := max a b
  if u == 0 then v == 5 || v == 6 || v == 7
  else if u ≥ 1 && u ≤ 4 && v ≥ 1 && v ≤ 4 then
    bitN m14 (pairs14Idx u v) == 1
  else if u ≥ 1 && u ≤ 4 && v == 5 then
    bitN (norm8M5 ei) (u - 1) == 1
  else if u ≥ 1 && u ≤ 4 && v == 6 then
    bitN m6 (u - 1) == 1
  else if u ≥ 1 && u ≤ 4 && v == 7 then
    bitN m7 (u - 1) == 1
  else if u == 5 && v == 6 then
    ei ≥ 1
  else if u == 5 && v == 7 then
    ei == 3
  else if u == 6 && v == 7 then
    ei ≥ 2
  else false

def mkNorm8 (ei m6 m7 m14 : Nat) : SimpleGraph 8 where
  adj u v := (u != v) && !(norm8CompEdge ei m6 m7 m14 u.val v.val)
  symm u v := by
    have hne : (u != v) = (v != u) := by
      have heq : (u == v) = (v == u) := by
        cases h1 : (u == v) <;> cases h2 : (v == u) <;> simp_all [beq_iff_eq]
      simp only [bne, heq]
    have hcomp : norm8CompEdge ei m6 m7 m14 u.val v.val = norm8CompEdge ei m6 m7 m14 v.val u.val := by
      unfold norm8CompEdge
      rw [Nat.min_comm u.val v.val, Nat.max_comm u.val v.val]
    rw [hne, hcomp]
  loopless u := by simp

def lookupNorm8 (code : Nat) : List (List (Fin 8)) :=
  match code with
  | 3884 => [[0, 1, 2, 4, 5, 7, 6, 3], [0, 2, 7, 1, 3, 5, 6, 4]]
  | 3890 => [[0, 1, 2, 3, 5, 7, 6, 4], [0, 2, 7, 1, 4, 5, 6, 3]]
  | 5556 => [[0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 4, 5, 7, 1, 3]]
  | 5752 => [[0, 1, 2, 6, 4, 5, 7, 3], [0, 2, 7, 6, 5, 3, 1, 4]]
  | 5804 => [[0, 1, 2, 4, 6, 5, 7, 3], [0, 2, 6, 7, 1, 3, 5, 4]]
  | 5810 => [[0, 1, 2, 3, 5, 7, 6, 4], [0, 2, 6, 5, 4, 1, 7, 3]]
  | 5916 => [[0, 1, 2, 6, 7, 5, 4, 3], [0, 2, 7, 1, 3, 5, 6, 4]]
  | 5937 => [[0, 1, 3, 2, 6, 7, 5, 4], [0, 2, 7, 1, 4, 6, 5, 3]]
  | 6516 => [[0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 7, 5, 4, 6, 1, 3]]
  | 6764 => [[0, 1, 2, 4, 5, 6, 7, 3], [0, 2, 7, 5, 3, 1, 6, 4]]
  | 6770 => [[0, 1, 2, 3, 7, 5, 6, 4], [0, 2, 7, 6, 1, 4, 5, 3]]
  | 6822 => [[0, 1, 2, 3, 5, 7, 6, 4], [0, 2, 4, 5, 6, 1, 7, 3]]
  | 6934 => [[0, 1, 2, 3, 5, 7, 6, 4], [0, 2, 7, 1, 6, 5, 4, 3]]
  | 6949 => [[0, 1, 3, 2, 7, 6, 5, 4], [0, 2, 4, 6, 1, 7, 5, 3]]
  | 9592 => [[0, 1, 2, 6, 3, 5, 7, 4], [0, 2, 7, 6, 5, 4, 1, 3]]
  | 9644 => [[0, 1, 2, 4, 5, 7, 6, 3], [0, 2, 6, 5, 3, 1, 7, 4]]
  | 9650 => [[0, 1, 2, 3, 6, 5, 7, 4], [0, 2, 6, 7, 1, 4, 5, 3]]
  | 9898 => [[0, 1, 2, 4, 5, 6, 7, 3], [0, 2, 6, 3, 5, 7, 1, 4]]
  | 10010 => [[0, 1, 2, 6, 7, 5, 3, 4], [0, 2, 7, 1, 4, 5, 6, 3]]
  | 10025 => [[0, 1, 3, 5, 7, 6, 2, 4], [0, 2, 7, 1, 4, 5, 6, 3]]
  | 10604 => [[0, 1, 2, 4, 7, 5, 6, 3], [0, 2, 7, 6, 1, 3, 5, 4]]
  | 10610 => [[0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 7, 5, 4, 1, 6, 3]]
  | 10662 => [[0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 4, 5, 7, 1, 6, 3]]
  | 10858 => [[0, 1, 2, 4, 5, 6, 7, 3], [0, 2, 7, 5, 3, 6, 1, 4]]
  | 11022 => [[0, 1, 2, 4, 5, 7, 6, 3], [0, 2, 7, 1, 6, 5, 3, 4]]
  | 11043 => [[0, 1, 4, 2, 7, 6, 5, 3], [0, 2, 3, 6, 1, 7, 5, 4]]
  | 12524 => [[0, 1, 2, 4, 5, 6, 7, 3], [0, 2, 6, 1, 3, 5, 7, 4]]
  | 12530 => [[0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 1, 4, 5, 7, 3]]
  | 12636 => [[0, 1, 2, 6, 5, 7, 4, 3], [0, 2, 7, 6, 1, 3, 5, 4]]
  | 12657 => [[0, 1, 3, 2, 6, 5, 7, 4], [0, 2, 7, 6, 1, 4, 5, 3]]
  | 12694 => [[0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 1, 7, 5, 4, 3]]
  | 12709 => [[0, 1, 3, 2, 6, 7, 5, 4], [0, 2, 4, 7, 1, 6, 5, 3]]
  | 12890 => [[0, 1, 2, 6, 5, 7, 3, 4], [0, 2, 7, 6, 1, 4, 5, 3]]
  | 12905 => [[0, 1, 3, 5, 6, 7, 2, 4], [0, 2, 6, 1, 4, 5, 7, 3]]
  | 12942 => [[0, 1, 2, 4, 5, 6, 7, 3], [0, 2, 6, 1, 7, 5, 3, 4]]
  | 12963 => [[0, 1, 4, 2, 6, 7, 5, 3], [0, 2, 3, 7, 1, 6, 5, 4]]
  | 13069 => [[0, 1, 3, 4, 5, 6, 7, 2], [0, 3, 5, 7, 1, 6, 2, 4]]
  | 13075 => [[0, 1, 4, 3, 5, 6, 7, 2], [0, 3, 2, 6, 1, 7, 5, 4]]
  | 17852 => [[0, 1, 2, 5, 3, 6, 7, 4], [0, 2, 6, 4, 5, 7, 1, 3]]
  | 18106 => [[0, 1, 2, 5, 4, 6, 7, 3], [0, 2, 6, 3, 5, 7, 1, 4]]
  | 18233 => [[0, 1, 3, 5, 4, 6, 7, 2], [0, 3, 6, 2, 5, 7, 1, 4]]
  | 18812 => [[0, 1, 2, 5, 3, 6, 7, 4], [0, 2, 7, 5, 4, 6, 1, 3]]
  | 18870 => [[0, 1, 2, 3, 5, 7, 6, 4], [0, 2, 5, 4, 7, 1, 6, 3]]
  | 19066 => [[0, 1, 2, 5, 3, 7, 6, 4], [0, 2, 7, 5, 4, 1, 6, 3]]
  | 19118 => [[0, 1, 2, 4, 5, 7, 6, 3], [0, 2, 5, 3, 7, 1, 6, 4]]
  | 19230 => [[0, 1, 2, 5, 7, 6, 3, 4], [0, 2, 7, 1, 6, 4, 5, 3]]
  | 19245 => [[0, 1, 3, 5, 2, 7, 6, 4], [0, 2, 4, 5, 7, 1, 6, 3]]
  | 19251 => [[0, 1, 4, 5, 2, 7, 6, 3], [0, 2, 3, 5, 7, 1, 6, 4]]
  | 20732 => [[0, 1, 2, 5, 4, 6, 7, 3], [0, 2, 6, 1, 3, 5, 7, 4]]
  | 20917 => [[0, 1, 3, 2, 5, 7, 6, 4], [0, 2, 6, 1, 7, 4, 5, 3]]
  | 21113 => [[0, 1, 3, 5, 2, 7, 6, 4], [0, 2, 6, 1, 4, 5, 7, 3]]
  | 21150 => [[0, 1, 2, 5, 3, 7, 6, 4], [0, 2, 6, 1, 7, 5, 4, 3]]
  | 21165 => [[0, 1, 3, 5, 7, 6, 2, 4], [0, 2, 5, 4, 6, 1, 7, 3]]
  | 21171 => [[0, 1, 4, 5, 2, 6, 7, 3], [0, 2, 3, 5, 7, 1, 6, 4]]
  | 21277 => [[0, 1, 3, 4, 5, 7, 6, 2], [0, 3, 5, 2, 7, 1, 6, 4]]
  | 24826 => [[0, 1, 2, 5, 3, 6, 7, 4], [0, 2, 6, 1, 4, 5, 7, 3]]
  | 24953 => [[0, 1, 3, 5, 2, 6, 7, 4], [0, 2, 7, 5, 4, 1, 6, 3]]
  | 24990 => [[0, 1, 2, 5, 3, 6, 7, 4], [0, 2, 6, 1, 7, 5, 4, 3]]
  | 25005 => [[0, 1, 3, 5, 2, 6, 7, 4], [0, 2, 4, 5, 7, 1, 6, 3]]
  | 25011 => [[0, 1, 4, 5, 7, 6, 2, 3], [0, 2, 5, 3, 6, 1, 7, 4]]
  | 25259 => [[0, 1, 4, 2, 5, 7, 6, 3], [0, 2, 6, 1, 7, 3, 5, 4]]
  | 25371 => [[0, 1, 4, 3, 5, 7, 6, 2], [0, 3, 6, 1, 7, 2, 5, 4]]
  | 32958 => [[0, 1, 2, 5, 7, 3, 6, 4], [0, 2, 6, 1, 7, 4, 5, 3]]
  | 33085 => [[0, 1, 3, 5, 7, 2, 6, 4], [0, 2, 5, 4, 7, 1, 6, 3]]
  | 33339 => [[0, 1, 4, 5, 7, 2, 6, 3], [0, 2, 5, 3, 7, 1, 6, 4]]
  | 49215 => [[0, 1, 5, 2, 6, 3, 7, 4], [0, 2, 7, 1, 6, 4, 5, 3]]
  | _ => []

def isRegNorm8 (ei m6 m7 m14 : Nat) : Bool :=
  let m5 := norm8M5 ei
  pop4 m6 == norm8D6 ei &&
  pop4 m7 == norm8D7 ei &&
  (bitN m5 0 + bitN m6 0 + bitN m7 0 + innerDeg4 m14 0 == 3) &&
  (bitN m5 1 + bitN m6 1 + bitN m7 1 + innerDeg4 m14 1 == 3) &&
  (bitN m5 2 + bitN m6 2 + bitN m7 2 + innerDeg4 m14 2 == 3) &&
  (bitN m5 3 + bitN m6 3 + bitN m7 3 + innerDeg4 m14 3 == 3)

def checkNorm8Ei (ei : Nat) : Bool :=
  let m5 := norm8M5 ei
  (masksPop4Fast (norm8D6 ei)).all fun m6 =>
    (masksPop4Fast (norm8D7 ei)).all fun m7 =>
      let b0 := bitN m5 0 + bitN m6 0 + bitN m7 0
      let b1 := bitN m5 1 + bitN m6 1 + bitN m7 1
      let b2 := bitN m5 2 + bitN m6 2 + bitN m7 2
      let b3 := bitN m5 3 + bitN m6 3 + bitN m7 3
      if b0 ≤ 3 && b1 ≤ 3 && b2 ≤ 3 && b3 ≤ 3 then
        (validM14 (3 - b0) (3 - b1) (3 - b2) (3 - b3)).all fun m14 =>
          let code := ((ei * 16 + m6) * 16 + m7) * 64 + m14
          checkTwoHamCycles (mkNorm8 ei m6 m7 m14) (lookupNorm8 code)
      else true

theorem all_norm8_ei0 : checkNorm8Ei 0 = true := by decide
theorem all_norm8_ei1 : checkNorm8Ei 1 = true := by decide
theorem all_norm8_ei2 : checkNorm8Ei 2 = true := by decide
theorem all_norm8_ei3 : checkNorm8Ei 3 = true := by decide

theorem norm8_has_decomp2 {ei m6 m7 m14 : Nat}
    (hei : ei < 4) (hm6 : m6 < 16) (hm7 : m7 < 16) (hm14 : m14 < 64)
    (hreg : isRegNorm8 ei m6 m7 m14 = true)
    (h4 : IsFourReg (mkNorm8 ei m6 m7 m14)) :
    ∃ D : List (List (Fin 8)), IsCyclePartition (mkNorm8 ei m6 m7 m14) D ∧ D.length = 2 := by
  have hall : checkNorm8Ei ei = true := by
    have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact all_norm8_ei0
    · exact all_norm8_ei1
    · exact all_norm8_ei2
    · exact all_norm8_ei3
  simp only [isRegNorm8, Bool.and_eq_true, beq_iff_eq] at hreg
  rcases hreg with ⟨⟨⟨⟨⟨hpop6, hpop7⟩, hd0⟩, hd1⟩, hd2⟩, hd3⟩
  have hd6_le : norm8D6 ei ≤ 2 := by
    have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hd7_le : norm8D7 ei ≤ 2 := by
    have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hm6_mem : m6 ∈ masksPop4Fast (norm8D6 ei) := by
    rw [← hpop6]; exact mem_masksPop4Fast hm6 (by omega)
  have hm7_mem : m7 ∈ masksPop4Fast (norm8D7 ei) := by
    rw [← hpop7]; exact mem_masksPop4Fast hm7 (by omega)
  have hm14_mem : m14 ∈ validM14
      (3 - (bitN (norm8M5 ei) 0 + bitN m6 0 + bitN m7 0))
      (3 - (bitN (norm8M5 ei) 1 + bitN m6 1 + bitN m7 1))
      (3 - (bitN (norm8M5 ei) 2 + bitN m6 2 + bitN m7 2))
      (3 - (bitN (norm8M5 ei) 3 + bitN m6 3 + bitN m7 3)) := by
    have e0 : 3 - (bitN (norm8M5 ei) 0 + bitN m6 0 + bitN m7 0) = innerDeg4 m14 0 := by omega
    have e1 : 3 - (bitN (norm8M5 ei) 1 + bitN m6 1 + bitN m7 1) = innerDeg4 m14 1 := by omega
    have e2 : 3 - (bitN (norm8M5 ei) 2 + bitN m6 2 + bitN m7 2) = innerDeg4 m14 2 := by omega
    have e3 : 3 - (bitN (norm8M5 ei) 3 + bitN m6 3 + bitN m7 3) = innerDeg4 m14 3 := by omega
    rw [e0, e1, e2, e3]
    exact mem_validM14 hm14
  simp only [checkNorm8Ei, List.all_eq_true] at hall
  have h1 := hall m6 hm6_mem m7 hm7_mem
  have hcond : (decide (bitN (norm8M5 ei) 0 + bitN m6 0 + bitN m7 0 ≤ 3) &&
      decide (bitN (norm8M5 ei) 1 + bitN m6 1 + bitN m7 1 ≤ 3) &&
      decide (bitN (norm8M5 ei) 2 + bitN m6 2 + bitN m7 2 ≤ 3) &&
      decide (bitN (norm8M5 ei) 3 + bitN m6 3 + bitN m7 3 ≤ 3)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  simp only [hcond, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 m14 hm14_mem
  exact ⟨lookupNorm8 (((ei * 16 + m6) * 16 + m7) * 64 + m14),
    checkTwoHamCycles_sound (by omega) h4 h2⟩

-- Explicit {5,6,7}-permutations on Fin 8 fixing {0,1,2,3,4}
def swap67Fin8 (x : Fin 8) : Fin 8 :=
  match x with | 6 => 7 | 7 => 6 | _ => x

def swap56Fin8 (x : Fin 8) : Fin 8 :=
  match x with | 5 => 6 | 6 => 5 | _ => x

def rot567Fin8 (x : Fin 8) : Fin 8 :=
  match x with | 5 => 6 | 6 => 7 | 7 => 5 | _ => x

def rot576Fin8 (x : Fin 8) : Fin 8 :=
  match x with | 5 => 7 | 6 => 5 | 7 => 6 | _ => x

theorem normalize_567 (G : SimpleGraph 8)
    (h0 : ∀ v : Fin 8, G.adj 0 v = decide (1 ≤ v.val ∧ v.val ≤ 4)) :
    ∃ (f g : Fin 8 → Fin 8) (ei : Nat),
      ei < 4 ∧
      (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x) ∧
      (∀ v : Fin 8, (relabelGraph G g).adj 0 v = decide (1 ≤ v.val ∧ v.val ≤ 4)) ∧
      (relabelGraph G g).adj 5 6 = decide (ei = 0) ∧
      (relabelGraph G g).adj 5 7 = decide (ei < 3) ∧
      (relabelGraph G g).adj 6 7 = decide (ei < 2) := by
  have h_id_inv : ∀ x : Fin 8, id (id x) = x := fun _ => rfl
  have h_s67_inv : ∀ x : Fin 8, swap67Fin8 (swap67Fin8 x) = x := by decide
  have h_s56_inv : ∀ x : Fin 8, swap56Fin8 (swap56Fin8 x) = x := by decide
  have h_r1 : ∀ x : Fin 8, rot576Fin8 (rot567Fin8 x) = x := by decide
  have h_r2 : ∀ x : Fin 8, rot567Fin8 (rot576Fin8 x) = x := by decide
  have h_s67_0 : ∀ v : Fin 8, decide (1 ≤ (swap67Fin8 v).val ∧ (swap67Fin8 v).val ≤ 4) =
      decide (1 ≤ v.val ∧ v.val ≤ 4) := by decide
  have h_s56_0 : ∀ v : Fin 8, decide (1 ≤ (swap56Fin8 v).val ∧ (swap56Fin8 v).val ≤ 4) =
      decide (1 ≤ v.val ∧ v.val ≤ 4) := by decide
  have h_r_0 : ∀ v : Fin 8, decide (1 ≤ (rot567Fin8 v).val ∧ (rot567Fin8 v).val ≤ 4) =
      decide (1 ≤ v.val ∧ v.val ≤ 4) := by decide
  cases h56 : G.adj 5 6 <;> cases h57 : G.adj 5 7 <;> cases h67 : G.adj 6 7
  · -- (F, F, F) -> ei = 3, id
    exact ⟨id, id, 3, by omega, h_id_inv, h_id_inv, h0, h56, h57, h67⟩
  · -- (F, F, T) -> ei = 2, swap56: new (5,6)=(6,5)=F, (5,7)=(6,7)=T, (6,7)=(5,7)=F
    refine ⟨swap56Fin8, swap56Fin8, 2, by omega, h_s56_inv, h_s56_inv, ?_, ?_, ?_, ?_⟩
    · intro v; change G.adj 0 (swap56Fin8 v) = _; rw [h0, h_s56_0]
    · change G.adj 6 5 = false; rw [G.symm]; exact h56
    · change G.adj 6 7 = true; exact h67
    · change G.adj 5 7 = false; exact h57
  · -- (F, T, F) -> ei = 2, id
    exact ⟨id, id, 2, by omega, h_id_inv, h_id_inv, h0, h56, h57, h67⟩
  · -- (F, T, T) -> ei = 1, id
    exact ⟨id, id, 1, by omega, h_id_inv, h_id_inv, h0, h56, h57, h67⟩
  · -- (T, F, F) -> ei = 2, swap67: new (5,6)=(5,7)=F, (5,7)=(5,6)=T, (6,7)=(7,6)=F
    refine ⟨swap67Fin8, swap67Fin8, 2, by omega, h_s67_inv, h_s67_inv, ?_, ?_, ?_, ?_⟩
    · intro v; change G.adj 0 (swap67Fin8 v) = _; rw [h0, h_s67_0]
    · change G.adj 5 7 = false; exact h57
    · change G.adj 5 6 = true; exact h56
    · change G.adj 7 6 = false; rw [G.symm]; exact h67
  · -- (T, F, T) -> ei = 1, swap67: new (5,6)=(5,7)=F, (5,7)=(5,6)=T, (6,7)=(7,6)=T
    refine ⟨swap67Fin8, swap67Fin8, 1, by omega, h_s67_inv, h_s67_inv, ?_, ?_, ?_, ?_⟩
    · intro v; change G.adj 0 (swap67Fin8 v) = _; rw [h0, h_s67_0]
    · change G.adj 5 7 = false; exact h57
    · change G.adj 5 6 = true; exact h56
    · change G.adj 7 6 = true; rw [G.symm]; exact h67
  · -- (T, T, F) -> ei = 1, rot567: new (5,6)=(6,7)=F, (5,7)=(6,5)=T, (6,7)=(7,5)=T
    refine ⟨rot576Fin8, rot567Fin8, 1, by omega, h_r1, h_r2, ?_, ?_, ?_, ?_⟩
    · intro v; change G.adj 0 (rot567Fin8 v) = _; rw [h0, h_r_0]
    · change G.adj 6 7 = false; exact h67
    · change G.adj 6 5 = true; rw [G.symm]; exact h56
    · change G.adj 7 5 = true; rw [G.symm]; exact h57
  · -- (T, T, T) -> ei = 0, id
    exact ⟨id, id, 0, by omega, h_id_inv, h_id_inv, h0, h56, h57, h67⟩

theorem ded_adj5_norm8 (ei : Nat) (hei : ei < 4) (b1 b2 b3 b4 : Bool)
    (hm12 : b1 = true → b2 = false → False)
    (hm23 : b2 = true → b3 = false → False)
    (hm34 : b3 = true → b4 = false → False)
    (hdeg : (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
            (if b4 then 1 else 0) + (if decide (ei = 0) then 1 else 0) +
            (if decide (ei < 3) then 1 else 0) = 4) :
    b1 = !(bitN (norm8M5 ei) 0 == 1) ∧ b2 = !(bitN (norm8M5 ei) 1 == 1) ∧
    b3 = !(bitN (norm8M5 ei) 2 == 1) ∧ b4 = !(bitN (norm8M5 ei) 3 == 1) := by
  have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
  (cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all [norm8M5, bitN])

theorem sum4_comp_eq (b1 b2 b3 b4 : Bool) (x : Nat)
    (hsum : (if b1 then 1 else 0) + (if b2 then 1 else 0) +
            (if b3 then 1 else 0) + (if b4 then 1 else 0) + x = 4) :
    (if b1 then 0 else 1) + (if b2 then 0 else 1) +
    (if b3 then 0 else 1) + (if b4 then 0 else 1) = x := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp at hsum ⊢ <;> omega

theorem sum6_comp_eq (b1 b2 b3 b4 b5 b6 : Bool)
    (hsum : 1 + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
            (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) = 4) :
    (if b4 then 0 else 1) + (if b5 then 0 else 1) + (if b6 then 0 else 1) +
    ((if b1 then 0 else 1) + (if b2 then 0 else 1) + (if b3 then 0 else 1)) = 3 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp at hsum ⊢

-- THEOREM 2b: UNIVERSALLY EVERY 4-regular simple graph on Fin 8 decomposes into 2 cycles (c = 2 < 3)!
theorem all_four_reg_8_decomp2 (G : SimpleGraph 8) (h4 : IsFourReg G) :
    ∃ D : List (List (Fin 8)), IsCyclePartition G D ∧ D.length = 2 := by
  -- Step 1: normalize N(0) = {1,2,3,4}
  rcases normalize_n0 (by omega) G h4 with ⟨f1, g1, hfg1, hgf1, h0_1⟩
  let G1 := relabelGraph G g1
  have h4_1 : IsFourReg G1 := isFourReg_relabel h4 hfg1 hgf1
  -- Step 2: normalize {5,6,7} triangle pattern to ei ∈ {0,1,2,3}
  rcases normalize_567 G1 h0_1 with ⟨f2, g2, ei, hei, hfg2, hgf2, h0_2, h56_2, h57_2, h67_2⟩
  let G2 := relabelGraph G1 g2
  have h4_2 : IsFourReg G2 := isFourReg_relabel h4_1 hfg2 hgf2
  -- Step 3: normalize N_comp(5) in {1,2,3,4} to prefix (fixes 0, 5, 6, 7!)
  rcases normalize_n5_in_14 (by omega) G2 h0_2 with ⟨f3, g3, hfg3, hgf3, hfix3, h0_3, h5_mono⟩
  let G3 := relabelGraph G2 g3
  have h4_3 : IsFourReg G3 := isFourReg_relabel h4_2 hfg3 hgf3
  have h56_3 : G3.adj 5 6 = decide (ei = 0) := by
    simp only [G3, relabelGraph, hfix3 5 (by decide), hfix3 6 (by decide)]; exact h56_2
  have h57_3 : G3.adj 5 7 = decide (ei < 3) := by
    simp only [G3, relabelGraph, hfix3 5 (by decide), hfix3 7 (by decide)]; exact h57_2
  have h67_3 : G3.adj 6 7 = decide (ei < 2) := by
    simp only [G3, relabelGraph, hfix3 6 (by decide), hfix3 7 (by decide)]; exact h67_2
  -- Helper: compute deg G3 u explicitly for u = 0..7
  have hdeg_eval : ∀ u : Fin 8,
      (if G3.adj u 0 then 1 else 0) + (if G3.adj u 1 then 1 else 0) +
      (if G3.adj u 2 then 1 else 0) + (if G3.adj u 3 then 1 else 0) +
      (if G3.adj u 4 then 1 else 0) + (if G3.adj u 5 then 1 else 0) +
      (if G3.adj u 6 then 1 else 0) + (if G3.adj u 7 then 1 else 0) = 4 := by
    intro u
    have hd := h4_3 u
    unfold deg at hd
    have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    rw [hfr] at hd
    simp only [List.countP_cons, List.countP_nil] at hd
    omega
  have ha0 : G3.adj 0 1 = true ∧ G3.adj 0 2 = true ∧ G3.adj 0 3 = true ∧ G3.adj 0 4 = true ∧
      G3.adj 0 5 = false ∧ G3.adj 0 6 = false ∧ G3.adj 0 7 = false :=
    ⟨h0_3 1, h0_3 2, h0_3 3, h0_3 4, h0_3 5, h0_3 6, h0_3 7⟩
  -- Deduce G3.adj 5 v for v ∈ {1,2,3,4} from deg G3 5 = 4, h5_mono, and ei!
  have h5_vals :
      G3.adj 5 1 = !(bitN (norm8M5 ei) 0 == 1) ∧
      G3.adj 5 2 = !(bitN (norm8M5 ei) 1 == 1) ∧
      G3.adj 5 3 = !(bitN (norm8M5 ei) 2 == 1) ∧
      G3.adj 5 4 = !(bitN (norm8M5 ei) 3 == 1) := by
    have hdeg5 := hdeg_eval 5
    have h50 : G3.adj 5 0 = false := by rw [G3.symm]; exact ha0.2.2.2.2.1
    have h55 : G3.adj 5 5 = false := G3.loopless 5
    rw [h50, h55, h56_3, h57_3] at hdeg5
    exact ded_adj5_norm8 ei hei (G3.adj 5 1) (G3.adj 5 2) (G3.adj 5 3) (G3.adj 5 4)
      (h5_mono 1 2 (by omega) (by omega) (by omega))
      (h5_mono 2 3 (by omega) (by omega) (by omega))
      (h5_mono 3 4 (by omega) (by omega) (by omega))
      (by simp only [Bool.false_eq_true, ↓reduceIte] at hdeg5; omega)
  let m6 : Nat := extractMask14 G3 (by omega) 6
  let m7 : Nat := extractMask14 G3 (by omega) 7
  let m14 : Nat := extractM14 G3 (by omega)
  rcases bitN_mask4 (G3.adj 6 1) (G3.adj 6 2) (G3.adj 6 3) (G3.adj 6 4) with
    ⟨hm6_lt, hm6_0, hm6_1, hm6_2, hm6_3, hbm6_0, hbm6_1, hbm6_2, hbm6_3, hpop6⟩
  rcases bitN_mask4 (G3.adj 7 1) (G3.adj 7 2) (G3.adj 7 3) (G3.adj 7 4) with
    ⟨hm7_lt, hm7_0, hm7_1, hm7_2, hm7_3, hbm7_0, hbm7_1, hbm7_2, hbm7_3, hpop7⟩
  rcases bitN_mask6 (G3.adj 1 2) (G3.adj 1 3) (G3.adj 1 4)
                    (G3.adj 2 3) (G3.adj 2 4) (G3.adj 3 4) with
    ⟨hm14_lt, hm14_0, hm14_1, hm14_2, hm14_3, hm14_4, hm14_5, hid0, hid1, hid2, hid3⟩
  change m6 < 16 at hm6_lt
  change (bitN m6 0 == 1) = !G3.adj 6 1 at hm6_0
  change (bitN m6 1 == 1) = !G3.adj 6 2 at hm6_1
  change (bitN m6 2 == 1) = !G3.adj 6 3 at hm6_2
  change (bitN m6 3 == 1) = !G3.adj 6 4 at hm6_3
  change bitN m6 0 = (if G3.adj 6 1 then 0 else 1) at hbm6_0
  change bitN m6 1 = (if G3.adj 6 2 then 0 else 1) at hbm6_1
  change bitN m6 2 = (if G3.adj 6 3 then 0 else 1) at hbm6_2
  change bitN m6 3 = (if G3.adj 6 4 then 0 else 1) at hbm6_3
  change pop4 m6 = _ at hpop6
  change m7 < 16 at hm7_lt
  change (bitN m7 0 == 1) = !G3.adj 7 1 at hm7_0
  change (bitN m7 1 == 1) = !G3.adj 7 2 at hm7_1
  change (bitN m7 2 == 1) = !G3.adj 7 3 at hm7_2
  change (bitN m7 3 == 1) = !G3.adj 7 4 at hm7_3
  change bitN m7 0 = (if G3.adj 7 1 then 0 else 1) at hbm7_0
  change bitN m7 1 = (if G3.adj 7 2 then 0 else 1) at hbm7_1
  change bitN m7 2 = (if G3.adj 7 3 then 0 else 1) at hbm7_2
  change bitN m7 3 = (if G3.adj 7 4 then 0 else 1) at hbm7_3
  change pop4 m7 = _ at hpop7
  change m14 < 64 at hm14_lt
  change (bitN m14 0 == 1) = !G3.adj 1 2 at hm14_0
  change (bitN m14 1 == 1) = !G3.adj 1 3 at hm14_1
  change (bitN m14 2 == 1) = !G3.adj 1 4 at hm14_2
  change (bitN m14 3 == 1) = !G3.adj 2 3 at hm14_3
  change (bitN m14 4 == 1) = !G3.adj 2 4 at hm14_4
  change (bitN m14 5 == 1) = !G3.adj 3 4 at hm14_5
  change innerDeg4 m14 0 = _ at hid0
  change innerDeg4 m14 1 = _ at hid1
  change innerDeg4 m14 2 = _ at hid2
  change innerDeg4 m14 3 = _ at hid3
  -- Prove G3.adj = (mkNorm8 ei m6 m7 m14).adj for all u, v : Fin 8!
  have hG3_eq : ∀ u v : Fin 8, G3.adj u v = (mkNorm8 ei m6 m7 m14).adj u v := by
    have hlt : ∀ u v : Fin 8, u.val < v.val → G3.adj u v = (mkNorm8 ei m6 m7 m14).adj u v := by
      intro u v huv
      have hsym5 : ∀ x : Fin 8, G3.adj x 5 = G3.adj 5 x := fun x => G3.symm x 5
      have hsym6 : ∀ x : Fin 8, G3.adj x 6 = G3.adj 6 x := fun x => G3.symm x 6
      have hsym7 : ∀ x : Fin 8, G3.adj x 7 = G3.adj 7 x := fun x => G3.symm x 7
      match u with
      | ⟨0, _⟩ =>
        match v with
        | ⟨0, _⟩ => exfalso; simp at huv
        | ⟨1, _⟩ => exact ha0.1
        | ⟨2, _⟩ => exact ha0.2.1
        | ⟨3, _⟩ => exact ha0.2.2.1
        | ⟨4, _⟩ => exact ha0.2.2.2.1
        | ⟨5, _⟩ => exact ha0.2.2.2.2.1
        | ⟨6, _⟩ => exact ha0.2.2.2.2.2.1
        | ⟨7, _⟩ => exact ha0.2.2.2.2.2.2
      | ⟨1, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ => exfalso; simp at huv
        | ⟨2, _⟩ => change G3.adj 1 2 = !(bitN m14 0 == 1); rw [hm14_0]; simp
        | ⟨3, _⟩ => change G3.adj 1 3 = !(bitN m14 1 == 1); rw [hm14_1]; simp
        | ⟨4, _⟩ => change G3.adj 1 4 = !(bitN m14 2 == 1); rw [hm14_2]; simp
        | ⟨5, _⟩ => change G3.adj 1 5 = !(bitN (norm8M5 ei) 0 == 1); rw [hsym5 1, h5_vals.1]
        | ⟨6, _⟩ => change G3.adj 1 6 = !(bitN m6 0 == 1); rw [hsym6 1, hm6_0]; simp
        | ⟨7, _⟩ => change G3.adj 1 7 = !(bitN m7 0 == 1); rw [hsym7 1, hm7_0]; simp
      | ⟨2, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exfalso; simp at huv
        | ⟨3, _⟩ => change G3.adj 2 3 = !(bitN m14 3 == 1); rw [hm14_3]; simp
        | ⟨4, _⟩ => change G3.adj 2 4 = !(bitN m14 4 == 1); rw [hm14_4]; simp
        | ⟨5, _⟩ => change G3.adj 2 5 = !(bitN (norm8M5 ei) 1 == 1); rw [hsym5 2, h5_vals.2.1]
        | ⟨6, _⟩ => change G3.adj 2 6 = !(bitN m6 1 == 1); rw [hsym6 2, hm6_1]; simp
        | ⟨7, _⟩ => change G3.adj 2 7 = !(bitN m7 1 == 1); rw [hsym7 2, hm7_1]; simp
      | ⟨3, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exfalso; simp at huv
        | ⟨4, _⟩ => change G3.adj 3 4 = !(bitN m14 5 == 1); rw [hm14_5]; simp
        | ⟨5, _⟩ => change G3.adj 3 5 = !(bitN (norm8M5 ei) 2 == 1); rw [hsym5 3, h5_vals.2.2.1]
        | ⟨6, _⟩ => change G3.adj 3 6 = !(bitN m6 2 == 1); rw [hsym6 3, hm6_2]; simp
        | ⟨7, _⟩ => change G3.adj 3 7 = !(bitN m7 2 == 1); rw [hsym7 3, hm7_2]; simp
      | ⟨4, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => exfalso; simp at huv
        | ⟨5, _⟩ => change G3.adj 4 5 = !(bitN (norm8M5 ei) 3 == 1); rw [hsym5 4, h5_vals.2.2.2]
        | ⟨6, _⟩ => change G3.adj 4 6 = !(bitN m6 3 == 1); rw [hsym6 4, hm6_3]; simp
        | ⟨7, _⟩ => change G3.adj 4 7 = !(bitN m7 3 == 1); rw [hsym7 4, hm7_3]; simp
      | ⟨5, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => exfalso; simp at huv
        | ⟨6, _⟩ =>
          change G3.adj 5 6 = !(decide (ei ≥ 1))
          rw [h56_3]; have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> rfl
        | ⟨7, _⟩ =>
          change G3.adj 5 7 = !(ei == 3)
          rw [h57_3]; have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> rfl
      | ⟨6, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => exfalso; simp at huv
        | ⟨7, _⟩ =>
          change G3.adj 6 7 = !(decide (ei ≥ 2))
          rw [h67_3]; have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> rfl
      | ⟨7, _⟩ =>
        match v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => exfalso; simp at huv
    intro u v
    by_cases h1 : u.val < v.val
    · exact hlt u v h1
    · by_cases h2 : v.val < u.val
      · rw [G3.symm, (mkNorm8 ei m6 m7 m14).symm]; exact hlt v u h2
      · have heq : u = v := Fin.ext (by omega)
        subst heq; rw [G3.loopless, (mkNorm8 ei m6 m7 m14).loopless]
  -- Prove isRegNorm8 ei m6 m7 m14 = true instantaneously via sum4_comp_eq / sum6_comp_eq!
  have hreg8 : isRegNorm8 ei m6 m7 m14 = true := by
    have hd6 := hdeg_eval 6; have hd7 := hdeg_eval 7
    have hd1 := hdeg_eval 1; have hd2 := hdeg_eval 2
    have hd3 := hdeg_eval 3; have hd4 := hdeg_eval 4
    have h60 : G3.adj 6 0 = false := by rw [G3.symm]; exact ha0.2.2.2.2.2.1
    have h65 : G3.adj 6 5 = G3.adj 5 6 := G3.symm 6 5
    have h66 : G3.adj 6 6 = false := G3.loopless 6
    rw [h60, h65, h56_3, h66, h67_3] at hd6
    have h70 : G3.adj 7 0 = false := by rw [G3.symm]; exact ha0.2.2.2.2.2.2
    have h75 : G3.adj 7 5 = G3.adj 5 7 := G3.symm 7 5
    have h76 : G3.adj 7 6 = G3.adj 6 7 := G3.symm 7 6
    have h77 : G3.adj 7 7 = false := G3.loopless 7
    rw [h70, h75, h57_3, h76, h67_3, h77] at hd7
    have h10 : G3.adj 1 0 = true := by rw [G3.symm]; exact ha0.1
    have h20 : G3.adj 2 0 = true := by rw [G3.symm]; exact ha0.2.1
    have h30 : G3.adj 3 0 = true := by rw [G3.symm]; exact ha0.2.2.1
    have h40 : G3.adj 4 0 = true := by rw [G3.symm]; exact ha0.2.2.2.1
    have h11 := G3.loopless 1; have h22 := G3.loopless 2
    have h33 := G3.loopless 3; have h44 := G3.loopless 4
    have h15 : G3.adj 1 5 = G3.adj 5 1 := G3.symm 1 5
    have h25 : G3.adj 2 5 = G3.adj 5 2 := G3.symm 2 5
    have h35 : G3.adj 3 5 = G3.adj 5 3 := G3.symm 3 5
    have h45 : G3.adj 4 5 = G3.adj 5 4 := G3.symm 4 5
    have h16 : G3.adj 1 6 = G3.adj 6 1 := G3.symm 1 6
    have h26 : G3.adj 2 6 = G3.adj 6 2 := G3.symm 2 6
    have h36 : G3.adj 3 6 = G3.adj 6 3 := G3.symm 3 6
    have h46 : G3.adj 4 6 = G3.adj 6 4 := G3.symm 4 6
    have h17 : G3.adj 1 7 = G3.adj 7 1 := G3.symm 1 7
    have h27 : G3.adj 2 7 = G3.adj 7 2 := G3.symm 2 7
    have h37 : G3.adj 3 7 = G3.adj 7 3 := G3.symm 3 7
    have h47 : G3.adj 4 7 = G3.adj 7 4 := G3.symm 4 7
    have h21 : G3.adj 2 1 = G3.adj 1 2 := G3.symm 2 1
    have h31 : G3.adj 3 1 = G3.adj 1 3 := G3.symm 3 1
    have h41 : G3.adj 4 1 = G3.adj 1 4 := G3.symm 4 1
    have h32 : G3.adj 3 2 = G3.adj 2 3 := G3.symm 3 2
    have h42 : G3.adj 4 2 = G3.adj 2 4 := G3.symm 4 2
    have h43 : G3.adj 4 3 = G3.adj 3 4 := G3.symm 4 3
    rw [h10, h11, h15, h5_vals.1, h16, h17] at hd1
    rw [h20, h21, h22, h25, h5_vals.2.1, h26, h27] at hd2
    rw [h30, h31, h32, h33, h35, h5_vals.2.2.1, h36, h37] at hd3
    rw [h40, h41, h42, h43, h44, h45, h5_vals.2.2.2, h46, h47] at hd4
    have hm5_bit : ∀ b : Nat, b < 4 →
        bitN (norm8M5 ei) b = if !(bitN (norm8M5 ei) b == 1) then 0 else 1 := by
      intro b hb
      have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
      have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases ‹ei = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
      rcases ‹b = 0 ∨ _› with rfl | rfl | rfl | rfl <;> rfl
    have he6 : (if decide (ei = 0) then 1 else 0) + (if decide (ei < 2) then 1 else 0) = norm8D6 ei := by
      have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have he7 : (if decide (ei < 3) then 1 else 0) + (if decide (ei < 2) then 1 else 0) = norm8D7 ei := by
      have : ei = 0 ∨ ei = 1 ∨ ei = 2 ∨ ei = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hd1 hd2 hd3 hd4 hd6 hd7
    have hp6 : pop4 m6 = norm8D6 ei := by
      rw [hpop6]; apply sum4_comp_eq; rw [← he6, ← Nat.add_assoc]; exact hd6
    have hp7 : pop4 m7 = norm8D7 ei := by
      rw [hpop7]; apply sum4_comp_eq; rw [← he7, ← Nat.add_assoc]; exact hd7
    have hq1 : bitN (norm8M5 ei) 0 + bitN m6 0 + bitN m7 0 + innerDeg4 m14 0 = 3 := by
      rw [hm5_bit 0 (by omega), hbm6_0, hbm7_0, hid0]
      exact sum6_comp_eq (G3.adj 1 2) (G3.adj 1 3) (G3.adj 1 4)
        (!(bitN (norm8M5 ei) 0 == 1)) (G3.adj 6 1) (G3.adj 7 1) hd1
    have hq2 : bitN (norm8M5 ei) 1 + bitN m6 1 + bitN m7 1 + innerDeg4 m14 1 = 3 := by
      rw [hm5_bit 1 (by omega), hbm6_1, hbm7_1, hid1]
      exact sum6_comp_eq (G3.adj 1 2) (G3.adj 2 3) (G3.adj 2 4)
        (!(bitN (norm8M5 ei) 1 == 1)) (G3.adj 6 2) (G3.adj 7 2) hd2
    have hq3 : bitN (norm8M5 ei) 2 + bitN m6 2 + bitN m7 2 + innerDeg4 m14 2 = 3 := by
      rw [hm5_bit 2 (by omega), hbm6_2, hbm7_2, hid2]
      exact sum6_comp_eq (G3.adj 1 3) (G3.adj 2 3) (G3.adj 3 4)
        (!(bitN (norm8M5 ei) 2 == 1)) (G3.adj 6 3) (G3.adj 7 3) hd3
    have hq4 : bitN (norm8M5 ei) 3 + bitN m6 3 + bitN m7 3 + innerDeg4 m14 3 = 3 := by
      rw [hm5_bit 3 (by omega), hbm6_3, hbm7_3, hid3]
      exact sum6_comp_eq (G3.adj 1 4) (G3.adj 2 4) (G3.adj 3 4)
        (!(bitN (norm8M5 ei) 3 == 1)) (G3.adj 6 4) (G3.adj 7 4) hd4
    simp only [isRegNorm8, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hp6, hp7⟩, hq1⟩, hq2⟩, hq3⟩, hq4⟩
  have h4_norm : IsFourReg (mkNorm8 ei m6 m7 m14) := by
    intro u; unfold deg
    have heq : (fun v => (mkNorm8 ei m6 m7 m14).adj u v) = (fun v => G3.adj u v) := by
      funext v; exact (hG3_eq u v).symm
    rw [heq]; exact h4_3 u
  rcases norm8_has_decomp2 hei hm6_lt hm7_lt hm14_lt hreg8 h4_norm with ⟨D3, hD3, hlen3⟩
  have hD3_G3 : IsCyclePartition G3 D3 := by
    refine ⟨fun c hc => ?_, fun u v hadj => ?_⟩
    · have hsc := hD3.1 c hc
      exact ⟨hsc.1, hsc.2.1, fun e he => by rw [hG3_eq]; exact hsc.2.2 e he⟩
    · rw [hG3_eq] at hadj; exact hD3.2 u v hadj
  have hD2 := cyclePartition_of_relabel hfg3 hgf3 hD3_G3
  have hD1 := cyclePartition_of_relabel hfg2 hgf2 hD2
  have hD0 := cyclePartition_of_relabel hfg1 hgf1 hD1
  exact ⟨_, hD0, by simp [hlen3]⟩

-- ============================================================================
-- Section 7: Infinite Extremal Family G_p (n = 9p + 11, Exact c(G_p) = 4p + 4 = (4n - 8)/9)
-- ============================================================================

-- 7.1 Universal double-counting identity: deg G u = 2 * #{C ∈ D | u ∈ C}
theorem sum_countP_swap {α β : Type} (A : List α) (B : List β) (P : α → β → Bool) :
    (A.map (fun a => B.countP (fun b => P a b))).sum =
    (B.map (fun b => A.countP (fun a => P a b))).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil]
    have hzero : ∀ M : List β, (M.map (fun _ => 0)).sum = 0 := by
      intro M; induction M with | nil => rfl | cons _ t ih => simp [List.map_cons, List.sum_cons, ih]
    exact (hzero B).symm
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction B with
    | nil => simp
    | cons b r ihr =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.countP_cons]
      omega

theorem deg_eq_twice_cycle_count {n : Nat} {G : SimpleGraph n} {D : List (List (Fin n))}
    (hD : IsCyclePartition G D) (u : Fin n) :
    deg G u = 2 * D.countP (fun cyc => decide (u ∈ cyc)) := by
  have hstep1 : deg G u = ((List.finRange n).map (fun v => D.countP (fun cyc => cycleHasEdge cyc u v))).sum := by
    unfold deg
    have haux : ∀ M : List (Fin n),
        M.countP (fun v => G.adj u v) = (M.map (fun v => D.countP (fun cyc => cycleHasEdge cyc u v))).sum := by
      intro M
      induction M with
      | nil => simp
      | cons v r ih =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
        cases hadj : G.adj u v
        · have hzero : D.countP (fun cyc => cycleHasEdge cyc u v) = 0 := by
            rw [List.countP_eq_zero]
            intro cyc hmem
            cases hce : cycleHasEdge cyc u v
            · simp
            · exfalso
              have := cycleHasEdge_imp_adj (hD.1 cyc hmem) hce
              rw [hadj] at this; cases this
          simp [hzero]
        · have hone := hD.2 u v hadj
          unfold edgeCoverCount at hone
          simp [hone]; omega
    exact haux (List.finRange n)
  rw [hstep1, sum_countP_swap]
  have hstep2 : ∀ L : List (List (Fin n)), (∀ cyc ∈ L, IsSimpleCycle G cyc) →
      (L.map (fun cyc => (List.finRange n).countP (fun v => cycleHasEdge cyc u v))).sum =
      2 * L.countP (fun cyc => decide (u ∈ cyc)) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons cyc t ih =>
      intro hL
      have hcyc := hL cyc (List.mem_cons_self ..)
      have ht := ih (fun c hc => hL c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ht]
      by_cases hu : u ∈ cyc
      · rw [cycle_deg_eq_two hcyc.1 hcyc.2.1 hu]; simp [hu]; omega
      · rw [cycle_deg_eq_zero hu]; simp [hu]
  exact hstep2 D hD.1

-- 7.2 Generic injective graph-block embedding machinery
def imageAdj {k n : Nat} (H : SimpleGraph k) (f : Fin k → Fin n) (u v : Fin n) : Bool :=
  (List.finRange k).any fun i =>
    (List.finRange k).any fun j =>
      (f i == u) && (f j == v) && H.adj i j

theorem imageAdj_eq_true {k n : Nat} {H : SimpleGraph k} {f : Fin k → Fin n} {u v : Fin n} :
    imageAdj H f u v = true ↔ ∃ i j : Fin k, f i = u ∧ f j = v ∧ H.adj i j = true := by
  simp only [imageAdj, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, j, ⟨h1, h2⟩, h3⟩; exact ⟨i, j, h1, h2, h3⟩
  · rintro ⟨i, j, h1, h2, h3⟩; exact ⟨i, j, ⟨h1, h2⟩, h3⟩

theorem imageAdj_symm {k n : Nat} (H : SimpleGraph k) (f : Fin k → Fin n) (u v : Fin n) :
    imageAdj H f u v = imageAdj H f v u := by
  cases h1 : imageAdj H f u v
  · cases h2 : imageAdj H f v u
    · rfl
    · exfalso
      rcases imageAdj_eq_true.mp h2 with ⟨i, j, hi, hj, hadj⟩
      have : imageAdj H f u v = true :=
        imageAdj_eq_true.mpr ⟨j, i, hj, hi, by rw [H.symm]; exact hadj⟩
      rw [h1] at this; cases this
  · symm
    rcases imageAdj_eq_true.mp h1 with ⟨i, j, hi, hj, hadj⟩
    exact imageAdj_eq_true.mpr ⟨j, i, hj, hi, by rw [H.symm]; exact hadj⟩

theorem imageAdj_loopless {k n : Nat} (H : SimpleGraph k) {f : Fin k → Fin n}
    (hinj : ∀ i j : Fin k, f i = f j → i = j) (u : Fin n) :
    imageAdj H f u u = false := by
  cases h : imageAdj H f u u
  · rfl
  · exfalso
    rcases imageAdj_eq_true.mp h with ⟨i, j, hi, hj, hadj⟩
    have hij : i = j := hinj i j (hi.trans hj.symm)
    subst hij
    rw [H.loopless] at hadj; cases hadj

theorem cycleHasEdge_map_inj {k n : Nat} {f : Fin k → Fin n}
    (hinj : ∀ i j : Fin k, f i = f j → i = j)
    (cyc : List (Fin k)) (i j : Fin k) :
    cycleHasEdge (cyc.map f) (f i) (f j) = cycleHasEdge cyc i j := by
  simp only [cycleHasEdge, cycleEdges_map, List.any_map]
  congr 1; funext e; simp only [Function.comp_apply, sameEdge]
  have heq : ∀ x y : Fin k, (f x == f y) = (x == y) := by
    intro x y
    cases h1 : (f x == f y) <;> cases h2 : (x == y) <;> simp_all [beq_iff_eq]
    exact h2 (hinj x y h1)
  rw [heq e.1 i, heq e.2 j, heq e.1 j, heq e.2 i]

theorem cycleHasEdge_map_not_range {k n : Nat} (f : Fin k → Fin n)
    (cyc : List (Fin k)) {u v : Fin n} (hnot : (∀ i : Fin k, f i ≠ u) ∨ (∀ j : Fin k, f j ≠ v)) :
    cycleHasEdge (cyc.map f) u v = false := by
  cases h : cycleHasEdge (cyc.map f) u v
  · rfl
  · exfalso
    simp only [cycleHasEdge, cycleEdges_map, List.any_map, List.any_eq_true, Function.comp_apply] at h
    rcases h with ⟨e, _, hsame⟩
    rw [sameEdge_eq_true] at hsame
    rcases hnot with hu | hv
    · rcases hsame with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hu e.1 h1
      · exact hu e.2 h2
    · rcases hsame with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hv e.2 h2
      · exact hv e.1 h1

theorem map_inj_simple_cycles {k n : Nat} {H : SimpleGraph k} {G : SimpleGraph n}
    {f : Fin k → Fin n} (hinj : ∀ i j : Fin k, f i = f j → i = j)
    (hsub : ∀ u v : Fin n, imageAdj H f u v = true → G.adj u v = true)
    {D0 : List (List (Fin k))} (hD0 : IsCyclePartition H D0) :
    ∀ cyc ∈ D0.map (List.map f), IsSimpleCycle G cyc := by
  intro cyc hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨c0, hc0, rfl⟩
  have hsc := hD0.1 c0 hc0
  refine ⟨by simpa using hsc.1, nodup_map_of_inj_on hsc.2.1 (fun x _ y _ h => hinj x y h), ?_⟩
  intro e he
  rw [cycleEdges_map, List.mem_map] at he
  rcases he with ⟨e0, he0, rfl⟩
  exact hsub (f e0.1) (f e0.2) (imageAdj_eq_true.mpr ⟨e0.1, e0.2, rfl, rfl, hsc.2.2 e0 he0⟩)

theorem map_inj_cover_count {k n : Nat} {H : SimpleGraph k}
    {f : Fin k → Fin n} (hinj : ∀ i j : Fin k, f i = f j → i = j)
    {D0 : List (List (Fin k))} (hD0 : IsCyclePartition H D0) (u v : Fin n) :
    (D0.map (List.map f)).countP (fun cyc => cycleHasEdge cyc u v) =
    if imageAdj H f u v then 1 else 0 := by
  by_cases hu : ∃ i : Fin k, f i = u
  · by_cases hv : ∃ j : Fin k, f j = v
    · rcases hu with ⟨i, rfl⟩; rcases hv with ⟨j, rfl⟩
      rw [List.countP_map]
      have hpred : (fun cyc => cycleHasEdge (cyc.map f) (f i) (f j)) =
                   (fun cyc => cycleHasEdge cyc i j) := by
        funext cyc; exact cycleHasEdge_map_inj hinj cyc i j
      have himg : imageAdj H f (f i) (f j) = H.adj i j := by
        cases h1 : H.adj i j
        · cases h2 : imageAdj H f (f i) (f j)
          · rfl
          · exfalso
            rcases imageAdj_eq_true.mp h2 with ⟨i', j', hi', hj', hadj⟩
            have := hinj i' i hi'; have := hinj j' j hj'
            subst_vars; rw [h1] at hadj; cases hadj
        · exact imageAdj_eq_true.mpr ⟨i, j, rfl, rfl, h1⟩
      simp only [Function.comp_def, hpred, himg]
      cases hadj : H.adj i j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.countP_eq_zero]
        intro cyc hmem
        cases hce : cycleHasEdge cyc i j
        · simp
        · exfalso; have := cycleHasEdge_imp_adj (hD0.1 cyc hmem) hce; rw [hadj] at this; cases this
      · simp only [↓reduceIte]
        exact hD0.2 i j hadj
    · have hnotv : ∀ j : Fin k, f j ≠ v := fun j hj => hv ⟨j, hj⟩
      have himg : imageAdj H f u v = false := by
        cases h : imageAdj H f u v
        · rfl
        · exfalso; rcases imageAdj_eq_true.mp h with ⟨_, j, _, hj, _⟩; exact hnotv j hj
      rw [himg]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro cyc hmem
      rw [List.mem_map] at hmem; rcases hmem with ⟨c0, _, rfl⟩
      simp [cycleHasEdge_map_not_range f c0 (Or.inr hnotv)]
  · have hnotu : ∀ i : Fin k, f i ≠ u := fun i hi => hu ⟨i, hi⟩
    have himg : imageAdj H f u v = false := by
      cases h : imageAdj H f u v
      · rfl
      · exfalso; rcases imageAdj_eq_true.mp h with ⟨i, _, hi, _, _⟩; exact hnotu i hi
    rw [himg]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.countP_eq_zero]
    intro cyc hmem
    rw [List.mem_map] at hmem; rcases hmem with ⟨c0, _, rfl⟩
    simp [cycleHasEdge_map_not_range f c0 (Or.inl hnotu)]

theorem map_inj_mem_count {k n : Nat} {f : Fin k → Fin n}
    (hinj : ∀ i j : Fin k, f i = f j → i = j)
    (D0 : List (List (Fin k))) (u : Fin n) :
    (D0.map (List.map f)).countP (fun cyc => decide (u ∈ cyc)) =
    match (List.finRange k).find? (fun i => f i == u) with
    | some i => D0.countP (fun cyc => decide (i ∈ cyc))
    | none => 0 := by
  cases hf : (List.finRange k).find? (fun i => f i == u) with
  | some i =>
    have hi : f i = u := by simpa [beq_iff_eq] using List.find?_some hf
    subst hi
    rw [List.countP_map]
    congr 1; funext cyc; simp only [Function.comp_apply]
    have hiff : f i ∈ cyc.map f ↔ i ∈ cyc := by
      rw [List.mem_map]
      exact ⟨fun ⟨x, hx, hfx⟩ => by rw [← hinj x i hfx]; exact hx, fun hi => ⟨i, hi, rfl⟩⟩
    by_cases h : i ∈ cyc <;> simp [hiff, h]
  | none =>
    rw [List.countP_eq_zero]
    intro cyc hmem
    rw [List.mem_map] at hmem; rcases hmem with ⟨c0, _, rfl⟩
    simp only [decide_eq_true_eq, List.mem_map]
    rintro ⟨i, _, hfi⟩
    have hnone := List.find?_eq_none.mp hf i (List.mem_finRange i)
    simp [hfi] at hnone

-- 7.3 The two atomic extremal building blocks: B_6 (6v, 11e, c=2) and K_{2,3}+e (5v, 7e, c=2)
def B6_graph : SimpleGraph 6 where
  adj u v :=
    let a := u.val; let b := v.val
    (a != b) && (
      (a == 0 && (b == 1 || b == 2)) ||
      (b == 0 && (a == 1 || a == 2)) ||
      (a ≥ 1 && b ≥ 1 && !((a == 1 && b == 2) || (a == 2 && b == 1)))
    )
  symm u v := by revert u v; decide
  loopless u := by simp

def B6_decomp : List (List (Fin 6)) :=
  [[0, 1, 3, 4, 5, 2], [1, 4, 2, 3, 5]]

theorem B6_decomp_valid : IsCyclePartition B6_graph B6_decomp :=
  checkCyclePartition_sound (by decide)

theorem B6_mem_count : ∀ i : Fin 6,
    B6_decomp.countP (fun cyc => decide (i ∈ cyc)) = if i.val = 0 then 1 else 2 := by
  decide

theorem B6_edge_has_int : ∀ i j : Fin 6, B6_graph.adj i j = true → i.val ≥ 1 ∨ j.val ≥ 1 := by
  decide

def K23e_graph : SimpleGraph 5 where
  adj u v :=
    let a := u.val; let b := v.val
    (a != b) && (
      ((a == 1 || a == 2) && (b == 0 || b == 3 || b == 4)) ||
      ((b == 1 || b == 2) && (a == 0 || a == 3 || a == 4)) ||
      (a == 1 && b == 2) || (a == 2 && b == 1)
    )
  symm u v := by revert u v; decide
  loopless u := by simp

def K23e_decomp : List (List (Fin 5)) :=
  [[0, 1, 4, 2], [1, 2, 3]]

theorem K23e_decomp_valid : IsCyclePartition K23e_graph K23e_decomp :=
  checkCyclePartition_sound (by decide)

theorem K23e_mem_count : ∀ i : Fin 5,
    K23e_decomp.countP (fun cyc => decide (i ∈ cyc)) =
    if i.val = 1 ∨ i.val = 2 then 2 else 1 := by
  decide

theorem K23e_edge_has_int : ∀ i j : Fin 5, K23e_graph.adj i j = true →
    (i.val = 1 ∨ i.val = 2) ∨ (j.val = 1 ∨ j.val = 2) := by
  decide

-- 7.4 Uniform embeddings for G_p on Fin (9 * p + 11) (no special case for p = 0!)
def embLeft (p : Nat) (i : Fin 6) : Fin (9 * p + 11) :=
  match i with
  | ⟨0, _⟩ => ⟨5, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩

def embRight (p : Nat) (i : Fin 6) : Fin (9 * p + 11) :=
  ⟨5 + 9 * p + i.val, by have := i.isLt; omega⟩

def embMid (p : Nat) (q : Fin p) (i : Fin 5) : Fin (9 * p + 11) :=
  let b := 5 + 9 * q.val
  match i with
  | ⟨0, _⟩ => ⟨b, by have := q.isLt; omega⟩
  | ⟨1, _⟩ => ⟨b + 1, by have := q.isLt; omega⟩
  | ⟨2, _⟩ => ⟨b + 2, by have := q.isLt; omega⟩
  | ⟨3, _⟩ => ⟨b + 3, by have := q.isLt; omega⟩
  | ⟨4, _⟩ => ⟨b + 9, by have := q.isLt; omega⟩

def embSide (p : Nat) (q : Fin p) (i : Fin 6) : Fin (9 * p + 11) :=
  ⟨8 + 9 * q.val + i.val, by have := q.isLt; have := i.isLt; omega⟩

theorem embLeft_inj (p : Nat) : ∀ i j : Fin 6, embLeft p i = embLeft p j → i = j := by
  intro i j h
  have hv := congrArg Fin.val h
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 => simp [embLeft] at hv

theorem embRight_inj (p : Nat) : ∀ i j : Fin 6, embRight p i = embRight p j → i = j := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [embRight] at hv
  exact Fin.ext (by omega)

theorem embMid_inj (p : Nat) (q : Fin p) : ∀ i j : Fin 5, embMid p q i = embMid p q j → i = j := by
  intro i j h
  have hv := congrArg Fin.val h
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 => simp [embMid] at hv

theorem embSide_inj (p : Nat) (q : Fin p) : ∀ i j : Fin 6, embSide p q i = embSide p q j → i = j := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [embSide] at hv
  exact Fin.ext (by omega)

-- The infinite extremal 4-regular family G_p on n = 9p + 11 vertices!
def extremalGraph (p : Nat) : SimpleGraph (9 * p + 11) where
  adj u v :=
    imageAdj B6_graph (embLeft p) u v ||
    imageAdj B6_graph (embRight p) u v ||
    (List.finRange p).any (fun q =>
      imageAdj K23e_graph (embMid p q) u v ||
      imageAdj B6_graph (embSide p q) u v)
  symm u v := by
    rw [imageAdj_symm B6_graph (embLeft p) u v, imageAdj_symm B6_graph (embRight p) u v]
    congr 1; congr 1; funext q
    rw [imageAdj_symm K23e_graph (embMid p q) u v, imageAdj_symm B6_graph (embSide p q) u v]
  loopless u := by
    simp only [imageAdj_loopless B6_graph (embLeft_inj p) u,
               imageAdj_loopless B6_graph (embRight_inj p) u,
               Bool.false_or, List.any_eq_false]
    intro q _
    simp [imageAdj_loopless K23e_graph (embMid_inj p q) u,
          imageAdj_loopless B6_graph (embSide_inj p q) u]

def extremalDecomp (p : Nat) : List (List (Fin (9 * p + 11))) :=
  B6_decomp.map (List.map (embLeft p)) ++
  B6_decomp.map (List.map (embRight p)) ++
  ((List.finRange p).map (fun q =>
    K23e_decomp.map (List.map (embMid p q)) ++
    B6_decomp.map (List.map (embSide p q)))).flatten

theorem extremalDecomp_length (p : Nat) : (extremalDecomp p).length = 4 * p + 4 := by
  have hflat : ∀ (L : List (Fin p)),
      (L.map (fun q => K23e_decomp.map (List.map (embMid p q)) ++
                       B6_decomp.map (List.map (embSide p q)))).flatten.length = 4 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons _ t ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, ih,
          List.length_append, List.length_map, List.length_map, List.length_cons]
      simp only [K23e_decomp, B6_decomp, List.length_cons, List.length_nil]
      omega
  unfold extremalDecomp
  rw [List.length_append, List.length_append, List.length_map, List.length_map, hflat, List.length_finRange]
  simp only [B6_decomp, List.length_cons, List.length_nil]
  omega

-- Range lemmas for each block's edges (yields block edge-disjointness AND cut-vertex separation!)
theorem embLeft_val_le5 (p : Nat) (i : Fin 6) : (embLeft p i).val ≤ 5 := by
  rcases i with ⟨i, hi⟩
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp [embLeft]

theorem embLeft_int_lt5 (p : Nat) (i : Fin 6) (hi : i.val ≥ 1) : (embLeft p i).val < 5 := by
  rcases i with ⟨i, hi'⟩
  match i with
  | 0 => simp at hi
  | 1 | 2 | 3 | 4 | 5 => simp [embLeft]

theorem embLeft_edge_bounds {p : Nat} {u v : Fin (9 * p + 11)}
    (h : imageAdj B6_graph (embLeft p) u v = true) :
    u.val ≤ 5 ∧ v.val ≤ 5 ∧ (u.val < 5 ∨ v.val < 5) := by
  rcases imageAdj_eq_true.mp h with ⟨i, j, rfl, rfl, hadj⟩
  refine ⟨embLeft_val_le5 p i, embLeft_val_le5 p j, ?_⟩
  rcases B6_edge_has_int i j hadj with hi | hj
  · exact Or.inl (embLeft_int_lt5 p i hi)
  · exact Or.inr (embLeft_int_lt5 p j hj)

theorem embRight_edge_bounds {p : Nat} {u v : Fin (9 * p + 11)}
    (h : imageAdj B6_graph (embRight p) u v = true) :
    u.val ≥ 5 + 9 * p ∧ v.val ≥ 5 + 9 * p ∧ (u.val ≥ 6 + 9 * p ∨ v.val ≥ 6 + 9 * p) := by
  rcases imageAdj_eq_true.mp h with ⟨i, j, rfl, rfl, hadj⟩
  simp only [embRight]
  refine ⟨by omega, by omega, ?_⟩
  rcases B6_edge_has_int i j hadj with hi | hj <;> omega

theorem embMid_val_bounds (p : Nat) (q : Fin p) (i : Fin 5) :
    let b := 5 + 9 * q.val
    (embMid p q i).val = b ∨ (embMid p q i).val = b + 1 ∨
    (embMid p q i).val = b + 2 ∨ (embMid p q i).val = b + 3 ∨ (embMid p q i).val = b + 9 := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem embMid_edge_bounds {p : Nat} {q : Fin p} {u v : Fin (9 * p + 11)}
    (h : imageAdj K23e_graph (embMid p q) u v = true) :
    let b := 5 + 9 * q.val
    b ≤ u.val ∧ u.val ≤ b + 9 ∧ b ≤ v.val ∧ v.val ≤ b + 9 ∧
    (u.val < b + 4 ∨ u.val = b + 9) ∧ (v.val < b + 4 ∨ v.val = b + 9) ∧
    (u.val = b + 1 ∨ u.val = b + 2 ∨ v.val = b + 1 ∨ v.val = b + 2) := by
  rcases imageAdj_eq_true.mp h with ⟨i, j, rfl, rfl, hadj⟩
  have hu := embMid_val_bounds p q i
  have hv := embMid_val_bounds p q j
  have hint := K23e_edge_has_int i j hadj
  have h12 : ∀ x : Fin 5, (x.val = 1 ∨ x.val = 2) →
      (embMid p q x).val = 5 + 9 * q.val + 1 ∨ (embMid p q x).val = 5 + 9 * q.val + 2 := by
    intro x hx
    rcases x with ⟨x, hxlt⟩
    match x with
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | 0 | 3 | 4 => simp at hx
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rcases hint with hi | hj
  · rcases h12 i hi with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases h12 j hj with h1 | h2
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))

theorem embSide_edge_bounds {p : Nat} {q : Fin p} {u v : Fin (9 * p + 11)}
    (h : imageAdj B6_graph (embSide p q) u v = true) :
    let b := 5 + 9 * q.val
    b + 3 ≤ u.val ∧ u.val ≤ b + 8 ∧ b + 3 ≤ v.val ∧ v.val ≤ b + 8 ∧
    ((b + 4 ≤ u.val ∧ u.val ≤ b + 8) ∨ (b + 4 ≤ v.val ∧ v.val ≤ b + 8)) := by
  rcases imageAdj_eq_true.mp h with ⟨i, j, rfl, rfl, hadj⟩
  simp only [embSide]
  have hi_lt := i.isLt; have hj_lt := j.isLt
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rcases B6_edge_has_int i j hadj with hi | hj <;> omega

-- Helper: countP over flattened list = sum of countP's
theorem countP_flatten {α : Type} (p : α → Bool) :
    ∀ (LL : List (List α)), LL.flatten.countP p = (LL.map (fun L => L.countP p)).sum
  | [] => rfl
  | L :: rest => by
    simp only [List.flatten_cons, List.countP_append, List.map_cons, List.sum_cons, countP_flatten p rest]

-- Helper: sum of {0, 1} indicators over a Nodup list where at most one element is true!
theorem sum_indicators_unique {α : Type} {L : List α} (hnd : L.Nodup) (P : α → Bool)
    (huniq : ∀ x ∈ L, ∀ y ∈ L, P x = true → P y = true → x = y) :
    (L.map (fun x => if P x then 1 else 0)).sum = if L.any P then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    have iht := ih hnd.2 (fun x hx y hy => huniq x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    rw [iht]
    by_cases ha : P a = true
    · have htail : t.any P = false := by
        rw [List.any_eq_false]
        intro y hy
        cases hpy : P y
        · simp
        · exfalso
          have := huniq a (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) ha hpy
          subst this; exact hnd.1 hy
      simp [ha, htail]
    · have haf : P a = false := by cases h : P a <;> simp_all
      simp [haf]

-- 7.5 Proof that extremalDecomp p is an exact Cycle Partition of extremalGraph p!
theorem extremalDecomp_partition (p : Nat) : IsCyclePartition (extremalGraph p) (extremalDecomp p) := by
  refine ⟨?_, ?_⟩
  · intro cyc hmem
    simp only [extremalDecomp, List.mem_append] at hmem
    rcases hmem with (hL | hR) | hS
    · exact map_inj_simple_cycles (embLeft_inj p)
        (fun u v h => by simp [extremalGraph, h]) B6_decomp_valid cyc hL
    · exact map_inj_simple_cycles (embRight_inj p)
        (fun u v h => by simp [extremalGraph, h]) B6_decomp_valid cyc hR
    · rw [List.mem_flatten] at hS
      rcases hS with ⟨block, hbm, hcyc⟩
      rw [List.mem_map] at hbm
      rcases hbm with ⟨q, hq, rfl⟩
      rw [List.mem_append] at hcyc
      rcases hcyc with hM | hB
      · exact map_inj_simple_cycles (embMid_inj p q)
          (fun u v h => by
            simp only [extremalGraph, Bool.or_eq_true, List.any_eq_true]
            exact Or.inr ⟨q, hq, Or.inl h⟩) K23e_decomp_valid cyc hM
      · exact map_inj_simple_cycles (embSide_inj p q)
          (fun u v h => by
            simp only [extremalGraph, Bool.or_eq_true, List.any_eq_true]
            exact Or.inr ⟨q, hq, Or.inr h⟩) B6_decomp_valid cyc hB
  · intro u v hadj
    unfold edgeCoverCount extremalDecomp
    rw [List.countP_append, List.countP_append, countP_flatten]
    rw [map_inj_cover_count (embLeft_inj p) B6_decomp_valid u v]
    rw [map_inj_cover_count (embRight_inj p) B6_decomp_valid u v]
    -- Simplify the spine flatten countP!
    let spinePred : Fin p → Bool := fun q =>
      imageAdj K23e_graph (embMid p q) u v || imageAdj B6_graph (embSide p q) u v
    have hspine_each : ∀ q : Fin p,
        (K23e_decomp.map (List.map (embMid p q)) ++ B6_decomp.map (List.map (embSide p q))).countP
          (fun cyc => cycleHasEdge cyc u v) = if spinePred q then 1 else 0 := by
      intro q
      rw [List.countP_append,
          map_inj_cover_count (embMid_inj p q) K23e_decomp_valid u v,
          map_inj_cover_count (embSide_inj p q) B6_decomp_valid u v]
      dsimp only [spinePred]
      by_cases hM : imageAdj K23e_graph (embMid p q) u v = true
      · by_cases hB : imageAdj B6_graph (embSide p q) u v = true
        · exfalso
          have bm := embMid_edge_bounds hM
          have bs := embSide_edge_bounds hB
          omega
        · have hBf : imageAdj B6_graph (embSide p q) u v = false := by
            cases h : imageAdj B6_graph (embSide p q) u v <;> simp_all
          simp [hM, hBf]
      · have hMf : imageAdj K23e_graph (embMid p q) u v = false := by
          cases h : imageAdj K23e_graph (embMid p q) u v <;> simp_all
        simp [hMf]
    have hspine_map :
        (((List.finRange p).map (fun q =>
          K23e_decomp.map (List.map (embMid p q)) ++ B6_decomp.map (List.map (embSide p q)))).map
            (fun L => L.countP (fun cyc => cycleHasEdge cyc u v))) =
        (List.finRange p).map (fun q => if spinePred q then 1 else 0) := by
      rw [List.map_map]; congr 1; funext q; exact hspine_each q
    rw [hspine_map]
    have hspine_uniq : ∀ q1 ∈ List.finRange p, ∀ q2 ∈ List.finRange p,
        spinePred q1 = true → spinePred q2 = true → q1 = q2 := by
      intro q1 _ q2 _ h1 h2
      have hb : ∀ q : Fin p, spinePred q = true →
          (5 + 9 * q.val < u.val ∧ u.val < 5 + 9 * (q.val + 1)) ∨
          (5 + 9 * q.val < v.val ∧ v.val < 5 + 9 * (q.val + 1)) := by
        intro q hq
        simp only [spinePred, Bool.or_eq_true] at hq
        rcases hq with hM | hB
        · have bm := embMid_edge_bounds hM; omega
        · have bs := embSide_edge_bounds hB; omega
      have hb1 := hb q1 h1; have hb2 := hb q2 h2
      have hmax : ∀ q : Fin p, spinePred q = true →
          5 + 9 * q.val ≤ u.val ∧ u.val ≤ 5 + 9 * (q.val + 1) ∧
          5 + 9 * q.val ≤ v.val ∧ v.val ≤ 5 + 9 * (q.val + 1) := by
        intro q hq
        simp only [spinePred, Bool.or_eq_true] at hq
        rcases hq with hM | hB
        · have bm := embMid_edge_bounds hM; omega
        · have bs := embSide_edge_bounds hB; omega
      have hm1 := hmax q1 h1; have hm2 := hmax q2 h2
      exact Fin.ext (by omega)
    rw [sum_indicators_unique (List.nodup_finRange p) spinePred hspine_uniq]
    -- Now only at most ONE of (Left, Right, Spine) can be true, and at least one IS true by hadj!
    cases hL : imageAdj B6_graph (embLeft p) u v <;>
    cases hR : imageAdj B6_graph (embRight p) u v <;>
    cases hS : (List.finRange p).any spinePred
    · exfalso; simp [extremalGraph, spinePred, hL, hR, hS] at hadj
    · simp
    · simp
    · exfalso
      rw [List.any_eq_true] at hS; rcases hS with ⟨q, _, hq⟩
      have hqlt := q.isLt
      have bR := embRight_edge_bounds hR
      simp only [spinePred, Bool.or_eq_true] at hq
      rcases hq with hM | hB
      · have bm := embMid_edge_bounds hM; omega
      · have bs := embSide_edge_bounds hB; omega
    · simp
    · exfalso
      rw [List.any_eq_true] at hS; rcases hS with ⟨q, _, hq⟩
      have bL := embLeft_edge_bounds hL
      simp only [spinePred, Bool.or_eq_true] at hq
      rcases hq with hM | hB
      · have bm := embMid_edge_bounds hM; omega
      · have bs := embSide_edge_bounds hB; omega
    · exfalso
      have bL := embLeft_edge_bounds hL
      have bR := embRight_edge_bounds hR
      omega
    · exfalso
      have bL := embLeft_edge_bounds hL
      have bR := embRight_edge_bounds hR
      omega

theorem embLeft_surj (p : Nat) (u : Fin (9 * p + 11)) (hu : u.val ≤ 5) :
    ∃ i : Fin 6, embLeft p i = u := by
  rcases u with ⟨u, hult⟩
  match u with
  | 0 => exact ⟨1, rfl⟩
  | 1 => exact ⟨2, rfl⟩
  | 2 => exact ⟨3, rfl⟩
  | 3 => exact ⟨4, rfl⟩
  | 4 => exact ⟨5, rfl⟩
  | 5 => exact ⟨0, rfl⟩
  | _ + 6 => simp at hu

theorem spine_sum_step (u k : Nat) :
    (if k = 0 then 0 else if u = 5 ∨ u = 5 + 9 * k then 1 else if 5 < u ∧ u < 5 + 9 * k then 2 else 0) +
    (if u = 5 + 9 * k ∨ u = 5 + 9 * k + 9 then 1 else if 5 + 9 * k < u ∧ u < 5 + 9 * k + 9 then 2 else 0) =
    if u = 5 ∨ u = 5 + 9 * (k + 1) then 1 else if 5 < u ∧ u < 5 + 9 * (k + 1) then 2 else 0 := by
  repeat (first | split | omega)

theorem total_cnt_eq_two (u p : Nat) :
    (if u < 5 then 2 else if u = 5 then 1 else 0) +
    (if u > 5 + 9 * p then 2 else if u = 5 + 9 * p then 1 else 0) +
    (if p = 0 then 0 else if u = 5 ∨ u = 5 + 9 * p then 1 else if 5 < u ∧ u < 5 + 9 * p then 2 else 0) = 2 := by
  repeat (first | split | omega)

-- 7.6 Proof that extremalGraph p is 4-regular (via deg_eq_twice_cycle_count!)
theorem extremalGraph_four_reg (p : Nat) : IsFourReg (extremalGraph p) := by
  intro u
  rw [deg_eq_twice_cycle_count (extremalDecomp_partition p) u]
  have hcnt2 : (extremalDecomp p).countP (fun cyc => decide (u ∈ cyc)) = 2 := by
    unfold extremalDecomp
    rw [List.countP_append, List.countP_append, countP_flatten]
    -- Count in Left B6
    have hL : (B6_decomp.map (List.map (embLeft p))).countP (fun cyc => decide (u ∈ cyc)) =
        if u.val < 5 then 2 else if u.val = 5 then 1 else 0 := by
      rw [map_inj_mem_count (embLeft_inj p)]
      cases hf : (List.finRange 6).find? (fun i => embLeft p i == u) with
      | some i =>
        dsimp only
        have hi : embLeft p i = u := by simpa [beq_iff_eq] using List.find?_some hf
        rw [B6_mem_count i, ← hi]
        rcases i with ⟨i, hilt⟩
        match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp [embLeft]
      | none =>
        dsimp only
        have hgt : u.val > 5 := Classical.byContradiction fun hle => by
          rcases embLeft_surj p u (by omega) with ⟨idx, hfu⟩
          have hnone := List.find?_eq_none.mp hf idx (List.mem_finRange idx)
          simp [hfu] at hnone
        have h1 : ¬(u.val < 5) := by omega
        have h2 : ¬(u.val = 5) := by omega
        simp [h1, h2]
    -- Count in Right B6
    have hR : (B6_decomp.map (List.map (embRight p))).countP (fun cyc => decide (u ∈ cyc)) =
        if u.val > 5 + 9 * p then 2 else if u.val = 5 + 9 * p then 1 else 0 := by
      rw [map_inj_mem_count (embRight_inj p)]
      cases hf : (List.finRange 6).find? (fun i => embRight p i == u) with
      | some i =>
        dsimp only
        have hi : embRight p i = u := by simpa [beq_iff_eq] using List.find?_some hf
        rw [B6_mem_count i, ← hi]
        simp only [embRight]
        rcases i with ⟨i, hilt⟩
        match i with | 0 => simp | 1 | 2 | 3 | 4 | 5 => simp
      | none =>
        dsimp only
        have hlt : u.val < 5 + 9 * p := Classical.byContradiction fun hge => by
          have hult := u.isLt
          let idx : Fin 6 := ⟨u.val - (5 + 9 * p), by omega⟩
          have hfu : embRight p idx = u := Fin.ext (by simp [embRight, idx]; omega)
          have hnone := List.find?_eq_none.mp hf idx (List.mem_finRange idx)
          simp [hfu] at hnone
        have h1 : ¬(u.val > 5 + 9 * p) := by omega
        have h2 : ¬(u.val = 5 + 9 * p) := by omega
        simp [h1, h2]
    -- Count in Spine block q
    have hq_cnt : ∀ q : Fin p,
        (K23e_decomp.map (List.map (embMid p q)) ++ B6_decomp.map (List.map (embSide p q))).countP
          (fun cyc => decide (u ∈ cyc)) =
        let b := 5 + 9 * q.val
        if u.val = b ∨ u.val = b + 9 then 1
        else if b < u.val ∧ u.val < b + 9 then 2
        else 0 := by
      intro q
      have hM : (K23e_decomp.map (List.map (embMid p q))).countP (fun cyc => decide (u ∈ cyc)) =
          if u.val = 5 + 9 * q.val ∨ u.val = 5 + 9 * q.val + 3 ∨ u.val = 5 + 9 * q.val + 9 then 1
          else if u.val = 5 + 9 * q.val + 1 ∨ u.val = 5 + 9 * q.val + 2 then 2 else 0 := by
        rw [map_inj_mem_count (embMid_inj p q)]
        cases hf : (List.finRange 5).find? (fun i => embMid p q i == u) with
        | some i =>
          dsimp only
          have hi : embMid p q i = u := by simpa [beq_iff_eq] using List.find?_some hf
          rw [K23e_mem_count i, ← hi]
          rcases i with ⟨i, hilt⟩
          match i with
          | 0 | 1 | 2 | 3 | 4 => simp [embMid]
        | none =>
          dsimp only
          have hno : ∀ i : Fin 5, embMid p q i ≠ u := fun i hi => by
            have hnone := List.find?_eq_none.mp hf i (List.mem_finRange i)
            simp [hi] at hnone
          have h0 : u.val ≠ 5 + 9 * q.val := fun h => hno ⟨0, by omega⟩ (Fin.ext (by simp [embMid, h]))
          have h1 : u.val ≠ 5 + 9 * q.val + 1 := fun h => hno ⟨1, by omega⟩ (Fin.ext (by simp [embMid, h]))
          have h2 : u.val ≠ 5 + 9 * q.val + 2 := fun h => hno ⟨2, by omega⟩ (Fin.ext (by simp [embMid, h]))
          have h3 : u.val ≠ 5 + 9 * q.val + 3 := fun h => hno ⟨3, by omega⟩ (Fin.ext (by simp [embMid, h]))
          have h4 : u.val ≠ 5 + 9 * q.val + 9 := fun h => hno ⟨4, by omega⟩ (Fin.ext (by simp [embMid, h]))
          simp [h0, h1, h2, h3, h4]
      have hB : (B6_decomp.map (List.map (embSide p q))).countP (fun cyc => decide (u ∈ cyc)) =
          if u.val = 5 + 9 * q.val + 3 then 1
          else if 5 + 9 * q.val + 4 ≤ u.val ∧ u.val ≤ 5 + 9 * q.val + 8 then 2 else 0 := by
        rw [map_inj_mem_count (embSide_inj p q)]
        cases hf : (List.finRange 6).find? (fun i => embSide p q i == u) with
        | some i =>
          dsimp only
          have hi : embSide p q i = u := by simpa [beq_iff_eq] using List.find?_some hf
          rw [B6_mem_count i, ← hi]
          simp only [embSide]
          by_cases hi0 : i.val = 0
          · have heq : 8 + 9 * q.val = 5 + 9 * q.val + 3 := by omega
            simp [hi0, heq]
          · have hilt := i.isLt
            have hne : ¬(8 + 9 * q.val + i.val = 5 + 9 * q.val + 3) := by omega
            have hin : 5 + 9 * q.val + 4 ≤ 8 + 9 * q.val + i.val ∧
                       8 + 9 * q.val + i.val ≤ 5 + 9 * q.val + 8 := by omega
            simp [hi0, hne, hin]
        | none =>
          dsimp only
          have hno : ¬(8 + 9 * q.val ≤ u.val ∧ u.val ≤ 13 + 9 * q.val) := by
            rintro ⟨hlo, hhi⟩
            let idx : Fin 6 := ⟨u.val - (8 + 9 * q.val), by omega⟩
            have hfu : embSide p q idx = u := Fin.ext (by simp [embSide, idx]; omega)
            have hnone := List.find?_eq_none.mp hf idx (List.mem_finRange idx)
            simp [hfu] at hnone
          have h1 : ¬(u.val = 5 + 9 * q.val + 3) := by omega
          have h2 : ¬(5 + 9 * q.val + 4 ≤ u.val ∧ u.val ≤ 5 + 9 * q.val + 8) := by omega
          simp [h1, h2]
      rw [List.countP_append, hM, hB]
      dsimp only
      repeat (first | split | omega)
    -- Sum hq_cnt over List.finRange p!
    have hS_sum :
        (((List.finRange p).map (fun q =>
          K23e_decomp.map (List.map (embMid p q)) ++ B6_decomp.map (List.map (embSide p q)))).map
            (fun L => L.countP (fun cyc => decide (u ∈ cyc)))).sum =
        if p = 0 then 0
        else if u.val = 5 ∨ u.val = 5 + 9 * p then 1
        else if 5 < u.val ∧ u.val < 5 + 9 * p then 2
        else 0 := by
      rw [List.map_map]
      have hfn : ((fun L => L.countP (fun cyc => decide (u ∈ cyc))) ∘
          (fun q => K23e_decomp.map (List.map (embMid p q)) ++ B6_decomp.map (List.map (embSide p q)))) =
          (fun q : Fin p =>
            let b := 5 + 9 * q.val
            if u.val = b ∨ u.val = b + 9 then 1
            else if b < u.val ∧ u.val < b + 9 then 2
            else 0) := by
        funext q; exact hq_cnt q
      rw [hfn]
      have hrange_eq : ∀ (m : Nat) (f : Nat → Nat),
          ((List.finRange m).map (fun q => f q.val)) = (List.range m).map f := by
        intro m f
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [hrange_eq p (fun q =>
        let b := 5 + 9 * q
        if u.val = b ∨ u.val = b + 9 then 1
        else if b < u.val ∧ u.val < b + 9 then 2
        else 0)]
      have hind : ∀ m : Nat,
          ((List.range m).map (fun q =>
            let b := 5 + 9 * q
            if u.val = b ∨ u.val = b + 9 then 1
            else if b < u.val ∧ u.val < b + 9 then 2
            else 0)).sum =
          if m = 0 then 0
          else if u.val = 5 ∨ u.val = 5 + 9 * m then 1
          else if 5 < u.val ∧ u.val < 5 + 9 * m then 2
          else 0 := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have hne : k + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          exact spine_sum_step u.val k
      exact hind p
    rw [hL, hR, hS_sum]
    exact total_cnt_eq_two u.val p
  rw [hcnt2]

-- 7.7 Proof that extremalGraph p is Connected!
theorem extremalGraph_connected (p : Nat) : IsConnected (extremalGraph p) := by
  let G := extremalGraph p
  have hB6_reach : ∀ {f : Fin 6 → Fin (9 * p + 11)},
      (∀ u v, imageAdj B6_graph f u v = true → G.adj u v = true) →
      ∀ i : Fin 6, Reach G (f i) (f 0) := by
    intro f hsub i
    have hedge : ∀ a b : Fin 6, B6_graph.adj a b = true → G.adj (f a) (f b) = true :=
      fun a b hab => hsub (f a) (f b) (imageAdj_eq_true.mpr ⟨a, b, rfl, rfl, hab⟩)
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => exact Reach.refl _
    | 1 => exact Reach.step (hedge 1 0 (by decide)) (Reach.refl _)
    | 2 => exact Reach.step (hedge 2 0 (by decide)) (Reach.refl _)
    | 3 => exact Reach.step (hedge 3 1 (by decide)) (Reach.step (hedge 1 0 (by decide)) (Reach.refl _))
    | 4 => exact Reach.step (hedge 4 1 (by decide)) (Reach.step (hedge 1 0 (by decide)) (Reach.refl _))
    | 5 => exact Reach.step (hedge 5 1 (by decide)) (Reach.step (hedge 1 0 (by decide)) (Reach.refl _))
  have hMid_adj : ∀ (q : Fin p) (a b : Fin 5), K23e_graph.adj a b = true →
      G.adj (embMid p q a) (embMid p q b) = true := by
    intro q a b hab
    simp only [G, extremalGraph, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨q, List.mem_finRange q, Or.inl (imageAdj_eq_true.mpr ⟨a, b, rfl, rfl, hab⟩)⟩
  have hspine_reach : ∀ (m : Nat) (hm : m ≤ p), Reach G ⟨5 + 9 * m, by omega⟩ ⟨5, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Reach.refl _
    | succ k ih =>
      intro hk
      let q : Fin p := ⟨k, by omega⟩
      have hstep1 : G.adj ⟨5 + 9 * (k + 1), by omega⟩ ⟨5 + 9 * k + 1, by omega⟩ = true := by
        have := hMid_adj q 4 1 (by decide)
        simpa [embMid, q, Nat.mul_succ, Nat.add_assoc] using this
      have hstep2 : G.adj ⟨5 + 9 * k + 1, by omega⟩ ⟨5 + 9 * k, by omega⟩ = true := by
        have := hMid_adj q 1 0 (by decide)
        simpa [embMid, q] using this
      exact Reach.step hstep1 (Reach.step hstep2 (ih (by omega)))
  have hall_reach5 : ∀ u : Fin (9 * p + 11), Reach G u ⟨5, by omega⟩ := by
    intro u
    by_cases hL : u.val ≤ 5
    · rcases embLeft_surj p u hL with ⟨idx, hfu⟩
      rw [← hfu]
      exact hB6_reach (f := embLeft p) (fun x y h => by simp [G, extremalGraph, h]) idx
    · by_cases hR : u.val ≥ 5 + 9 * p
      · have hult := u.isLt
        let idx : Fin 6 := ⟨u.val - (5 + 9 * p), by omega⟩
        have hfu : embRight p idx = u := Fin.ext (by simp [embRight, idx]; omega)
        rw [← hfu]
        have hr1 := hB6_reach (f := embRight p) (fun x y h => by simp [G, extremalGraph, h]) idx
        exact hr1.trans (hspine_reach p (Nat.le_refl p))
      · have hex : ∃ qv rv : Nat, u.val = 5 + 9 * qv + rv ∧ rv < 9 ∧ qv < p :=
          ⟨(u.val - 5) / 9, (u.val - 5) % 9, by omega, by omega, by omega⟩
        rcases hex with ⟨qv, rv, hu_eq, hrv, hqlt⟩
        let q : Fin p := ⟨qv, hqlt⟩
        have hr_spine : Reach G u ⟨5 + 9 * qv, by omega⟩ := by
          by_cases hside : rv ≥ 3
          · let idx : Fin 6 := ⟨rv - 3, by omega⟩
            have hfu : embSide p q idx = u := Fin.ext (by simp [embSide, q, idx]; omega)
            rw [← hfu]
            have h1 := hB6_reach (f := embSide p q) (fun x y h => by
              simp only [G, extremalGraph, Bool.or_eq_true, List.any_eq_true]
              exact Or.inr ⟨q, List.mem_finRange q, Or.inr h⟩) idx
            have hmid31 : G.adj (embSide p q 0) (embMid p q 1) = true := by
              have h := hMid_adj q 3 1 (by decide)
              have heq : embMid p q 3 = embSide p q 0 := Fin.ext (by simp [embMid, embSide, q]; omega)
              rwa [heq] at h
            have hmid10 : G.adj (embMid p q 1) ⟨5 + 9 * qv, by omega⟩ = true := by
              have h := hMid_adj q 1 0 (by decide)
              simpa [embMid, q] using h
            exact h1.trans (Reach.step hmid31 (Reach.step hmid10 (Reach.refl _)))
          · match rv, hrv, hu_eq with
            | 0, _, hu0 =>
              have hu_fin : u = ⟨5 + 9 * qv, by omega⟩ := Fin.ext (by omega)
              rw [hu_fin]; exact Reach.refl _
            | 1, _, hu1 =>
              have hu_fin : u = embMid p q 1 := Fin.ext (by simp [embMid, q]; omega)
              rw [hu_fin]
              exact Reach.step (by simpa [embMid, q] using hMid_adj q 1 0 (by decide)) (Reach.refl _)
            | 2, _, hu2 =>
              have hu_fin : u = embMid p q 2 := Fin.ext (by simp [embMid, q]; omega)
              rw [hu_fin]
              exact Reach.step (by simpa [embMid, q] using hMid_adj q 2 0 (by decide)) (Reach.refl _)
            | _ + 3, _, _ => omega
        exact hr_spine.trans (hspine_reach qv (by omega))
  intro u v
  exact (hall_reach5 u).trans (hall_reach5 v).symm

-- 7.8 Block-Cut Separation Lemma + Exact Lower Bound c(G_p) >= 4p + 4!
theorem cut_vertex_separates_cycle {n : Nat} {G : SimpleGraph n}
    {I B : Fin n → Bool} {c : Fin n}
    (_hIc : I c = false) (_hBc : B c = false)
    (hdisj : ∀ v : Fin n, I v = true → B v = false)
    (hcov : ∀ v : Fin n, v = c ∨ I v = true ∨ B v = true)
    (hnoedge : ∀ u v : Fin n, G.adj u v = true → I u = true → B v = true → False)
    {cyc : List (Fin n)} (hcyc : IsSimpleCycle G cyc)
    {a b : Fin n} (ha : a ∈ cyc) (hb : b ∈ cyc) (hIa : I a = true) (hBb : B b = true) : False := by
  have hIb : I b = false := by
    cases h : I b
    · rfl
    · exfalso; have := hdisj b h; rw [hBb] at this; cases this
  have hBa : B a = false := hdisj a hIa
  rcases cycle_has_both_crossings I ha hb hIa hIb with ⟨⟨e1, he1, hI1, hI2⟩, _⟩
  rcases cycle_has_both_crossings B hb ha hBb hBa with ⟨⟨e2, he2, hB1, hB2⟩, _⟩
  have he1_c : e1.2 = c := by
    rcases hcov e1.2 with hc | hI | hB
    · exact hc
    · rw [hI2] at hI; cases hI
    · exact False.elim (hnoedge e1.1 e1.2 (hcyc.2.2 e1 he1) hI1 hB)
  have he2_c : e2.2 = c := by
    rcases hcov e2.2 with hc | hI | hB
    · exact hc
    · exact False.elim (hnoedge e2.2 e2.1 (by rw [G.symm]; exact hcyc.2.2 e2 he2) hI hB1)
    · rw [hB2] at hB; cases hB
  have heq : e1 = e2 := unique_of_map_nodup (cycleEdges_nodup_snd hcyc.2.1) he1 he2 (he1_c.trans he2_c.symm)
  rw [heq] at hI1
  have := hdisj e2.1 hI1
  rw [hB1] at this; cases this

-- Template A: Spine cut at c = 5 + 9 * m (0 <= m <= p) separates (< c) from (> c)!
theorem ext_spine_cut {p m : Nat} (hm : m ≤ p)
    {cyc : List (Fin (9 * p + 11))} (hcyc : IsSimpleCycle (extremalGraph p) cyc)
    {a b : Fin (9 * p + 11)} (ha : a ∈ cyc) (hb : b ∈ cyc)
    (hlt : a.val < 5 + 9 * m) (hgt : b.val > 5 + 9 * m) : False := by
  let c : Fin (9 * p + 11) := ⟨5 + 9 * m, by omega⟩
  let I : Fin (9 * p + 11) → Bool := fun v => decide (v.val < 5 + 9 * m)
  let B : Fin (9 * p + 11) → Bool := fun v => decide (v.val > 5 + 9 * m)
  refine cut_vertex_separates_cycle (I := I) (B := B) (c := c)
    (by simp [I, c]) (by simp [B, c])
    (fun v hv => by simp [I, B] at hv ⊢; omega)
    (fun v => by
      by_cases h1 : v.val = 5 + 9 * m
      · exact Or.inl (Fin.ext h1)
      · by_cases h2 : v.val < 5 + 9 * m
        · exact Or.inr (Or.inl (by simp [I, h2]))
        · exact Or.inr (Or.inr (by simp [B]; omega)))
    ?_ hcyc ha hb (by simp [I, hlt]) (by simp [B, hgt])
  intro u v hadj hu hv
  simp only [I, B, decide_eq_true_eq] at hu hv
  simp only [extremalGraph, Bool.or_eq_true, List.any_eq_true] at hadj
  rcases hadj with (hL | hR) | ⟨q, _, hM | hS⟩
  · have := embLeft_edge_bounds hL; omega
  · have := embRight_edge_bounds hR; omega
  · have := embMid_edge_bounds hM; omega
  · have := embSide_edge_bounds hS; omega

-- Template B: Side cut at c = 8 + 9 * q (q < p) separates [9+9q..13+9q] from (< 8+9q ∨ > 13+9q)!
theorem ext_side_cut {p : Nat} (q : Fin p)
    {cyc : List (Fin (9 * p + 11))} (hcyc : IsSimpleCycle (extremalGraph p) cyc)
    {a b : Fin (9 * p + 11)} (ha : a ∈ cyc) (hb : b ∈ cyc)
    (hin : 9 + 9 * q.val ≤ a.val ∧ a.val ≤ 13 + 9 * q.val)
    (hout : b.val < 8 + 9 * q.val ∨ b.val > 13 + 9 * q.val) : False := by
  let c : Fin (9 * p + 11) := ⟨8 + 9 * q.val, by have := q.isLt; omega⟩
  let I : Fin (9 * p + 11) → Bool := fun v => decide (9 + 9 * q.val ≤ v.val ∧ v.val ≤ 13 + 9 * q.val)
  let B : Fin (9 * p + 11) → Bool := fun v => decide (v.val < 8 + 9 * q.val ∨ v.val > 13 + 9 * q.val)
  refine cut_vertex_separates_cycle (I := I) (B := B) (c := c)
    (by simp [I, c]) (by simp [B, c])
    (fun v hv => by simp [I, B] at hv ⊢; omega)
    (fun v => by
      by_cases h1 : v.val = 8 + 9 * q.val
      · exact Or.inl (Fin.ext h1)
      · by_cases h2 : 9 + 9 * q.val ≤ v.val ∧ v.val ≤ 13 + 9 * q.val
        · exact Or.inr (Or.inl (by simp [I, h2]))
        · exact Or.inr (Or.inr (by simp [B]; omega)))
    ?_ hcyc ha hb (by simp [I, hin]) (by simp [B, hout])
  intro u v hadj hu hv
  simp only [I, B, decide_eq_true_eq] at hu hv
  simp only [extremalGraph, Bool.or_eq_true, List.any_eq_true] at hadj
  rcases hadj with (hL | hR) | ⟨q', _, hM | hS⟩
  · have := embLeft_edge_bounds hL; omega
  · have hqlt := q.isLt; have := embRight_edge_bounds hR; omega
  · have := embMid_edge_bounds hM; omega
  · have := embSide_edge_bounds hS; omega

-- The 2p + 2 block-representative vertices (one degree-4 internal vertex per block!)
def repVert (p : Nat) (k : Fin (2 * p + 2)) : Fin (9 * p + 11) :=
  if k.val = 0 then ⟨0, by omega⟩
  else if k.val = 1 then ⟨6 + 9 * p, by omega⟩
  else if (k.val - 2) % 2 = 0 then ⟨9 + 9 * ((k.val - 2) / 2), by have := k.isLt; omega⟩
  else ⟨6 + 9 * ((k.val - 2) / 2), by have := k.isLt; omega⟩

theorem repVert_val (p : Nat) (k : Fin (2 * p + 2)) :
    (repVert p k).val =
      if k.val = 0 then 0
      else if k.val = 1 then 6 + 9 * p
      else if (k.val - 2) % 2 = 0 then 9 + 9 * ((k.val - 2) / 2)
      else 6 + 9 * ((k.val - 2) / 2) := by
  unfold repVert
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases h1 : k.val = 1
    · simp [h1]
    · by_cases h2 : (k.val - 2) % 2 = 0 <;> simp [h0, h1, h2]

theorem repVert_no_shared_cycle (p : Nat) {cyc : List (Fin (9 * p + 11))}
    (hcyc : IsSimpleCycle (extremalGraph p) cyc)
    {k1 k2 : Fin (2 * p + 2)} (hne : k1 ≠ k2)
    (h1 : repVert p k1 ∈ cyc) (h2 : repVert p k2 ∈ cyc) : False := by
  have hk1lt := k1.isLt; have hk2lt := k2.isLt
  have hval_ge6 : ∀ k : Fin (2 * p + 2), k.val ≠ 0 → (repVert p k).val > 5 := by
    intro k hk; rw [repVert_val]; have := k.isLt; repeat (first | split | omega)
  have hval_lt_cp : ∀ k : Fin (2 * p + 2), k.val ≠ 1 → (repVert p k).val < 5 + 9 * p := by
    intro k hk; rw [repVert_val]; have := k.isLt; repeat (first | split | omega)
  have hval_out_side : ∀ (q : Fin p) (k : Fin (2 * p + 2)), k.val ≠ 2 + 2 * q.val →
      (repVert p k).val < 8 + 9 * q.val ∨ (repVert p k).val > 13 + 9 * q.val := by
    intro q k hk; rw [repVert_val]; have := q.isLt; have := k.isLt
    by_cases h0 : k.val = 0
    · simp [h0]; omega
    · by_cases h1' : k.val = 1
      · simp [h1']; omega
      · by_cases h2' : (k.val - 2) % 2 = 0 <;> simp [h0, h1', h2'] <;> omega
  by_cases h10 : k1.val = 0
  · have h20 : k2.val ≠ 0 := fun h => hne (Fin.ext (h10.trans h.symm))
    have ha : (repVert p k1).val < 5 + 9 * 0 := by rw [repVert_val]; simp [h10]
    exact ext_spine_cut (m := 0) (by omega) hcyc h1 h2 ha (by have := hval_ge6 k2 h20; omega)
  · by_cases h20 : k2.val = 0
    · have hb : (repVert p k2).val < 5 + 9 * 0 := by rw [repVert_val]; simp [h20]
      exact ext_spine_cut (m := 0) (by omega) hcyc h2 h1 hb (by have := hval_ge6 k1 h10; omega)
    · by_cases h11 : k1.val = 1
      · have h21 : k2.val ≠ 1 := fun h => hne (Fin.ext (h11.trans h.symm))
        have ha : (repVert p k1).val > 5 + 9 * p := by rw [repVert_val]; simp [h11]
        exact ext_spine_cut (m := p) (Nat.le_refl p) hcyc h2 h1 (hval_lt_cp k2 h21) ha
      · by_cases h21 : k2.val = 1
        · have hb : (repVert p k2).val > 5 + 9 * p := by rw [repVert_val]; simp [h21]
          exact ext_spine_cut (m := p) (Nat.le_refl p) hcyc h1 h2 (hval_lt_cp k1 h11) hb
        · by_cases hev1 : (k1.val - 2) % 2 = 0
          · let q : Fin p := ⟨(k1.val - 2) / 2, by omega⟩
            have hin1 : 9 + 9 * q.val ≤ (repVert p k1).val ∧ (repVert p k1).val ≤ 13 + 9 * q.val := by
              rw [repVert_val]; simp [h10, h11, hev1, q]
            have hne2 : k2.val ≠ 2 + 2 * q.val := fun h => hne (Fin.ext (by dsimp [q] at h; omega))
            exact ext_side_cut q hcyc h1 h2 hin1 (hval_out_side q k2 hne2)
          · by_cases hev2 : (k2.val - 2) % 2 = 0
            · let q : Fin p := ⟨(k2.val - 2) / 2, by omega⟩
              have hin2 : 9 + 9 * q.val ≤ (repVert p k2).val ∧ (repVert p k2).val ≤ 13 + 9 * q.val := by
                rw [repVert_val]; simp [h20, h21, hev2, q]
              have hne1 : k1.val ≠ 2 + 2 * q.val := fun h => hne (Fin.ext (by dsimp [q] at h; omega))
              exact ext_side_cut q hcyc h2 h1 hin2 (hval_out_side q k1 hne1)
            · have hv1 : (repVert p k1).val = 6 + 9 * ((k1.val - 2) / 2) := by
                rw [repVert_val]; simp [h10, h11, hev1]
              have hv2 : (repVert p k2).val = 6 + 9 * ((k2.val - 2) / 2) := by
                rw [repVert_val]; simp [h20, h21, hev2]
              have hq_ne : (k1.val - 2) / 2 ≠ (k2.val - 2) / 2 := fun h => hne (Fin.ext (by omega))
              by_cases hlt : (k1.val - 2) / 2 < (k2.val - 2) / 2
              · exact ext_spine_cut (m := (k1.val - 2) / 2 + 1) (by omega)
                  hcyc h1 h2 (by omega) (by omega)
              · exact ext_spine_cut (m := (k2.val - 2) / 2 + 1) (by omega)
                  hcyc h2 h1 (by omega) (by omega)

-- Helper: sum of countP over pairwise-disjoint predicates is <= D.length!
theorem sum_countP_disjoint_le {α : Type} {m : Nat} (D : List α) (P : Fin m → α → Bool)
    (hdisj : ∀ x ∈ D, ∀ k1 k2 : Fin m, k1 ≠ k2 → P k1 x = true → P k2 x = true → False) :
    ((List.finRange m).map (fun k => D.countP (P k))).sum ≤ D.length := by
  rw [← sum_countP_swap D (List.finRange m) (fun x k => P k x)]
  have haux : ∀ L : List α,
      (∀ x ∈ L, ∀ k1 k2 : Fin m, k1 ≠ k2 → P k1 x = true → P k2 x = true → False) →
      (L.map (fun x => (List.finRange m).countP (fun k => P k x))).sum ≤ L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x t ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx_le1 : (List.finRange m).countP (fun k => P k x) ≤ 1 := by
        have hcnt : ∀ (M : List (Fin m)), M.Nodup →
            (∀ k1 ∈ M, ∀ k2 ∈ M, P k1 x = true → P k2 x = true → k1 = k2) →
            M.countP (fun k => P k x) ≤ 1 := by
          intro M
          induction M with
          | nil => intro _ _; simp
          | cons a r ihr =>
            intro hndM huniq
            rw [List.nodup_cons] at hndM
            simp only [List.countP_cons]
            cases ha : P a x
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ihr hndM.2 (fun k1 h1 k2 h2 =>
                huniq k1 (List.mem_cons_of_mem _ h1) k2 (List.mem_cons_of_mem _ h2))
            · have hzero : r.countP (fun k => P k x) = 0 := by
                rw [List.countP_eq_zero]
                intro k hk
                cases hpk : P k x
                · simp
                · exfalso
                  have := huniq a (List.mem_cons_self ..) k (List.mem_cons_of_mem _ hk) ha hpk
                  subst this; exact hndM.1 hk
              simp [hzero]
        exact hcnt (List.finRange m) (List.nodup_finRange m) (fun k1 _ k2 _ h1 h2 =>
          Classical.byContradiction fun hne => hL x (List.mem_cons_self ..) k1 k2 hne h1 h2)
      have ht := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      omega
  exact haux D hdisj

theorem extremalGraph_lower (p : Nat) (D : List (List (Fin (9 * p + 11))))
    (hD : IsCyclePartition (extremalGraph p) D) : D.length ≥ 4 * p + 4 := by
  let P : Fin (2 * p + 2) → List (Fin (9 * p + 11)) → Bool :=
    fun k cyc => decide (repVert p k ∈ cyc)
  have hsum_le : ((List.finRange (2 * p + 2)).map (fun k => D.countP (P k))).sum ≤ D.length := by
    apply sum_countP_disjoint_le D P
    intro cyc hmem k1 k2 hne h1 h2
    simp only [P, decide_eq_true_eq] at h1 h2
    exact repVert_no_shared_cycle p (hD.1 cyc hmem) hne h1 h2
  have heach2 : ∀ k : Fin (2 * p + 2), D.countP (P k) = 2 := by
    intro k
    have hdeg := extremalGraph_four_reg p (repVert p k)
    have h2 := deg_eq_twice_cycle_count hD (repVert p k)
    dsimp only [P]; omega
  have hsum_eq : ((List.finRange (2 * p + 2)).map (fun k => D.countP (P k))).sum = 4 * p + 4 := by
    have hconst : ∀ (M : List (Fin (2 * p + 2))), (M.map (fun k => D.countP (P k))).sum = 2 * M.length := by
      intro M
      induction M with
      | nil => simp
      | cons k t ih => simp [List.map_cons, List.sum_cons, heach2 k, ih]; omega
    rw [hconst, List.length_finRange]; omega
  omega

-- HEADLINE THEOREM 5: For EVERY p : Nat, G_p is a connected simple 4-regular graph of order
-- n = 9p + 11 with EXACT cycle-decomposition number c(G_p) = 4p + 4 = (4n - 8) / 9!
theorem extremal_family_exact (p : Nat) :
    let n := 9 * p + 11
    let G := extremalGraph p
    IsFourReg G ∧
    IsConnected G ∧
    (∃ D, IsCyclePartition G D ∧ D.length = 4 * p + 4) ∧
    (∀ D, IsCyclePartition G D → D.length ≥ 4 * p + 4) ∧
    9 * (4 * p + 4) = 4 * n - 8 := by
  refine ⟨extremalGraph_four_reg p, extremalGraph_connected p,
    ⟨extremalDecomp p, extremalDecomp_partition p, extremalDecomp_length p⟩,
    extremalGraph_lower p, by omega⟩

end Hajos4Reg

#print axioms Hajos4Reg.no_one_cycle_four_reg
#print axioms Hajos4Reg.k5_sharp
#print axioms Hajos4Reg.t6_sharp
#print axioms Hajos4Reg.two_reg_cycle_decomp
#print axioms Hajos4Reg.hamiltonian_four_reg_strict_hajos
#print axioms Hajos4Reg.two_edge_cut_c_ge_three
#print axioms Hajos4Reg.n10_witness_exact_c3
#print axioms Hajos4Reg.all_four_reg_7_decomp2
#print axioms Hajos4Reg.all_four_reg_8_decomp2
#print axioms Hajos4Reg.extremal_family_exact
