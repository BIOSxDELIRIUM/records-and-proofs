/-!
# Resolution of Open Cases of Hendry (1988): Minimum Degree in Hamiltonian Path Graphs

Pure zero-import Lean 4.36.0 formalization (0 `sorry`, 0 `native_decide`, standard axioms only).

## Problem Statement (Hendry, *J. Graph Theory* 12 (1988), 491–497, doi:10.1002/jgt.3190120404)
For a finite simple graph `G` on `p` vertices, the **Hamiltonian path graph** `H(G)` has vertex set
`V(G)` and edge `uv ∈ E(H(G))` iff `G` contains a Hamiltonian `u,v`-path. Let `m(p, s)` denote the
maximum number of edges in a `p`-vertex graph `G` with minimum degree `δ(H(G)) = s`.
Hendry (1988) proved:
  - `m(p, s) = 2 * C(s, 2) + C(p - s, 2) + 2` for `2 ≤ s ≤ (p - 1) / 2`,
  - `m(p, s) = C(s, 2) + 2 * C(p - s, 2) + s` for `s = p / 2` and `(2p - 2) / 3 ≤ s ≤ p - 1`,
and left the intermediate range `p / 2 < s < (2p - 2) / 3` open (smallest open cases: `(9, 5)`,
`(11, 6)`, `(12, 7)`, `(13, 7)`, `(14, 8)`, `(15, 8)`, `(15, 9)`, ...).

## Main Theorems Proved Unconditionally Here
1. **Structural theorems (all `p`, all `G`)**:
   - `bondy_chvatal_H_invariant`: adding any non-edge `xy` with `deg_G(x) + deg_G(y) ≥ p + 1`
     preserves `H(G)` identically (`HasHamPath (addEdge G x y) u v ↔ HasHamPath G u v`).
   - `clique_complement_gap`: if `K` is any clique of size `p - a` in `G`, then every vertex `v`
     satisfies `hpDeg G v ≤ a ∨ p - a - 1 ≤ hpDeg G v`.
   - `path_cover_join_ham_connected` & `matching_clique_join_ham_connected`: if `B` is universal of size `b`
     and `V \ B` is covered by `t ≤ b - 1` vertex-disjoint valid paths (in particular `G[A]` max degree ≤ 1
     with `t` edges + clique `C`), then `G` is Hamiltonian-connected (`δ(H(G)) = p - 1`).
   - `hpDeg_le_of_cut` & `hpDeg_zero_of_cut`: if `G - B` has `m ≥ |B|` pairwise non-adjacent non-empty parts,
     no Hamiltonian path has both endpoints in `B` (hence `δ(H(G)) ≤ p - |B|`), and if `m ≥ |B| + 1`,
     no Hamiltonian path has an endpoint in `B` (`δ(H(G)) = 0`).
2. **Exact upper-range lower bound (all `p, s` with `2 ≤ s ≤ p - 1`, `p ≤ 2 * s`)**:
   - `hendry_lower_bound_G2`: `∀ p s, 2 ≤ s → s ≤ p - 1 → p ≤ 2 * s → ∃ G, HasMinHpDeg G s ∧ edgeCount G = hendrysF2 p s`.
3. **Three infinite families resolving Hendry's open range**:
   - `hendry_odd_half_plus_one`: `∀ r ≥ 2, IsExactMaxEdges (2 * r + 1) (r + 1) (hendrysF2 (2 * r + 1) (r + 1))`
     (resolves `(9,5), (11,6), (13,7), (15,8), (17,9), ...`).
   - `hendry_even_half_plus_one`: `∀ r ≥ 3, IsExactMaxEdges (2 * r) (r + 1) (hendrysF2 (2 * r) (r + 1))`
     (resolves `(12,7), (14,8), (16,9), (18,10), ...`).
   - `hendry_odd_half_plus_two`: `∀ r ≥ 4, IsExactMaxEdges (2 * r + 1) (r + 2) (hendrysF2 (2 * r + 1) (r + 2))`
     (resolves `(15,9), (17,10), (19,11), ...`).
   - Together, `hendry_all_open_up_to_17` resolves EVERY open case of Hendry (1988) for `p ≤ 17`.
-/

namespace HendryHamPath

/-! ## Section 1: Core Textbook Definitions -/

structure SimpleGraph (p : Nat) where
  adj    : Fin p → Fin p → Bool
  irrefl : ∀ v : Fin p, adj v v = false
  symm   : ∀ u v : Fin p, adj u v = adj v u

def IsPath {p : Nat} (G : SimpleGraph p) : List (Fin p) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => G.adj x y = true ∧ IsPath G (y :: rest)

def HasHamPath {p : Nat} (G : SimpleGraph p) (u v : Fin p) : Prop :=
  ∃ L : List (Fin p),
    L.length = p ∧ L.Nodup ∧ IsPath G L ∧ L.head? = some u ∧ L.getLast? = some v

noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

theorem propBool_eq_true {P : Prop} : propBool P = true ↔ P := by
  unfold propBool
  exact @decide_eq_true_iff P (Classical.propDecidable P)

theorem propBool_eq_false {P : Prop} : propBool P = false ↔ ¬P := by
  unfold propBool
  exact @decide_eq_false_iff_not P (Classical.propDecidable P)

noncomputable def hpDeg {p : Nat} (G : SimpleGraph p) (u : Fin p) : Nat :=
  (List.finRange p).countP (fun v => propBool (u ≠ v ∧ HasHamPath G u v))

def HasMinHpDeg {p : Nat} (G : SimpleGraph p) (s : Nat) : Prop :=
  (∀ u : Fin p, s ≤ hpDeg G u) ∧ (∃ u : Fin p, hpDeg G u = s)

def degG {p : Nat} (G : SimpleGraph p) (u : Fin p) : Nat :=
  (List.finRange p).countP (fun v => G.adj u v)

def edgeCount {p : Nat} (G : SimpleGraph p) : Nat :=
  ((List.finRange p).map (fun u =>
    (List.finRange p).countP (fun v => decide (u.val < v.val) && G.adj u v))).sum

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

def hendrysF1 (p s : Nat) : Nat := 2 * choose2 s + choose2 (p - s) + 2
def hendrysF2 (p s : Nat) : Nat := choose2 s + 2 * choose2 (p - s) + s

def IsExactMaxEdges (p s m : Nat) : Prop :=
  (∀ G : SimpleGraph p, HasMinHpDeg G s → edgeCount G ≤ m) ∧
  (∃ G : SimpleGraph p, HasMinHpDeg G s ∧ edgeCount G = m)

def complGraph {p : Nat} (G : SimpleGraph p) : SimpleGraph p where
  adj u v := (u != v) && !(G.adj u v)
  irrefl v := by simp
  symm u v := by
    rw [G.symm u v]
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u != v) = true := bne_iff_ne.mpr h
      have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
      rw [h1, h2]

def addEdge {p : Nat} (G : SimpleGraph p) (x y : Fin p) (hne : x ≠ y) : SimpleGraph p where
  adj u v := G.adj u v || (u == x && v == y) || (u == y && v == x)
  irrefl v := by
    rw [G.irrefl v]
    cases hx : (v == x) <;> cases hy : (v == y) <;> simp
    exact hne ((beq_iff_eq.mp hx).symm.trans (beq_iff_eq.mp hy))
  symm u v := by
    rw [G.symm u v]
    cases (u == x) <;> cases (v == y) <;> cases (u == y) <;> cases (v == x) <;> simp_all
    all_goals (try (rw [beq_comm]; simp))

/-! ## Section 2: Elementary List, Path & Counting Lemmas -/

def card {p : Nat} (S : Fin p → Bool) : Nat :=
  (List.finRange p).countP S

theorem countP_congr_list {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) : l.countP f = l.countP g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem countP_congr {p : Nat} (f g : Fin p → Bool) (h : ∀ x, f x = g x) :
    (List.finRange p).countP f = (List.finRange p).countP g :=
  countP_congr_list _ _ _ (fun x _ => h x)

theorem countP_mono_list {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = true → g x = true) : l.countP f ≤ l.countP g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.countP_cons]
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hfa : f a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases g a <;> simp <;> omega
    · have hga := h a (List.mem_cons_self ..) hfa
      rw [hga]; simp only [↓reduceIte]; omega

theorem countP_add_compl_list {α : Type} (l : List α) (f : α → Bool) :
    l.countP f + l.countP (fun x => !f x) = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases f a <;> simp <;> omega

theorem countP_split_list {α : Type} (l : List α) (f g : α → Bool) :
    l.countP f = l.countP (fun x => f x && g x) + l.countP (fun x => f x && !g x) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons]
    cases f a <;> cases g a <;> simp <;> omega

theorem countP_disjoint_add_list {α : Type} (l : List α) (f g : α → Bool)
    (hdisj : ∀ x ∈ l, !(f x && g x) = true) :
    l.countP f + l.countP g ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    have ha := hdisj a (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    cases hfa : f a <;> cases hga : g a <;> simp_all <;> omega

theorem countP_disjoint_add_list_eq {α : Type} (l : List α) (f g : α → Bool)
    (hdisj : ∀ x ∈ l, !(f x && g x) = true) :
    l.countP (fun x => f x || g x) = l.countP f + l.countP g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons]
    have ha := hdisj a (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    cases hfa : f a <;> cases hga : g a <;> simp_all <;> omega

theorem countP_le_length {α : Type} (l : List α) (f : α → Bool) :
    l.countP f ≤ l.length := by
  have := countP_add_compl_list l f; omega

theorem countP_eq_zero_iff {α : Type} (l : List α) (f : α → Bool) :
    l.countP f = 0 ↔ ∀ x ∈ l, f x = false := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.mem_cons]
    cases hfa : f a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      constructor
      · intro h x hx; rcases hx with rfl | hx; exact hfa; exact h x hx
      · intro h x hx; exact h x (Or.inr hx)
    · simp only [↓reduceIte]
      constructor
      · intro h; omega
      · intro h; have := h a (Or.inl rfl); rw [hfa] at this; exact absurd this (by decide)

theorem exists_mem_of_countP_pos {α : Type} (l : List α) (f : α → Bool)
    (hpos : 0 < l.countP f) : ∃ x ∈ l, f x = true := by
  induction l with
  | nil => simp at hpos
  | cons a t ih =>
    simp only [List.countP_cons] at hpos
    cases hfa : f a
    · rw [hfa] at hpos
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos
      obtain ⟨x, hx, hfx⟩ := ih hpos
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
    · exact ⟨a, List.mem_cons_self .., hfa⟩

theorem head?_append_of_ne_nil {α : Type} (l1 l2 : List α) (h : l1 ≠ []) :
    (l1 ++ l2).head? = l1.head? := by
  cases l1 with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem le_sum_of_mem {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

theorem getLast?_append_of_ne_nil {α : Type} (l1 l2 : List α) (h : l2 ≠ []) :
    (l1 ++ l2).getLast? = l2.getLast? := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    cases hteq : t ++ l2 with
    | nil =>
      have : l2 = [] := (List.append_eq_nil_iff.mp hteq).2
      exact absurd this h
    | cons b r =>
      rw [List.cons_append, hteq]
      simpa [hteq] using ih

theorem nodup_reverse_of {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih h.2, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro heq; subst heq
    exact h.1 (List.mem_reverse.mp hx)

theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega)) h.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega)) h.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih h.2 (by simp at hi; omega) (by simp at hj; omega) heq)

theorem getElem_congr_idx {α : Type} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

theorem countP_eq_erase_add {α : Type} [DecidableEq α] (l : List α) (f : α → Bool) (a : α)
    (hnd : l.Nodup) (ha : a ∈ l) :
    l.countP f = (l.erase a).countP f + (if f a then 1 else 0) := by
  induction l with
  | nil => cases ha
  | cons b s ih =>
    rw [List.nodup_cons] at hnd
    by_cases hab : b = a
    · subst hab; simp [List.erase_cons_head, List.countP_cons]
    · have hbne : (b == a) = false := beq_false_of_ne hab
      simp only [List.erase_cons, hbne, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      have ha_s : a ∈ s := by
        rcases List.mem_cons.mp ha with rfl | hs
        · exact absurd rfl hab
        · exact hs
      rw [ih hnd.2 ha_s]; omega

theorem countP_le_of_nodup_subset {α : Type} [DecidableEq α] (l1 l2 : List α) (f : α → Bool)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.countP f ≤ l2.countP f := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
      (hnd2.mem_erase_iff).mpr ⟨fun h => hnd1.1 (h ▸ hx), hsub x (List.mem_cons_of_mem a hx)⟩
    have ih' := ih (l2.erase a) hnd1.2 (hnd2.erase a) hsub'
    rw [countP_eq_erase_add l2 f a hnd2 ha2, List.countP_cons]
    omega

theorem countP_eq_singleton_one {α : Type} [DecidableEq α] (l : List α) (a : α)
    (hnd : l.Nodup) (ha : a ∈ l) :
    l.countP (fun v => v == a) = 1 := by
  rw [countP_eq_erase_add l (fun v => v == a) a hnd ha]
  have hz : (l.erase a).countP (fun v => v == a) = 0 := by
    rw [countP_eq_zero_iff]; intro v hv
    exact beq_false_of_ne (hnd.mem_erase_iff.mp hv).1
  simp [hz]

theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem sum_map_if_const {α : Type} (l : List α) (f : α → Bool) (c : Nat) :
    (l.map (fun x => if f x then c else 0)).sum = l.countP f * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases f a <;> simp [Nat.add_mul] <;> omega

theorem sum_countP_comm {α β : Type} (la : List α) (lb : List β) (R : α → β → Bool) :
    (la.map (fun a => lb.countP (fun b => R a b))).sum =
    (lb.map (fun b => la.countP (fun a => R a b))).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    have : lb.map (fun _ => 0) = lb.map (fun b => [].countP (fun a => R a b)) := rfl
    rw [← this, sum_map_const, Nat.mul_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hstep : (lb.map (fun b => (a :: t).countP (fun x => R x b))).sum =
        (lb.map (fun b => t.countP (fun x => R x b) + (if R a b then 1 else 0))).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro b _; simp [List.countP_cons]
    rw [hstep, sum_map_add, sum_map_if_const, Nat.mul_one, Nat.add_comm]

theorem countP_eq_of_nodup_equiv {α : Type} [DecidableEq α] (l1 l2 : List α) (f : α → Bool)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.countP f = l2.countP f := by
  have h1 := countP_le_of_nodup_subset l1 l2 f hnd1 hnd2 (fun x hx => (heq x).mp hx)
  have h2 := countP_le_of_nodup_subset l2 l1 f hnd2 hnd1 (fun x hx => (heq x).mpr hx)
  omega

theorem countP_finRange_eq_of_nodup_len {p : Nat} (L : List (Fin p))
    (hlen : L.length = p) (hnd : L.Nodup) (f : Fin p → Bool) :
    (List.finRange p).countP f = L.countP f := by
  have hmem_all : ∀ x : Fin p, x ∈ L := by
    intro x
    apply Classical.byContradiction
    intro hnot
    have hle : L.length ≤ (List.finRange p).countP (fun y => y != x) := by
      have h1 : L.countP (fun y => y != x) = L.length := by
        have := countP_add_compl_list L (fun y => y != x)
        have hz : L.countP (fun y => !(y != x)) = 0 := by
          rw [countP_eq_zero_iff]; intro y hy
          have hne : y ≠ x := fun h => hnot (h ▸ hy)
          simp [bne_iff_ne.mpr hne]
        omega
      rw [← h1]
      exact countP_le_of_nodup_subset L (List.finRange p) _ hnd (List.nodup_finRange p)
        (fun z _ => List.mem_finRange z)
    have hlt : (List.finRange p).countP (fun y => y != x) < p := by
      have htot := countP_add_compl_list (List.finRange p) (fun y => y != x)
      have hx_pos : 0 < (List.finRange p).countP (fun y => !(y != x)) := by
        apply Classical.byContradiction; intro h0
        have hz : (List.finRange p).countP (fun y => !(y != x)) = 0 := by omega
        have := (countP_eq_zero_iff _ _).mp hz x (List.mem_finRange x)
        simp at this
      rw [List.length_finRange] at htot; omega
    omega
  exact countP_eq_of_nodup_equiv (List.finRange p) L f (List.nodup_finRange p) hnd
    (fun x => ⟨fun _ => hmem_all x, fun _ => List.mem_finRange x⟩)

theorem mem_of_nodup_len {p : Nat} (L : List (Fin p)) (hlen : L.length = p) (hnd : L.Nodup)
    (x : Fin p) : x ∈ L := by
  have h1 := countP_finRange_eq_of_nodup_len L hlen hnd (fun y => y == x)
  have hpos : 0 < (List.finRange p).countP (fun y => y == x) := by
    apply Classical.byContradiction; intro h0
    have hz : (List.finRange p).countP (fun y => y == x) = 0 := by omega
    have := (countP_eq_zero_iff _ _).mp hz x (List.mem_finRange x)
    simp at this
  rw [h1] at hpos
  obtain ⟨y, hy, hyx⟩ := exists_mem_of_countP_pos L _ hpos
  exact (beq_iff_eq.mp hyx) ▸ hy

/-- Handshaking lemma: `2 * edgeCount G = ∑_u degG G u`. -/
theorem two_mul_edgeCount {p : Nat} (G : SimpleGraph p) :
    2 * edgeCount G = ((List.finRange p).map (fun u => degG G u)).sum := by
  have hsplit : ∀ u : Fin p,
      degG G u =
        (List.finRange p).countP (fun v => decide (u.val < v.val) && G.adj u v) +
        (List.finRange p).countP (fun v => decide (v.val < u.val) && G.adj u v) := fun u => by
    unfold degG
    have h1 := countP_split_list (List.finRange p) (fun v => G.adj u v) (fun v => decide (u.val < v.val))
    rw [h1]
    have hc1 : (List.finRange p).countP (fun v => G.adj u v && decide (u.val < v.val)) =
        (List.finRange p).countP (fun v => decide (u.val < v.val) && G.adj u v) :=
      countP_congr _ _ (fun v => Bool.and_comm _ _)
    have hc2 : (List.finRange p).countP (fun v => G.adj u v && !decide (u.val < v.val)) =
        (List.finRange p).countP (fun v => decide (v.val < u.val) && G.adj u v) := by
      apply countP_congr; intro v
      by_cases hlt : u.val < v.val
      · have hgt : ¬(v.val < u.val) := by omega
        simp [hlt, hgt]
      · by_cases heq : u.val = v.val
        · have huv : u = v := Fin.ext heq
          subst huv; simp [G.irrefl]
        · have hgt : v.val < u.val := by omega
          simp [hlt, hgt]
    rw [hc1, hc2]
  have hsum : ((List.finRange p).map (fun u => degG G u)).sum =
      ((List.finRange p).map (fun u =>
        (List.finRange p).countP (fun v => decide (u.val < v.val) && G.adj u v))).sum +
      ((List.finRange p).map (fun u =>
        (List.finRange p).countP (fun v => decide (v.val < u.val) && G.adj u v))).sum := by
    rw [← sum_map_add]
    apply congrArg List.sum; apply List.map_congr_left; intro u _; exact hsplit u
  have hcomm := sum_countP_comm (List.finRange p) (List.finRange p)
    (fun u v => decide (v.val < u.val) && G.adj u v)
  have hsym : ((List.finRange p).map (fun v =>
      (List.finRange p).countP (fun u => decide (v.val < u.val) && G.adj u v))).sum =
      edgeCount G := by
    unfold edgeCount
    apply congrArg List.sum; apply List.map_congr_left; intro v _
    exact countP_congr _ _ (fun u => by rw [G.symm u v])
  rw [hsum, hcomm, hsym]; unfold edgeCount; omega

theorem degG_add_compl {p : Nat} (G : SimpleGraph p) (u : Fin p) :
    degG G u + degG (complGraph G) u = p - 1 := by
  unfold degG complGraph
  have h1 : (List.finRange p).countP (fun v => (u != v) && G.adj u v) =
      (List.finRange p).countP (fun v => G.adj u v) := by
    apply countP_congr; intro v
    by_cases h : u = v
    · subst h; simp [G.irrefl]
    · simp [bne_iff_ne.mpr h]
  rw [← h1, ← countP_split_list (List.finRange p) (fun v => u != v) (fun v => G.adj u v)]
  have htot := countP_add_compl_list (List.finRange p) (fun v => u != v)
  have hones : (List.finRange p).countP (fun v => !(u != v)) = 1 := by
    have hcongr : (List.finRange p).countP (fun v => !(u != v)) =
        (List.finRange p).countP (fun v => v == u) :=
      countP_congr _ _ (fun v => by
        by_cases h : u = v
        · subst h; simp
        · simp [beq_false_of_ne (Ne.symm h), bne_iff_ne.mpr h])
    rw [hcongr]
    exact countP_eq_singleton_one (List.finRange p) u (List.nodup_finRange p) (List.mem_finRange u)
  rw [List.length_finRange] at htot; omega

theorem edgeCount_add_compl {p : Nat} (G : SimpleGraph p) :
    edgeCount G + edgeCount (complGraph G) = choose2 p := by
  have h1 := two_mul_edgeCount G
  have h2 := two_mul_edgeCount (complGraph G)
  have hsum : ((List.finRange p).map (fun u => degG G u)).sum +
      ((List.finRange p).map (fun u => degG (complGraph G) u)).sum = p * (p - 1) := by
    rw [← sum_map_add]
    have hc : ((List.finRange p).map (fun u => degG G u + degG (complGraph G) u)) =
        ((List.finRange p).map (fun _ => p - 1)) := by
      apply List.map_congr_left; intro u _; exact degG_add_compl G u
    rw [hc, sum_map_const, List.length_finRange]
  unfold choose2
  have heven : 2 ∣ p * (p - 1) := by
    by_cases hp : p % 2 = 0
    · refine ⟨(p / 2) * (p - 1), ?_⟩
      have h2 : p = 2 * (p / 2) := by omega
      calc p * (p - 1) = (2 * (p / 2)) * (p - 1) := congrArg (· * (p - 1)) h2
        _ = 2 * ((p / 2) * (p - 1)) := Nat.mul_assoc ..
    · refine ⟨p * ((p - 1) / 2), ?_⟩
      have h2 : p - 1 = 2 * ((p - 1) / 2) := by omega
      calc p * (p - 1) = p * (2 * ((p - 1) / 2)) := congrArg (p * ·) h2
        _ = 2 * (p * ((p - 1) / 2)) := Nat.mul_left_comm ..
  obtain ⟨m, hm⟩ := heven
  rw [hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  omega

theorem degG_addEdge_x {p : Nat} (G : SimpleGraph p) (x y : Fin p) (hne : x ≠ y)
    (hnon : G.adj x y = false) :
    degG (addEdge G x y hne) x = degG G x + 1 := by
  unfold degG addEdge
  have hcongr : (List.finRange p).countP (fun v => G.adj x v || (x == x && v == y) || (x == y && v == x)) =
      (List.finRange p).countP (fun v => G.adj x v || (v == y)) := by
    apply countP_congr; intro v
    have hxy : (x == y) = false := beq_false_of_ne hne
    simp [hxy]
  rw [hcongr]
  have hsplit := countP_split_list (List.finRange p) (fun v => G.adj x v || (v == y)) (fun v => v == y)
  rw [hsplit]
  have hleft : (List.finRange p).countP (fun v => (G.adj x v || (v == y)) && (v == y)) = 1 := by
    have hc : (List.finRange p).countP (fun v => (G.adj x v || (v == y)) && (v == y)) =
        (List.finRange p).countP (fun v => v == y) :=
      countP_congr _ _ (fun v => by cases (v == y) <;> simp)
    rw [hc]
    exact countP_eq_singleton_one (List.finRange p) y (List.nodup_finRange p) (List.mem_finRange y)
  have hright : (List.finRange p).countP (fun v => (G.adj x v || (v == y)) && !(v == y)) =
      (List.finRange p).countP (fun v => G.adj x v) := by
    apply countP_congr; intro v
    by_cases h : v = y
    · subst h; simp [hnon]
    · simp [beq_false_of_ne h]
  rw [hleft, hright]; omega

theorem edgeCount_addEdge {p : Nat} (G : SimpleGraph p) (x y : Fin p) (hne : x ≠ y)
    (hnon : G.adj x y = false) :
    edgeCount (addEdge G x y hne) = edgeCount G + 1 := by
  have h1 := two_mul_edgeCount (addEdge G x y hne)
  have h2 := two_mul_edgeCount G
  have hdiff : ∀ u : Fin p,
      degG (addEdge G x y hne) u = degG G u + (if (u == x || u == y) then 1 else 0) := fun u => by
    by_cases hux : u = x
    · subst hux; simp [degG_addEdge_x G u y hne hnon]
    · by_cases huy : u = y
      · subst huy
        have hsym_eq : addEdge G x u hne = addEdge G u x (Ne.symm hne) := by
          cases G; simp only [addEdge]
          congr 1; funext a b
          cases (a == x) <;> cases (b == u) <;> cases (a == u) <;> cases (b == x) <;> simp
        have hnon' : G.adj u x = false := by rw [G.symm]; exact hnon
        rw [hsym_eq, degG_addEdge_x G u x (Ne.symm hne) hnon']
        simp
      · simp only [beq_false_of_ne hux, beq_false_of_ne huy, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        unfold degG addEdge
        apply countP_congr; intro v
        simp [beq_false_of_ne hux, beq_false_of_ne huy]
  have hsum : ((List.finRange p).map (fun u => degG (addEdge G x y hne) u)).sum =
      ((List.finRange p).map (fun u => degG G u)).sum +
      ((List.finRange p).map (fun u => if (u == x || u == y) then 1 else 0)).sum := by
    rw [← sum_map_add]; apply congrArg List.sum; apply List.map_congr_left; intro u _; exact hdiff u
  have htwo : ((List.finRange p).map (fun u => if (u == x || u == y) then 1 else 0)).sum = 2 := by
    rw [sum_map_if_const, Nat.mul_one]
    have hsp := countP_split_list (List.finRange p) (fun u => u == x || u == y) (fun u => u == x)
    rw [hsp]
    have hcnt : ∀ z : Fin p, (List.finRange p).countP (fun u => u == z) = 1 := fun z =>
      countP_eq_singleton_one (List.finRange p) z (List.nodup_finRange p) (List.mem_finRange z)
    have c1 : (List.finRange p).countP (fun u => (u == x || u == y) && (u == x)) = 1 := by
      rw [countP_congr _ (fun u => u == x) (fun u => by cases (u == x) <;> simp)]
      exact hcnt x
    have c2 : (List.finRange p).countP (fun u => (u == x || u == y) && !(u == x)) = 1 := by
      rw [countP_congr _ (fun u => u == y) (fun u => by
        by_cases hx : u = x
        · subst hx; simp [beq_false_of_ne hne]
        · simp [beq_false_of_ne hx])]
      exact hcnt y
    rw [c1, c2]
  omega

/-! ### Path Manipulation Lemmas (`IsPath` under append, reverse, indexing) -/

theorem isPath_append {p : Nat} (G : SimpleGraph p) (L1 L2 : List (Fin p))
    (h1 : IsPath G L1) (h2 : IsPath G L2)
    (hlink : ∀ a b, L1.getLast? = some a → L2.head? = some b → G.adj a b = true) :
    IsPath G (L1 ++ L2) := by
  induction L1 with
  | nil => simpa using h2
  | cons x t ih =>
    cases t with
    | nil =>
      cases L2 with
      | nil => trivial
      | cons y r =>
        exact ⟨hlink x y rfl rfl, h2⟩
    | cons z r =>
      exact ⟨h1.1, ih h1.2 (fun a b ha hb => hlink a b (by simpa using ha) hb)⟩

theorem isPath_reverse {p : Nat} (G : SimpleGraph p) (L : List (Fin p))
    (h : IsPath G L) : IsPath G L.reverse := by
  induction L with
  | nil => trivial
  | cons x t ih =>
    rw [List.reverse_cons]
    cases t with
    | nil => trivial
    | cons y r =>
      apply isPath_append G (y :: r).reverse [x] (ih h.2) trivial
      intro a b ha hb
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst hb
      have hlast : (y :: r).reverse.getLast? = some y := by
        rw [List.reverse_cons, getLast?_append_of_ne_nil _ _ (by simp)]
        rfl
      rw [hlast, Option.some.injEq] at ha
      subst ha
      rw [G.symm]; exact h.1

theorem isPath_iff_getElem {p : Nat} (G : SimpleGraph p) (L : List (Fin p)) :
    IsPath G L ↔ ∀ i (hi : i + 1 < L.length), G.adj L[i] L[i + 1] = true := by
  induction L with
  | nil => simp [IsPath]
  | cons x t ih =>
    cases t with
    | nil => simp [IsPath]
    | cons y r =>
      simp only [IsPath, ih]
      constructor
      · rintro ⟨hxy, hrest⟩ i hi
        cases i with
        | zero => exact hxy
        | succ k => exact hrest k (by simp at hi ⊢; omega)
      · intro hall
        refine ⟨hall 0 (by simp), fun k hk => hall (k + 1) (by simp at hk ⊢; omega)⟩

theorem isPath_take {p : Nat} (G : SimpleGraph p) (L : List (Fin p)) (k : Nat)
    (h : IsPath G L) : IsPath G (L.take k) := by
  rw [isPath_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_take] at hi
  have h1 : i < k := by omega
  have h2 : i + 1 < k := by omega
  have h3 : i + 1 < L.length := by omega
  simp only [List.getElem_take]
  exact h i h3

theorem isPath_drop {p : Nat} (G : SimpleGraph p) (L : List (Fin p)) (k : Nat)
    (h : IsPath G L) : IsPath G (L.drop k) := by
  rw [isPath_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have h3 : k + i + 1 < L.length := by omega
  have heq : L[k + (i + 1)]'(by omega) = L[k + i + 1]'h3 :=
    getElem_congr_idx L _ _ (by omega)
  rw [heq]; exact h (k + i) h3

theorem isPath_mono {p : Nat} (G1 G2 : SimpleGraph p)
    (hsub : ∀ u v, G1.adj u v = true → G2.adj u v = true)
    (L : List (Fin p)) (h : IsPath G1 L) : IsPath G2 L := by
  rw [isPath_iff_getElem] at h ⊢
  intro i hi; exact hsub _ _ (h i hi)

theorem hasHamPath_symm {p : Nat} (G : SimpleGraph p) (u v : Fin p)
    (h : HasHamPath G u v) : HasHamPath G v u := by
  obtain ⟨L, hlen, hnd, hp, hhead, hlast⟩ := h
  refine ⟨L.reverse, by simp [hlen], nodup_reverse_of hnd, isPath_reverse G L hp, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hlast
  · rw [List.getLast?_reverse]; exact hhead

theorem hasHamPath_mono {p : Nat} (G1 G2 : SimpleGraph p)
    (hsub : ∀ u v, G1.adj u v = true → G2.adj u v = true) (u v : Fin p)
    (h : HasHamPath G1 u v) : HasHamPath G2 u v := by
  obtain ⟨L, hlen, hnd, hp, hh, hl⟩ := h
  exact ⟨L, hlen, hnd, isPath_mono G1 G2 hsub L hp, hh, hl⟩

/-! ## Section 3: Bondy–Chvátal `(p+1)`-Closure Invariance of `H(G)` -/

theorem bondy_chvatal_H_invariant {p : Nat} (G : SimpleGraph p) (x y : Fin p)
    (hne : x ≠ y) (hnon : G.adj x y = false)
    (hdeg : p + 1 ≤ degG G x + degG G y) (u v : Fin p) :
    HasHamPath (addEdge G x y hne) u v ↔ HasHamPath G u v := by
  constructor
  · intro ⟨L, hlen, hnd, hpath, hhead, hlast⟩
    by_cases hG : IsPath G L
    · exact ⟨L, hlen, hnd, hG, hhead, hlast⟩
    · -- L uses the added edge {x, y} at some unique index i (since L is Nodup)!
      have hpathE := (isPath_iff_getElem (addEdge G x y hne) L).mp hpath
      have hnotG : ∃ i, ∃ (hi : i + 1 < L.length), G.adj L[i] L[i + 1] = false := by
        apply Classical.byContradiction; intro hall
        apply hG; rw [isPath_iff_getElem]; intro i hi
        cases h : G.adj L[i] L[i + 1]
        · exact absurd ⟨i, hi, h⟩ hall
        · rfl
      obtain ⟨idx, hidx, hfalse⟩ := hnotG
      have hedge := hpathE idx hidx
      -- Since G.adj L[idx] L[idx+1] = false but addEdge adj = true, {L[idx], L[idx+1]} = {x, y}!
      have hxy_idx : (L[idx] = x ∧ L[idx + 1] = y) ∨ (L[idx] = y ∧ L[idx + 1] = x) := by
        simp only [addEdge, hfalse, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hedge
        exact hedge
      -- WLOG swap x, y so L[idx] = a, L[idx+1] = b with a ≠ b, G.adj a b = false, degG a + degG b ≥ p + 1!
      suffices ∀ (a b : Fin p), a ≠ b → G.adj a b = false → p + 1 ≤ degG G a + degG G b →
          L[idx] = a → L[idx + 1] = b →
          (∀ j (hj : j + 1 < L.length), j ≠ idx → G.adj L[j] L[j + 1] = true) →
          HasHamPath G u v by
        have huniq : ∀ j (hj : j + 1 < L.length), j ≠ idx → G.adj L[j] L[j + 1] = true := by
          intro j hj hne_j
          cases hgj : G.adj L[j] L[j + 1]
          · have hej := hpathE j hj
            simp only [addEdge, hgj, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hej
            rcases hxy_idx with ⟨hx0, hy0⟩ | ⟨hy0, hx0⟩ <;> rcases hej with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩
            · exact absurd (nodup_getElem_inj hnd (by omega) (by omega) (hx1.trans hx0.symm)) hne_j
            · have h1 := nodup_getElem_inj hnd (by omega) (by omega) (hy1.trans hy0.symm)
              have h2 := nodup_getElem_inj hnd (by omega) (by omega) (hx1.trans hx0.symm)
              omega
            · have h1 := nodup_getElem_inj hnd (by omega) (by omega) (hx1.trans hx0.symm)
              have h2 := nodup_getElem_inj hnd (by omega) (by omega) (hy1.trans hy0.symm)
              omega
            · exact absurd (nodup_getElem_inj hnd (by omega) (by omega) (hy1.trans hy0.symm)) hne_j
          · rfl
        rcases hxy_idx with ⟨hx0, hy0⟩ | ⟨hy0, hx0⟩
        · exact this x y hne hnon hdeg hx0 hy0 huniq
        · exact this y x (Ne.symm hne) (by rw [G.symm]; exact hnon) (by omega) hy0 hx0 huniq
      intro a b hab hnab hdegab ha hb hother
      -- Pigeonhole on J = Fin (p - 1): find j ∈ Fin (p - 1) with j ≠ idx,
      -- G.adj a L[j] = true AND G.adj b L[j + 1] = true!
      have hp2 : 2 ≤ p := by omega
      let q := p - 1
      have hq : q + 1 = p := by omega
      have hL_q : ∀ j : Fin q, j.val < L.length := fun j => by omega
      have hL_q1 : ∀ j : Fin q, j.val + 1 < L.length := fun j => by omega
      let fA : Fin q → Bool := fun j => G.adj a (L[j.val]'(hL_q j))
      let fB : Fin q → Bool := fun j => G.adj b (L[j.val + 1]'(hL_q1 j))
      -- Bound countP fA ≥ degG G a - 1 and countP fB ≥ degG G b - 1!
      have hcountA : degG G a ≤ (List.finRange q).countP fA + 1 := by
        unfold degG
        rw [countP_finRange_eq_of_nodup_len L hlen hnd (fun w => G.adj a w)]
        -- Split L into L.take q ++ [L[q]]!
        have hLsplit : L = L.take q ++ [L[q]'(by omega)] := by
          have h1 : L = L.take q ++ L.drop q := (List.take_append_drop q L).symm
          have h2 : L.drop q = [L[q]'(by omega)] := by
            apply List.ext_getElem
            · simp [hlen]; omega
            · intro i hi1 hi2
              simp at hi2
              have : i = 0 := by omega
              subst this; simp
          exact h1.trans (congrArg (L.take q ++ ·) h2)
        have htake_eq : (L.take q).countP (fun w => G.adj a w) = (List.finRange q).countP fA := by
          have hmap : L.take q = (List.finRange q).map (fun j : Fin q => L[j.val]'(hL_q j)) := by
            apply List.ext_getElem
            · simp [hlen]; omega
            · intro i hi1 hi2; simp
          rw [hmap, List.countP_map]
          rfl
        have hcnt := congrArg (List.countP (fun w => G.adj a w)) hLsplit
        rw [hcnt, List.countP_append, htake_eq, List.countP_cons, List.countP_nil]
        cases G.adj a (L[q]'(by omega)) <;> simp <;> omega
      have hcountB : degG G b ≤ (List.finRange q).countP fB + 1 := by
        unfold degG
        rw [countP_finRange_eq_of_nodup_len L hlen hnd (fun w => G.adj b w)]
        have hLsplit : L = [L[0]'(by omega)] ++ L.drop 1 := by
          cases L with
          | nil => simp at hlen; omega
          | cons c t => rfl
        have hdrop_eq : (L.drop 1).countP (fun w => G.adj b w) = (List.finRange q).countP fB := by
          have hmap : L.drop 1 = (List.finRange q).map (fun j : Fin q => L[j.val + 1]'(hL_q1 j)) := by
            apply List.ext_getElem
            · simp [hlen]; omega
            · intro i hi1 hi2; simp
          rw [hmap, List.countP_map]
          rfl
        have hcnt := congrArg (List.countP (fun w => G.adj b w)) hLsplit
        rw [hcnt, List.countP_append, hdrop_eq, List.countP_cons, List.countP_nil]
        cases G.adj b (L[0]'(by omega)) <;> simp <;> omega
      -- Moreover fA idx = false and fB idx = false!
      let idxF : Fin q := ⟨idx, by omega⟩
      have hfA_idx : fA idxF = false := by simp [fA, idxF, ha, G.irrefl]
      have hfB_idx : fB idxF = false := by simp [fB, idxF, hb, G.irrefl]
      -- By pigeonhole on (List.finRange q).erase idxF (length q - 1 = p - 2):
      -- there exists j ∈ Fin q with fA j = true ∧ fB j = true!
      have hex_j : ∃ j : Fin q, fA j = true ∧ fB j = true := by
        apply Classical.byContradiction; intro hnone
        have hdisj : ∀ j ∈ (List.finRange q).erase idxF, !(fA j && fB j) = true := by
          intro j _
          cases h1 : fA j <;> cases h2 : fB j <;> simp
          exact hnone ⟨j, h1, h2⟩
        have hle := countP_disjoint_add_list ((List.finRange q).erase idxF) fA fB hdisj
        have her_len : ((List.finRange q).erase idxF).length = q - 1 := by
          rw [List.length_erase_of_mem (List.mem_finRange idxF), List.length_finRange]
        have her_eq : ∀ (f : Fin q → Bool), f idxF = false →
            (List.finRange q).countP f = ((List.finRange q).erase idxF).countP f := fun f hf => by
          rw [countP_eq_erase_add _ f idxF (List.nodup_finRange q) (List.mem_finRange idxF), hf]
          simp
        rw [her_eq fA hfA_idx] at hcountA
        rw [her_eq fB hfB_idx] at hcountB
        omega
      obtain ⟨jF, hjA, hjB⟩ := hex_j
      let j := jF.val
      have hjne : j ≠ idx := by
        intro heq; have : jF = idxF := Fin.ext heq; rw [this, hfA_idx] at hjA; exact absurd hjA (by decide)
      -- Split into j < idx vs idx < j and construct the rerouted Hamiltonian u, v-path L'!
      -- In BOTH cases:
      --   if j < idx:  L' = L.take (j + 1) ++ (L.drop (j + 1) |>.take (idx - j)).reverse ++ L.drop (idx + 1)
      --   if idx < j:  L' = L.take (idx + 1) ++ (L.drop (idx + 1) |>.take (j - idx)).reverse ++ L.drop (j + 1)
      -- Notice in BOTH cases L = P1 ++ P2 ++ P3 where P1 non-empty (contains L[0]=u), P3 non-empty (contains L[p-1]=v),
      -- and L' = P1 ++ P2.reverse ++ P3!
      -- Let's prove a general 1-shot 2-opt segment-reversal lemma right here!
      have h2opt : ∀ (s1 s2 : Nat) (hs1 : 1 ≤ s1) (hs12 : s1 < s2) (hs2 : s2 < L.length),
          IsPath G (L.take s1) →
          IsPath G ((L.drop s1).take (s2 - s1)) →
          IsPath G (L.drop s2) →
          G.adj (L[s1 - 1]'(by omega)) (L[s2 - 1]'(by omega)) = true →
          G.adj (L[s1]'(by omega)) (L[s2]'(by omega)) = true →
          HasHamPath G u v := by
        intro s1 s2 hs1 hs12 hs2 hp1 hp2 hp3 he1 he2
        let P1 := L.take s1
        let P2 := (L.drop s1).take (s2 - s1)
        let P3 := L.drop s2
        have hdecomp : L = P1 ++ P2 ++ P3 := by
          have h1 : L = P1 ++ L.drop s1 := (List.take_append_drop s1 L).symm
          have h2 : L.drop s1 = P2 ++ (L.drop s1).drop (s2 - s1) :=
            (List.take_append_drop (s2 - s1) (L.drop s1)).symm
          have h3 : (L.drop s1).drop (s2 - s1) = P3 := by
            rw [List.drop_drop, show s1 + (s2 - s1) = s2 by omega]
          rw [List.append_assoc]
          exact h1.trans (congrArg (P1 ++ ·) (h2.trans (congrArg (P2 ++ ·) h3)))
        let L' := P1 ++ P2.reverse ++ P3
        have hlen' : L'.length = p := by
          have h0 := congrArg List.length hdecomp
          simp only [L', List.length_append, List.length_reverse] at h0 ⊢; omega
        have hnd' : L'.Nodup := by
          have hnd_dec : (P1 ++ P2 ++ P3).Nodup := hdecomp ▸ hnd
          rw [List.nodup_append] at hnd_dec ⊢
          rcases hnd_dec with ⟨hnd12, hnd3, hdisj12_3⟩
          rw [List.nodup_append] at hnd12
          rcases hnd12 with ⟨hnd1, hnd2, hdisj1_2⟩
          refine ⟨?_, hnd3, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hnd1, nodup_reverse_of hnd2, fun x hx y hy => hdisj1_2 x hx y (List.mem_reverse.mp hy)⟩
          · intro x hx y hy
            apply hdisj12_3 x _ y hy
            rcases List.mem_append.mp hx with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_reverse.mp h)
        have hP1_ne : P1 ≠ [] := by intro h; have := congrArg List.length h; simp only [P1, List.length_take, List.length_nil] at this; omega
        have hP2_ne : P2 ≠ [] := by intro h; have := congrArg List.length h; simp only [P2, List.length_take, List.length_drop, List.length_nil] at this; omega
        have hP3_ne : P3 ≠ [] := by intro h; have := congrArg List.length h; simp only [P3, List.length_drop, List.length_nil] at this; omega
        have hP1_last : P1.getLast? = some (L[s1 - 1]'(by omega)) := by
          rw [List.getLast?_eq_getElem?]
          have hlen1 : P1.length = s1 := by simp [P1]; omega
          rw [hlen1, List.getElem?_eq_getElem (by rw [hlen1]; omega)]
          simp [P1]
        have hP2_head : P2.head? = some (L[s1]'(by omega)) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [P2]; omega)]
          simp [P2]
        have hP2_last : P2.getLast? = some (L[s2 - 1]'(by omega)) := by
          rw [List.getLast?_eq_getElem?]
          have hlen2 : P2.length = s2 - s1 := by simp [P2]; omega
          rw [hlen2, List.getElem?_eq_getElem (by rw [hlen2]; omega)]
          simp [P2, show s1 + (s2 - s1 - 1) = s2 - 1 by omega]
        have hP3_head : P3.head? = some (L[s2]'(by omega)) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [P3]; omega)]
          simp [P3]
        have hp' : IsPath G L' := by
          apply isPath_append G (P1 ++ P2.reverse) P3
          · apply isPath_append G P1 P2.reverse hp1 (isPath_reverse G P2 hp2)
            intro c d hc hd
            rw [hP1_last, Option.some.injEq] at hc
            rw [List.head?_reverse, hP2_last, Option.some.injEq] at hd
            subst hc; subst hd; exact he1
          · exact hp3
          · intro c d hc hd
            have hne_rev : P2.reverse ≠ [] := by simp [hP2_ne]
            rw [getLast?_append_of_ne_nil _ _ hne_rev, List.getLast?_reverse, hP2_head, Option.some.injEq] at hc
            rw [hP3_head, Option.some.injEq] at hd
            subst hc; subst hd; exact he2
        have hhead' : L'.head? = some u := by
          simp only [L', List.append_assoc]
          rw [head?_append_of_ne_nil _ _ hP1_ne]
          have hdec_head : L.head? = P1.head? := by
            have hh := congrArg List.head? hdecomp
            rw [hh, List.append_assoc, head?_append_of_ne_nil _ _ hP1_ne]
          rw [← hdec_head]; exact hhead
        have hlast' : L'.getLast? = some v := by
          simp only [L']
          rw [getLast?_append_of_ne_nil _ _ hP3_ne]
          have hdec_last : L.getLast? = P3.getLast? := by
            have hl := congrArg List.getLast? hdecomp
            rw [hl, getLast?_append_of_ne_nil _ _ hP3_ne]
          rw [← hdec_last]; exact hlast
        exact ⟨L', hlen', hnd', hp', hhead', hlast'⟩
      -- Helper to prove IsPath G on slices avoiding idx:
      have hslice_ok : ∀ (s len : Nat), s + len ≤ L.length →
          (∀ k, k + 1 < len → s + k ≠ idx) → IsPath G ((L.drop s).take len) := by
        intro s len hle havoid
        rw [isPath_iff_getElem]
        intro k hk
        simp only [List.length_take, List.length_drop] at hk
        have hk' : k + 1 < len := by omega
        simp only [List.getElem_take, List.getElem_drop]
        have h1 : L[s + (k + 1)]'(by omega) = L[s + k + 1]'(by omega) :=
          getElem_congr_idx L _ _ (by omega)
        rw [h1]
        exact hother (s + k) (by omega) (havoid k hk')
      by_cases hlt : j < idx
      · apply h2opt (j + 1) (idx + 1) (by omega) (by omega) (by omega)
        · simpa using hslice_ok 0 (j + 1) (by omega) (fun k hk => by omega)
        · exact hslice_ok (j + 1) (idx + 1 - (j + 1)) (by omega) (fun k hk => by omega)
        · have : L.drop (idx + 1) = (L.drop (idx + 1)).take (L.length - (idx + 1)) := by
            rw [List.take_of_length_le (by simp)]
          rw [this]
          exact hslice_ok (idx + 1) (L.length - (idx + 1)) (by omega) (fun k hk => by omega)
        · simp only [Nat.add_sub_cancel, ha]; rw [G.symm]; exact hjA
        · simp only [hb]; rw [G.symm]; exact hjB
      · have hgt : idx < j := by omega
        apply h2opt (idx + 1) (j + 1) (by omega) (by omega) (by omega)
        · simpa using hslice_ok 0 (idx + 1) (by omega) (fun k hk => by omega)
        · exact hslice_ok (idx + 1) (j + 1 - (idx + 1)) (by omega) (fun k hk => by omega)
        · have : L.drop (j + 1) = (L.drop (j + 1)).take (L.length - (j + 1)) := by
            rw [List.take_of_length_le (by simp)]
          rw [this]
          exact hslice_ok (j + 1) (L.length - (j + 1)) (by omega) (fun k hk => by omega)
        · simp only [Nat.add_sub_cancel, ha]; exact hjA
        · simp only [hb]; exact hjB
  · exact hasHamPath_mono G (addEdge G x y hne) (fun a b hab => by simp [addEdge, hab]) u v

theorem bondy_chvatal_minHpDeg_invariant {p : Nat} (G : SimpleGraph p) (x y : Fin p)
    (hne : x ≠ y) (hnon : G.adj x y = false)
    (hdeg : p + 1 ≤ degG G x + degG G y) (s : Nat) :
    HasMinHpDeg (addEdge G x y hne) s ↔ HasMinHpDeg G s := by
  have hdeg_eq : ∀ u : Fin p, hpDeg (addEdge G x y hne) u = hpDeg G u := fun u => by
    unfold hpDeg
    apply countP_congr; intro v
    by_cases h : u ≠ v ∧ HasHamPath G u v
    · have h' : u ≠ v ∧ HasHamPath (addEdge G x y hne) u v :=
        ⟨h.1, (bondy_chvatal_H_invariant G x y hne hnon hdeg u v).mpr h.2⟩
      rw [propBool_eq_true.mpr h', propBool_eq_true.mpr h]
    · have h' : ¬(u ≠ v ∧ HasHamPath (addEdge G x y hne) u v) := fun ⟨hne', hp'⟩ =>
        h ⟨hne', (bondy_chvatal_H_invariant G x y hne hnon hdeg u v).mp hp'⟩
      rw [propBool_eq_false.mpr h', propBool_eq_false.mpr h]
  simp only [HasMinHpDeg, hdeg_eq]

/-- Strong induction closure reduction: if every `(p+1)`-closed graph on `p` vertices
    with `δ(H(G)) = s` has `edgeCount G ≤ m`, then EVERY graph on `p` vertices with
    `δ(H(G)) = s` has `edgeCount G ≤ m`! -/
def IsClosed {p : Nat} (G : SimpleGraph p) : Prop :=
  ∀ x y : Fin p, x ≠ y → G.adj x y = false → degG G x + degG G y ≤ p

theorem reduce_to_closed {p s m : Nat}
    (hclosed : ∀ G : SimpleGraph p, IsClosed G → HasMinHpDeg G s → edgeCount G ≤ m) :
    ∀ G : SimpleGraph p, HasMinHpDeg G s → edgeCount G ≤ m := by
  -- Strong induction on missing edges `edgeCount (complGraph G)`!
  suffices ∀ (k : Nat) (G : SimpleGraph p), edgeCount (complGraph G) = k →
      HasMinHpDeg G s → edgeCount G ≤ m from
    fun G hG => this (edgeCount (complGraph G)) G rfl hG
  intro k
  induction k with
  | zero =>
    intro G h0 hmin
    apply hclosed G _ hmin
    intro x y hne hnon
    have hpos : 0 < edgeCount (complGraph G) := by
      have h1 := two_mul_edgeCount (complGraph G)
      have hdeg_pos : 0 < degG (complGraph G) x := by
        apply Classical.byContradiction; intro hc
        have hz : degG (complGraph G) x = 0 := by omega
        have := (countP_eq_zero_iff _ _).mp hz y (List.mem_finRange y)
        simp [complGraph, bne_iff_ne.mpr hne, hnon] at this
      have hmem : degG (complGraph G) x ∈ (List.finRange p).map (fun u => degG (complGraph G) u) :=
        List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩
      have hle := le_sum_of_mem hmem
      omega
    omega
  | succ k ih =>
    intro G hk hmin
    by_cases hc : IsClosed G
    · exact hclosed G hc hmin
    · have hex : ∃ x y : Fin p, ∃ (hne : x ≠ y), G.adj x y = false ∧ p + 1 ≤ degG G x + degG G y := by
        apply Classical.byContradiction; intro hall
        apply hc; intro x y hne hnon
        apply Classical.byContradiction; intro hgt
        exact hall ⟨x, y, hne, hnon, by omega⟩
      obtain ⟨x, y, hne, hnon, hdeg⟩ := hex
      let G' := addEdge G x y hne
      have he_eq : edgeCount G' = edgeCount G + 1 := edgeCount_addEdge G x y hne hnon
      have hc1 := edgeCount_add_compl G
      have hc2 := edgeCount_add_compl G'
      have hk' : edgeCount (complGraph G') = k := by omega
      have hmin' : HasMinHpDeg G' s := (bondy_chvatal_minHpDeg_invariant G x y hne hnon hdeg s).mpr hmin
      have hle' := ih G' hk' hmin'
      omega

/-! ## Section 4: The 5-Line Clique-Complement Gap Theorem -/

/-- If `K : Fin p → Bool` is a clique in `G` and `A = !K` has size `a = card A`,
    then EVERY vertex `v` satisfies `hpDeg G v ≤ a ∨ p - a - 1 ≤ hpDeg G v`! -/
theorem clique_complement_gap {p : Nat} (G : SimpleGraph p) (K : Fin p → Bool)
    (hclique : ∀ x y : Fin p, x ≠ y → K x = true → K y = true → G.adj x y = true)
    (v : Fin p) :
    hpDeg G v ≤ card (fun x => !K x) ∨ p - card (fun x => !K x) - 1 ≤ hpDeg G v := by
  by_cases hex : ∃ w : Fin p, v ≠ w ∧ K w = true ∧ HasHamPath G v w
  · right
    obtain ⟨w, hvw, hKw, L, hlen, hnd, hpath, hhead, hlast⟩ := hex
    have hp2 : 2 ≤ p := by
      by_cases h1 : p ≤ 1
      · have : v = w := Fin.ext (by have := v.isLt; have := w.isLt; omega)
        exact absurd this hvw
      · omega
    let q := p - 1
    have hq : q + 1 = p := by omega
    have hLq : L[q]'(by omega) = w := by
      rw [List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
      exact hlast
    have hL0 : L[0]'(by omega) = v := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead
      exact hhead
    have hreach : ∀ j : Fin q, K (L[j.val]'(by omega)) = true →
        v ≠ L[j.val + 1]'(by omega) ∧ HasHamPath G v (L[j.val + 1]'(by omega)) := by
      intro j hKj
      have hj_lt : j.val < q := j.isLt
      have hne_v : v ≠ L[j.val + 1]'(by omega) := by
        intro heq
        have h0 := nodup_getElem_inj hnd (by omega) (by omega) (hL0.trans heq)
        omega
      refine ⟨hne_v, ?_⟩
      by_cases hjlast : j.val + 1 = q
      · have hw_eq : L[j.val + 1]'(by omega) = w :=
          (getElem_congr_idx L _ _ hjlast).trans hLq
        rw [hw_eq]; exact ⟨L, hlen, hnd, hpath, hhead, hlast⟩
      · let P1 := L.take (j.val + 1)
        let P2 := L.drop (j.val + 1)
        let L' := P1 ++ P2.reverse
        have hdecomp : L = P1 ++ P2 := (List.take_append_drop (j.val + 1) L).symm
        have hP1_ne : P1 ≠ [] := by intro h; have := congrArg List.length h; simp [P1, hlen] at this; omega
        have hP2_ne : P2 ≠ [] := by intro h; have := congrArg List.length h; simp [P2, hlen] at this; omega
        have hlen' : L'.length = p := by
          have h0 := congrArg List.length hdecomp
          simp only [L', List.length_append, List.length_reverse] at h0 ⊢; omega
        have hnd' : L'.Nodup := by
          have hnd0 : (P1 ++ P2).Nodup := hdecomp ▸ hnd
          rw [List.nodup_append] at hnd0 ⊢
          exact ⟨hnd0.1, nodup_reverse_of hnd0.2.1,
            fun a ha b hb => hnd0.2.2 a ha b (List.mem_reverse.mp hb)⟩
        have hP1_last : P1.getLast? = some (L[j.val]'(by omega)) := by
          rw [List.getLast?_eq_getElem?]
          have hl1 : P1.length = j.val + 1 := by simp [P1, hlen]; omega
          rw [hl1, List.getElem?_eq_getElem (by rw [hl1]; omega)]; simp [P1]
        have hP2_last : P2.getLast? = some w := by
          have hl := congrArg List.getLast? hdecomp
          rw [hlast, getLast?_append_of_ne_nil _ _ hP2_ne] at hl
          exact hl.symm
        have hP2_head : P2.head? = some (L[j.val + 1]'(by omega)) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [P2, hlen]; omega)]; simp [P2]
        have hne_jw : L[j.val]'(by omega) ≠ w := by
          intro heq
          have h0 := nodup_getElem_inj hnd (by omega) (by omega) (heq.trans hLq.symm)
          omega
        have hp' : IsPath G L' := by
          apply isPath_append G P1 P2.reverse (isPath_take G L _ hpath) (isPath_reverse G P2 (isPath_drop G L _ hpath))
          intro a b ha hb
          rw [hP1_last, Option.some.injEq] at ha
          rw [List.head?_reverse, hP2_last, Option.some.injEq] at hb
          subst ha; subst hb
          exact hclique _ _ hne_jw hKj hKw
        have hhead' : L'.head? = some v := by
          rw [head?_append_of_ne_nil _ _ hP1_ne]
          have hh := congrArg List.head? hdecomp
          rw [hhead, head?_append_of_ne_nil _ _ hP1_ne] at hh
          exact hh.symm
        have hlast' : L'.getLast? = some (L[j.val + 1]'(by omega)) := by
          rw [getLast?_append_of_ne_nil _ _ (by simp [hP2_ne]), List.getLast?_reverse, hP2_head]
        exact ⟨L', hlen', hnd', hp', hhead', hlast'⟩
    have hK_count : (List.finRange q).countP (fun j : Fin q => K (L[j.val]'(by omega))) = card K - 1 := by
      unfold card
      rw [countP_finRange_eq_of_nodup_len L hlen hnd K]
      have hLsplit : L = L.take q ++ [w] := by
        have h1 := (List.take_append_drop q L).symm
        have h2 : L.drop q = [w] := by
          apply List.ext_getElem
          · simp [hlen]; omega
          · intro i hi1 hi2; simp at hi2; subst hi2; simpa using hLq
        exact h1.trans (congrArg (L.take q ++ ·) h2)
      have htake_eq : (L.take q).countP K = (List.finRange q).countP (fun j : Fin q => K (L[j.val]'(by omega))) := by
        have hmap : L.take q = (List.finRange q).map (fun j : Fin q => L[j.val]'(by omega)) := by
          apply List.ext_getElem
          · simp [hlen]; omega
          · intro i hi1 hi2; simp
        rw [hmap, List.countP_map]; rfl
      have hcnt := congrArg (List.countP K) hLsplit
      rw [hcnt, List.countP_append, htake_eq, List.countP_cons, List.countP_nil, hKw]; simp
    have hle1 : (List.finRange q).countP (fun j : Fin q => K (L[j.val]'(by omega))) ≤
        (List.finRange q).countP (fun j : Fin q => propBool (v ≠ L[j.val + 1]'(by omega) ∧ HasHamPath G v (L[j.val + 1]'(by omega)))) :=
      countP_mono_list _ _ _ (fun j _ hj => propBool_eq_true.mpr (hreach j hj))
    have hdrop_eq : (List.finRange q).countP (fun j : Fin q => propBool (v ≠ L[j.val + 1]'(by omega) ∧ HasHamPath G v (L[j.val + 1]'(by omega)))) =
        (L.drop 1).countP (fun x => propBool (v ≠ x ∧ HasHamPath G v x)) := by
      have hmap : L.drop 1 = (List.finRange q).map (fun j : Fin q => L[j.val + 1]'(by omega)) := by
        apply List.ext_getElem
        · simp [hlen]; omega
        · intro i hi1 hi2; simp
      rw [hmap, List.countP_map]; rfl
    have hle2 : (L.drop 1).countP (fun x => propBool (v ≠ x ∧ HasHamPath G v x)) ≤ hpDeg G v := by
      unfold hpDeg
      rw [countP_finRange_eq_of_nodup_len L hlen hnd]
      have hLsplit : L = [L[0]'(by omega)] ++ L.drop 1 := by
        cases L with | nil => simp at hlen; omega | cons c t => rfl
      have hcnt := congrArg (List.countP (fun x => propBool (v ≠ x ∧ HasHamPath G v x))) hLsplit
      rw [hcnt, List.countP_append]; omega
    have htot : card K + card (fun x => !K x) = p := by
      unfold card; rw [countP_add_compl_list, List.length_finRange]
    omega
  · left
    unfold hpDeg card
    apply countP_mono_list
    intro w _ hw
    have hw' := propBool_eq_true.mp hw
    cases hKw : K w
    · rfl
    · exact absurd ⟨w, hw'.1, hKw, hw'.2⟩ hex

/-! ## Section 5: Path-Cover Join Hamiltonian-Connectedness & Cut-Component Obstructions -/

/-- Interleave a list of non-empty paths `pieces` with universal separator vertices `bs`.
    Any surplus vertices of `bs` are placed right before the final piece so the last vertex
    of `weavePrefix pieces bs` is ALWAYS the last vertex of the last piece! -/
def weavePrefix {p : Nat} : List (List (Fin p)) → List (Fin p) → List (Fin p)
  | [], bs => bs
  | [P], bs => bs ++ P
  | P :: Q :: rest, [] => P ++ weavePrefix (Q :: rest) []
  | P :: Q :: rest, b :: bs => P ++ [b] ++ weavePrefix (Q :: rest) bs

theorem filter_length_eq_countP {α : Type} (l : List α) (f : α → Bool) :
    (l.filter f).length = l.countP f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons, List.countP_cons]; cases f a <;> simp [ih]

theorem nodup_of_cover_len {α : Type} [DecidableEq α] (M N : List α)
    (hN : N.Nodup) (hcov : ∀ z ∈ N, z ∈ M) (hle : M.length ≤ N.length) : M.Nodup := by
  induction M generalizing N with
  | nil => exact List.nodup_nil
  | cons a r ih =>
    rw [List.nodup_cons]
    by_cases haN : a ∈ N
    · have hcov' : ∀ z ∈ N.erase a, z ∈ r := fun z hz => by
        have ⟨hne, hzN⟩ := hN.mem_erase_iff.mp hz
        rcases List.mem_cons.mp (hcov z hzN) with rfl | hr
        · exact absurd rfl hne
        · exact hr
      have hr_nd := ih (N.erase a) (hN.erase a) hcov'
        (by rw [List.length_erase_of_mem haN]; simp at hle; omega)
      refine ⟨fun har => ?_, hr_nd⟩
      have hle_cnt := countP_le_of_nodup_subset N r (fun _ => true) hN hr_nd
        (fun z hz => by rcases List.mem_cons.mp (hcov z hz) with rfl | hr; exact har; exact hr)
      simp only [List.countP_true, List.length_cons] at hle_cnt hle; omega
    · exfalso
      have hsubN : ∀ z ∈ N, z ∈ r := fun z hz => by
        rcases List.mem_cons.mp (hcov z hz) with rfl | hr
        · exact absurd hz haN
        · exact hr
      have hlen_le : N.length ≤ r.length := by
        clear ih hcov hle haN a
        induction N generalizing r with
        | nil => exact Nat.zero_le _
        | cons c s ihN =>
          rw [List.nodup_cons] at hN
          have hc : c ∈ r := hsubN c (List.mem_cons_self ..)
          have hsub' : ∀ z ∈ s, z ∈ r.erase c := fun z hz => by
            have hne : z ≠ c := fun h => hN.1 (h ▸ hz)
            have hz_r := hsubN z (List.mem_cons_of_mem c hz)
            clear ihN hsubN hN s hz hc
            induction r with
            | nil => cases hz_r
            | cons d r' ihr =>
              by_cases hdc : d = c
              · subst hdc
                rcases List.mem_cons.mp hz_r with rfl | hr'
                · exact absurd rfl hne
                · simpa [List.erase_cons_head] using hr'
              · simp only [List.erase_cons, beq_false_of_ne hdc, Bool.false_eq_true, ↓reduceIte]
                rcases List.mem_cons.mp hz_r with rfl | hr'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem d (ihr hr')
          have := ihN (r.erase c) hN.2 hsub'
          rw [List.length_erase_of_mem hc] at this
          have : 0 < r.length := by cases r with | nil => cases hc | cons _ _ => simp
          simp; omega
      simp at hle; omega

theorem weavePrefix_length {p : Nat} (pieces : List (List (Fin p))) (bs : List (Fin p)) :
    (weavePrefix pieces bs).length = pieces.flatten.length + bs.length := by
  induction pieces generalizing bs with
  | nil => simp [weavePrefix]
  | cons P t ih =>
    cases t with
    | nil => simp [weavePrefix]; omega
    | cons Q rest =>
      cases bs with
      | nil =>
        have hih := ih []
        simp only [weavePrefix, List.length_append, List.flatten_cons, List.length_nil, Nat.add_zero] at hih ⊢
        omega
      | cons b bs' =>
        have hih := ih bs'
        simp only [weavePrefix, List.length_append, List.length_cons, List.length_nil, List.flatten_cons] at hih ⊢
        omega

theorem weavePrefix_mem {p : Nat} (pieces : List (List (Fin p))) (bs : List (Fin p)) (x : Fin p) :
    x ∈ weavePrefix pieces bs ↔ x ∈ pieces.flatten ∨ x ∈ bs := by
  induction pieces generalizing bs with
  | nil => simp [weavePrefix]
  | cons P t ih =>
    cases t with
    | nil => simp [weavePrefix, or_comm]
    | cons Q rest =>
      cases bs with
      | nil =>
        simp only [weavePrefix, List.mem_append, List.flatten_cons, List.not_mem_nil, or_false]
        rw [ih []]; simp
      | cons b bs' =>
        simp only [weavePrefix, List.mem_append, List.mem_singleton]
        rw [ih bs']
        simp only [List.flatten_cons, List.mem_append, List.mem_cons]
        constructor
        · rintro ((hP | rfl) | ((hQ | hR) | hbs))
          · exact Or.inl (Or.inl hP)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl hQ))
          · exact Or.inl (Or.inr (Or.inr hR))
          · exact Or.inr (Or.inr hbs)
        · rintro ((hP | (hQ | hR)) | (rfl | hbs))
          · exact Or.inl (Or.inl hP)
          · exact Or.inr (Or.inl (Or.inl hQ))
          · exact Or.inr (Or.inl (Or.inr hR))
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr hbs)

theorem weavePrefix_nodup {p : Nat} (pieces : List (List (Fin p))) (bs : List (Fin p))
    (hnd : (pieces.flatten ++ bs).Nodup) : (weavePrefix pieces bs).Nodup := by
  induction pieces generalizing bs with
  | nil => simpa [weavePrefix] using hnd
  | cons P t ih =>
    cases t with
    | nil =>
      simp only [weavePrefix]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hnd
      rw [List.nodup_append] at hnd ⊢
      exact ⟨hnd.2.1, hnd.1, fun a ha b hb => Ne.symm (hnd.2.2 b hb a ha)⟩
    | cons Q rest =>
      cases bs with
      | nil =>
        simp only [weavePrefix]
        simp only [List.flatten_cons, List.append_nil] at hnd
        rw [List.nodup_append] at hnd ⊢
        refine ⟨hnd.1, ih [] (by simpa using hnd.2.1), fun a ha b hb => ?_⟩
        rw [weavePrefix_mem] at hb
        rcases hb with hb | hb
        · exact hnd.2.2 a ha b hb
        · cases hb
      | cons b bs' =>
        simp only [weavePrefix]
        simp only [List.flatten_cons] at hnd
        rw [List.append_assoc, List.nodup_append] at hnd
        rcases hnd with ⟨hndP, hndRest, hdisjP⟩
        rw [List.nodup_append] at hndRest
        rcases hndRest with ⟨hndQR, hndB, hdisjQR_B⟩
        rw [List.nodup_cons] at hndB
        have hndSub : ((Q :: rest).flatten ++ bs').Nodup := by
          rw [List.nodup_append]
          exact ⟨hndQR, hndB.2, fun x hx y hy => hdisjQR_B x hx y (List.mem_cons_of_mem b hy)⟩
        have hndW := ih bs' hndSub
        rw [List.nodup_append]
        refine ⟨?_, hndW, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hndP, by simp, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; rw [hy]
          exact hdisjP x hx b (List.mem_append_right _ (List.mem_cons_self ..))
        · intro x hx y hy
          rw [weavePrefix_mem] at hy
          rcases List.mem_append.mp hx with hP | hb_eq
          · rcases hy with hQR | hbs'
            · exact hdisjP x hP y (List.mem_append_left _ hQR)
            · exact hdisjP x hP y (List.mem_append_right _ (List.mem_cons_of_mem b hbs'))
          · simp only [List.mem_singleton] at hb_eq; rw [hb_eq]
            rcases hy with hQR | hbs'
            · exact Ne.symm (hdisjQR_B y hQR b (List.mem_cons_self ..))
            · intro heq; rw [← heq] at hbs'; exact hndB.1 hbs'

theorem isPath_of_universal {p : Nat} (G : SimpleGraph p) (bs : List (Fin p))
    (hnd : bs.Nodup) (huniv : ∀ b ∈ bs, ∀ v : Fin p, b ≠ v → G.adj b v = true) :
    IsPath G bs := by
  induction bs with
  | nil => trivial
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases t with
    | nil => trivial
    | cons b r =>
      refine ⟨huniv a (List.mem_cons_self ..) b (fun h => hnd.1 (h ▸ List.mem_cons_self ..)),
        ih hnd.2 (fun x hx => huniv x (List.mem_cons_of_mem a hx))⟩

theorem weavePrefix_isPath {p : Nat} (G : SimpleGraph p) (pieces : List (List (Fin p)))
    (bs : List (Fin p))
    (hpieces : ∀ P ∈ pieces, P ≠ [] ∧ IsPath G P)
    (huniv : ∀ b ∈ bs, ∀ v : Fin p, b ≠ v → G.adj b v = true)
    (hlen : pieces.length ≤ bs.length + 1)
    (hnd : (pieces.flatten ++ bs).Nodup) :
    IsPath G (weavePrefix pieces bs) := by
  induction pieces generalizing bs with
  | nil =>
    simp only [weavePrefix]
    exact isPath_of_universal G bs (by simpa using hnd) huniv
  | cons P t ih =>
    cases t with
    | nil =>
      simp only [weavePrefix]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hnd
      rw [List.nodup_append] at hnd
      have hP := hpieces P (List.mem_cons_self ..)
      apply isPath_append G bs P (isPath_of_universal G bs hnd.2.1 huniv) hP.2
      intro a b ha hb
      have ha_mem : a ∈ bs := List.mem_of_getLast? ha
      have hb_mem : b ∈ P := List.mem_of_head? hb
      exact huniv a ha_mem b (Ne.symm (hnd.2.2 b hb_mem a ha_mem))
    | cons Q rest =>
      cases bs with
      | nil => simp at hlen
      | cons b bs' =>
        simp only [weavePrefix]
        simp only [List.flatten_cons] at hnd
        rw [List.append_assoc, List.nodup_append] at hnd
        rcases hnd with ⟨hndP, hndRest, hdisjP⟩
        rw [List.nodup_append] at hndRest
        rcases hndRest with ⟨hndQR, hndB, hdisjQR_B⟩
        rw [List.nodup_cons] at hndB
        have hndSub : ((Q :: rest).flatten ++ bs').Nodup := by
          rw [List.nodup_append]
          exact ⟨hndQR, hndB.2, fun x hx y hy => hdisjQR_B x hx y (List.mem_cons_of_mem b hy)⟩
        have hsubP := ih bs' (fun X hX => hpieces X (List.mem_cons_of_mem P hX))
          (fun x hx => huniv x (List.mem_cons_of_mem b hx)) (by simp at hlen ⊢; omega) hndSub
        have hP := hpieces P (List.mem_cons_self ..)
        apply isPath_append G (P ++ [b]) (weavePrefix (Q :: rest) bs')
        · apply isPath_append G P [b] hP.2 trivial
          intro x y hx hy
          simp only [List.head?_cons, Option.some.injEq] at hy; subst hy
          have hx_mem : x ∈ P := List.mem_of_getLast? hx
          rw [G.symm]
          exact huniv b (List.mem_cons_self ..) x (Ne.symm (hdisjP x hx_mem b (List.mem_append_right _ (List.mem_cons_self ..))))
        · exact hsubP
        · intro x y hx hy
          rw [getLast?_append_of_ne_nil _ _ (by simp)] at hx
          simp only [List.getLast?_singleton, Option.some.injEq] at hx; subst hx
          have hy_mem : y ∈ weavePrefix (Q :: rest) bs' := List.mem_of_head? hy
          rw [weavePrefix_mem] at hy_mem
          apply huniv b (List.mem_cons_self ..) y
          rcases hy_mem with hQR | hbs'
          · exact Ne.symm (hdisjQR_B y hQR b (List.mem_cons_self ..))
          · intro heq; subst heq; exact hndB.1 hbs'

theorem weavePrefix_head {p : Nat} (P Q : List (Fin p)) (rest : List (List (Fin p)))
    (b : Fin p) (bs : List (Fin p)) (hP : P ≠ []) :
    (weavePrefix (P :: Q :: rest) (b :: bs)).head? = P.head? := by
  simp only [weavePrefix, List.append_assoc]
  exact head?_append_of_ne_nil P _ hP

theorem weavePrefix_last {p : Nat} (pieces : List (List (Fin p))) (lastP : List (Fin p))
    (bs : List (Fin p)) (hlast : lastP ≠ []) (hlen : (pieces ++ [lastP]).length ≤ bs.length + 1) :
    (weavePrefix (pieces ++ [lastP]) bs).getLast? = lastP.getLast? := by
  induction pieces generalizing bs with
  | nil =>
    simp only [List.nil_append, weavePrefix]
    exact getLast?_append_of_ne_nil bs lastP hlast
  | cons P t ih =>
    cases hteq : t ++ [lastP] with
    | nil =>
      have := congrArg List.length hteq; simp at this
    | cons Q rest =>
      cases bs with
      | nil =>
        simp only [List.cons_append, hteq, List.length_cons, List.length_nil] at hlen
        omega
      | cons b bs' =>
        simp only [List.cons_append, hteq, weavePrefix]
        have hlen' : (t ++ [lastP]).length ≤ bs'.length + 1 := by
          simp only [List.cons_append, List.length_cons] at hlen; omega
        have hne_sub : weavePrefix (Q :: rest) bs' ≠ [] := by
          intro h0
          have hl := weavePrefix_length (Q :: rest) bs'
          rw [h0] at hl
          have hlast_len : 0 < lastP.length := by cases lastP with | nil => exact absurd rfl hlast | cons _ _ => simp
          have hge : lastP.length ≤ (Q :: rest).flatten.length := by
            rw [← hteq, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
            omega
          simp only [List.length_nil] at hl; omega
        rw [getLast?_append_of_ne_nil _ _ hne_sub, ← hteq]
        exact ih bs' hlen'

theorem mem_split_list {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    ∃ l1 l2 : List α, l = l1 ++ [x] ++ l2 := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨[], t, rfl⟩
    · obtain ⟨l1, l2, rfl⟩ := ih ht
      exact ⟨a :: l1, l2, rfl⟩

theorem mem_flatten_split {α : Type} {x : α} {ll : List (List α)} (h : x ∈ ll.flatten) :
    ∃ (p1 p2 : List (List α)) (P : List α), ll = p1 ++ [P] ++ p2 ∧ x ∈ P := by
  induction ll with
  | nil => simp at h
  | cons P t ih =>
    simp only [List.flatten_cons, List.mem_append] at h
    rcases h with hP | ht
    · exact ⟨[], t, P, rfl, hP⟩
    · obtain ⟨p1, p2, Q, rfl, hQ⟩ := ih ht
      exact ⟨P :: p1, p2, Q, rfl, hQ⟩

theorem isPath_of_append_left {p : Nat} (G : SimpleGraph p) (l1 l2 : List (Fin p))
    (h : IsPath G (l1 ++ l2)) : IsPath G l1 := by
  have := isPath_take G (l1 ++ l2) l1.length h
  rwa [List.take_left] at this

theorem isPath_of_append_right {p : Nat} (G : SimpleGraph p) (l1 l2 : List (Fin p))
    (h : IsPath G (l1 ++ l2)) : IsPath G l2 := by
  have := isPath_drop G (l1 ++ l2) l1.length h
  rwa [List.drop_left] at this

theorem nodup_perm_of_mem_len {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) (hle : l2.length ≤ l1.length) :
    l1.length = l2.length := by
  have h1 : l1.countP (fun _ => true) ≤ l2.countP (fun _ => true) :=
    countP_le_of_nodup_subset l1 l2 (fun _ => true) hnd1 hnd2 hsub
  simp only [List.countP_true] at h1
  omega

/-- General Path-Cover Join Hamiltonian-Connectedness Theorem:
    If `B` is a set of universal vertices of size `b`, and `paths` is a vertex-disjoint
    path cover of `V \ B` with `paths.length + 1 ≤ b`, then `G` is Hamiltonian-connected! -/
theorem path_cover_join_ham_connected {p : Nat} (G : SimpleGraph p)
    (B : Fin p → Bool)
    (huniv : ∀ b : Fin p, B b = true → ∀ v : Fin p, b ≠ v → G.adj b v = true)
    (paths : List (List (Fin p)))
    (hpaths_ok : ∀ P ∈ paths, P ≠ [] ∧ IsPath G P)
    (hpaths_nd : paths.flatten.Nodup)
    (hpaths_cover : ∀ v : Fin p, v ∈ paths.flatten ↔ B v = false)
    (hsize : paths.length + 1 ≤ card B) :
    ∀ u v : Fin p, u ≠ v → HasHamPath G u v := by
  let bs := (List.finRange p).filter B
  have hbs_nd : bs.Nodup := (List.nodup_finRange p).filter B
  have hbs_mem : ∀ v : Fin p, v ∈ bs ↔ B v = true := fun v => by simp [bs, List.mem_finRange]
  have hbs_len : bs.length = card B := by
    unfold bs card
    clear huniv hpaths_ok hpaths_nd hpaths_cover hsize
    induction (List.finRange p) with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, List.countP_cons]
      cases B a <;> simp [ih]
  have hflat_len : paths.flatten.length + bs.length = p := by
    have hdisj_pb : ∀ x ∈ paths.flatten, ∀ y ∈ bs, x ≠ y := by
      intro x hx y hy heq; subst heq
      have h1 := (hpaths_cover x).mp hx
      have h2 := (hbs_mem x).mp hy
      rw [h1] at h2; exact absurd h2 (by decide)
    have hnd_all : (paths.flatten ++ bs).Nodup :=
      List.nodup_append.mpr ⟨hpaths_nd, hbs_nd, hdisj_pb⟩
    have hmem_all : ∀ x : Fin p, x ∈ paths.flatten ++ bs := fun x => by
      cases hBx : B x
      · exact List.mem_append_left _ ((hpaths_cover x).mpr hBx)
      · exact List.mem_append_right _ ((hbs_mem x).mpr hBx)
    have hlen_all : (paths.flatten ++ bs).length = p := by
      have h1 := countP_eq_of_nodup_equiv (paths.flatten ++ bs) (List.finRange p) (fun _ => true)
        hnd_all (List.nodup_finRange p) (fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem_all x⟩)
      simp only [List.countP_true, List.length_finRange] at h1
      exact h1
    simpa [List.length_append] using hlen_all
  -- Helper: given a rearrangement `pieces` of `paths.flatten` and a subset `bs'` of `bs`:
  -- Wait: prove each of the 4 cases directly using `weavePrefix`!
  -- First prove Case (B u = true, B v = false) as a reusable helper!
  have h_TF : ∀ u v : Fin p, B u = true → B v = false → HasHamPath G u v := by
    intro u v hBu hBv
    obtain ⟨p1, p2, P, hp_eq, hvP⟩ := mem_flatten_split ((hpaths_cover v).mpr hBv)
    obtain ⟨L1, R1, hP_eq⟩ := mem_split_list hvP
    have hP_ok : P ≠ [] ∧ IsPath G P := hpaths_ok P (by rw [hp_eq]; simp)
    let P_end := L1 ++ [v]
    have hPend_ne : P_end ≠ [] := by intro h; have := congrArg List.length h; simp [P_end] at this
    have hPend_path : IsPath G P_end := by
      have : P = P_end ++ R1 := by simpa [P_end, List.append_assoc] using hP_eq
      exact isPath_of_append_left G P_end R1 (this ▸ hP_ok.2)
    have hPend_last : P_end.getLast? = some v := by
      simp only [P_end, getLast?_append_of_ne_nil L1 [v] (by simp), List.getLast?_singleton]
    let mid : List (List (Fin p)) := p1 ++ p2 ++ (if R1.isEmpty then [] else [R1])
    let pieces := mid ++ [P_end]
    let bs_rem := bs.erase u
    have hu_bs : u ∈ bs := (hbs_mem u).mpr hBu
    have hbs_rem_len : bs_rem.length = card B - 1 := by
      rw [List.length_erase_of_mem hu_bs, hbs_len]
    have hpieces_len : pieces.length ≤ bs_rem.length + 1 := by
      have hp_len : paths.length = p1.length + p2.length + 1 := by
        have := congrArg List.length hp_eq; simp at this; omega
      have hmid_len : mid.length ≤ p1.length + p2.length + 1 := by
        simp only [mid, List.length_append]
        cases R1.isEmpty <;> simp <;> omega
      simp only [pieces, List.length_append, List.length_singleton]; omega
    have hpieces_ok : ∀ Q ∈ pieces, Q ≠ [] ∧ IsPath G Q := by
      intro Q hQ
      simp only [pieces, mid, List.mem_append, List.mem_singleton] at hQ
      rcases hQ with ((h1 | h2) | hR) | rfl
      · exact hpaths_ok Q (by rw [hp_eq]; simp [h1])
      · exact hpaths_ok Q (by rw [hp_eq]; simp [h2])
      · cases hRe : R1.isEmpty
        · simp only [hRe, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hR; rw [hR]
          refine ⟨by intro h0; rw [h0] at hRe; simp at hRe, ?_⟩
          have : P = P_end ++ R1 := by simpa [P_end, List.append_assoc] using hP_eq
          exact isPath_of_append_right G P_end R1 (this ▸ hP_ok.2)
        · simp [hRe] at hR
      · exact ⟨hPend_ne, hPend_path⟩
    have hpieces_mem : ∀ x : Fin p, x ∈ pieces.flatten ↔ x ∈ paths.flatten := by
      intro x
      have hpf : paths.flatten = p1.flatten ++ P ++ p2.flatten := by
        rw [hp_eq]; simp [List.flatten_append, List.append_assoc]
      have hqf : pieces.flatten = p1.flatten ++ p2.flatten ++ (if R1.isEmpty then [] else R1) ++ P_end := by
        simp only [pieces, mid, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        cases R1.isEmpty <;> simp [List.append_assoc]
      rw [hpf, hqf, hP_eq]
      cases hRe : R1.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, P_end, List.mem_append, List.mem_singleton]
        constructor
        · rintro (((h1 | h2) | hR) | (hL | rfl))
          · exact Or.inl (Or.inl h1)
          · exact Or.inr h2
          · exact Or.inl (Or.inr (Or.inr hR))
          · exact Or.inl (Or.inr (Or.inl (Or.inl hL)))
          · exact Or.inl (Or.inr (Or.inl (Or.inr rfl)))
        · rintro ((h1 | ((hL | rfl) | hR)) | h2)
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inl hL)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr hR)
          · exact Or.inl (Or.inl (Or.inr h2))
      · have hRnil : R1 = [] := List.isEmpty_iff.mp hRe
        rw [hRnil]
        simp only [↓reduceIte, P_end, List.append_nil, List.mem_append, List.mem_singleton]
        constructor
        · rintro ((h1 | h2) | (hL | rfl))
          · exact Or.inl (Or.inl h1)
          · exact Or.inr h2
          · exact Or.inl (Or.inr (Or.inl hL))
          · exact Or.inl (Or.inr (Or.inr rfl))
        · rintro ((h1 | (hL | rfl)) | h2)
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl hL)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr h2)
    have hpieces_flat_len : pieces.flatten.length = paths.flatten.length := by
      have hpf : paths.flatten = p1.flatten ++ P ++ p2.flatten := by
        rw [hp_eq]; simp [List.flatten_append, List.append_assoc]
      have hqf : pieces.flatten = p1.flatten ++ p2.flatten ++ (if R1.isEmpty then [] else R1) ++ P_end := by
        simp only [pieces, mid, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        cases R1.isEmpty <;> simp [List.append_assoc]
      rw [hpf, hqf, hP_eq]
      cases hRe : R1.isEmpty
      · simp [P_end, List.length_append]; omega
      · have hRnil : R1 = [] := List.isEmpty_iff.mp hRe
        subst hRnil; simp [P_end, List.length_append]; omega
    have hpieces_nd : pieces.flatten.Nodup := by
      -- Every element of p1.flatten, p2.flatten, R1, P_end appears once in paths.flatten!
      have hpf : paths.flatten = p1.flatten ++ (P_end ++ R1) ++ p2.flatten := by
        rw [hp_eq, hP_eq]; simp [P_end, List.flatten_append, List.append_assoc]
      have hnd0 : (p1.flatten ++ (P_end ++ R1) ++ p2.flatten).Nodup := hpf ▸ hpaths_nd
      rw [List.nodup_append] at hnd0
      rcases hnd0 with ⟨hnd1, hndp2, hd12⟩
      rw [List.nodup_append] at hnd1
      rcases hnd1 with ⟨hndp1, hndPR, hdp1_PR⟩
      rw [List.nodup_append] at hndPR
      rcases hndPR with ⟨hndPe, hndR1, hdPe_R1⟩
      have hqf : pieces.flatten = p1.flatten ++ p2.flatten ++ (if R1.isEmpty then [] else R1) ++ P_end := by
        simp only [pieces, mid, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        cases R1.isEmpty <;> simp [List.append_assoc]
      rw [hqf]
      have hndR_if : (if R1.isEmpty then ([] : List (Fin p)) else R1).Nodup := by
        cases R1.isEmpty <;> simp [hndR1]
      have hmemR_if : ∀ x, x ∈ (if R1.isEmpty then ([] : List (Fin p)) else R1) → x ∈ R1 := by
        intro x hx; cases hRe : R1.isEmpty <;> simp_all
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨hndp1, hndp2, fun x hx y hy => hd12 x (List.mem_append_left _ hx) y hy⟩, hndR_if, ?_⟩, hndPe, ?_⟩
      · intro x hx y hy
        have hyR := hmemR_if y hy
        rcases List.mem_append.mp hx with hp1 | hp2
        · exact hdp1_PR x hp1 y (List.mem_append_right _ hyR)
        · exact Ne.symm (hd12 y (List.mem_append_right _ (List.mem_append_right _ hyR)) x hp2)
      · intro x hx y hy
        rcases List.mem_append.mp hx with h12 | hR
        · rcases List.mem_append.mp h12 with hp1 | hp2
          · exact hdp1_PR x hp1 y (List.mem_append_left _ hy)
          · exact Ne.symm (hd12 y (List.mem_append_right _ (List.mem_append_left _ hy)) x hp2)
        · exact Ne.symm (hdPe_R1 y hy x (hmemR_if x hR))
    have hnd_pb : (pieces.flatten ++ bs_rem).Nodup := by
      rw [List.nodup_append]
      refine ⟨hpieces_nd, hbs_nd.erase u, fun x hx y hy heq => ?_⟩
      subst heq
      have h1 := (hpaths_cover x).mp ((hpieces_mem x).mp hx)
      have h2 := (hbs_mem x).mp (hbs_nd.mem_erase_iff.mp hy).2
      rw [h1] at h2; exact absurd h2 (by decide)
    let W := weavePrefix pieces bs_rem
    let L := u :: W
    have hW_ne : W ≠ [] := by
      intro h0
      have hl : W.length = pieces.flatten.length + bs_rem.length := weavePrefix_length pieces bs_rem
      rw [h0] at hl
      have hpe : 0 < P_end.length := by cases hPe : P_end with | nil => exact absurd hPe hPend_ne | cons _ _ => simp
      have hge : P_end.length ≤ pieces.flatten.length := by
        simp only [pieces, List.flatten_append, List.flatten_cons, List.flatten_nil, List.length_append]; omega
      simp only [List.length_nil] at hl; omega
    have hL_len : L.length = p := by
      simp only [L, List.length_cons, W, weavePrefix_length, hpieces_flat_len, hbs_rem_len]
      have : 1 ≤ card B := by omega
      omega
    have hL_nd : L.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, weavePrefix_nodup pieces bs_rem hnd_pb⟩
      intro huW
      rw [weavePrefix_mem] at huW
      rcases huW with huP | huB
      · have := (hpaths_cover u).mp ((hpieces_mem u).mp huP)
        rw [hBu] at this; exact absurd this (by decide)
      · exact (hbs_nd.mem_erase_iff.mp huB).1 rfl
    have hL_path : IsPath G L := by
      have hW_path := weavePrefix_isPath G pieces bs_rem hpieces_ok
        (fun b hb => huniv b ((hbs_mem b).mp (hbs_nd.mem_erase_iff.mp hb).2)) hpieces_len hnd_pb
      have : L = [u] ++ W := rfl
      rw [this]
      apply isPath_append G [u] W trivial hW_path
      intro a b ha hb
      simp only [List.getLast?_singleton, Option.some.injEq] at ha; subst ha
      have hbW : b ∈ W := List.mem_of_head? hb
      apply huniv u hBu b
      intro heq; subst heq
      rw [List.nodup_cons] at hL_nd
      exact hL_nd.1 hbW
    have hL_last : L.getLast? = some v := by
      have : L = [u] ++ W := rfl
      rw [this, getLast?_append_of_ne_nil _ _ hW_ne]
      exact (weavePrefix_last mid P_end bs_rem hPend_ne hpieces_len).trans hPend_last
    exact ⟨L, hL_len, hL_nd, hL_path, rfl, hL_last⟩
  -- Now handle all 4 cases of (B u, B v)!
  intro u v huv
  cases hBu : B u <;> cases hBv : B v
  · -- Case (false, false): u and v both in paths.flatten!
    -- Helper when u and v are in distinct paths with Pu before Pv:
    have h_diff : ∀ (x y : Fin p) (p1 p2 p3 : List (List (Fin p))) (Px Py : List (Fin p)),
        paths = p1 ++ [Px] ++ p2 ++ [Py] ++ p3 → x ∈ Px → y ∈ Py → HasHamPath G x y := by
      intro x y p1 p2 p3 Px Py hp_eq hxPx hyPy
      obtain ⟨Lx, Rx, hPx_eq⟩ := mem_split_list hxPx
      obtain ⟨Ly, Ry, hPy_eq⟩ := mem_split_list hyPy
      have hPx_ok := hpaths_ok Px (by rw [hp_eq]; simp)
      have hPy_ok := hpaths_ok Py (by rw [hp_eq]; simp)
      let P_start := (Lx ++ [x]).reverse
      let P_end := Ly ++ [y]
      have hPs_ne : P_start ≠ [] := by intro h; have := congrArg List.length h; simp [P_start] at this
      have hPe_ne : P_end ≠ [] := by intro h; have := congrArg List.length h; simp [P_end] at this
      have hPs_path : IsPath G P_start := by
        apply isPath_reverse
        have : Px = (Lx ++ [x]) ++ Rx := by simpa [List.append_assoc] using hPx_eq
        exact isPath_of_append_left G (Lx ++ [x]) Rx (this ▸ hPx_ok.2)
      have hPe_path : IsPath G P_end := by
        have : Py = P_end ++ Ry := by simpa [P_end, List.append_assoc] using hPy_eq
        exact isPath_of_append_left G P_end Ry (this ▸ hPy_ok.2)
      have hPs_head : P_start.head? = some x := by
        simp only [P_start, List.head?_reverse, getLast?_append_of_ne_nil Lx [x] (by simp), List.getLast?_singleton]
      have hPe_last : P_end.getLast? = some y := by
        simp only [P_end, getLast?_append_of_ne_nil Ly [y] (by simp), List.getLast?_singleton]
      let mid : List (List (Fin p)) :=
        p1 ++ p2 ++ p3 ++ (if Rx.isEmpty then [] else [Rx]) ++ (if Ry.isEmpty then [] else [Ry])
      let pieces := P_start :: (mid ++ [P_end])
      have hp_len : paths.length = p1.length + p2.length + p3.length + 2 := by
        have := congrArg List.length hp_eq; simp at this; omega
      have hmid_len : mid.length ≤ p1.length + p2.length + p3.length + 2 := by
        simp only [mid, List.length_append]
        cases Rx.isEmpty <;> cases Ry.isEmpty <;> simp <;> omega
      have hpieces_len : pieces.length ≤ bs.length + 1 := by
        simp only [pieces, List.length_cons, List.length_append, List.length_nil]; omega
      have hpieces_ok : ∀ Q ∈ pieces, Q ≠ [] ∧ IsPath G Q := by
        intro Q hQ
        simp only [pieces, mid, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | (((((h1 | h2) | h3) | hRx) | hRy) | rfl)
        · exact ⟨hPs_ne, hPs_path⟩
        · exact hpaths_ok Q (by rw [hp_eq]; simp [h1])
        · exact hpaths_ok Q (by rw [hp_eq]; simp [h2])
        · exact hpaths_ok Q (by rw [hp_eq]; simp [h3])
        · cases hRe : Rx.isEmpty
          · simp only [hRe, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hRx; rw [hRx]
            refine ⟨by intro h0; rw [h0] at hRe; simp at hRe, ?_⟩
            have : Px = (Lx ++ [x]) ++ Rx := by simpa [List.append_assoc] using hPx_eq
            exact isPath_of_append_right G (Lx ++ [x]) Rx (this ▸ hPx_ok.2)
          · simp [hRe] at hRx
        · cases hRe : Ry.isEmpty
          · simp only [hRe, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hRy; rw [hRy]
            refine ⟨by intro h0; rw [h0] at hRe; simp at hRe, ?_⟩
            have : Py = P_end ++ Ry := by simpa [P_end, List.append_assoc] using hPy_eq
            exact isPath_of_append_right G P_end Ry (this ▸ hPy_ok.2)
          · simp [hRe] at hRy
        · exact ⟨hPe_ne, hPe_path⟩
      have hpf : paths.flatten = p1.flatten ++ ((Lx ++ [x]) ++ Rx) ++ p2.flatten ++ (P_end ++ Ry) ++ p3.flatten := by
        rw [hp_eq, hPx_eq, hPy_eq]; simp [P_end, List.flatten_append, List.append_assoc]
      have hqf : pieces.flatten = P_start ++ p1.flatten ++ p2.flatten ++ p3.flatten ++
          (if Rx.isEmpty then [] else Rx) ++ (if Ry.isEmpty then [] else Ry) ++ P_end := by
        simp only [pieces, mid, List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil]
        cases Rx.isEmpty <;> cases Ry.isEmpty <;> simp [List.append_assoc]
      have hpieces_flat_len : pieces.flatten.length = paths.flatten.length := by
        rw [hpf, hqf]
        cases hRx : Rx.isEmpty <;> cases hRy : Ry.isEmpty
        · simp [P_start, P_end, List.length_append, List.length_reverse]; omega
        · have hRnil := List.isEmpty_iff.mp hRy; rw [hRnil]
          simp [P_start, P_end, List.length_append, List.length_reverse]; omega
        · have hRnil := List.isEmpty_iff.mp hRx; rw [hRnil]
          simp [P_start, P_end, List.length_append, List.length_reverse]; omega
        · have h1 := List.isEmpty_iff.mp hRx; have h2 := List.isEmpty_iff.mp hRy; rw [h1, h2]
          simp [P_start, P_end, List.length_append, List.length_reverse]; omega
      have hpieces_mem : ∀ z : Fin p, z ∈ pieces.flatten ↔ z ∈ paths.flatten := by
        intro z; rw [hpf, hqf]
        have hRx_mem : ∀ w, w ∈ (if Rx.isEmpty then ([] : List (Fin p)) else Rx) ↔ w ∈ Rx := fun w => by
          cases hRe : Rx.isEmpty
          · simp
          · rw [List.isEmpty_iff.mp hRe]; simp
        have hRy_mem : ∀ w, w ∈ (if Ry.isEmpty then ([] : List (Fin p)) else Ry) ↔ w ∈ Ry := fun w => by
          cases hRe : Ry.isEmpty
          · simp
          · rw [List.isEmpty_iff.mp hRe]; simp
        simp only [P_start, List.mem_append, List.mem_reverse, hRx_mem, hRy_mem]
        constructor
        · rintro ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h1))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl h2)))
          · exact Or.inl (Or.inl (Or.inr h3))
          · exact Or.inr h4
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr h5))))
          · exact Or.inl (Or.inr (Or.inr h6))
          · exact Or.inl (Or.inr (Or.inl h7))
        · rintro ((((h1 | (h2 | h3)) | h4) | (h5 | h6)) | h7)
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
          · exact Or.inl (Or.inl (Or.inr h3))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
          · exact Or.inr h5
          · exact Or.inl (Or.inr h6)
          · exact Or.inl (Or.inl (Or.inl (Or.inr h7)))
      have hpieces_nd : pieces.flatten.Nodup :=
        nodup_of_cover_len pieces.flatten paths.flatten hpaths_nd
          (fun z hz => (hpieces_mem z).mpr hz) (by omega)
      have hnd_pb : (pieces.flatten ++ bs).Nodup := by
        rw [List.nodup_append]
        refine ⟨hpieces_nd, hbs_nd, fun a ha b hb heq => ?_⟩
        subst heq
        have h1 := (hpaths_cover a).mp ((hpieces_mem a).mp ha)
        have h2 := (hbs_mem a).mp hb
        rw [h1] at h2; exact absurd h2 (by decide)
      cases hbs_eq : bs with
      | nil =>
        have : 0 < bs.length := by omega
        rw [hbs_eq] at this; simp at this
      | cons b0 bs0 =>
        have hhead_w : (weavePrefix pieces bs).head? = some x := by
          cases hmid_eq : mid ++ [P_end] with
          | nil => have := congrArg List.length hmid_eq; simp at this
          | cons Q rest =>
            simp only [pieces, hmid_eq, hbs_eq]
            exact (weavePrefix_head P_start Q rest b0 bs0 hPs_ne).trans hPs_head
        have hlast_w : (weavePrefix pieces bs).getLast? = some y := by
          have : pieces = (P_start :: mid) ++ [P_end] := rfl
          rw [this]
          exact (weavePrefix_last (P_start :: mid) P_end bs hPe_ne hpieces_len).trans hPe_last
        exact ⟨weavePrefix pieces bs,
          by rw [weavePrefix_length, hpieces_flat_len, hflat_len],
          weavePrefix_nodup pieces bs hnd_pb,
          weavePrefix_isPath G pieces bs hpieces_ok (fun b hb => huniv b ((hbs_mem b).mp hb)) hpieces_len hnd_pb,
          hhead_w, hlast_w⟩
    -- Helper when u and v are in the SAME path P with u before v:
    have h_same : ∀ (x y : Fin p) (p1 p2 : List (List (Fin p))) (P L1 M R1 : List (Fin p)),
        paths = p1 ++ [P] ++ p2 → P = L1 ++ [x] ++ M ++ [y] ++ R1 → HasHamPath G x y := by
      intro x y p1 p2 P L1 M R1 hp_eq hP_eq
      have hP_ok := hpaths_ok P (by rw [hp_eq]; simp)
      let P_start := (L1 ++ [x]).reverse
      let P_end := ([y] ++ R1).reverse
      have hPs_ne : P_start ≠ [] := by intro h; have := congrArg List.length h; simp [P_start] at this
      have hPe_ne : P_end ≠ [] := by intro h; have := congrArg List.length h; simp [P_end] at this
      have hPs_path : IsPath G P_start := by
        apply isPath_reverse
        have : P = (L1 ++ [x]) ++ (M ++ [y] ++ R1) := by simpa [List.append_assoc] using hP_eq
        exact isPath_of_append_left G (L1 ++ [x]) _ (this ▸ hP_ok.2)
      have hPe_path : IsPath G P_end := by
        apply isPath_reverse
        have : P = (L1 ++ [x] ++ M) ++ ([y] ++ R1) := by simpa [List.append_assoc] using hP_eq
        exact isPath_of_append_right G _ ([y] ++ R1) (this ▸ hP_ok.2)
      have hPs_head : P_start.head? = some x := by
        simp only [P_start, List.head?_reverse, getLast?_append_of_ne_nil L1 [x] (by simp), List.getLast?_singleton]
      have hPe_last : P_end.getLast? = some y := by
        simp only [P_end, List.getLast?_reverse, List.cons_append, List.nil_append, List.head?_cons]
      let mid : List (List (Fin p)) := p1 ++ p2 ++ (if M.isEmpty then [] else [M])
      let pieces := P_start :: (mid ++ [P_end])
      have hp_len : paths.length = p1.length + p2.length + 1 := by
        have := congrArg List.length hp_eq; simp at this; omega
      have hmid_len : mid.length ≤ p1.length + p2.length + 1 := by
        simp only [mid, List.length_append]
        cases M.isEmpty <;> simp <;> omega
      have hpieces_len : pieces.length ≤ bs.length + 1 := by
        simp only [pieces, List.length_cons, List.length_append, List.length_nil]; omega
      have hpieces_ok : ∀ Q ∈ pieces, Q ≠ [] ∧ IsPath G Q := by
        intro Q hQ
        simp only [pieces, mid, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | ((((h1 | h2) | hM)) | rfl)
        · exact ⟨hPs_ne, hPs_path⟩
        · exact hpaths_ok Q (by rw [hp_eq]; simp [h1])
        · exact hpaths_ok Q (by rw [hp_eq]; simp [h2])
        · cases hMe : M.isEmpty
          · simp only [hMe, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hM; rw [hM]
            refine ⟨by intro h0; rw [h0] at hMe; simp at hMe, ?_⟩
            have h1 : P = (L1 ++ [x]) ++ (M ++ ([y] ++ R1)) := by simpa [List.append_assoc] using hP_eq
            exact isPath_of_append_left G M ([y] ++ R1) (isPath_of_append_right G (L1 ++ [x]) _ (h1 ▸ hP_ok.2))
          · simp [hMe] at hM
        · exact ⟨hPe_ne, hPe_path⟩
      have hpf : paths.flatten = p1.flatten ++ ((L1 ++ [x]) ++ M ++ ([y] ++ R1)) ++ p2.flatten := by
        rw [hp_eq, hP_eq]; simp [List.flatten_append, List.append_assoc]
      have hqf : pieces.flatten = P_start ++ p1.flatten ++ p2.flatten ++ (if M.isEmpty then [] else M) ++ P_end := by
        simp only [pieces, mid, List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil]
        cases M.isEmpty <;> simp [List.append_assoc]
      have hpieces_flat_len : pieces.flatten.length = paths.flatten.length := by
        rw [hpf, hqf]
        cases hMe : M.isEmpty
        · simp [P_start, P_end, List.length_append, List.length_reverse]; omega
        · have hMnil := List.isEmpty_iff.mp hMe; rw [hMnil]
          simp [P_start, P_end, List.length_append, List.length_reverse]; omega
      have hpieces_mem : ∀ z : Fin p, z ∈ pieces.flatten ↔ z ∈ paths.flatten := by
        intro z; rw [hpf, hqf]
        have hM_mem : ∀ w, w ∈ (if M.isEmpty then ([] : List (Fin p)) else M) ↔ w ∈ M := fun w => by
          cases hMe : M.isEmpty
          · simp
          · rw [List.isEmpty_iff.mp hMe]; simp
        simp only [P_start, P_end, List.mem_append, List.mem_reverse, hM_mem]
        constructor
        · rintro ((((h1 | h2) | h3) | h4) | h5)
          · exact Or.inl (Or.inr (Or.inl (Or.inl h1)))
          · exact Or.inl (Or.inl h2)
          · exact Or.inr h3
          · exact Or.inl (Or.inr (Or.inl (Or.inr h4)))
          · exact Or.inl (Or.inr (Or.inr h5))
        · rintro ((h1 | ((h2 | h3) | h4)) | h5)
          · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
          · exact Or.inl (Or.inl (Or.inl (Or.inl h2)))
          · exact Or.inl (Or.inr h3)
          · exact Or.inr h4
          · exact Or.inl (Or.inl (Or.inr h5))
      have hpieces_nd : pieces.flatten.Nodup :=
        nodup_of_cover_len pieces.flatten paths.flatten hpaths_nd
          (fun z hz => (hpieces_mem z).mpr hz) (by omega)
      have hnd_pb : (pieces.flatten ++ bs).Nodup := by
        rw [List.nodup_append]
        refine ⟨hpieces_nd, hbs_nd, fun a ha b hb heq => ?_⟩
        subst heq
        have h1 := (hpaths_cover a).mp ((hpieces_mem a).mp ha)
        have h2 := (hbs_mem a).mp hb
        rw [h1] at h2; exact absurd h2 (by decide)
      cases hbs_eq : bs with
      | nil =>
        have : 0 < bs.length := by omega
        rw [hbs_eq] at this; simp at this
      | cons b0 bs0 =>
        have hhead_w : (weavePrefix pieces bs).head? = some x := by
          cases hmid_eq : mid ++ [P_end] with
          | nil => have := congrArg List.length hmid_eq; simp at this
          | cons Q rest =>
            simp only [pieces, hmid_eq, hbs_eq]
            exact (weavePrefix_head P_start Q rest b0 bs0 hPs_ne).trans hPs_head
        have hlast_w : (weavePrefix pieces bs).getLast? = some y := by
          have : pieces = (P_start :: mid) ++ [P_end] := rfl
          rw [this]
          exact (weavePrefix_last (P_start :: mid) P_end bs hPe_ne hpieces_len).trans hPe_last
        exact ⟨weavePrefix pieces bs,
          by rw [weavePrefix_length, hpieces_flat_len, hflat_len],
          weavePrefix_nodup pieces bs hnd_pb,
          weavePrefix_isPath G pieces bs hpieces_ok (fun b hb => huniv b ((hbs_mem b).mp hb)) hpieces_len hnd_pb,
          hhead_w, hlast_w⟩
    -- Now split on where u and v lie in `paths`:
    obtain ⟨p1, p2, Pu, hp_eq, huPu⟩ := mem_flatten_split ((hpaths_cover u).mpr hBu)
    have hv_flat : v ∈ (p1 ++ [Pu] ++ p2).flatten := hp_eq ▸ (hpaths_cover v).mpr hBv
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hv_flat
    rcases hv_flat with (hv1 | hvPu) | hv2
    · obtain ⟨q1, q2, Pv, hq_eq, hvPv⟩ := mem_flatten_split hv1
      apply hasHamPath_symm
      exact h_diff v u q1 q2 p2 Pv Pu (by rw [hp_eq, hq_eq]) hvPv huPu
    · obtain ⟨L1, R1, hPu_eq⟩ := mem_split_list huPu
      have hv_split : v ∈ L1 ++ [u] ++ R1 := hPu_eq ▸ hvPu
      simp only [List.mem_append, List.mem_singleton] at hv_split
      rcases hv_split with (hvL | rfl) | hvR
      · obtain ⟨A1, B1, hL1_eq⟩ := mem_split_list hvL
        apply hasHamPath_symm
        exact h_same v u p1 p2 Pu A1 B1 R1 hp_eq (by rw [hPu_eq, hL1_eq])
      · exact absurd rfl huv
      · obtain ⟨A1, B1, hR1_eq⟩ := mem_split_list hvR
        exact h_same u v p1 p2 Pu L1 A1 B1 hp_eq (by rw [hPu_eq, hR1_eq]; simp [List.append_assoc])
    · obtain ⟨q1, q2, Pv, hq_eq, hvPv⟩ := mem_flatten_split hv2
      exact h_diff u v p1 q1 q2 Pu Pv (by rw [hp_eq, hq_eq]; simp [List.append_assoc]) huPu hvPv
  · -- Case (false, true): symmetry of (true, false)!
    exact hasHamPath_symm G v u (h_TF v u hBv hBu)
  · -- Case (true, false)
    exact h_TF u v hBu hBv
  · -- Case (true, true): [u] ++ weavePrefix paths ((bs.erase u).erase v) ++ [v]!
    let bs_mid := (bs.erase u).erase v
    have hu_bs : u ∈ bs := (hbs_mem u).mpr hBu
    have hv_bs' : v ∈ bs.erase u := (hbs_nd.mem_erase_iff).mpr ⟨Ne.symm huv, (hbs_mem v).mpr hBv⟩
    have hbs_mid_len : bs_mid.length = card B - 2 := by
      rw [List.length_erase_of_mem hv_bs', List.length_erase_of_mem hu_bs, hbs_len]; omega
    have hbs_mid_nd : bs_mid.Nodup := (hbs_nd.erase u).erase v
    have hbs_mid_mem : ∀ x, x ∈ bs_mid ↔ x ≠ v ∧ x ≠ u ∧ x ∈ bs := fun x => by
      simp only [bs_mid]
      rw [(hbs_nd.erase u).mem_erase_iff, hbs_nd.mem_erase_iff]
    have hnd_pb : (paths.flatten ++ bs_mid).Nodup := by
      rw [List.nodup_append]
      refine ⟨hpaths_nd, hbs_mid_nd, fun x hx y hy heq => ?_⟩
      subst heq
      have h1 := (hpaths_cover x).mp hx
      have h2 := (hbs_mem x).mp ((hbs_mid_mem x).mp hy).2.2
      rw [h1] at h2; exact absurd h2 (by decide)
    have hlen_w : paths.length ≤ bs_mid.length + 1 := by
      have : 2 ≤ card B := by
        have hcnt : 2 ≤ bs.length := by
          have : 0 < (bs.erase u).length := by
            cases he : bs.erase u with | nil => rw [he] at hv_bs'; cases hv_bs' | cons _ _ => simp
          rw [List.length_erase_of_mem hu_bs] at this; omega
        omega
      omega
    let W := weavePrefix paths bs_mid
    let L := [u] ++ W ++ [v]
    have hW_nd := weavePrefix_nodup paths bs_mid hnd_pb
    have hW_path := weavePrefix_isPath G paths bs_mid hpaths_ok
      (fun b hb => huniv b ((hbs_mem b).mp ((hbs_mid_mem b).mp hb).2.2)) hlen_w hnd_pb
    have hu_notW : u ∉ W := fun huW => by
      rw [weavePrefix_mem] at huW
      rcases huW with h1 | h2
      · have := (hpaths_cover u).mp h1; rw [hBu] at this; exact absurd this (by decide)
      · exact ((hbs_mid_mem u).mp h2).2.1 rfl
    have hv_notW : v ∉ W := fun hvW => by
      rw [weavePrefix_mem] at hvW
      rcases hvW with h1 | h2
      · have := (hpaths_cover v).mp h1; rw [hBv] at this; exact absurd this (by decide)
      · exact ((hbs_mid_mem v).mp h2).1 rfl
    have hL_len : L.length = p := by
      have h2B : 2 ≤ card B := by
        have : 0 < (bs.erase u).length := by
          cases he : bs.erase u with | nil => rw [he] at hv_bs'; cases hv_bs' | cons _ _ => simp
        rw [List.length_erase_of_mem hu_bs, hbs_len] at this; omega
      simp only [L, List.length_append, List.length_singleton, W, weavePrefix_length, hbs_mid_len]
      omega
    have hL_nd : L.Nodup := by
      simp only [L]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨by simp, hW_nd, fun a ha b hb heq => by
        simp only [List.mem_singleton] at ha; rw [ha] at heq; rw [← heq] at hb; exact hu_notW hb⟩,
        by simp, fun a ha b hb heq => ?_⟩
      simp only [List.mem_singleton] at hb; rw [hb] at heq; rw [heq] at ha
      rcases List.mem_append.mp ha with ha1 | ha2
      · simp only [List.mem_singleton] at ha1; exact huv ha1.symm
      · exact hv_notW ha2
    have hL_path : IsPath G L := by
      simp only [L]
      apply isPath_append G ([u] ++ W) [v]
      · apply isPath_append G [u] W trivial hW_path
        intro a b ha hb
        simp only [List.getLast?_singleton, Option.some.injEq] at ha; subst ha
        exact huniv u hBu b (fun heq => hu_notW (heq ▸ List.mem_of_head? hb))
      · trivial
      · intro a b ha hb
        simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
        have ha_mem : a ∈ [u] ++ W := List.mem_of_getLast? ha
        rw [G.symm]
        apply huniv v hBv a
        intro heq; subst heq
        rcases List.mem_append.mp ha_mem with h1 | h2
        · simp at h1; exact huv h1.symm
        · exact hv_notW h2
    have hL_head : L.head? = some u := rfl
    have hL_last : L.getLast? = some v := by
      simp only [L, getLast?_append_of_ne_nil ([u] ++ W) [v] (by simp), List.getLast?_singleton]
    exact ⟨L, hL_len, hL_nd, hL_path, hL_head, hL_last⟩

/-- Corollary: if `G` is Hamiltonian-connected, then `∀ u, hpDeg G u = p - 1`. -/
theorem hpDeg_of_ham_connected {p : Nat} (G : SimpleGraph p)
    (hconn : ∀ u v : Fin p, u ≠ v → HasHamPath G u v) (u : Fin p) :
    hpDeg G u = p - 1 := by
  unfold hpDeg
  have hcongr : (List.finRange p).countP (fun v => propBool (u ≠ v ∧ HasHamPath G u v)) =
      (List.finRange p).countP (fun v => v != u) := by
    apply countP_congr; intro v
    by_cases h : u = v
    · subst h; rw [propBool_eq_false.mpr (fun ⟨hne, _⟩ => hne rfl)]; simp
    · rw [propBool_eq_true.mpr ⟨h, hconn u v h⟩]; simp [bne_iff_ne.mpr (Ne.symm h)]
  rw [hcongr]
  have htot := countP_add_compl_list (List.finRange p) (fun v => v != u)
  have h1 : (List.finRange p).countP (fun v => !(v != u)) = 1 := by
    rw [countP_congr _ (fun v => v == u) (fun v => by
      by_cases h : v = u
      · subst h; simp
      · simp [beq_false_of_ne h, bne_iff_ne.mpr h])]
    exact countP_eq_singleton_one (List.finRange p) u (List.nodup_finRange p) (List.mem_finRange u)
  rw [List.length_finRange] at htot; omega

/-- Matching + Clique Join Hamiltonian-Connectedness Lemma:
    If `A, C, B` partition `Fin p` with `B` universal, `C` a clique, and `G[A]` having max degree ≤ 1
    with `t` edges inside `A`, then `(card A - t) + (if 0 < card C then 1 else 0) + 1 ≤ card B`
    implies `G` is Hamiltonian-connected! -/
theorem matching_clique_join_ham_connected {p : Nat} (G : SimpleGraph p)
    (A C B : Fin p → Bool)
    (hpart : ∀ v : Fin p, (A v && C v) = false ∧ (A v && B v) = false ∧ (C v && B v) = false ∧
        (A v || C v || B v) = true)
    (huniv : ∀ b : Fin p, B b = true → ∀ v : Fin p, b ≠ v → G.adj b v = true)
    (hC_clique : ∀ x y : Fin p, x ≠ y → C x = true → C y = true → G.adj x y = true)
    (hA_max1 : ∀ x : Fin p, A x = true → (List.finRange p).countP (fun y => A y && G.adj x y) ≤ 1)
    (t : Nat)
    (ht_eq : 2 * t = ((List.finRange p).map (fun x => if A x then (List.finRange p).countP (fun y => A y && G.adj x y) else 0)).sum)
    (hbound : (card A - t) + (if 0 < card C then 1 else 0) + 1 ≤ card B) :
    ∀ u v : Fin p, u ≠ v → HasHamPath G u v := by
  -- For each x ∈ A, its unique neighbor in A (if any):
  let nbrOf (x : Fin p) : Option (Fin p) := (List.finRange p).find? (fun y => A y && G.adj x y)
  have hnbr_unique : ∀ x y : Fin p, A x = true → A y = true → G.adj x y = true →
      nbrOf x = some y := by
    intro x y hAx hAy hxy
    cases hfind : nbrOf x with
    | none =>
      have := List.find?_eq_none.mp hfind y (List.mem_finRange y)
      simp [hAy, hxy] at this
    | some z =>
      have hz := List.find?_some hfind
      simp only [Bool.and_eq_true] at hz
      by_cases hyz : y = z
      · subst hyz; rfl
      · exfalso
        have hle := hA_max1 x hAx
        -- Both y and z satisfy (A · && G.adj x ·), contradicting countP ≤ 1!
        have h1 : 2 ≤ (List.finRange p).countP (fun w => A w && G.adj x w) := by
          have hy_in : y ∈ List.finRange p := List.mem_finRange y
          have hz_er : z ∈ (List.finRange p).erase y :=
            (List.nodup_finRange p).mem_erase_iff.mpr ⟨Ne.symm hyz, List.mem_finRange z⟩
          rw [countP_eq_erase_add _ _ y (List.nodup_finRange p) hy_in]
          rw [countP_eq_erase_add _ _ z ((List.nodup_finRange p).erase y) hz_er]
          simp [hAy, hxy, hz.1, hz.2]
        omega
  have hnbr_symm : ∀ x y : Fin p, A x = true → nbrOf x = some y →
      A y = true ∧ G.adj x y = true ∧ x ≠ y ∧ nbrOf y = some x := by
    intro x y hAx hfind
    have hy := List.find?_some hfind
    simp only [Bool.and_eq_true] at hy
    have hne : x ≠ y := fun h => by subst h; rw [G.irrefl] at hy; exact absurd hy.2 (by decide)
    have hyx : G.adj y x = true := by rw [G.symm]; exact hy.2
    exact ⟨hy.1, hy.2, hne, hnbr_unique y x hy.1 hAx hyx⟩
  -- Build matchPaths: for each x ∈ finRange p with A x = true:
  --   none => [[x]]
  --   some y => if x.val < y.val then [[x, y]] else []
  let emitA (x : Fin p) : List (List (Fin p)) :=
    if A x then
      match nbrOf x with
      | none => [[x]]
      | some y => if x.val < y.val then [[x, y]] else []
    else []
  let matchPaths : List (List (Fin p)) := ((List.finRange p).map emitA).flatten
  let cs : List (Fin p) := (List.finRange p).filter C
  let cliquePaths : List (List (Fin p)) := if cs.isEmpty then [] else [cs]
  let paths : List (List (Fin p)) := matchPaths ++ cliquePaths
  -- Length of matchPaths: each isolated x contributes 1, each matched pair (x < y) contributes 1 (so 2*len = 2*a - 2*t => len = a - t)!
  have hmatch_len : matchPaths.length = card A - t := by
    -- Prove: matchPaths.length + (count of x ∈ A with nbrOf x = some y ∧ y.val < x.val) = card A,
    -- and (count with x < y) = (count with y < x), and their sum = 2*t!
    let isIso (x : Fin p) : Bool := A x && (nbrOf x).isNone
    let isLo  (x : Fin p) : Bool := A x && match nbrOf x with | some y => decide (x.val < y.val) | none => false
    let isHi  (x : Fin p) : Bool := A x && match nbrOf x with | some y => decide (y.val < x.val) | none => false
    have hml : matchPaths.length = card isIso + card isLo := by
      have hlen_flat : ∀ (l : List (Fin p)),
          (l.map emitA).flatten.length = l.countP isIso + l.countP isLo := by
        intro l
        induction l with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.countP_cons, ih, emitA, isIso, isLo]
          cases hAx : A x
          · simp
          · cases hn : nbrOf x with
            | none => simp; omega
            | some y =>
              by_cases hlt : x.val < y.val
              · simp [hlt]; omega
              · simp [hlt]
      exact hlen_flat (List.finRange p)
    have hcardA_split : card A = card isIso + card isLo + card isHi := by
      unfold card
      have h1 : ∀ (l : List (Fin p)),
          l.countP A = l.countP isIso + l.countP isLo + l.countP isHi := by
        intro l
        induction l with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.countP_cons, ih, isIso, isLo, isHi]
          cases hAx : A x
          · simp
          · cases hn : nbrOf x with
            | none => simp; omega
            | some y =>
              have ⟨_, _, hne, _⟩ := hnbr_symm x y hAx hn
              have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
              by_cases hlt : x.val < y.val
              · have hgt : ¬(y.val < x.val) := by omega
                simp [hlt, hgt]; omega
              · have hgt : y.val < x.val := by omega
                simp [hlt, hgt]; omega
      exact h1 (List.finRange p)
    have h2t_eq : 2 * t = card isLo + card isHi := by
      rw [ht_eq]
      have hsum_eq : ∀ x : Fin p,
          (if A x then (List.finRange p).countP (fun y => A y && G.adj x y) else 0) =
          (if isLo x then 1 else 0) + (if isHi x then 1 else 0) := fun x => by
        cases hAx : A x
        · simp [isLo, isHi, hAx]
        · cases hn : nbrOf x with
          | none =>
            have hz : (List.finRange p).countP (fun y => A y && G.adj x y) = 0 := by
              rw [countP_eq_zero_iff]; intro y hy
              exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hn y hy)
            simp [isLo, isHi, hAx, hn, hz]
          | some y =>
            have ⟨hAy, hxy, hne, _⟩ := hnbr_symm x y hAx hn
            have h1 : (List.finRange p).countP (fun w => A w && G.adj x w) = 1 := by
              have hle := hA_max1 x hAx
              have hge : 1 ≤ (List.finRange p).countP (fun w => A w && G.adj x w) := by
                rw [countP_eq_erase_add _ _ y (List.nodup_finRange p) (List.mem_finRange y)]
                simp [hAy, hxy]
              omega
            have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
            by_cases hlt : x.val < y.val
            · have hgt : ¬(y.val < x.val) := by omega
              simp [isLo, isHi, hAx, hn, h1, hlt, hgt]
            · have hgt : y.val < x.val := by omega
              simp [isLo, isHi, hAx, hn, h1, hlt, hgt]
      have hmap : ((List.finRange p).map (fun x => if A x then (List.finRange p).countP (fun y => A y && G.adj x y) else 0)).sum =
          ((List.finRange p).map (fun x => (if isLo x then 1 else 0) + (if isHi x then 1 else 0))).sum := by
        apply congrArg List.sum; apply List.map_congr_left; intro x _; exact hsum_eq x
      rw [hmap, sum_map_add, sum_map_if_const, sum_map_if_const, Nat.mul_one, Nat.mul_one]
      rfl
    have hLo_eq_Hi : card isLo = card isHi := by
      -- Double count pairs (x, y) with A x ∧ A y ∧ G.adj x y ∧ x.val < y.val!
      have hcomm := sum_countP_comm (List.finRange p) (List.finRange p)
        (fun x y => A x && A y && G.adj x y && decide (x.val < y.val))
      have hL : ((List.finRange p).map (fun x => (List.finRange p).countP (fun y => A x && A y && G.adj x y && decide (x.val < y.val)))).sum =
          card isLo := by
        have hm : ((List.finRange p).map (fun x => (List.finRange p).countP (fun y => A x && A y && G.adj x y && decide (x.val < y.val)))) =
            ((List.finRange p).map (fun x => if isLo x then 1 else 0)) := by
          apply List.map_congr_left; intro x _
          cases hAx : A x
          · simp [isLo, hAx]
          · cases hn : nbrOf x with
            | none =>
              simp only [isLo, hAx, hn, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [countP_eq_zero_iff]; intro y hy
              have h0 := List.find?_eq_none.mp hn y hy
              cases hAy : A y <;> cases hxy : G.adj x y <;> simp_all
            | some y =>
              have ⟨hAy, hxy, _, _⟩ := hnbr_symm x y hAx hn
              have huniq_y : ∀ w : Fin p, (A w && G.adj x w) = true → w = y := fun w hw => by
                simp only [Bool.and_eq_true] at hw
                have := hnbr_unique x w hAx hw.1 hw.2
                rw [hn, Option.some.injEq] at this; exact this.symm
              by_cases hlt : x.val < y.val
              · simp only [isLo, hAx, hn, hlt, decide_true, Bool.and_true, ↓reduceIte]
                rw [countP_congr _ (fun w => w == y) (fun w => by
                  by_cases hw : w = y
                  · subst hw; simp [hAy, hxy, hlt]
                  · simp only [beq_false_of_ne hw, Bool.true_and]
                    cases hAw : A w <;> cases hxw : G.adj x w <;> simp
                    exact absurd (huniq_y w (by simp [hAw, hxw])) hw)]
                exact countP_eq_singleton_one (List.finRange p) y (List.nodup_finRange p) (List.mem_finRange y)
              · simp only [isLo, hAx, hn, hlt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [countP_eq_zero_iff]; intro w _
                cases hAw : A w <;> cases hxw : G.adj x w <;> simp
                have rfl_w := huniq_y w (by simp [hAw, hxw]); rw [rfl_w]; omega
        rw [hm, sum_map_if_const, Nat.mul_one]; rfl
      have hR : ((List.finRange p).map (fun y => (List.finRange p).countP (fun x => A x && A y && G.adj x y && decide (x.val < y.val)))).sum =
          card isHi := by
        have hm : ((List.finRange p).map (fun y => (List.finRange p).countP (fun x => A x && A y && G.adj x y && decide (x.val < y.val)))) =
            ((List.finRange p).map (fun y => if isHi y then 1 else 0)) := by
          apply List.map_congr_left; intro y _
          cases hAy : A y
          · simp [isHi, hAy]
          · cases hn : nbrOf y with
            | none =>
              simp only [isHi, hAy, hn, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [countP_eq_zero_iff]; intro x hx
              have h0 := List.find?_eq_none.mp hn x hx
              rw [G.symm x y]
              cases hAx : A x <;> cases hyx : G.adj y x <;> simp_all
            | some x =>
              have ⟨hAx, hyx, _, _⟩ := hnbr_symm y x hAy hn
              have huniq_x : ∀ w : Fin p, (A w && G.adj y w) = true → w = x := fun w hw => by
                simp only [Bool.and_eq_true] at hw
                have := hnbr_unique y w hAy hw.1 hw.2
                rw [hn, Option.some.injEq] at this; exact this.symm
              by_cases hlt : x.val < y.val
              · simp only [isHi, hAy, hn, hlt, decide_true, Bool.and_true, ↓reduceIte]
                rw [countP_congr _ (fun w => w == x) (fun w => by
                  rw [G.symm w y]
                  by_cases hw : w = x
                  · subst hw; simp [hAx, hyx, hlt]
                  · simp only [beq_false_of_ne hw]
                    cases hAw : A w <;> cases hyw : G.adj y w <;> simp
                    exact absurd (huniq_x w (by simp [hAw, hyw])) hw)]
                exact countP_eq_singleton_one (List.finRange p) x (List.nodup_finRange p) (List.mem_finRange x)
              · simp only [isHi, hAy, hn, hlt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [countP_eq_zero_iff]; intro w _
                rw [G.symm w y]
                cases hAw : A w <;> cases hyw : G.adj y w <;> simp
                have rfl_w := huniq_x w (by simp [hAw, hyw]); rw [rfl_w]; omega
        rw [hm, sum_map_if_const, Nat.mul_one]; rfl
      rw [← hL, hcomm, hR]
    omega
  have hcs_len : cs.length = card C := filter_length_eq_countP (List.finRange p) C
  have hpaths_len : paths.length + 1 ≤ card B := by
    simp only [paths, List.length_append, hmatch_len, cliquePaths]
    cases hce : cs.isEmpty
    · have hpos : 0 < card C := by
        rw [← hcs_len]; cases hcs : cs with | nil => rw [hcs] at hce; simp at hce | cons _ _ => simp
      simp only [hpos, ↓reduceIte] at hbound; simp; omega
    · have h0 : card C = 0 := by
        rw [← hcs_len, List.isEmpty_iff.mp hce]; rfl
      have hnot : ¬(0 < card C) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero] at hbound; simp; omega
  have hpaths_ok : ∀ P ∈ paths, P ≠ [] ∧ IsPath G P := by
    intro P hP
    simp only [paths, List.mem_append] at hP
    rcases hP with hM | hCl
    · simp only [matchPaths, List.mem_flatten, List.mem_map] at hM
      obtain ⟨_, ⟨x, _, rfl⟩, hPx⟩ := hM
      simp only [emitA] at hPx
      cases hAx : A x
      · simp [hAx] at hPx
      · simp only [hAx, ↓reduceIte] at hPx
        cases hn : nbrOf x with
        | none =>
          simp only [hn, List.mem_singleton] at hPx; subst hPx
          exact ⟨by simp, trivial⟩
        | some y =>
          simp only [hn] at hPx
          by_cases hlt : x.val < y.val
          · simp only [hlt, ↓reduceIte, List.mem_singleton] at hPx; subst hPx
            have ⟨_, hxy, _, _⟩ := hnbr_symm x y hAx hn
            exact ⟨by simp, ⟨hxy, trivial⟩⟩
          · simp [hlt] at hPx
    · simp only [cliquePaths] at hCl
      cases hce : cs.isEmpty
      · simp only [hce, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hCl; rw [hCl]
        refine ⟨fun h0 => by rw [h0] at hce; simp at hce, ?_⟩
        have hnd_cs : cs.Nodup := (List.nodup_finRange p).filter C
        have hmem_cs : ∀ x ∈ cs, C x = true := fun x hx => (List.mem_filter.mp hx).2
        suffices ∀ (L : List (Fin p)), L.Nodup → (∀ x ∈ L, C x = true) → IsPath G L from
          this cs hnd_cs hmem_cs
        intro L hL hmemL
        induction L with
        | nil => trivial
        | cons a t ih =>
          rw [List.nodup_cons] at hL
          cases t with
          | nil => trivial
          | cons b r =>
            refine ⟨hC_clique a b (fun h => hL.1 (h ▸ List.mem_cons_self ..))
              (hmemL a (List.mem_cons_self ..)) (hmemL b (List.mem_cons_of_mem a (List.mem_cons_self ..))),
              ih hL.2 (fun x hx => hmemL x (List.mem_cons_of_mem a hx))⟩
      · simp [hce] at hCl
  -- Every v with A v = true is in matchPaths.flatten, and matchPaths.flatten.length = card A!
  have hmatch_mem : ∀ v : Fin p, v ∈ matchPaths.flatten ↔ A v = true := by
    intro v
    constructor
    · intro hv
      simp only [matchPaths, List.mem_flatten, List.mem_map] at hv
      obtain ⟨P, ⟨_, ⟨x, _, rfl⟩, hPx⟩, hvP⟩ := hv
      simp only [emitA] at hPx
      cases hAx : A x
      · simp [hAx] at hPx
      · simp only [hAx, ↓reduceIte] at hPx
        cases hn : nbrOf x with
        | none =>
          simp only [hn, List.mem_singleton] at hPx; subst hPx
          simp only [List.mem_singleton] at hvP; subst hvP; exact hAx
        | some y =>
          simp only [hn] at hPx
          by_cases hlt : x.val < y.val
          · simp only [hlt, ↓reduceIte, List.mem_singleton] at hPx; subst hPx
            have ⟨hAy, _, _, _⟩ := hnbr_symm x y hAx hn
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvP
            rcases hvP with rfl | rfl; exact hAx; exact hAy
          · simp [hlt] at hPx
    · intro hAv
      simp only [matchPaths, List.mem_flatten, List.mem_map]
      cases hn : nbrOf v with
      | none =>
        refine ⟨[v], ⟨[[v]], ⟨v, List.mem_finRange v, ?_⟩, List.mem_cons_self ..⟩, List.mem_cons_self ..⟩
        simp [emitA, hAv, hn]
      | some y =>
        have ⟨hAy, _, hne, hny⟩ := hnbr_symm v y hAv hn
        have hne_val : v.val ≠ y.val := fun h => hne (Fin.ext h)
        by_cases hlt : v.val < y.val
        · refine ⟨[v, y], ⟨[[v, y]], ⟨v, List.mem_finRange v, ?_⟩, List.mem_cons_self ..⟩, List.mem_cons_self ..⟩
          simp [emitA, hAv, hn, hlt]
        · have hgt : y.val < v.val := by omega
          refine ⟨[y, v], ⟨[[y, v]], ⟨y, List.mem_finRange y, ?_⟩, List.mem_cons_self ..⟩, List.mem_cons_of_mem y (List.mem_cons_self ..)⟩
          simp [emitA, hAy, hny, hgt]
  have hmatch_flat_len : matchPaths.flatten.length = card A := by
    have hstep : ∀ (l : List (Fin p)),
        (l.map emitA).flatten.flatten.length =
          l.countP (fun x => A x && (nbrOf x).isNone) +
          2 * l.countP (fun x => A x && match nbrOf x with | some y => decide (x.val < y.val) | none => false) := by
      intro l
      induction l with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.flatten_append, List.length_append, List.countP_cons, ih, emitA]
        cases hAx : A x
        · simp
        · cases hn : nbrOf x with
          | none => simp; omega
          | some y =>
            by_cases hlt : x.val < y.val
            · simp [hlt]; omega
            · simp [hlt]
    have h1 := hstep (List.finRange p)
    have h2 : matchPaths.flatten.length = 2 * matchPaths.length - (List.finRange p).countP (fun x => A x && (nbrOf x).isNone) := by
      have hml_gen : ∀ (l : List (Fin p)),
          (l.map emitA).flatten.length =
          l.countP (fun x => A x && (nbrOf x).isNone) +
          l.countP (fun x => A x && match nbrOf x with | some y => decide (x.val < y.val) | none => false) := by
        intro l
        induction l with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.countP_cons, ih, emitA]
          cases hAx : A x
          · simp
          · cases hn : nbrOf x with
            | none => simp; omega
            | some y => by_cases hlt : x.val < y.val <;> simp [hlt] <;> omega
      have hml : matchPaths.length =
          (List.finRange p).countP (fun x => A x && (nbrOf x).isNone) +
          (List.finRange p).countP (fun x => A x && match nbrOf x with | some y => decide (x.val < y.val) | none => false) :=
        hml_gen (List.finRange p)
      change ((List.finRange p).map emitA).flatten.flatten.length = _
      rw [h1]; omega
    have h3 : card A = (List.finRange p).countP (fun x => A x && (nbrOf x).isNone) + 2 * t := by
      rw [ht_eq]
      unfold card
      have hsp := countP_split_list (List.finRange p) A (fun x => (nbrOf x).isNone)
      rw [hsp]
      have hmatched : (List.finRange p).countP (fun x => A x && !(nbrOf x).isNone) =
          ((List.finRange p).map (fun x => if A x then (List.finRange p).countP (fun y => A y && G.adj x y) else 0)).sum := by
        rw [← Nat.mul_one ((List.finRange p).countP _), ← sum_map_if_const]
        apply congrArg List.sum; apply List.map_congr_left; intro x _
        cases hAx : A x
        · simp
        · cases hn : nbrOf x with
          | none =>
            have hz : (List.finRange p).countP (fun y => A y && G.adj x y) = 0 := by
              rw [countP_eq_zero_iff]; intro y hy; exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hn y hy)
            simp [hz]
          | some y =>
            have ⟨hAy, hxy, _, _⟩ := hnbr_symm x y hAx hn
            have hle := hA_max1 x hAx
            have hge : 1 ≤ (List.finRange p).countP (fun w => A w && G.adj x w) := by
              rw [countP_eq_erase_add _ _ y (List.nodup_finRange p) (List.mem_finRange y)]
              simp [hAy, hxy]
            simp only [Option.isNone_some, Bool.not_false, Bool.and_true, ↓reduceIte]; omega
      rw [hmatched]
    omega
  have hpaths_cover : ∀ v : Fin p, v ∈ paths.flatten ↔ B v = false := by
    intro v
    have hpv := hpart v
    simp only [paths, List.flatten_append, List.mem_append, hmatch_mem]
    have hcl_mem : v ∈ cliquePaths.flatten ↔ C v = true := by
      simp only [cliquePaths]
      cases hce : cs.isEmpty
      · simp [cs, List.mem_finRange]
      · have hnil := List.isEmpty_iff.mp hce
        simp only [↓reduceIte, List.flatten_nil, List.not_mem_nil, false_iff]
        intro hCv
        have : v ∈ cs := List.mem_filter.mpr ⟨List.mem_finRange v, hCv⟩
        rw [hnil] at this; cases this
    rw [hcl_mem]
    cases hAv : A v <;> cases hCv : C v <;> cases hBv : B v <;> simp_all
  have hpaths_flat_len : paths.flatten.length = card A + card C := by
    simp only [paths, List.flatten_append, List.length_append, hmatch_flat_len, cliquePaths]
    cases hce : cs.isEmpty
    · simp [hcs_len]
    · have h0 : card C = 0 := by rw [← hcs_len, List.isEmpty_iff.mp hce]; rfl
      simp [h0]
  have hpaths_nd : paths.flatten.Nodup := by
    let notB := (List.finRange p).filter (fun v => !B v)
    have hnotB_nd : notB.Nodup := (List.nodup_finRange p).filter _
    have hnotB_len : notB.length = card A + card C := by
      have hl : notB.length = (List.finRange p).countP (fun v => !B v) :=
        filter_length_eq_countP (List.finRange p) (fun v => !B v)
      rw [hl]
      unfold card
      have hsp := countP_split_list (List.finRange p) (fun v => !B v) A
      rw [hsp]
      have c1 : (List.finRange p).countP (fun v => !B v && A v) = (List.finRange p).countP A :=
        countP_congr _ _ (fun v => by
          have hv := hpart v
          cases hAv : A v <;> cases hBv : B v <;> simp_all)
      have c2 : (List.finRange p).countP (fun v => !B v && !A v) = (List.finRange p).countP C :=
        countP_congr _ _ (fun v => by
          have hv := hpart v
          cases hAv : A v <;> cases hCv : C v <;> cases hBv : B v <;> simp_all)
      rw [c1, c2]
    exact nodup_of_cover_len paths.flatten notB hnotB_nd
      (fun z hz => (hpaths_cover z).mpr (by have := (List.mem_filter.mp hz).2; cases hBz : B z <;> simp_all))
      (by omega)
  exact path_cover_join_ham_connected G B huniv paths hpaths_ok hpaths_nd hpaths_cover hpaths_len

/-! ### Component-Cut Obstructions (`no_hamPath_both_in_cut` & `no_hamPath_start_in_cut`) -/

/-- Find the least index `i < L.length` satisfying predicate `P` (given one exists). -/
theorem exists_min_index {α : Type} (L : List α) (P : α → Bool)
    (hex : ∃ i, ∃ (hi : i < L.length), P (L[i]'hi) = true) :
    ∃ i, ∃ (hi : i < L.length), P (L[i]'hi) = true ∧ ∀ j (hj : j < i), P (L[j]'(by omega)) = false := by
  suffices ∀ (k : Nat), (∃ i, ∃ (hi : i < L.length), i ≤ k ∧ P (L[i]'hi) = true) →
      ∃ i, ∃ (hi : i < L.length), P (L[i]'hi) = true ∧ ∀ j (hj : j < i), P (L[j]'(by omega)) = false by
    obtain ⟨i, hi, hP⟩ := hex
    exact this i ⟨i, hi, Nat.le_refl i, hP⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨i, hi, hi0, hP⟩
    have : i = 0 := by omega
    subst this
    exact ⟨0, hi, hP, fun j hj => by omega⟩
  | succ k ih =>
    rintro ⟨i, hi, hik, hP⟩
    by_cases hlt : ∃ i', ∃ (hi' : i' < L.length), i' ≤ k ∧ P (L[i']'hi') = true
    · exact ih hlt
    · have hik_eq : i = k + 1 := by
        by_cases h : i ≤ k
        · exact absurd ⟨i, hi, h, hP⟩ hlt
        · omega
      subst hik_eq
      refine ⟨k + 1, hi, hP, fun j hj => ?_⟩
      cases hPj : P (L[j]'(by omega))
      · rfl
      · exact absurd ⟨j, by omega, by omega, hPj⟩ hlt

/-- If `G - B` decomposes into `m` non-empty pairwise non-adjacent parts (`comp : Fin p → Nat`)
    and `card B ≤ m`, then NO two vertices `u, v ∈ B` have a Hamiltonian `u, v`-path! -/
theorem no_hamPath_both_in_cut {p m : Nat} (G : SimpleGraph p)
    (B : Fin p → Bool) (comp : Fin p → Nat)
    (hinhab : ∀ c : Fin m, ∃ v : Fin p, B v = false ∧ comp v = c.val)
    (hnoedge : ∀ x y : Fin p, B x = false → B y = false → G.adj x y = true → comp x = comp y)
    (hm : card B ≤ m) (u v : Fin p) (hBu : B u = true) (hBv : B v = true) :
    ¬ HasHamPath G u v := by
  rintro ⟨L, hlen, hnd, hpath, hhead, hlast⟩
  have hp_pos : 0 < p := by have := u.isLt; omega
  have hL0 : L[0]'(by omega) = u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead; exact hhead
  have hLlast : L[p - 1]'(by omega) = v := by
    rw [List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast; exact hlast
  -- For each c : Fin m, let entry(c) be the vertex L[i_c - 1] right before first entry into comp c!
  have hentry : ∀ c : Fin m, ∃ b : Fin p, B b = true ∧ b ≠ v ∧
      ∃ i, ∃ (hi : i + 1 < L.length), L[i] = b ∧ B (L[i + 1]) = false ∧ comp (L[i + 1]) = c.val := by
    intro c
    obtain ⟨w, hBw, hcw⟩ := hinhab c
    have hw_mem : w ∈ L := mem_of_nodup_len L hlen hnd w
    have hex_w : ∃ i, ∃ (hi : i < L.length), ((!B (L[i]'hi)) && (comp (L[i]'hi) == c.val)) = true := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw_mem
      exact ⟨i, hi, by simp [hBw, hcw]⟩
    obtain ⟨idx, hidx, hPidx, hmin⟩ := exists_min_index L (fun x => !B x && (comp x == c.val)) hex_w
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hPidx
    have hidx_pos : 1 ≤ idx := by
      by_cases h0 : idx = 0
      · subst h0; rw [hL0, hBu] at hPidx; exact absurd hPidx.1 (by decide)
      · omega
    have hidx_lt : idx < p - 1 := by
      by_cases hlast_eq : idx = p - 1
      · subst hlast_eq; rw [hLlast, hBv] at hPidx; exact absurd hPidx.1 (by decide)
      · omega
    let prev := L[idx - 1]'(by omega)
    have hadj : G.adj prev (L[idx]'hidx) = true := by
      have hE := (isPath_iff_getElem G L).mp hpath (idx - 1) (by omega)
      have heq : L[idx - 1 + 1]'(by omega) = L[idx]'hidx := getElem_congr_idx L _ _ (by omega)
      rwa [heq] at hE
    have hBprev : B prev = true := by
      cases hBp : B prev
      · have hcomp_eq : comp prev = c.val := (hnoedge prev (L[idx]'hidx) hBp hPidx.1 hadj).trans hPidx.2
        have hfalse := hmin (idx - 1) (by omega)
        simp [prev, hBp, hcomp_eq] at hfalse
      · rfl
    have hprev_ne_v : prev ≠ v := by
      intro heq
      have := nodup_getElem_inj hnd (by omega) (by omega) (heq.trans hLlast.symm)
      omega
    refine ⟨prev, hBprev, hprev_ne_v, idx - 1, by omega, rfl, ?_, ?_⟩
    · have heq : L[idx - 1 + 1]'(by omega) = L[idx]'hidx := getElem_congr_idx L _ _ (by omega)
      rw [heq]; exact hPidx.1
    · have heq : L[idx - 1 + 1]'(by omega) = L[idx]'hidx := getElem_congr_idx L _ _ (by omega)
      rw [heq]; exact hPidx.2
  -- Extract injective map f : Fin m → Fin p landing in B \ {v}!
  let f : Fin m → Fin p := fun c => Classical.choose (hentry c)
  have hf_spec : ∀ c : Fin m, B (f c) = true ∧ f c ≠ v ∧
      ∃ i, ∃ (hi : i + 1 < L.length), L[i] = f c ∧ B (L[i + 1]) = false ∧ comp (L[i + 1]) = c.val :=
    fun c => Classical.choose_spec (hentry c)
  have hf_inj : ∀ c1 c2 : Fin m, f c1 = f c2 → c1 = c2 := by
    intro c1 c2 heq
    obtain ⟨_, _, i1, hi1, hL1, _, hc1⟩ := hf_spec c1
    obtain ⟨_, _, i2, hi2, hL2, _, hc2⟩ := hf_spec c2
    have hi_eq : i1 = i2 := nodup_getElem_inj hnd (by omega) (by omega) (hL1.trans (heq.trans hL2.symm))
    subst hi_eq
    exact Fin.ext (hc1.symm.trans hc2)
  -- Image list `(List.finRange m).map f` is Nodup of length m, contained in `(List.finRange p).filter (fun x => B x && (x != v))`!
  let img := (List.finRange m).map f
  have himg_nd : img.Nodup := by
    have hmap_nd : ∀ (l : List (Fin m)), l.Nodup → (l.map f).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hl.2⟩
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        exact hl.1 (hf_inj b a hfb ▸ hb)
    exact hmap_nd (List.finRange m) (List.nodup_finRange m)
  have hle : m ≤ (List.finRange p).countP (fun x => B x && (x != v)) := by
    have h1 : img.countP (fun x => B x && (x != v)) = m := by
      have htot := countP_add_compl_list img (fun x => B x && (x != v))
      have himg_len : img.length = m := by simp [img]
      have hz : img.countP (fun x => !(B x && (x != v))) = 0 := by
        rw [countP_eq_zero_iff]; intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        have ⟨hBc, hne, _⟩ := hf_spec c
        simp [hBc, bne_iff_ne.mpr hne]
      omega
    rw [← h1]
    exact countP_le_of_nodup_subset img (List.finRange p) _ himg_nd (List.nodup_finRange p)
      (fun x _ => List.mem_finRange x)
  have hlt : (List.finRange p).countP (fun x => B x && (x != v)) = card B - 1 := by
    unfold card
    rw [countP_eq_erase_add _ B v (List.nodup_finRange p) (List.mem_finRange v), hBv]
    have h2 : (List.finRange p).countP (fun x => B x && (x != v)) = ((List.finRange p).erase v).countP B := by
      rw [countP_eq_erase_add _ (fun x => B x && (x != v)) v (List.nodup_finRange p) (List.mem_finRange v)]
      simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      apply countP_congr_list; intro x hx
      have hne := ((List.nodup_finRange p).mem_erase_iff.mp hx).1
      simp [bne_iff_ne.mpr hne]
    rw [h2]; simp
  have hBpos : 1 ≤ card B := by
    unfold card
    rw [countP_eq_erase_add _ B v (List.nodup_finRange p) (List.mem_finRange v), hBv]; simp
  omega

/-- If `G - B` has `m ≥ card B + 1` non-empty pairwise non-adjacent parts, then NO vertex
    `u ∈ B` has ANY Hamiltonian path (`hpDeg G u = 0`)! -/
theorem no_hamPath_start_in_cut {p m : Nat} (G : SimpleGraph p)
    (B : Fin p → Bool) (comp : Fin p → Nat)
    (hinhab : ∀ c : Fin m, ∃ v : Fin p, B v = false ∧ comp v = c.val)
    (hnoedge : ∀ x y : Fin p, B x = false → B y = false → G.adj x y = true → comp x = comp y)
    (hm : card B + 1 ≤ m) (u v : Fin p) (hBu : B u = true) :
    ¬ HasHamPath G u v := by
  rintro ⟨L, hlen, hnd, hpath, hhead, _⟩
  have hp_pos : 0 < p := by have := u.isLt; omega
  have hL0 : L[0]'(by omega) = u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead; exact hhead
  have hentry : ∀ c : Fin m, ∃ b : Fin p, B b = true ∧
      ∃ i, ∃ (hi : i + 1 < L.length), L[i] = b ∧ B (L[i + 1]) = false ∧ comp (L[i + 1]) = c.val := by
    intro c
    obtain ⟨w, hBw, hcw⟩ := hinhab c
    have hex_w : ∃ i, ∃ (hi : i < L.length), ((!B (L[i]'hi)) && (comp (L[i]'hi) == c.val)) = true := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_of_nodup_len L hlen hnd w)
      exact ⟨i, hi, by simp [hBw, hcw]⟩
    obtain ⟨idx, hidx, hPidx, hmin⟩ := exists_min_index L (fun x => !B x && (comp x == c.val)) hex_w
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hPidx
    have hidx_pos : 1 ≤ idx := by
      by_cases h0 : idx = 0
      · subst h0; rw [hL0, hBu] at hPidx; exact absurd hPidx.1 (by decide)
      · omega
    let prev := L[idx - 1]'(by omega)
    have hadj : G.adj prev (L[idx]'hidx) = true := by
      have hE := (isPath_iff_getElem G L).mp hpath (idx - 1) (by omega)
      have heq : L[idx - 1 + 1]'(by omega) = L[idx]'hidx := getElem_congr_idx L _ _ (by omega)
      rwa [heq] at hE
    have hBprev : B prev = true := by
      cases hBp : B prev
      · have hcomp_eq : comp prev = c.val := (hnoedge prev (L[idx]'hidx) hBp hPidx.1 hadj).trans hPidx.2
        have hfalse := hmin (idx - 1) (by omega)
        simp [prev, hBp, hcomp_eq] at hfalse
      · rfl
    refine ⟨prev, hBprev, idx - 1, by omega, rfl, ?_, ?_⟩
    · have heq : L[idx - 1 + 1]'(by omega) = L[idx]'hidx := getElem_congr_idx L _ _ (by omega)
      rw [heq]; exact hPidx.1
    · have heq : L[idx - 1 + 1]'(by omega) = L[idx]'hidx := getElem_congr_idx L _ _ (by omega)
      rw [heq]; exact hPidx.2
  let f : Fin m → Fin p := fun c => Classical.choose (hentry c)
  have hf_spec : ∀ c : Fin m, B (f c) = true ∧
      ∃ i, ∃ (hi : i + 1 < L.length), L[i] = f c ∧ B (L[i + 1]) = false ∧ comp (L[i + 1]) = c.val :=
    fun c => Classical.choose_spec (hentry c)
  have hf_inj : ∀ c1 c2 : Fin m, f c1 = f c2 → c1 = c2 := by
    intro c1 c2 heq
    obtain ⟨_, i1, hi1, hL1, _, hc1⟩ := hf_spec c1
    obtain ⟨_, i2, hi2, hL2, _, hc2⟩ := hf_spec c2
    have hi_eq : i1 = i2 := nodup_getElem_inj hnd (by omega) (by omega) (hL1.trans (heq.trans hL2.symm))
    subst hi_eq; exact Fin.ext (hc1.symm.trans hc2)
  let img := (List.finRange m).map f
  have himg_nd : img.Nodup := by
    have hmap_nd : ∀ (l : List (Fin m)), l.Nodup → (l.map f).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hl.2⟩
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        exact hl.1 (hf_inj b a hfb ▸ hb)
    exact hmap_nd (List.finRange m) (List.nodup_finRange m)
  have hle : m ≤ card B := by
    have h1 : img.countP B = m := by
      have htot := countP_add_compl_list img B
      have himg_len : img.length = m := by simp [img]
      have hz : img.countP (fun x => !B x) = 0 := by
        rw [countP_eq_zero_iff]; intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        simp [(hf_spec c).1]
      omega
    rw [← h1]; unfold card
    exact countP_le_of_nodup_subset img (List.finRange p) B himg_nd (List.nodup_finRange p)
      (fun x _ => List.mem_finRange x)
  omega

theorem hpDeg_le_of_cut {p m : Nat} (G : SimpleGraph p)
    (B : Fin p → Bool) (comp : Fin p → Nat)
    (hinhab : ∀ c : Fin m, ∃ v : Fin p, B v = false ∧ comp v = c.val)
    (hnoedge : ∀ x y : Fin p, B x = false → B y = false → G.adj x y = true → comp x = comp y)
    (hm : card B ≤ m) (u : Fin p) (hBu : B u = true) :
    hpDeg G u ≤ p - card B := by
  unfold hpDeg
  have hle : (List.finRange p).countP (fun v => propBool (u ≠ v ∧ HasHamPath G u v)) ≤
      (List.finRange p).countP (fun v => !B v) := by
    apply countP_mono_list; intro v _ hv
    have ⟨_, hhp⟩ := propBool_eq_true.mp hv
    cases hBv : B v
    · rfl
    · exact absurd hhp (no_hamPath_both_in_cut G B comp hinhab hnoedge hm u v hBu hBv)
  have htot : card B + (List.finRange p).countP (fun v => !B v) = p := by
    unfold card; rw [countP_add_compl_list, List.length_finRange]
  omega

theorem hpDeg_zero_of_cut {p m : Nat} (G : SimpleGraph p)
    (B : Fin p → Bool) (comp : Fin p → Nat)
    (hinhab : ∀ c : Fin m, ∃ v : Fin p, B v = false ∧ comp v = c.val)
    (hnoedge : ∀ x y : Fin p, B x = false → B y = false → G.adj x y = true → comp x = comp y)
    (hm : card B + 1 ≤ m) (u : Fin p) (hBu : B u = true) :
    hpDeg G u = 0 := by
  unfold hpDeg
  rw [countP_eq_zero_iff]; intro v _
  exact propBool_eq_false.mpr (fun ⟨_, hhp⟩ => no_hamPath_start_in_cut G B comp hinhab hnoedge hm u v hBu hhp)

/-! ## Section 6: Exact Lower Bounds (`hendry_lower_bound_G2` & `hendry_lower_bound_G1`) -/

theorem two_mul_sq (x : Nat) : 2 * x * (2 * x) = 4 * (x * x) := by
  calc 2 * x * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc ..
    _ = 2 * (2 * (x * x)) := congrArg (2 * ·) (Nat.mul_left_comm x 2 x)
    _ = 4 * (x * x) := by omega

theorem mul_pred_add (r : Nat) (hr : 1 ≤ r) : r * (r - 1) + r = r * r := by
  calc r * (r - 1) + r = r * (r - 1) + r * 1 := by rw [Nat.mul_one]
    _ = r * ((r - 1) + 1) := (Nat.mul_add r (r - 1) 1).symm
    _ = r * r := congrArg (r * ·) (by omega)

theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  unfold choose2
  have heven : n * (n - 1) % 2 = 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        have hstep : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        simp only [Nat.add_sub_cancel] at ih ⊢
        omega
  omega

theorem clique_isPath {p : Nat} (G : SimpleGraph p) (L : List (Fin p))
    (hnd : L.Nodup) (hcl : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.adj x y = true) : IsPath G L := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases t with
    | nil => trivial
    | cons b r =>
      refine ⟨hcl a (List.mem_cons_self ..) b (List.mem_cons_of_mem a (List.mem_cons_self ..))
        (fun h => hnd.1 (h ▸ List.mem_cons_self ..)), ?_⟩
      exact ih hnd.2 (fun x hx y hy => hcl x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

theorem countP_lt_finRange (p k : Nat) (hk : k ≤ p) :
    (List.finRange p).countP (fun v : Fin p => decide (v.val < k)) = k := by
  have hgen : ∀ (n m : Nat) (hnm : m ≤ n),
      (List.finRange n).countP (fun v : Fin n => decide (v.val < m)) = m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0; rfl
    | succ n ih =>
      intro m hm
      rw [List.finRange_succ, List.countP_cons, List.countP_map]
      cases m with
      | zero =>
        simp only [Fin.val_zero, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [countP_eq_zero_iff]; intro v _
        change decide ((Fin.succ v).val < 0) = false
        exact decide_eq_false (Nat.not_lt_zero _)
      | succ m' =>
        simp only [Fin.val_zero, Nat.zero_lt_succ, decide_true, ↓reduceIte]
        have hcongr : (List.finRange n).countP (fun v : Fin n => decide ((Fin.succ v).val < m' + 1)) =
            (List.finRange n).countP (fun v : Fin n => decide (v.val < m')) := by
          apply countP_congr; intro v
          simp only [Fin.val_succ]
          by_cases h : v.val < m'
          · rw [decide_eq_true h, decide_eq_true (show v.val + 1 < m' + 1 by omega)]
          · rw [decide_eq_false h, decide_eq_false (show ¬(v.val + 1 < m' + 1) by omega)]
        rw [show (fun x => decide (x.val < m' + 1)) ∘ Fin.succ = (fun v : Fin n => decide ((Fin.succ v).val < m' + 1)) from rfl]
        rw [hcongr, ih m' (by omega)]
  exact hgen p k hk

theorem countP_range_finRange (p lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ p) :
    (List.finRange p).countP (fun v : Fin p => decide (lo ≤ v.val ∧ v.val < hi)) = hi - lo := by
  have hsp := countP_split_list (List.finRange p) (fun v : Fin p => decide (v.val < hi)) (fun v : Fin p => decide (v.val < lo))
  have h1 : (List.finRange p).countP (fun v : Fin p => decide (v.val < hi) && decide (v.val < lo)) = lo := by
    rw [countP_congr _ (fun v : Fin p => decide (v.val < lo)) (fun v => by
      by_cases h1 : v.val < lo <;> by_cases h2 : v.val < hi <;> simp_all <;> omega)]
    exact countP_lt_finRange p lo (by omega)
  have h2 : (List.finRange p).countP (fun v : Fin p => decide (v.val < hi) && !decide (v.val < lo)) =
      (List.finRange p).countP (fun v : Fin p => decide (lo ≤ v.val ∧ v.val < hi)) := by
    apply countP_congr; intro v
    by_cases h1 : v.val < lo <;> by_cases h2 : v.val < hi <;> simp_all <;> omega
  have h3 := countP_lt_finRange p hi hhi
  omega

theorem sum_map_if_finRange {p : Nat} (S : Fin p → Bool) (c : Nat) :
    ((List.finRange p).map (fun v => if S v then c else 0)).sum = card S * c :=
  sum_map_if_const (List.finRange p) S c

theorem hpDeg_le_pred {p : Nat} (G : SimpleGraph p) (u : Fin p) : hpDeg G u ≤ p - 1 := by
  unfold hpDeg
  have hle : (List.finRange p).countP (fun v => propBool (u ≠ v ∧ HasHamPath G u v)) ≤
      (List.finRange p).countP (fun v => v != u) := by
    apply countP_mono_list; intro v _ hv
    have hne := (propBool_eq_true.mp hv).1
    exact bne_iff_ne.mpr (Ne.symm hne)
  have htot := countP_add_compl_list (List.finRange p) (fun v => v != u)
  have h1 : (List.finRange p).countP (fun v => !(v != u)) = 1 := by
    rw [countP_congr _ (fun v => v == u) (fun v => by
      by_cases h : v = u
      · subst h; simp
      · simp [beq_false_of_ne h, bne_iff_ne.mpr h])]
    exact countP_eq_singleton_one (List.finRange p) u (List.nodup_finRange p) (List.mem_finRange u)
  rw [List.length_finRange] at htot; omega

/-- Exact Clique-Cover Join Theorem (boundary `paths.length = card B`):
    If `B` is universal of size `b ≥ 1`, and `paths` is a partition of `V \ B` into `b`
    non-empty cliques, then:
    (1) Every `u ∈ B` and `v ∉ B` has a Hamiltonian `u, v`-path,
    (2) Every distinct `u, v ∉ B` have a Hamiltonian `u, v`-path! -/
theorem clique_cover_join_exact {p : Nat} (G : SimpleGraph p)
    (B : Fin p → Bool)
    (huniv : ∀ b : Fin p, B b = true → ∀ v : Fin p, b ≠ v → G.adj b v = true)
    (paths : List (List (Fin p)))
    (hpaths_cl : ∀ P ∈ paths, P ≠ [] ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → G.adj x y = true)
    (hpaths_nd : paths.flatten.Nodup)
    (hpaths_cover : ∀ v : Fin p, v ∈ paths.flatten ↔ B v = false)
    (hsize : paths.length = card B)
    (hB_pos : 1 ≤ card B) :
    (∀ u v : Fin p, B u = true → B v = false → HasHamPath G u v) ∧
    (∀ u v : Fin p, u ≠ v → B u = false → B v = false → HasHamPath G u v) := by
  let bs := (List.finRange p).filter B
  have hbs_nd : bs.Nodup := (List.nodup_finRange p).filter B
  have hbs_mem : ∀ v : Fin p, v ∈ bs ↔ B v = true := fun v => by simp [bs, List.mem_finRange]
  have hbs_len : bs.length = card B := filter_length_eq_countP (List.finRange p) B
  have hflat_len : paths.flatten.length + bs.length = p := by
    have hdisj : ∀ x ∈ paths.flatten, ∀ y ∈ bs, x ≠ y := by
      intro x hx y hy heq; subst heq
      have h1 := (hpaths_cover x).mp hx; have h2 := (hbs_mem x).mp hy
      rw [h1] at h2; exact absurd h2 (by decide)
    have hnd_all : (paths.flatten ++ bs).Nodup := List.nodup_append.mpr ⟨hpaths_nd, hbs_nd, hdisj⟩
    have hmem_all : ∀ x : Fin p, x ∈ paths.flatten ++ bs := fun x => by
      cases hBx : B x
      · exact List.mem_append_left _ ((hpaths_cover x).mpr hBx)
      · exact List.mem_append_right _ ((hbs_mem x).mpr hBx)
    have hlen_all : (paths.flatten ++ bs).length = p := by
      have h1 := countP_eq_of_nodup_equiv (paths.flatten ++ bs) (List.finRange p) (fun _ => true)
        hnd_all (List.nodup_finRange p) (fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem_all x⟩)
      simp only [List.countP_true, List.length_finRange] at h1; exact h1
    simpa [List.length_append] using hlen_all
  have hpath_nd_of_mem : ∀ P ∈ paths, P.Nodup := by
    intro P hP
    obtain ⟨p1, p2, hp_eq⟩ := mem_split_list hP
    have hnd := hpaths_nd
    rw [hp_eq] at hnd
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  constructor
  · -- Part 1: B u = true, B v = false
    intro u v hBu hBv
    obtain ⟨p1, p2, P, hp_eq, hvP⟩ := mem_flatten_split ((hpaths_cover v).mpr hBv)
    have hP_in : P ∈ paths := by rw [hp_eq]; simp
    have hP_nd : P.Nodup := hpath_nd_of_mem P hP_in
    have hP_cl := (hpaths_cl P hP_in).2
    let P_end := P.erase v ++ [v]
    have hPend_nd : P_end.Nodup := by
      rw [List.nodup_append]
      exact ⟨hP_nd.erase v, by simp, fun x hx y hy heq => by
        simp only [List.mem_singleton] at hy; subst hy; subst heq
        exact (hP_nd.mem_erase_iff.mp hx).1 rfl⟩
    have hPend_mem : ∀ x, x ∈ P_end ↔ x ∈ P := fun x => by
      simp only [P_end, List.mem_append, List.mem_singleton, hP_nd.mem_erase_iff]
      by_cases h : x = v
      · subst h; simp [hvP]
      · simp [h]
    have hPend_len : P_end.length = P.length := by
      simp only [P_end, List.length_append, List.length_singleton, List.length_erase_of_mem hvP]
      have : 0 < P.length := by cases hP : P with | nil => exact absurd hP (hpaths_cl P hP_in).1 | cons _ _ => simp
      omega
    have hPend_path : IsPath G P_end := clique_isPath G P_end hPend_nd (fun x hx y hy => hP_cl x ((hPend_mem x).mp hx) y ((hPend_mem y).mp hy))
    have hPend_ne : P_end ≠ [] := by intro h; have := congrArg List.length h; simp [P_end] at this
    have hPend_last : P_end.getLast? = some v := by
      simp only [P_end, getLast?_append_of_ne_nil (P.erase v) [v] (by simp), List.getLast?_singleton]
    let pieces := (p1 ++ p2) ++ [P_end]
    let bs_rem := bs.erase u
    have hu_bs : u ∈ bs := (hbs_mem u).mpr hBu
    have hbs_rem_len : bs_rem.length = card B - 1 := by rw [List.length_erase_of_mem hu_bs, hbs_len]
    have hpieces_len : pieces.length ≤ bs_rem.length + 1 := by
      have hp_len : paths.length = p1.length + p2.length + 1 := by
        have := congrArg List.length hp_eq; simp at this; omega
      simp only [pieces, List.length_append, List.length_singleton]; omega
    have hpieces_flat_len : pieces.flatten.length = paths.flatten.length := by
      have h1 := congrArg (fun ll => ll.flatten.length) hp_eq
      simp only [pieces, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at h1 ⊢
      omega
    have hpieces_mem : ∀ x, x ∈ pieces.flatten ↔ x ∈ paths.flatten := fun x => by
      have h1 : x ∈ paths.flatten ↔ x ∈ p1.flatten ∨ x ∈ P ∨ x ∈ p2.flatten := by
        rw [hp_eq]; simp
      simp only [pieces, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, hPend_mem, h1]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
             fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)⟩
    have hpieces_nd : pieces.flatten.Nodup :=
      nodup_of_cover_len pieces.flatten paths.flatten hpaths_nd
        (fun z hz => (hpieces_mem z).mpr hz) (by omega)
    have hnd_pb : (pieces.flatten ++ bs_rem).Nodup := by
      rw [List.nodup_append]
      refine ⟨hpieces_nd, hbs_nd.erase u, fun x hx y hy heq => ?_⟩
      subst heq
      have h1 := (hpaths_cover x).mp ((hpieces_mem x).mp hx)
      have h2 := (hbs_mem x).mp (hbs_nd.mem_erase_iff.mp hy).2
      rw [h1] at h2; exact absurd h2 (by decide)
    have hpieces_ok : ∀ Q ∈ pieces, Q ≠ [] ∧ IsPath G Q := by
      intro Q hQ
      simp only [pieces, List.mem_append, List.mem_singleton] at hQ
      rcases hQ with (h1 | h2) | rfl
      · have hQ_in : Q ∈ paths := by rw [hp_eq]; simp [h1]
        exact ⟨(hpaths_cl Q hQ_in).1, clique_isPath G Q (hpath_nd_of_mem Q hQ_in) (hpaths_cl Q hQ_in).2⟩
      · have hQ_in : Q ∈ paths := by rw [hp_eq]; simp [h2]
        exact ⟨(hpaths_cl Q hQ_in).1, clique_isPath G Q (hpath_nd_of_mem Q hQ_in) (hpaths_cl Q hQ_in).2⟩
      · exact ⟨hPend_ne, hPend_path⟩
    let W := weavePrefix pieces bs_rem
    let L := u :: W
    have hW_ne : W ≠ [] := by
      intro h0
      have hl : W.length = pieces.flatten.length + bs_rem.length := weavePrefix_length pieces bs_rem
      rw [h0] at hl
      have hpe : 0 < P_end.length := by simp [P_end]
      have hge : P_end.length ≤ pieces.flatten.length := by
        simp only [pieces, List.flatten_append, List.flatten_cons, List.flatten_nil, List.length_append]; omega
      simp only [List.length_nil] at hl; omega
    have hL_len : L.length = p := by
      simp only [L, List.length_cons, W, weavePrefix_length, hpieces_flat_len, hbs_rem_len]; omega
    have hL_nd : L.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, weavePrefix_nodup pieces bs_rem hnd_pb⟩
      intro huW; rw [weavePrefix_mem] at huW
      rcases huW with huP | huB
      · have := (hpaths_cover u).mp ((hpieces_mem u).mp huP)
        rw [hBu] at this; exact absurd this (by decide)
      · exact (hbs_nd.mem_erase_iff.mp huB).1 rfl
    have hL_path : IsPath G L := by
      have hW_path : IsPath G W :=
        weavePrefix_isPath G pieces bs_rem hpieces_ok
          (fun b hb x hne => huniv b ((hbs_mem b).mp (hbs_nd.mem_erase_iff.mp hb).2) x hne)
          hpieces_len hnd_pb
      change IsPath G ([u] ++ W)
      apply isPath_append G [u] W trivial hW_path
      intro a b ha hb
      simp only [List.getLast?_singleton, Option.some.injEq] at ha; subst ha
      have hb_mem : b ∈ W := List.mem_of_head? hb
      exact huniv u hBu b (fun h => by subst h; exact (List.nodup_cons.mp hL_nd).1 hb_mem)
    have hL_last : L.getLast? = some v := by
      change ([u] ++ W).getLast? = some v
      rw [getLast?_append_of_ne_nil [u] W hW_ne]
      exact (weavePrefix_last (p1 ++ p2) P_end bs_rem hPend_ne hpieces_len).trans hPend_last
    exact ⟨L, hL_len, hL_nd, hL_path, rfl, hL_last⟩
  · -- Part 2: u ≠ v, B u = false, B v = false
    intro u v huv hBu hBv
    obtain ⟨p1, p2, Pu, hp_eq, huPu⟩ := mem_flatten_split ((hpaths_cover u).mpr hBu)
    have hPu_in : Pu ∈ paths := by rw [hp_eq]; simp
    have hPu_nd : Pu.Nodup := hpath_nd_of_mem Pu hPu_in
    have hPu_cl := (hpaths_cl Pu hPu_in).2
    -- Helper: given a rearrangement `pieces` of `paths.flatten` with `pieces.length ≤ card B + 1`,
    -- `pieces = P_start :: mid ++ [P_end]` (`P_start` starts with `u`, `P_end` ends with `v`):
    -- `weavePrefix pieces bs` is a Hamiltonian `u, v`-path!
    have hfinish : ∀ (P_start P_end : List (Fin p)) (mid : List (List (Fin p))),
        let pieces := P_start :: (mid ++ [P_end])
        P_start.head? = some u → P_end.getLast? = some v →
        (∀ Q ∈ pieces, Q ≠ [] ∧ IsPath G Q) →
        (∀ x, x ∈ pieces.flatten ↔ x ∈ paths.flatten) →
        pieces.flatten.length = paths.flatten.length →
        pieces.length ≤ card B + 1 →
        HasHamPath G u v := by
      intro P_start P_end mid pieces hst hen hpok hpmem hplen hpsize
      have hpieces_nd : pieces.flatten.Nodup :=
        nodup_of_cover_len pieces.flatten paths.flatten hpaths_nd
          (fun z hz => (hpmem z).mpr hz) (by omega)
      have hnd_pb : (pieces.flatten ++ bs).Nodup := by
        rw [List.nodup_append]
        refine ⟨hpieces_nd, hbs_nd, fun x hx y hy heq => ?_⟩
        subst heq
        have h1 := (hpaths_cover x).mp ((hpmem x).mp hx)
        have h2 := (hbs_mem x).mp hy
        rw [h1] at h2; exact absurd h2 (by decide)
      let W := weavePrefix pieces bs
      have hW_len : W.length = p := by
        simp only [W, weavePrefix_length, hplen]; omega
      have hW_nd : W.Nodup := weavePrefix_nodup pieces bs hnd_pb
      have hW_path : IsPath G W :=
        weavePrefix_isPath G pieces bs hpok
          (fun b hb x hne => huniv b ((hbs_mem b).mp hb) x hne) (by omega) hnd_pb
      have hW_head : W.head? = some u := by
        cases hbs_eq : bs with
        | nil =>
          have : bs.length = 0 := by rw [hbs_eq]; rfl
          omega
        | cons b bs' =>
          cases hmeq : mid ++ [P_end] with
          | nil => have := congrArg List.length hmeq; simp at this
          | cons Q rest =>
            have hPs_ne : P_start ≠ [] := (hpok P_start (List.mem_cons_self ..)).1
            have : W = weavePrefix (P_start :: Q :: rest) (b :: bs') := by
              simp only [W, pieces, hbs_eq, hmeq]
            rw [this, weavePrefix_head P_start Q rest b bs' hPs_ne, hst]
      have hW_last : W.getLast? = some v := by
        have hPe_ne : P_end ≠ [] := (hpok P_end (by simp [pieces])).1
        have hpeq : pieces = (P_start :: mid) ++ [P_end] := rfl
        rw [show W = weavePrefix ((P_start :: mid) ++ [P_end]) bs from rfl]
        exact (weavePrefix_last (P_start :: mid) P_end bs hPe_ne (by rw [← hpeq]; omega)).trans hen
      exact ⟨W, hW_len, hW_nd, hW_path, hW_head, hW_last⟩
    by_cases hvPu : v ∈ Pu
    · -- Same clique Pu: split into [u] and ((Pu.erase u).erase v) ++ [v]!
      let P_start := [u]
      let P_end := ((Pu.erase u).erase v) ++ [v]
      have hv_er : v ∈ Pu.erase u := hPu_nd.mem_erase_iff.mpr ⟨Ne.symm huv, hvPu⟩
      have hPe_nd : P_end.Nodup := by
        rw [List.nodup_append]
        exact ⟨(hPu_nd.erase u).erase v, by simp, fun x hx y hy heq => by
          simp only [List.mem_singleton] at hy; subst hy; subst heq
          exact ((hPu_nd.erase u).mem_erase_iff.mp hx).1 rfl⟩
      have hPe_sub : ∀ x, x ∈ P_end → x ∈ Pu := fun x hx => by
        simp only [P_end, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (hPu_nd.mem_erase_iff.mp ((hPu_nd.erase u).mem_erase_iff.mp hx).2).2
        · exact hvPu
      have hPe_path : IsPath G P_end :=
        clique_isPath G P_end hPe_nd (fun x hx y hy => hPu_cl x (hPe_sub x hx) y (hPe_sub y hy))
      have hPe_len : P_end.length + 1 = Pu.length := by
        simp only [P_end, List.length_append, List.length_singleton,
          List.length_erase_of_mem hv_er, List.length_erase_of_mem huPu]
        have h2 : 2 ≤ Pu.length := by
          have : 0 < (Pu.erase u).length := by
            cases h : Pu.erase u with | nil => rw [h] at hv_er; cases hv_er | cons _ _ => simp
          rw [List.length_erase_of_mem huPu] at this; omega
        omega
      apply hfinish P_start P_end (p1 ++ p2) rfl
        (by simp [P_end, getLast?_append_of_ne_nil _ [v] (by simp)])
      · intro Q hQ
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | (h1 | h2) | rfl
        · exact ⟨by simp [P_start], trivial⟩
        · have hQ_in : Q ∈ paths := by rw [hp_eq]; simp [h1]
          exact ⟨(hpaths_cl Q hQ_in).1, clique_isPath G Q (hpath_nd_of_mem Q hQ_in) (hpaths_cl Q hQ_in).2⟩
        · have hQ_in : Q ∈ paths := by rw [hp_eq]; simp [h2]
          exact ⟨(hpaths_cl Q hQ_in).1, clique_isPath G Q (hpath_nd_of_mem Q hQ_in) (hpaths_cl Q hQ_in).2⟩
        · exact ⟨by intro h; have := congrArg List.length h; simp [P_end] at this, hPe_path⟩
      · intro x
        have h1 : x ∈ paths.flatten ↔ x ∈ p1.flatten ∨ x ∈ Pu ∨ x ∈ p2.flatten := by
          rw [hp_eq]; simp
        simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
          List.mem_append, P_start, List.mem_singleton, h1]
        constructor
        · rintro (rfl | (h | h) | h)
          · exact Or.inr (Or.inl huPu)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl (hPe_sub x h))
        · rintro (h | h | h)
          · exact Or.inr (Or.inl (Or.inl h))
          · by_cases hxu : x = u
            · exact Or.inl hxu
            · by_cases hxv : x = v
              · exact Or.inr (Or.inr (by simp [P_end, hxv]))
              · exact Or.inr (Or.inr (List.mem_append_left _ (((hPu_nd.erase u).mem_erase_iff).mpr ⟨hxv, hPu_nd.mem_erase_iff.mpr ⟨hxu, h⟩⟩)))
          · exact Or.inr (Or.inl (Or.inr h))
      · have h1 := congrArg (fun ll => ll.flatten.length) hp_eq
        simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
          List.length_append, P_start, List.length_singleton] at h1 ⊢
        omega
      · have h1 := congrArg List.length hp_eq
        simp only [List.length_cons, List.length_append] at h1 ⊢
        omega
    · -- Different cliques Pu ≠ Pv: reorder Pu to start with u, Pv to end with v!
      have hv_rest : v ∈ (p1 ++ p2).flatten := by
        have hv_all := (hpaths_cover v).mpr hBv
        rw [hp_eq] at hv_all
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hv_all ⊢
        rcases hv_all with (h | h) | h
        · exact Or.inl h
        · exact absurd h hvPu
        · exact Or.inr h
      obtain ⟨q1, q2, Pv, hq_eq, hvPv⟩ := mem_flatten_split hv_rest
      have hPv_in : Pv ∈ paths := by
        rw [hp_eq]
        have : Pv ∈ p1 ++ p2 := by rw [hq_eq]; simp
        rcases List.mem_append.mp this with h | h <;> simp [h]
      have hPv_nd : Pv.Nodup := hpath_nd_of_mem Pv hPv_in
      have hPv_cl := (hpaths_cl Pv hPv_in).2
      let P_start := u :: Pu.erase u
      let P_end := Pv.erase v ++ [v]
      have hPs_nd : P_start.Nodup := List.nodup_cons.mpr ⟨fun h => (hPu_nd.mem_erase_iff.mp h).1 rfl, hPu_nd.erase u⟩
      have hPs_mem : ∀ x, x ∈ P_start ↔ x ∈ Pu := fun x => by
        simp only [P_start, List.mem_cons, hPu_nd.mem_erase_iff]
        by_cases h : x = u
        · subst h; simp [huPu]
        · simp [h]
      have hPs_len : P_start.length = Pu.length := by
        simp only [P_start, List.length_cons, List.length_erase_of_mem huPu]
        have : 0 < Pu.length := by cases h : Pu with | nil => exact absurd h (hpaths_cl Pu hPu_in).1 | cons _ _ => simp
        omega
      have hPs_path : IsPath G P_start :=
        clique_isPath G P_start hPs_nd (fun x hx y hy => hPu_cl x ((hPs_mem x).mp hx) y ((hPs_mem y).mp hy))
      have hPe_nd : P_end.Nodup := by
        rw [List.nodup_append]
        exact ⟨hPv_nd.erase v, by simp, fun x hx y hy heq => by
          simp only [List.mem_singleton] at hy; subst hy; subst heq
          exact (hPv_nd.mem_erase_iff.mp hx).1 rfl⟩
      have hPe_mem : ∀ x, x ∈ P_end ↔ x ∈ Pv := fun x => by
        simp only [P_end, List.mem_append, List.mem_singleton, hPv_nd.mem_erase_iff]
        by_cases h : x = v
        · subst h; simp [hvPv]
        · simp [h]
      have hPe_len : P_end.length = Pv.length := by
        simp only [P_end, List.length_append, List.length_singleton, List.length_erase_of_mem hvPv]
        have : 0 < Pv.length := by cases h : Pv with | nil => exact absurd h (hpaths_cl Pv hPv_in).1 | cons _ _ => simp
        omega
      have hPe_path : IsPath G P_end :=
        clique_isPath G P_end hPe_nd (fun x hx y hy => hPv_cl x ((hPe_mem x).mp hx) y ((hPe_mem y).mp hy))
      apply hfinish P_start P_end (q1 ++ q2) rfl
        (by simp [P_end, getLast?_append_of_ne_nil _ [v] (by simp)])
      · intro Q hQ
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | (h1 | h2) | rfl
        · exact ⟨by simp [P_start], hPs_path⟩
        · have hQ_in : Q ∈ paths := by
            have : Q ∈ p1 ++ p2 := by rw [hq_eq]; simp [h1]
            rw [hp_eq]; rcases List.mem_append.mp this with h | h <;> simp [h]
          exact ⟨(hpaths_cl Q hQ_in).1, clique_isPath G Q (hpath_nd_of_mem Q hQ_in) (hpaths_cl Q hQ_in).2⟩
        · have hQ_in : Q ∈ paths := by
            have : Q ∈ p1 ++ p2 := by rw [hq_eq]; simp [h2]
            rw [hp_eq]; rcases List.mem_append.mp this with h | h <;> simp [h]
          exact ⟨(hpaths_cl Q hQ_in).1, clique_isPath G Q (hpath_nd_of_mem Q hQ_in) (hpaths_cl Q hQ_in).2⟩
        · exact ⟨by intro h; have := congrArg List.length h; simp [P_end] at this, hPe_path⟩
      · intro x
        have h1 : x ∈ paths.flatten ↔ x ∈ Pu ∨ x ∈ (p1 ++ p2).flatten := by
          rw [hp_eq]; simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
          exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
                 fun h => by rcases h with h | h | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩
        have h2 : x ∈ (p1 ++ p2).flatten ↔ x ∈ q1.flatten ∨ x ∈ Pv ∨ x ∈ q2.flatten := by
          rw [hq_eq]; simp
        have h3 : x ∈ (P_start :: (q1 ++ q2 ++ [P_end])).flatten ↔ x ∈ Pu ∨ x ∈ q1.flatten ∨ x ∈ q2.flatten ∨ x ∈ Pv := by
          simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
            List.mem_append, hPs_mem, hPe_mem]
          exact ⟨fun h => by rcases h with h | (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)),
                 fun h => by rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl (Or.inl h)); exact Or.inr (Or.inl (Or.inr h)); exact Or.inr (Or.inr h)⟩
        rw [h3, h1, h2]
        exact ⟨fun h => by rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)),
               fun h => by rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))⟩
      · have h1 := congrArg (fun ll => ll.flatten.length) hp_eq
        have h2 := congrArg (fun ll => ll.flatten.length) hq_eq
        simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil, List.length_append] at h1 h2 ⊢
        omega
      · have h1 := congrArg List.length hp_eq
        have h2 := congrArg List.length hq_eq
        simp only [List.length_cons, List.length_append] at h1 h2 ⊢
        omega

/-- Hendry's extremal graph `G_2(p, s) = K_{p-s} + (\bar{K}_{p-s-1} ∪ K_{2s-p+1})`
    for `2 ≤ s ≤ p - 1` and `p ≤ 2 * s`.
    Vertex layout: `A = [0, q-1)`, `C = [q-1, s)`, `B = [s, p)` where `q = p - s`. -/
def hendryG2 (p s : Nat) : SimpleGraph p where
  adj u v :=
    let q := p - s
    (u != v) && !((u.val < q - 1 && v.val < s) || (v.val < q - 1 && u.val < s))
  irrefl v := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp only [bne_iff_ne.mpr h, bne_iff_ne.mpr (Ne.symm h), Bool.true_and]
      rw [Bool.or_comm]

theorem hendryG2_edgeCount (p s : Nat) (hs : 2 ≤ s) (hsp : s ≤ p - 1) (hp2s : p ≤ 2 * s) :
    edgeCount (hendryG2 p s) = hendrysF2 p s := by
  let q := p - s
  let H := complGraph (hendryG2 p s)
  have hdegH : ∀ u : Fin p,
      degG H u = (if u.val < q - 1 then s - 1 else 0) +
                 (if q - 1 ≤ u.val ∧ u.val < s then q - 1 else 0) := by
    intro u
    unfold degG
    by_cases huA : u.val < q - 1
    · have hu_notC : ¬(q - 1 ≤ u.val ∧ u.val < s) := by omega
      simp only [huA, ↓reduceIte, hu_notC, Nat.add_zero]
      have hcongr : (List.finRange p).countP (fun v => H.adj u v) =
          (List.finRange p).countP (fun v => decide (v.val < s) && (v != u)) := by
        apply countP_congr; intro v
        simp only [H, complGraph, hendryG2, Bool.not_and, Bool.not_not]
        by_cases huv : u = v
        · subst huv; simp
        · have h1 : (u != v) = true := bne_iff_ne.mpr huv
          have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm huv)
          have hlt : u.val < p - s - 1 := huA
          have hls : u.val < s := by omega
          by_cases hv : v.val < s
          · simp [h1, h2, hlt, hls, hv]
          · have hv_notA : ¬(v.val < p - s - 1) := by omega
            simp [h1, h2, hlt, hls, hv, hv_notA]
      rw [hcongr]
      have hlt_s := countP_lt_finRange p s (by omega)
      rw [countP_eq_erase_add _ (fun v : Fin p => decide (v.val < s)) u (List.nodup_finRange p) (List.mem_finRange u)] at hlt_s
      rw [countP_eq_erase_add _ (fun v : Fin p => decide (v.val < s) && (v != u)) u (List.nodup_finRange p) (List.mem_finRange u)]
      have hus : decide (u.val < s) = true := by simp; omega
      simp only [hus, ↓reduceIte, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, Nat.add_zero] at hlt_s ⊢
      have heq : ((List.finRange p).erase u).countP (fun v : Fin p => decide (v.val < s) && (v != u)) =
          ((List.finRange p).erase u).countP (fun v : Fin p => decide (v.val < s)) := by
        apply countP_congr_list; intro v hv
        have hne := ((List.nodup_finRange p).mem_erase_iff.mp hv).1
        simp [bne_iff_ne.mpr hne]
      rw [heq]; omega
    · by_cases huC : u.val < s
      · have hC : q - 1 ≤ u.val ∧ u.val < s := ⟨by omega, huC⟩
        have huA' : ¬(u.val < p - s - 1) := huA
        simp only [huA, ↓reduceIte, hC, Nat.zero_add]
        have hcongr : (List.finRange p).countP (fun v => H.adj u v) =
            (List.finRange p).countP (fun v => decide (v.val < q - 1)) := by
          apply countP_congr; intro v
          simp only [H, complGraph, hendryG2]
          by_cases hv : v.val < p - s - 1
          · have huv : u ≠ v := fun h => by subst h; omega
            simp [bne_iff_ne.mpr huv, huA', huC, hv, q]
          · by_cases huv : u = v
            · subst huv; simp [hv, q]
            · simp [bne_iff_ne.mpr huv, huA', huC, hv, q]
        rw [hcongr]
        exact countP_lt_finRange p (q - 1) (by omega)
      · have hu_notC : ¬(q - 1 ≤ u.val ∧ u.val < s) := by omega
        have huA' : ¬(u.val < p - s - 1) := huA
        simp only [huA, ↓reduceIte, hu_notC, Nat.add_zero]
        rw [countP_eq_zero_iff]; intro v _
        simp only [H, complGraph, hendryG2]
        by_cases huv : u = v
        · subst huv; simp
        · simp [bne_iff_ne.mpr huv, huA', huC]
  have hsum : 2 * edgeCount H = (q - 1) * (s - 1) + (s - (q - 1)) * (q - 1) := by
    rw [two_mul_edgeCount H]
    have h1 : ((List.finRange p).map (fun u => degG H u)).sum =
        ((List.finRange p).map (fun u => if decide (u.val < q - 1) then s - 1 else 0)).sum +
        ((List.finRange p).map (fun u => if decide (q - 1 ≤ u.val ∧ u.val < s) then q - 1 else 0)).sum := by
      rw [← sum_map_add]
      apply congrArg List.sum; apply List.map_congr_left; intro u _
      rw [hdegH u]
      by_cases h1 : u.val < q - 1 <;> by_cases h2 : q - 1 ≤ u.val ∧ u.val < s <;> simp [h1, h2]
    rw [h1, sum_map_if_finRange, sum_map_if_finRange]
    unfold card
    rw [countP_lt_finRange p (q - 1) (by omega), countP_range_finRange p (q - 1) s (by omega) (by omega)]
  have hcomp := edgeCount_add_compl (hendryG2 p s)
  have hcp := two_mul_choose2 p
  have hcs := two_mul_choose2 s
  have hcq := two_mul_choose2 q
  unfold hendrysF2
  -- Expand 2 * hendrysF2 p s + 2 * edgeCount H = p * (p - 1) using q = p - s!
  have hmul : (q - 1) * (s - 1) + (s - (q - 1)) * (q - 1) + (s * (s - 1) + 2 * (q * (q - 1)) + 2 * s) = p * (p - 1) := by
    have hp_eq : p = s + q := by omega
    rw [hp_eq]
    have hq1 : 1 ≤ q := by omega
    have h1 : (q - 1) * (s - 1) + (s - (q - 1)) * (q - 1) = (q - 1) * (2 * s - q) := by
      rw [Nat.mul_comm (s - (q - 1)) (q - 1), ← Nat.mul_add]
      congr 1; omega
    rw [h1]
    -- Now: (q - 1) * (2 * s - q) + s * (s - 1) + 2 * (q * (q - 1)) + 2 * s = (s + q) * (s + q - 1)
    -- Rewrite in terms of q' = q - 1 (so q = q' + 1) and s' = s - q' - 1 (so s = q' + 1 + s') to eliminate ALL subtraction!
    let q' := q - 1
    let d := s - q
    have hq_eq : q = q' + 1 := by omega
    have hs_eq : s = q' + 1 + d := by omega
    rw [hq_eq, hs_eq]
    have hsub1 : q' + 1 - 1 = q' := by omega
    have hsub2 : 2 * (q' + 1 + d) - (q' + 1) = q' + 1 + 2 * d := by omega
    have hsub3 : q' + 1 + d - 1 = q' + d := by omega
    have hsub4 : q' + 1 + d + (q' + 1) - 1 = 2 * q' + 1 + d := by omega
    rw [hsub1, hsub2, hsub3, hsub4]
    -- Pure polynomial identity in q' and d (zero subtraction!):
    have poly1 : q' * (q' + 1 + 2 * d) = q' * q' + q' + 2 * (q' * d) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm q' 2, Nat.mul_assoc]
    have poly2 : (q' + 1 + d) * (q' + d) = q' * q' + 2 * (q' * d) + d * d + q' + d := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_comm d q']; omega
    have poly3 : 2 * ((q' + 1) * q') = 2 * (q' * q') + 2 * q' := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have poly4 : (q' + 1 + d + (q' + 1)) * (2 * q' + 1 + d) =
        4 * (q' * q') + 4 * (q' * d) + d * d + 6 * q' + 3 * d + 2 := by
      have ha : q' + 1 + d + (q' + 1) = 2 * q' + d + 2 := by omega
      rw [ha, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have p1 : 2 * q' * (2 * q') = 4 * (q' * q') := two_mul_sq q'
      have p2 : 2 * q' * d = 2 * (q' * d) := by rw [Nat.mul_assoc]
      have p3 : d * (2 * q') = 2 * (q' * d) := by rw [Nat.mul_comm d (2 * q'), Nat.mul_assoc]
      have p4 : 2 * (2 * q') = 4 * q' := by omega
      rw [p1, p2, p3, p4, Nat.mul_one, Nat.mul_one, Nat.mul_one]; omega
    rw [poly1, poly2, poly3, poly4]; omega
  have hcomp' : edgeCount (hendryG2 p s) + edgeCount H = choose2 p := hcomp
  change edgeCount (hendryG2 p s) = choose2 s + 2 * choose2 q + s
  omega

/-- Exact lower bound (Hendry 1988, upper range `p ≤ 2 * s`):
    For EVERY `2 ≤ s ≤ p - 1` with `p ≤ 2 * s`, `hendryG2 p s` satisfies
    `HasMinHpDeg (hendryG2 p s) s ∧ edgeCount (hendryG2 p s) = hendrysF2 p s`. -/
theorem hendry_lower_bound_G2 (p s : Nat) (hs : 2 ≤ s) (hsp : s ≤ p - 1) (hp2s : p ≤ 2 * s) :
    ∃ G : SimpleGraph p, HasMinHpDeg G s ∧ edgeCount G = hendrysF2 p s := by
  refine ⟨hendryG2 p s, ?_, hendryG2_edgeCount p s hs hsp hp2s⟩
  let q := p - s
  let B : Fin p → Bool := fun v => decide (s ≤ v.val)
  have hcardB : card B = q := by
    unfold card B
    have h1 := countP_range_finRange p s p (by omega) (Nat.le_refl p)
    have h2 : (List.finRange p).countP (fun v : Fin p => decide (s ≤ v.val)) =
        (List.finRange p).countP (fun v : Fin p => decide (s ≤ v.val ∧ v.val < p)) := by
      apply countP_congr; intro v; simp [v.isLt]
    rw [h2, h1]
  have huniv : ∀ b : Fin p, B b = true → ∀ v : Fin p, b ≠ v → (hendryG2 p s).adj b v = true := by
    intro b hBb v hne
    have hbs : s ≤ b.val := of_decide_eq_true hBb
    simp only [hendryG2, bne_iff_ne.mpr hne, Bool.true_and, Bool.not_eq_true']
    have h1 : ¬(b.val < p - s - 1) := by omega
    have h2 : ¬(b.val < s) := by omega
    simp [h1, h2]
  let aList := (List.finRange p).filter (fun v => decide (v.val < q - 1))
  let cList := (List.finRange p).filter (fun v => decide (q - 1 ≤ v.val ∧ v.val < s))
  let paths : List (List (Fin p)) := aList.map (fun x => [x]) ++ [cList]
  have ha_len : aList.length = q - 1 := by
    rw [filter_length_eq_countP, countP_lt_finRange p (q - 1) (by omega)]
  have hc_len : cList.length = s - (q - 1) := by
    rw [filter_length_eq_countP, countP_range_finRange p (q - 1) s (by omega) (by omega)]
  have hpaths_len : paths.length = card B := by
    simp only [paths, List.length_append, List.length_map, List.length_singleton, ha_len, hcardB]; omega
  have hpaths_cl : ∀ P ∈ paths, P ≠ [] ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (hendryG2 p s).adj x y = true := by
    intro P hP
    simp only [paths, List.mem_append, List.mem_map, List.mem_singleton] at hP
    rcases hP with ⟨x, _, rfl⟩ | rfl
    · exact ⟨by simp, fun a ha b hb hne => by
        simp only [List.mem_singleton] at ha hb; subst ha; subst hb; exact absurd rfl hne⟩
    · refine ⟨by intro h0; have := congrArg List.length h0; simp [hc_len] at this; omega, ?_⟩
      intro x hx y hy hne
      have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
      have hy' := of_decide_eq_true (List.mem_filter.mp hy).2
      simp only [hendryG2, bne_iff_ne.mpr hne, Bool.true_and, Bool.not_eq_true']
      have h1 : ¬(x.val < p - s - 1) := by omega
      have h2 : ¬(y.val < p - s - 1) := by omega
      simp [h1, h2]
  have hflat_eq : paths.flatten = aList ++ cList := by
    simp only [paths, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hmap_sing : ∀ (l : List (Fin p)), (l.map (fun x => [x])).flatten = l := by
      intro l; induction l with | nil => rfl | cons a t ih => simp [ih]
    rw [hmap_sing]
  have hpaths_nd : paths.flatten.Nodup := by
    rw [hflat_eq, List.nodup_append]
    refine ⟨(List.nodup_finRange p).filter _, (List.nodup_finRange p).filter _, fun x hx y hy heq => ?_⟩
    subst heq
    have h1 := of_decide_eq_true (List.mem_filter.mp hx).2
    have h2 := of_decide_eq_true (List.mem_filter.mp hy).2
    omega
  have hpaths_cover : ∀ v : Fin p, v ∈ paths.flatten ↔ B v = false := by
    intro v
    rw [hflat_eq, List.mem_append]
    simp only [aList, cList, List.mem_filter, List.mem_finRange, true_and, B, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  have ⟨hTF, hFF⟩ := clique_cover_join_exact (hendryG2 p s) B huniv paths hpaths_cl hpaths_nd hpaths_cover hpaths_len (by omega)
  -- Every vertex has hpDeg ≥ s!
  have hge : ∀ u : Fin p, s ≤ hpDeg (hendryG2 p s) u := by
    intro u
    cases hBu : B u
    · -- u ∉ B: reaches ALL other p - 1 vertices!
      have hconn : ∀ v : Fin p, u ≠ v → HasHamPath (hendryG2 p s) u v := by
        intro v hne
        cases hBv : B v
        · exact hFF u v hne hBu hBv
        · exact hasHamPath_symm (hendryG2 p s) v u (hTF v u hBv hBu)
      have heq : hpDeg (hendryG2 p s) u = p - 1 := by
        unfold hpDeg
        have hc : (List.finRange p).countP (fun v => propBool (u ≠ v ∧ HasHamPath (hendryG2 p s) u v)) =
            (List.finRange p).countP (fun v => v != u) := by
          apply countP_congr; intro v
          by_cases h : u = v
          · subst h; rw [propBool_eq_false.mpr (fun ⟨hne, _⟩ => hne rfl)]; simp
          · rw [propBool_eq_true.mpr ⟨h, hconn v h⟩]; simp [bne_iff_ne.mpr (Ne.symm h)]
        rw [hc]
        have htot := countP_add_compl_list (List.finRange p) (fun v => v != u)
        have h1 : (List.finRange p).countP (fun v => !(v != u)) = 1 := by
          rw [countP_congr _ (fun v => v == u) (fun v => by
            by_cases h : v = u
            · subst h; simp
            · simp [beq_false_of_ne h, bne_iff_ne.mpr h])]
          exact countP_eq_singleton_one (List.finRange p) u (List.nodup_finRange p) (List.mem_finRange u)
        rw [List.length_finRange] at htot; omega
      omega
    · -- u ∈ B: reaches ALL v ∉ B (size p - q = s)!
      unfold hpDeg
      have hle : (List.finRange p).countP (fun v => !B v) ≤
          (List.finRange p).countP (fun v => propBool (u ≠ v ∧ HasHamPath (hendryG2 p s) u v)) := by
        apply countP_mono_list; intro v _ hv
        have hBv : B v = false := by cases h : B v <;> simp_all
        have hne : u ≠ v := fun h => by subst h; rw [hBu] at hBv; exact absurd hBv (by decide)
        exact propBool_eq_true.mpr ⟨hne, hTF u v hBu hBv⟩
      have htot : card B + (List.finRange p).countP (fun v => !B v) = p := by
        unfold card; rw [countP_add_compl_list, List.length_finRange]
      omega
  -- Witness u0 = ⟨s, by omega⟩ ∈ B has hpDeg = s!
  let u0 : Fin p := ⟨s, by omega⟩
  have hBu0 : B u0 = true := by simp [B, u0]
  have hle_u0 : hpDeg (hendryG2 p s) u0 ≤ s := by
    let comp : Fin p → Nat := fun v => if v.val < q - 1 then v.val else q - 1
    have hinhab : ∀ c : Fin q, ∃ v : Fin p, B v = false ∧ comp v = c.val := by
      intro c
      by_cases hc : c.val < q - 1
      · refine ⟨⟨c.val, by omega⟩, by simp [B]; omega, by simp [comp, hc]⟩
      · refine ⟨⟨q - 1, by omega⟩, by simp [B]; omega, ?_⟩
        have hce : c.val = q - 1 := by have := c.isLt; omega
        simp [comp, hce]
    have hnoedge : ∀ x y : Fin p, B x = false → B y = false → (hendryG2 p s).adj x y = true → comp x = comp y := by
      intro x y hBx hBy hadj
      have hxs : x.val < s := by simp [B] at hBx; omega
      have hys : y.val < s := by simp [B] at hBy; omega
      simp only [hendryG2, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hadj
      have hx_ge : ¬(x.val < q - 1) := by
        intro hxlt
        have hxlt' : x.val < p - s - 1 := hxlt
        rcases hadj.2.1 with h1 | h2
        · simp [hxlt'] at h1
        · simp [hys] at h2
      have hy_ge : ¬(y.val < q - 1) := by
        intro hylt
        have hylt' : y.val < p - s - 1 := hylt
        rcases hadj.2.2 with h1 | h2
        · simp [hylt'] at h1
        · simp [hxs] at h2
      simp [comp, hx_ge, hy_ge]
    have hcut := hpDeg_le_of_cut (hendryG2 p s) B comp hinhab hnoedge (by omega) u0 hBu0
    omega
  exact ⟨hge, u0, by have := hge u0; omega⟩

/-! ## Section 7: Three Infinite Families Resolving Open Cases of Hendry (1988) -/

/-! ### Section 7a: Shared `(p+1)`-Closed Structural Engine -/

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem mul_sub_ge_pred (n d : Nat) (h1 : 1 ≤ d) (h2 : d ≤ n) : n ≤ d * (n + 1 - d) := by
  let d' := d - 1
  let k := n - d
  have hd : d = d' + 1 := by omega
  have hn : n = d' + 1 + k := by omega
  have hsub : n + 1 - d = k + 1 := by omega
  rw [hsub, hd, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem exists_min_on_finRange {p : Nat} (S : Fin p → Bool) (f : Fin p → Nat)
    (hpos : 0 < card S) :
    ∃ y : Fin p, S y = true ∧ ∀ z : Fin p, S z = true → f y ≤ f z := by
  suffices ∀ (M : Nat), (∃ y : Fin p, S y = true ∧ f y ≤ M) →
      ∃ y : Fin p, S y = true ∧ ∀ z : Fin p, S z = true → f y ≤ f z by
    obtain ⟨y0, _, hSy0⟩ := exists_mem_of_countP_pos (List.finRange p) S hpos
    exact this (f y0) ⟨y0, hSy0, Nat.le_refl _⟩
  intro M
  induction M with
  | zero =>
    rintro ⟨y, hSy, hy0⟩
    exact ⟨y, hSy, fun z _ => by omega⟩
  | succ k ih =>
    rintro ⟨y, hSy, hyk⟩
    by_cases hlt : ∃ y' : Fin p, S y' = true ∧ f y' ≤ k
    · exact ih hlt
    · refine ⟨y, hSy, fun z hSz => ?_⟩
      apply Classical.byContradiction; intro hgt
      exact hlt ⟨z, hSz, by omega⟩

def setA {p : Nat} (G : SimpleGraph p) : Fin p → Bool :=
  fun v => decide ((p - 1) / 2 ≤ degG (complGraph G) v)

def setC {p : Nat} (G : SimpleGraph p) : Fin p → Bool :=
  fun v => decide (1 ≤ degG (complGraph G) v ∧ degG (complGraph G) v < (p - 1) / 2)

def setB {p : Nat} (G : SimpleGraph p) : Fin p → Bool :=
  fun v => decide (degG (complGraph G) v = 0)

def sumDegS {p : Nat} (H : SimpleGraph p) (S : Fin p → Bool) : Nat :=
  ((List.finRange p).map (fun v => if S v then degG H v else 0)).sum

def sumAdjSS {p : Nat} (G : SimpleGraph p) (S : Fin p → Bool) : Nat :=
  ((List.finRange p).map (fun x => if S x then (List.finRange p).countP (fun y => S y && G.adj x y) else 0)).sum

theorem closed_H_edge_deg_sum {p : Nat} (G : SimpleGraph p) (hcl : IsClosed G)
    (x y : Fin p) (hadj : (complGraph G).adj x y = true) :
    p - 2 ≤ degG (complGraph G) x + degG (complGraph G) y := by
  simp only [complGraph, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hadj
  have h1 := hcl x y hadj.1 hadj.2
  have h2 := degG_add_compl G x
  have h3 := degG_add_compl G y
  omega

theorem closed_partition {p : Nat} (G : SimpleGraph p) (hp3 : 3 ≤ p) (hcl : IsClosed G) :
    let A := setA G
    let C := setC G
    let B := setB G
    (∀ v : Fin p, (A v && C v) = false ∧ (A v && B v) = false ∧ (C v && B v) = false ∧ (A v || C v || B v) = true) ∧
    (card A + card C + card B = p) ∧
    (∀ b : Fin p, B b = true → ∀ v : Fin p, b ≠ v → G.adj b v = true) ∧
    (∀ x y : Fin p, C x = true → C y = true → (complGraph G).adj x y = false) ∧
    (∀ x y : Fin p, x ≠ y → (B x || C x) = true → (B y || C y) = true → G.adj x y = true) := by
  intro A C B
  have hh_pos : 1 ≤ (p - 1) / 2 := by omega
  have hpart : ∀ v : Fin p, (A v && C v) = false ∧ (A v && B v) = false ∧ (C v && B v) = false ∧ (A v || C v || B v) = true := by
    intro v
    simp only [A, C, B, setA, setC, setB]
    by_cases h1 : (p - 1) / 2 ≤ degG (complGraph G) v
    · have h2 : ¬(1 ≤ degG (complGraph G) v ∧ degG (complGraph G) v < (p - 1) / 2) := by omega
      have h3 : ¬(degG (complGraph G) v = 0) := by omega
      simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_false h3,
        Bool.and_false, Bool.true_or, and_self]
    · by_cases h3 : degG (complGraph G) v = 0
      · have h2 : ¬(1 ≤ degG (complGraph G) v ∧ degG (complGraph G) v < (p - 1) / 2) := by omega
        simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3,
          Bool.false_and, Bool.false_or, Bool.or_true, and_self]
      · have h2 : 1 ≤ degG (complGraph G) v ∧ degG (complGraph G) v < (p - 1) / 2 := by omega
        simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_false h3,
          Bool.false_and, Bool.and_false, Bool.false_or, Bool.true_or, and_self]
  have hsum_card : card A + card C + card B = p := by
    unfold card
    have hdisjAC : ∀ x ∈ List.finRange p, !(A x && C x) = true := fun x _ => by simp [(hpart x).1]
    have hdisjACB : ∀ x ∈ List.finRange p, !((A x || C x) && B x) = true := fun x _ => by
      have ⟨_, h2, h3, _⟩ := hpart x
      cases hAx : A x <;> cases hCx : C x <;> cases hBx : B x <;> simp_all
    rw [← countP_disjoint_add_list_eq _ A C hdisjAC, ← countP_disjoint_add_list_eq _ (fun x => A x || C x) B hdisjACB]
    have hall : (List.finRange p).countP (fun x => A x || C x || B x) = (List.finRange p).countP (fun _ => true) :=
      countP_congr _ _ (fun x => (hpart x).2.2.2)
    rw [hall, List.countP_true, List.length_finRange]
  have huniv : ∀ b : Fin p, B b = true → ∀ v : Fin p, b ≠ v → G.adj b v = true := by
    intro b hBb v hne
    have h0 : degG (complGraph G) b = 0 := of_decide_eq_true hBb
    have hfalse := (countP_eq_zero_iff _ _).mp h0 v (List.mem_finRange v)
    simp only [complGraph, bne_iff_ne.mpr hne, Bool.true_and, Bool.not_eq_false'] at hfalse
    exact hfalse
  have hC_ind : ∀ x y : Fin p, C x = true → C y = true → (complGraph G).adj x y = false := by
    intro x y hCx hCy
    cases hadj : (complGraph G).adj x y
    · rfl
    · exfalso
      have h1 := of_decide_eq_true hCx
      have h2 := of_decide_eq_true hCy
      have h3 := closed_H_edge_deg_sum G hcl x y hadj
      omega
  have hBC_cl : ∀ x y : Fin p, x ≠ y → (B x || C x) = true → (B y || C y) = true → G.adj x y = true := by
    intro x y hne hx hy
    rcases Bool.or_eq_true_iff.mp hx with hBx | hCx
    · exact huniv x hBx y hne
    · rcases Bool.or_eq_true_iff.mp hy with hBy | hCy
      · rw [G.symm]; exact huniv y hBy x (Ne.symm hne)
      · have h0 := hC_ind x y hCx hCy
        simp only [complGraph, bne_iff_ne.mpr hne, Bool.true_and, Bool.not_eq_false'] at h0
        exact h0
  exact ⟨hpart, hsum_card, huniv, hC_ind, hBC_cl⟩

theorem closed_a_ge_q_sub_1 {p s : Nat} (G : SimpleGraph p) (hp3 : 3 ≤ p) (hp2s : p ≤ 2 * s)
    (hcl : IsClosed G) (hmin : HasMinHpDeg G s) :
    p - s - 1 ≤ card (setA G) := by
  have ⟨hpart, _, _, _, hBC_cl⟩ := closed_partition G hp3 hcl
  let K : Fin p → Bool := fun v => setB G v || setC G v
  have hnotK : card (fun v => !K v) = card (setA G) := by
    unfold card
    apply countP_congr; intro v
    have hv := hpart v
    cases hA : setA G v <;> cases hC : setC G v <;> cases hB : setB G v <;> simp_all [K]
  obtain ⟨u, hu⟩ := hmin.2
  have hgap := clique_complement_gap G K hBC_cl u
  rw [hu, hnotK] at hgap
  rcases hgap with hle | hge <;> omega

theorem closed_identities {p : Nat} (G : SimpleGraph p) (hp3 : 3 ≤ p) (hcl : IsClosed G) :
    let H := complGraph G
    let A := setA G
    let C := setC G
    (∀ y : Fin p, C y = true → degG H y = (List.finRange p).countP (fun x => A x && H.adj y x)) ∧
    (∀ x : Fin p, A x = true → degG H x = (List.finRange p).countP (fun y => A y && H.adj x y) +
                                          (List.finRange p).countP (fun y => C y && H.adj x y)) ∧
    (∀ x : Fin p, A x = true → (List.finRange p).countP (fun y => A y && H.adj x y) +
                               (List.finRange p).countP (fun y => A y && G.adj x y) = card A - 1) ∧
    (sumDegS H C = ((List.finRange p).map (fun x => if A x then (List.finRange p).countP (fun y => C y && H.adj x y) else 0)).sum) ∧
    (2 * edgeCount H = sumDegS H A + sumDegS H C) ∧
    (2 * sumDegS H A ≤ 2 * edgeCount H + card A * (card A - 1)) ∧
    (2 * edgeCount H + sumAdjSS G A = card A * (card A - 1) + 2 * sumDegS H C) := by
  intro H A C
  have ⟨hpart, _, huniv, hC_ind, _⟩ := closed_partition G hp3 hcl
  have hB_noH : ∀ b v : Fin p, setB G b = true → H.adj b v = false := by
    intro b v hBb
    by_cases h : b = v
    · subst h; exact H.irrefl b
    · simp only [H, complGraph, huniv b hBb v h, Bool.not_true, Bool.and_false]
  have hC_nbrA : ∀ y : Fin p, C y = true → degG H y = (List.finRange p).countP (fun x => A x && H.adj y x) := by
    intro y hCy
    unfold degG
    apply countP_congr; intro x
    have hx := hpart x
    cases hAx : A x
    · simp only [Bool.false_and]
      have hBC : setB G x = true ∨ C x = true := by
        cases hBx : setB G x <;> cases hCx : C x <;> simp_all [A, C]
      rcases hBC with hBx | hCx
      · rw [H.symm]; exact hB_noH x y hBx
      · exact hC_ind y x hCy hCx
    · simp
  have hA_split : ∀ x : Fin p, A x = true →
      degG H x = (List.finRange p).countP (fun y => A y && H.adj x y) +
                 (List.finRange p).countP (fun y => C y && H.adj x y) := by
    intro x _
    unfold degG
    have hdisj : ∀ y ∈ List.finRange p, !((A y && H.adj x y) && (C y && H.adj x y)) = true := by
      intro y _
      have hy := (hpart y).1
      cases hAy : A y <;> cases hCy : C y <;> simp_all [A, C]
    rw [← countP_disjoint_add_list_eq _ _ _ hdisj]
    apply countP_congr; intro y
    have hy := hpart y
    cases hAy : A y <;> cases hCy : C y <;> cases hBy : setB G y <;> simp_all [A, C]
    rw [H.symm]; exact hB_noH y x hBy
  have hA_compl : ∀ x : Fin p, A x = true →
      (List.finRange p).countP (fun y => A y && H.adj x y) +
      (List.finRange p).countP (fun y => A y && G.adj x y) = card A - 1 := by
    intro x hAx
    have hdisj : ∀ y ∈ List.finRange p, !((A y && H.adj x y) && (A y && G.adj x y)) = true := by
      intro y _
      simp only [H, complGraph]
      cases A y <;> cases G.adj x y <;> simp
    rw [← countP_disjoint_add_list_eq _ _ _ hdisj]
    have hcongr : (List.finRange p).countP (fun y => (A y && H.adj x y) || (A y && G.adj x y)) =
        (List.finRange p).countP (fun y => A y && (y != x)) := by
      apply countP_congr; intro y
      by_cases hxy : x = y
      · subst hxy; simp [H.irrefl, G.irrefl]
      · simp only [H, complGraph, bne_iff_ne.mpr hxy, bne_iff_ne.mpr (Ne.symm hxy), Bool.true_and, Bool.and_true]
        cases A y <;> cases G.adj x y <;> simp
    rw [hcongr]
    unfold card
    rw [countP_eq_erase_add _ A x (List.nodup_finRange p) (List.mem_finRange x), hAx]
    rw [countP_eq_erase_add _ (fun y => A y && (y != x)) x (List.nodup_finRange p) (List.mem_finRange x)]
    simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have heq : ((List.finRange p).erase x).countP (fun y => A y && (y != x)) = ((List.finRange p).erase x).countP A := by
      apply countP_congr_list; intro y hy
      simp [bne_iff_ne.mpr ((List.nodup_finRange p).mem_erase_iff.mp hy).1]
    rw [heq]; simp
  have hsumC_eq : sumDegS H C =
      ((List.finRange p).map (fun x => if A x then (List.finRange p).countP (fun y => C y && H.adj x y) else 0)).sum := by
    unfold sumDegS
    have h1 : ((List.finRange p).map (fun y => if C y then degG H y else 0)).sum =
        ((List.finRange p).map (fun y => (List.finRange p).countP (fun x => C y && A x && H.adj y x))).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro y _
      cases hCy : C y
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact (countP_eq_zero_iff _ _ |>.mpr (fun _ _ => rfl)).symm
      · simp only [↓reduceIte, Bool.true_and]; exact hC_nbrA y hCy
    have h2 := sum_countP_comm (List.finRange p) (List.finRange p) (fun y x => C y && A x && H.adj y x)
    have h3 : ((List.finRange p).map (fun x => (List.finRange p).countP (fun y => C y && A x && H.adj y x))).sum =
        ((List.finRange p).map (fun x => if A x then (List.finRange p).countP (fun y => C y && H.adj x y) else 0)).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro x _
      cases hAx : A x
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact countP_eq_zero_iff _ _ |>.mpr (fun _ _ => rfl)
      · simp only [↓reduceIte, Bool.and_true]
        apply countP_congr; intro y; rw [H.symm]
    rw [h1, h2, h3]
  have h2eH : 2 * edgeCount H = sumDegS H A + sumDegS H C := by
    rw [two_mul_edgeCount H]
    unfold sumDegS
    rw [← sum_map_add]
    apply congrArg List.sum; apply List.map_congr_left; intro v _
    have hv := hpart v
    cases hAv : A v <;> cases hCv : C v <;> cases hBv : setB G v <;> simp_all [A, C]
    have h0 : degG H v = 0 := of_decide_eq_true hBv
    exact h0
  have hsumA_split : sumDegS H A = sumAdjSS H A + sumDegS H C := by
    rw [hsumC_eq]; unfold sumDegS sumAdjSS
    rw [← sum_map_add]
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    cases hAx : A x
    · simp
    · simp only [↓reduceIte]; exact hA_split x hAx
  have hsumAA_compl : sumAdjSS H A + sumAdjSS G A = card A * (card A - 1) := by
    unfold sumAdjSS
    rw [← sum_map_add]
    have h1 : ((List.finRange p).map (fun x =>
        (if A x then (List.finRange p).countP (fun y => A y && H.adj x y) else 0) +
        (if A x then (List.finRange p).countP (fun y => A y && G.adj x y) else 0))).sum =
        ((List.finRange p).map (fun x => if A x then card A - 1 else 0)).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro x _
      cases hAx : A x
      · simp
      · simp only [↓reduceIte]; exact hA_compl x hAx
    rw [h1, sum_map_if_finRange]
  have h2sumA : 2 * sumDegS H A ≤ 2 * edgeCount H + card A * (card A - 1) := by omega
  have h2eH_AG : 2 * edgeCount H + sumAdjSS G A = card A * (card A - 1) + 2 * sumDegS H C := by omega
  exact ⟨hC_nbrA, hA_split, hA_compl, hsumC_eq, h2eH, h2sumA, h2eH_AG⟩

theorem exists_mem_of_card_pos {p : Nat} (S : Fin p → Bool) (hpos : 0 < card S) :
    ∃ x : Fin p, S x = true := by
  obtain ⟨x, _, hx⟩ := exists_mem_of_countP_pos (List.finRange p) S hpos
  exact ⟨x, hx⟩

theorem closed_a_eq_q_sub_1_bound {p : Nat} (s : Nat) (G : SimpleGraph p)
    (hp3 : 3 ≤ p) (hs : 2 ≤ s) (_hsp : s ≤ p - 1) (hstrict : p + 1 ≤ 2 * s)
    (hcl : IsClosed G) (ha : card (setA G) = p - s - 1) :
    (p - s - 1) * (2 * s - (p - s)) ≤ 2 * edgeCount (complGraph G) := by
  by_cases hq1 : p - s ≤ 1
  · have h0 : p - s - 1 = 0 := by omega
    rw [h0, Nat.zero_mul]; exact Nat.zero_le _
  have ⟨hC_nbrA, hA_split, hA_compl, _, _, h2sumA, _⟩ := closed_identities G hp3 hcl
  have hh_gt : p - s - 1 < (p - 1) / 2 := by omega
  have hdegA_ge : ∀ x : Fin p, setA G x = true → s - 1 ≤ degG (complGraph G) x := by
    intro x hAx
    have hge_h : (p - 1) / 2 ≤ degG (complGraph G) x := of_decide_eq_true hAx
    have hsp' := hA_split x hAx
    have hle_a1 : (List.finRange p).countP (fun y => setA G y && (complGraph G).adj x y) ≤ p - s - 2 := by
      have := hA_compl x hAx; omega
    have hc_pos : 0 < (List.finRange p).countP (fun y => setC G y && (complGraph G).adj x y) := by omega
    obtain ⟨y, _, hy⟩ := exists_mem_of_countP_pos (List.finRange p) (fun y => setC G y && (complGraph G).adj x y) hc_pos
    have ⟨hCy, hxy⟩ := Bool.and_eq_true_iff.mp hy
    have hdy_le : degG (complGraph G) y ≤ p - s - 1 := by
      rw [hC_nbrA y hCy]
      have hle : (List.finRange p).countP (fun z => setA G z && (complGraph G).adj y z) ≤ card (setA G) :=
        countP_mono_list _ _ _ (fun z _ hz => (Bool.and_eq_true_iff.mp hz).1)
      omega
    have hsum := closed_H_edge_deg_sum G hcl x y hxy
    omega
  have hsumA_ge : (p - s - 1) * (s - 1) ≤ sumDegS (complGraph G) (setA G) := by
    rw [← ha, ← sum_map_if_finRange (setA G) (s - 1)]
    unfold sumDegS
    apply sum_map_le; intro x _
    cases hAx : setA G x
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]; exact hdegA_ge x hAx
  have hmul : (p - s - 1) * (2 * s - (p - s)) + (p - s - 1) * (p - s - 2) = 2 * ((p - s - 1) * (s - 1)) := by
    rw [← Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (p - s - 1), Nat.mul_assoc]
    congr 1; omega
  have ha1 : card (setA G) * (card (setA G) - 1) = (p - s - 1) * (p - s - 2) := by
    rw [ha, show p - s - 1 - 1 = p - s - 2 by omega]
  omega

theorem closed_sumA_lower_by_C_vertex {p : Nat} (G : SimpleGraph p)
    (hp3 : 3 ≤ p) (hcl : IsClosed G) (y : Fin p) (hCy : setC G y = true) :
    1 ≤ degG (complGraph G) y ∧ degG (complGraph G) y < (p - 1) / 2 ∧
    degG (complGraph G) y ≤ card (setA G) ∧
    degG (complGraph G) y * (p - 2 - degG (complGraph G) y) +
      (card (setA G) - degG (complGraph G) y) * ((p - 1) / 2) ≤ sumDegS (complGraph G) (setA G) := by
  have ⟨hC_nbrA, _, _, _, _, _, _⟩ := closed_identities G hp3 hcl
  have ⟨hd1, hdh⟩ : 1 ≤ degG (complGraph G) y ∧ degG (complGraph G) y < (p - 1) / 2 := of_decide_eq_true hCy
  have hd_cnt : (List.finRange p).countP (fun x => setA G x && (complGraph G).adj y x) = degG (complGraph G) y :=
    (hC_nbrA y hCy).symm
  have hd_le_a : degG (complGraph G) y ≤ card (setA G) := by
    rw [← hd_cnt]; exact countP_mono_list _ _ _ (fun x _ hx => (Bool.and_eq_true_iff.mp hx).1)
  have hA_split_y : card (setA G) =
      (List.finRange p).countP (fun x => setA G x && (complGraph G).adj y x) +
      (List.finRange p).countP (fun x => setA G x && !((complGraph G).adj y x)) :=
    countP_split_list (List.finRange p) (setA G) (fun x => (complGraph G).adj y x)
  have hnon_cnt : (List.finRange p).countP (fun x => setA G x && !((complGraph G).adj y x)) =
      card (setA G) - degG (complGraph G) y := by omega
  have hsum_le : degG (complGraph G) y * (p - 2 - degG (complGraph G) y) +
      (card (setA G) - degG (complGraph G) y) * ((p - 1) / 2) ≤ sumDegS (complGraph G) (setA G) := by
    have h1 := sum_map_if_finRange (fun x => setA G x && (complGraph G).adj y x) (p - 2 - degG (complGraph G) y)
    unfold card at h1; rw [hd_cnt] at h1
    have h2 := sum_map_if_finRange (fun x => setA G x && !((complGraph G).adj y x)) ((p - 1) / 2)
    unfold card at h2; rw [hnon_cnt] at h2
    rw [← h1, ← h2, ← sum_map_add]
    unfold sumDegS
    apply sum_map_le; intro x _
    cases hAx : setA G x
    · simp
    · cases hadj : (complGraph G).adj y x
      · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.zero_add]
        exact of_decide_eq_true hAx
      · simp only [Bool.true_and, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Nat.add_zero]
        have hsum := closed_H_edge_deg_sum G hcl y x hadj
        omega
  exact ⟨hd1, hdh, hd_le_a, hsum_le⟩

theorem sumDegS_single_le {p : Nat} (H : SimpleGraph p) (S : Fin p → Bool) (y : Fin p)
    (hSy : S y = true) : degG H y ≤ sumDegS H S := by
  unfold sumDegS
  have hmem : (if S y then degG H y else 0) ∈ (List.finRange p).map (fun v => if S v then degG H v else 0) :=
    List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩
  have h := le_sum_of_mem hmem
  simpa [hSy] using h

theorem lin_comb_gen (a h k d : Nat) (hda : d ≤ a) :
    d * (h + k) + (a - d) * h = a * h + d * k := by
  rw [Nat.mul_add, Nat.add_comm (d * h), Nat.add_assoc, ← Nat.add_mul,
      show d + (a - d) = a by omega, Nat.add_comm]

theorem r1_mul_r2_add (r : Nat) (hr : 2 ≤ r) : (r - 1) * (r - 2) + 3 * r = r * r + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

theorem r1_mul_rm1_add (r : Nat) (hr : 1 ≤ r) : (r + 1) * (r - 1) + 1 = r * r := by
  have h := mul_pred_add r hr
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem r2_mul_rm1_add (r : Nat) (hr : 1 ≤ r) : (r + 2) * (r - 1) + 2 = r * r + r := by
  have h := mul_pred_add r hr
  rw [Nat.add_mul]; omega

theorem rm2_mul_r1_add (r : Nat) (hr : 2 ≤ r) : (r - 2) * (r + 1) + r + 2 = r * r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega, show k + 2 + 1 = k + 3 by omega,
      Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

/-- General cut-component obstruction for `(p+1)`-closed graphs when every `x ∈ A`
    is non-adjacent in `G` to every other vertex of `A ∪ C` (i.e. `degG H x = card A - 1 + card C`). -/
theorem closed_cut_no_edges_out_of_A {p : Nat} (G : SimpleGraph p)
    (hp3 : 3 ≤ p) (hcl : IsClosed G)
    (hfull : ∀ x : Fin p, setA G x = true → degG (complGraph G) x = card (setA G) - 1 + card (setC G)) :
    (card (setB G) ≤ card (setA G) + (if 0 < card (setC G) then 1 else 0) →
      ∀ u : Fin p, setB G u = true → hpDeg G u ≤ p - card (setB G)) ∧
    (card (setB G) + 1 ≤ card (setA G) + (if 0 < card (setC G) then 1 else 0) →
      ∀ u : Fin p, setB G u = true → hpDeg G u = 0) := by
  let m := card (setA G) + (if 0 < card (setC G) then 1 else 0)
  have ⟨hpart, _, _, _, _⟩ := closed_partition G hp3 hcl
  have ⟨_, hA_split, hA_compl, _, _, _, _⟩ := closed_identities G hp3 hcl
  -- Every x ∈ A has NO G-edges inside A and NO G-edges to C!
  have hno_G_from_A : ∀ x z : Fin p, setA G x = true → setB G z = false → G.adj x z = false := by
    intro x z hAx hBz
    have hsp := hA_split x hAx
    have hco := hA_compl x hAx
    have hf := hfull x hAx
    have hleA : (List.finRange p).countP (fun y => setA G y && (complGraph G).adj x y) ≤ card (setA G) - 1 := by omega
    have hleC : (List.finRange p).countP (fun y => setC G y && (complGraph G).adj x y) ≤ card (setC G) :=
      countP_mono_list _ _ _ (fun y _ hy => (Bool.and_eq_true_iff.mp hy).1)
    have hAG0 : (List.finRange p).countP (fun y => setA G y && G.adj x y) = 0 := by omega
    have hAC_full : (List.finRange p).countP (fun y => setC G y && (complGraph G).adj x y) = card (setC G) := by omega
    have hAz_or_Cz : setA G z = true ∨ setC G z = true := by
      have hz := hpart z; cases h1 : setA G z <;> cases h2 : setC G z <;> simp_all
    rcases hAz_or_Cz with hAz | hCz
    · have := (countP_eq_zero_iff _ _).mp hAG0 z (List.mem_finRange z)
      simp [hAz] at this; exact this
    · have hC_split := countP_split_list (List.finRange p) (setC G) (fun y => (complGraph G).adj x y)
      have hC_no : (List.finRange p).countP (fun y => setC G y && !((complGraph G).adj x y)) = 0 := by
        unfold card at hAC_full; omega
      have hH_xz : (complGraph G).adj x z = true := by
        have := (countP_eq_zero_iff _ _).mp hC_no z (List.mem_finRange z)
        simp [hCz] at this; exact this
      simp only [complGraph, Bool.and_eq_true, Bool.not_eq_true'] at hH_xz
      exact hH_xz.2
  -- Build comp : Fin p → Nat assigning distinct indices 0..a-1 to vertices of A, and a to vertices of C!
  let as := (List.finRange p).filter (setA G)
  have has_nd : as.Nodup := (List.nodup_finRange p).filter _
  have has_len : as.length = card (setA G) := filter_length_eq_countP (List.finRange p) (setA G)
  let comp : Fin p → Nat := fun v =>
    if setA G v then as.idxOf v else card (setA G)
  have hinhab : ∀ c : Fin m, ∃ v : Fin p, setB G v = false ∧ comp v = c.val := by
    intro c
    by_cases hca : c.val < card (setA G)
    · let v := as[c.val]'(by omega)
      have hv_mem : v ∈ as := List.getElem_mem (by omega)
      have hvA : setA G v = true := (List.mem_filter.mp hv_mem).2
      have hvB : setB G v = false := by have := (hpart v).2.1; rw [hvA] at this; simpa using this
      have hidx : as.idxOf v = c.val := by
        have hlt : as.idxOf v < as.length := List.idxOf_lt_length_of_mem hv_mem
        have hget : as[as.idxOf v]'hlt = v := List.getElem_idxOf hlt
        exact nodup_getElem_inj has_nd hlt (by omega) hget
      exact ⟨v, hvB, by simp [comp, hvA, hidx]⟩
    · have hcpos : 0 < card (setC G) := by have := c.isLt; by_cases h0 : 0 < card (setC G); exact h0; simp [m, h0] at this; omega
      have hceq : c.val = card (setA G) := by have := c.isLt; simp [m, hcpos] at this; omega
      obtain ⟨v, _, hvC⟩ := exists_mem_of_countP_pos (List.finRange p) (setC G) hcpos
      have hvA : setA G v = false := by have := (hpart v).1; rw [hvC] at this; simpa using this
      have hvB : setB G v = false := by have := (hpart v).2.2.1; rw [hvC] at this; simpa using this
      exact ⟨v, hvB, by simp [comp, hvA, hceq]⟩
  have hnoedge : ∀ x y : Fin p, setB G x = false → setB G y = false → G.adj x y = true → comp x = comp y := by
    intro x y hBx hBy hadj
    cases hAx : setA G x
    · cases hAy : setA G y
      · simp [comp, hAx, hAy]
      · rw [G.symm] at hadj
        have := hno_G_from_A y x hAy hBx; rw [this] at hadj; exact absurd hadj (by decide)
    · have := hno_G_from_A x y hAx hBy; rw [this] at hadj; exact absurd hadj (by decide)
  exact ⟨fun hm u hBu => hpDeg_le_of_cut G (setB G) comp hinhab hnoedge hm u hBu,
         fun hm u hBu => hpDeg_zero_of_cut G (setB G) comp hinhab hnoedge hm u hBu⟩

/-- General matching+clique join contradiction for `(p+1)`-closed graphs:
    Whenever `a - 1 + c ≤ h + 1` (so `Δ(G[A]) ≤ 1`) and `2 * (a + indC + 1) ≤ 2 * b + sumAdjSS G A`,
    `G` is Hamiltonian-connected (`hpDeg = p - 1`), contradicting `HasMinHpDeg G s` for `s < p - 1`! -/
theorem closed_ham_connected_contradiction {p s : Nat} (G : SimpleGraph p)
    (hp3 : 3 ≤ p) (hs_lt : s < p - 1) (hcl : IsClosed G) (hmin : HasMinHpDeg G s)
    (hmax1 : card (setA G) - 1 + card (setC G) ≤ (p - 1) / 2 + 1)
    (hjoin : 2 * (card (setA G) + (if 0 < card (setC G) then 1 else 0) + 1) ≤ 2 * card (setB G) + sumAdjSS G (setA G)) :
    False := by
  have ⟨hpart, _, huniv, _, hBC_cl⟩ := closed_partition G hp3 hcl
  have ⟨_, hA_split, hA_compl, _, _, _, h2eH_AG⟩ := closed_identities G hp3 hcl
  have hC_cl : ∀ x y : Fin p, x ≠ y → setC G x = true → setC G y = true → G.adj x y = true :=
    fun x y hne hCx hCy => hBC_cl x y hne (by simp [hCx]) (by simp [hCy])
  have hA_max1 : ∀ x : Fin p, setA G x = true → (List.finRange p).countP (fun y => setA G y && G.adj x y) ≤ 1 := by
    intro x hAx
    have hge_h : (p - 1) / 2 ≤ degG (complGraph G) x := of_decide_eq_true hAx
    have hsp := hA_split x hAx
    have hco := hA_compl x hAx
    have hleC : (List.finRange p).countP (fun y => setC G y && (complGraph G).adj x y) ≤ card (setC G) :=
      countP_mono_list _ _ _ (fun y _ hy => (Bool.and_eq_true_iff.mp hy).1)
    omega
  have hsumAG_le_a : sumAdjSS G (setA G) ≤ card (setA G) := by
    have h1 : sumAdjSS G (setA G) ≤ ((List.finRange p).map (fun x => if setA G x then 1 else 0)).sum := by
      unfold sumAdjSS
      apply sum_map_le; intro x _
      cases hAx : setA G x
      · exact Nat.le_refl 0
      · simp only [↓reduceIte]; exact hA_max1 x hAx
    rw [sum_map_if_finRange] at h1; omega
  have ha_even := two_mul_choose2 (card (setA G))
  let t := sumAdjSS G (setA G) / 2
  have ht_eq : 2 * t = sumAdjSS G (setA G) := by omega
  have hbound : (card (setA G) - t) + (if 0 < card (setC G) then 1 else 0) + 1 ≤ card (setB G) := by omega
  have hconn := matching_clique_join_ham_connected G (setA G) (setC G) (setB G) hpart huniv hC_cl hA_max1 t ht_eq hbound
  obtain ⟨u, hu⟩ := hmin.2
  have := hpDeg_of_ham_connected G hconn u
  omega

/-! ### Section 7b: Infinite Family 1 — `p = 2r + 1, s = r + 1` (`r ≥ 2`) -/

/-- **Theorem (Infinite Family 1):** For EVERY `r ≥ 2`,
    `m(2r + 1, r + 1) = hendrysF2 (2r + 1) (r + 1)`.
    Resolves infinitely many open cases of Hendry (1988): `(9,5), (11,6), (13,7), (15,8), (17,9), ...`! -/
theorem hendry_odd_half_plus_one (r : Nat) (hr : 2 ≤ r) :
    IsExactMaxEdges (2 * r + 1) (r + 1) (hendrysF2 (2 * r + 1) (r + 1)) := by
  refine ⟨reduce_to_closed ?_, hendry_lower_bound_G2 (2 * r + 1) (r + 1) (by omega) (by omega) (by omega)⟩
  intro G hcl hmin
  have hcomp := edgeCount_add_compl G
  have hcp := two_mul_choose2 (2 * r + 1)
  have hcs := two_mul_choose2 (r + 1)
  have hcq := two_mul_choose2 r
  suffices hgoal : r * r + r - 2 ≤ 2 * edgeCount (complGraph G) by
    unfold hendrysF2
    rw [show 2 * r + 1 - (r + 1) = r by omega]
    rw [show 2 * r + 1 - 1 = 2 * r by omega] at hcp
    rw [show r + 1 - 1 = r by omega] at hcs
    have hpoly : (2 * r + 1) * (2 * r) = (r + 1) * r + 2 * (r * (r - 1)) + 2 * (r + 1) + (r * r + r - 2) := by
      have h1 : (2 * r + 1) * (2 * r) = 4 * (r * r) + 2 * r := by
        rw [Nat.add_mul, Nat.one_mul, two_mul_sq]
      have h2 : (r + 1) * r = r * r + r := by rw [Nat.add_mul, Nat.one_mul]
      have h3 := mul_pred_add r (by omega)
      omega
    omega
  have ha_ge := closed_a_ge_q_sub_1 G (by omega) (by omega) hcl hmin
  have ⟨_, _, _, _, h2eH, h2sumA, _⟩ := closed_identities G (by omega) hcl
  have hsumA_ge : card (setA G) * r ≤ sumDegS (complGraph G) (setA G) := by
    rw [← sum_map_if_finRange (setA G) r]
    unfold sumDegS
    apply sum_map_le; intro x _
    cases hAx : setA G x
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]; have := of_decide_eq_true hAx; omega
  by_cases ha1 : card (setA G) = r - 1
  · have hb := closed_a_eq_q_sub_1_bound (r + 1) G (by omega) (by omega) (by omega) (by omega) hcl (by omega)
    rw [show 2 * r + 1 - (r + 1) - 1 = r - 1 by omega,
        show 2 * (r + 1) - (2 * r + 1 - (r + 1)) = r + 2 by omega] at hb
    have hmul : (r - 1) * (r + 2) = r * r + r - 2 := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [hr', show r' + 1 - 1 = r' by omega, show r' + 1 + 2 = r' + 3 by omega,
          Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  · by_cases ha2 : card (setA G) = r
    · rw [ha2] at hsumA_ge h2sumA
      have h1 := mul_pred_add r (by omega)
      omega
    · have ha3 : r + 1 ≤ card (setA G) := by omega
      have hmul : (r + 1) * r ≤ card (setA G) * r := Nat.mul_le_mul_right r ha3
      have h1 : (r + 1) * r = r * r + r := by rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ### Section 7c: Infinite Family 2 — `p = 2r, s = r + 1` (`r ≥ 3`) -/

/-- **Theorem (Infinite Family 2):** For EVERY `r ≥ 3`,
    `m(2r, r + 1) = hendrysF2 (2r) (r + 1)`.
    Resolves infinitely many open cases of Hendry (1988): `(12,7), (14,8), (16,9), (18,10), ...`! -/
theorem hendry_even_half_plus_one (r : Nat) (hr : 3 ≤ r) :
    IsExactMaxEdges (2 * r) (r + 1) (hendrysF2 (2 * r) (r + 1)) := by
  refine ⟨reduce_to_closed ?_, hendry_lower_bound_G2 (2 * r) (r + 1) (by omega) (by omega) (by omega)⟩
  intro G hcl hmin
  have hcomp := edgeCount_add_compl G
  have hcp := two_mul_choose2 (2 * r)
  have hcs := two_mul_choose2 (r + 1)
  have hcq := two_mul_choose2 (r - 1)
  suffices hgoal : r * r + r - 6 ≤ 2 * edgeCount (complGraph G) by
    unfold hendrysF2
    rw [show 2 * r - (r + 1) = r - 1 by omega]
    rw [show r + 1 - 1 = r by omega] at hcs
    rw [show r - 1 - 1 = r - 2 by omega] at hcq
    have hpoly : (2 * r) * (2 * r - 1) = (r + 1) * r + 2 * ((r - 1) * (r - 2)) + 2 * (r + 1) + (r * r + r - 6) := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      rw [hr', show 2 * (r' + 2) - 1 = 2 * r' + 3 by omega,
          show r' + 2 - 1 = r' + 1 by omega, show r' + 2 - 2 = r' by omega]
      have p1 : 2 * (r' + 2) * (2 * r' + 3) = 4 * (r' * r') + 14 * r' + 12 := by
        calc 2 * (r' + 2) * (2 * r' + 3)
            = (2 * r' + 4) * (2 * r' + 3) := congrArg (· * _) (by omega)
          _ = 2 * r' * (2 * r') + 2 * r' * 3 + (4 * (2 * r') + 4 * 3) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 4 * (r' * r') + 14 * r' + 12 := by rw [two_mul_sq]; omega
      have p2 : (r' + 2 + 1) * (r' + 2) = r' * r' + 5 * r' + 6 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]; omega
      have p3 : (r' + 1) * r' = r' * r' + r' := by rw [Nat.add_mul, Nat.one_mul]
      have p4 : (r' + 2) * (r' + 2) = r' * r' + 4 * r' + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [p1, p2, p3, p4]; omega
    omega
  apply Classical.byContradiction; intro hlt
  have h2eH_lt : 2 * edgeCount (complGraph G) < r * r + r - 6 := by omega
  have ⟨hpart, hcard_sum, _, _, _⟩ := closed_partition G (by omega) hcl
  have ⟨hC_nbrA, hA_split, hA_compl, _, h2eH, h2sumA, h2eH_AG⟩ := closed_identities G (by omega) hcl
  have ha_ge := closed_a_ge_q_sub_1 G (by omega) (by omega) hcl hmin
  have hsumA_ge : card (setA G) * (r - 1) ≤ sumDegS (complGraph G) (setA G) := by
    rw [← sum_map_if_finRange (setA G) (r - 1)]
    unfold sumDegS; apply sum_map_le; intro x _
    cases hAx : setA G x
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]; have := of_decide_eq_true hAx; omega
  have hr_sq_ge : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have hr_mul_sub1 := mul_pred_add r (by omega)
  have hr1_mul_r2 := r1_mul_r2_add r (by omega)
  have hr_even : 2 * choose2 (r + 1) = r * r + r := by
    have := two_mul_choose2 (r + 1); rw [show r + 1 - 1 = r by omega, Nat.add_mul, Nat.one_mul] at this; exact this
  by_cases ha0 : card (setA G) = r - 2
  · have hb := closed_a_eq_q_sub_1_bound (r + 1) G (by omega) (by omega) (by omega) (by omega) hcl (by omega)
    rw [show 2 * r - (r + 1) - 1 = r - 2 by omega,
        show 2 * (r + 1) - (2 * r - (r + 1)) = r + 3 by omega] at hb
    have hmul : (r - 2) * (r + 3) + 6 = r * r + r := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      rw [hr', show r' + 2 - 2 = r' by omega, show r' + 2 + 3 = r' + 5 by omega,
          Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  · by_cases ha1 : card (setA G) = r - 1
    · have hdeg_r : ∀ x : Fin (2 * r), setA G x = true → r ≤ degG (complGraph G) x := by
        intro x hAx
        have hge : r - 1 ≤ degG (complGraph G) x := by have := of_decide_eq_true hAx; omega
        have hsp := hA_split x hAx
        have hco := hA_compl x hAx
        have hc_pos : 0 < (List.finRange (2 * r)).countP (fun y => setC G y && (complGraph G).adj x y) := by omega
        obtain ⟨y, _, hy⟩ := exists_mem_of_countP_pos (List.finRange (2 * r)) (fun y => setC G y && (complGraph G).adj x y) hc_pos
        have ⟨hCy, hxy⟩ := Bool.and_eq_true_iff.mp hy
        have hdy : degG (complGraph G) y < r - 1 := by have := (of_decide_eq_true hCy).2; omega
        have hsum := closed_H_edge_deg_sum G hcl x y hxy
        omega
      have hsumA_r : (r - 1) * r ≤ sumDegS (complGraph G) (setA G) := by
        rw [← ha1, ← sum_map_if_finRange (setA G) r]
        unfold sumDegS; apply sum_map_le; intro x _
        cases hAx : setA G x
        · exact Nat.le_refl 0
        · simp only [↓reduceIte]; exact hdeg_r x hAx
      rw [ha1, show r - 1 - 1 = r - 2 by omega] at h2sumA
      have h1 : (r - 1) * r = r * (r - 1) := Nat.mul_comm _ _
      omega
    · by_cases ha2 : card (setA G) = r
      · by_cases hc0 : card (setC G) = 0
        · have hfull : ∀ x : Fin (2 * r), setA G x = true → degG (complGraph G) x = card (setA G) - 1 + card (setC G) := by
            intro x hAx
            have hge : r - 1 ≤ degG (complGraph G) x := by have := of_decide_eq_true hAx; omega
            have hsp := hA_split x hAx
            have hco := hA_compl x hAx
            have hleC : (List.finRange (2 * r)).countP (fun y => setC G y && (complGraph G).adj x y) ≤ card (setC G) :=
              countP_mono_list _ _ _ (fun y _ hy => (Bool.and_eq_true_iff.mp hy).1)
            omega
          have hcut := (closed_cut_no_edges_out_of_A G (by omega) hcl hfull).1
          obtain ⟨u, huB⟩ := exists_mem_of_card_pos (setB G) (by omega)
          have hle := hcut (by simp [hc0]; omega) u huB
          have hge := hmin.1 u
          omega
        · obtain ⟨y, hCy⟩ := exists_mem_of_card_pos (setC G) (by omega)
          have ⟨hd1, hdh, hda, hsumA_y⟩ := closed_sumA_lower_by_C_vertex G (by omega) hcl y hCy
          obtain ⟨d, hd_eq⟩ : ∃ d, degG (complGraph G) y = d := ⟨_, rfl⟩
          rw [hd_eq] at hd1 hdh hda hsumA_y
          rw [ha2] at hsumA_y h2sumA hda
          rw [show (2 * r - 1) / 2 = r - 1 by omega] at hsumA_y hdh
          rw [show 2 * r - 2 - d = (r - 1) + (r - 1 - d) by omega] at hsumA_y
          rw [lin_comb_gen r (r - 1) (r - 1 - d) d hda] at hsumA_y
          have hq := mul_sub_ge_pred (r - 2) d hd1 (by omega)
          rw [show r - 2 + 1 - d = r - 1 - d by omega] at hq
          omega
      · by_cases ha3 : card (setA G) = r + 1
        · by_cases hc0 : card (setC G) = 0
          · have ha_a1 : card (setA G) * (card (setA G) - 1) = r * r + r := by
              rw [ha3, show r + 1 - 1 = r by omega, Nat.add_mul, Nat.one_mul]
            exact closed_ham_connected_contradiction G (by omega) (by omega) hcl hmin (by omega) (by simp [hc0]; omega)
          · obtain ⟨y, hCy⟩ := exists_mem_of_card_pos (setC G) (by omega)
            have ⟨hd1, hdh, hda, hsumA_y⟩ := closed_sumA_lower_by_C_vertex G (by omega) hcl y hCy
            have hsumC_ge := sumDegS_single_le (complGraph G) (setC G) y hCy
            obtain ⟨d, hd_eq⟩ : ∃ d, degG (complGraph G) y = d := ⟨_, rfl⟩
            rw [hd_eq] at hd1 hdh hda hsumA_y hsumC_ge
            rw [ha3] at hsumA_y hda
            rw [show (2 * r - 1) / 2 = r - 1 by omega] at hsumA_y hdh
            rw [show 2 * r - 2 - d = (r - 1) + (r - 1 - d) by omega] at hsumA_y
            rw [lin_comb_gen (r + 1) (r - 1) (r - 1 - d) d hda] at hsumA_y
            have hd_step : d * (r - d) = d * (r - 1 - d) + d := by
              calc d * (r - d) = d * ((r - 1 - d) + 1) := congrArg (d * ·) (by omega)
                _ = d * (r - 1 - d) + d := by rw [Nat.mul_add, Nat.mul_one]
            have hq := mul_sub_ge_pred (r - 1) d hd1 (by omega)
            rw [show r - 1 + 1 - d = r - d by omega] at hq
            have hr1r1 := r1_mul_rm1_add r (by omega)
            omega
        · have ha4 : r + 2 ≤ card (setA G) := by omega
          have hmul : (r + 2) * (r - 1) ≤ card (setA G) * (r - 1) := Nat.mul_le_mul_right (r - 1) ha4
          have hexp := r2_mul_rm1_add r (by omega)
          omega

/-! ### Section 7d: Infinite Family 3 — `p = 2r + 1, s = r + 2` (`r ≥ 4`) -/

/-- **Theorem (Infinite Family 3):** For EVERY `r ≥ 4`,
    `m(2r + 1, r + 2) = hendrysF2 (2r + 1) (r + 2)`.
    Resolves infinitely many open cases of Hendry (1988): `(15,9), (17,10), (19,11), ...`! -/
theorem hendry_odd_half_plus_two (r : Nat) (hr : 4 ≤ r) :
    IsExactMaxEdges (2 * r + 1) (r + 2) (hendrysF2 (2 * r + 1) (r + 2)) := by
  refine ⟨reduce_to_closed ?_, hendry_lower_bound_G2 (2 * r + 1) (r + 2) (by omega) (by omega) (by omega)⟩
  intro G hcl hmin
  have hcomp := edgeCount_add_compl G
  have hcp := two_mul_choose2 (2 * r + 1)
  have hcs := two_mul_choose2 (r + 2)
  have hcq := two_mul_choose2 (r - 1)
  suffices hgoal : r * r + 3 * r - 10 ≤ 2 * edgeCount (complGraph G) by
    unfold hendrysF2
    rw [show 2 * r + 1 - (r + 2) = r - 1 by omega]
    rw [show 2 * r + 1 - 1 = 2 * r by omega] at hcp
    rw [show r + 2 - 1 = r + 1 by omega] at hcs
    rw [show r - 1 - 1 = r - 2 by omega] at hcq
    have hpoly : (2 * r + 1) * (2 * r) = (r + 2) * (r + 1) + 2 * ((r - 1) * (r - 2)) + 2 * (r + 2) + (r * r + 3 * r - 10) := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      rw [hr', show r' + 2 - 1 = r' + 1 by omega, show r' + 2 - 2 = r' by omega]
      have p1 : (2 * (r' + 2) + 1) * (2 * (r' + 2)) = 4 * (r' * r') + 18 * r' + 20 := by
        calc (2 * (r' + 2) + 1) * (2 * (r' + 2))
            = (2 * r' + 5) * (2 * r' + 4) := by
                rw [show 2 * (r' + 2) + 1 = 2 * r' + 5 by omega, show 2 * (r' + 2) = 2 * r' + 4 by omega]
          _ = 2 * r' * (2 * r') + 2 * r' * 4 + (5 * (2 * r') + 5 * 4) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 4 * (r' * r') + 18 * r' + 20 := by rw [two_mul_sq]; omega
      have p2 : (r' + 2 + 2) * (r' + 2 + 1) = r' * r' + 7 * r' + 12 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have p3 : (r' + 1) * r' = r' * r' + r' := by rw [Nat.add_mul, Nat.one_mul]
      have p4 : (r' + 2) * (r' + 2) = r' * r' + 4 * r' + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [p1, p2, p3, p4]; omega
    omega
  apply Classical.byContradiction; intro hlt
  have h2eH_lt : 2 * edgeCount (complGraph G) < r * r + 3 * r - 10 := by omega
  have ⟨hpart, hcard_sum, _, _, _⟩ := closed_partition G (by omega) hcl
  have ⟨hC_nbrA, hA_split, hA_compl, _, h2eH, h2sumA, h2eH_AG⟩ := closed_identities G (by omega) hcl
  have ha_ge := closed_a_ge_q_sub_1 G (by omega) (by omega) hcl hmin
  have hsumA_ge : card (setA G) * r ≤ sumDegS (complGraph G) (setA G) := by
    rw [← sum_map_if_finRange (setA G) r]
    unfold sumDegS; apply sum_map_le; intro x _
    cases hAx : setA G x
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]; have := of_decide_eq_true hAx; omega
  have hr_sq_ge : 4 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have hr_mul_sub1 := mul_pred_add r (by omega)
  have hr1_mul_r2 := r1_mul_r2_add r (by omega)
  have hr_even : 2 * choose2 (r + 1) = r * r + r := by
    have := two_mul_choose2 (r + 1); rw [show r + 1 - 1 = r by omega, Nat.add_mul, Nat.one_mul] at this; exact this
  have hminC : ∀ (hc_pos : 0 < card (setC G)), ∃ y : Fin (2 * r + 1), setC G y = true ∧
      card (setC G) * degG (complGraph G) y ≤ sumDegS (complGraph G) (setC G) ∧
      ∀ z : Fin (2 * r + 1), setC G z = true → degG (complGraph G) y ≤ degG (complGraph G) z := by
    intro hc_pos
    obtain ⟨y, hCy, hmin_y⟩ := exists_min_on_finRange (setC G) (degG (complGraph G)) hc_pos
    refine ⟨y, hCy, ?_, hmin_y⟩
    rw [← sum_map_if_finRange (setC G) (degG (complGraph G) y)]
    unfold sumDegS; apply sum_map_le; intro z _
    cases hCz : setC G z
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]; exact hmin_y z hCz
  by_cases ha0 : card (setA G) = r - 2
  · have hb := closed_a_eq_q_sub_1_bound (r + 2) G (by omega) (by omega) (by omega) (by omega) hcl (by omega)
    rw [show 2 * r + 1 - (r + 2) - 1 = r - 2 by omega,
        show 2 * (r + 2) - (2 * r + 1 - (r + 2)) = r + 5 by omega] at hb
    have hmul : (r - 2) * (r + 5) + 10 = r * r + 3 * r := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      rw [hr', show r' + 2 - 2 = r' by omega, show r' + 2 + 5 = r' + 7 by omega,
          Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  · by_cases ha1 : card (setA G) = r - 1
    · obtain ⟨x0, hx0A⟩ := exists_mem_of_card_pos (setA G) (by omega)
      have hc_ge2 : 2 ≤ card (setC G) := by
        have hge := of_decide_eq_true hx0A
        have hsp := hA_split x0 hx0A
        have hco := hA_compl x0 hx0A
        have hleC : (List.finRange (2 * r + 1)).countP (fun y => setC G y && (complGraph G).adj x0 y) ≤ card (setC G) :=
          countP_mono_list _ _ _ (fun y _ hy => (Bool.and_eq_true_iff.mp hy).1)
        omega
      by_cases hc2 : card (setC G) = 2
      · have hfull : ∀ x : Fin (2 * r + 1), setA G x = true → degG (complGraph G) x = card (setA G) - 1 + card (setC G) := by
          intro x hAx
          have hge := of_decide_eq_true hAx
          have hsp := hA_split x hAx
          have hco := hA_compl x hAx
          have hleC : (List.finRange (2 * r + 1)).countP (fun y => setC G y && (complGraph G).adj x y) ≤ card (setC G) :=
            countP_mono_list _ _ _ (fun y _ hy => (Bool.and_eq_true_iff.mp hy).1)
          omega
        have hcut := (closed_cut_no_edges_out_of_A G (by omega) hcl hfull).1
        obtain ⟨u, huB⟩ := exists_mem_of_card_pos (setB G) (by omega)
        have hle := hcut (by simp [hc2]; omega) u huB
        have hge := hmin.1 u
        omega
      · obtain ⟨y, hCy, hsumC_min, _⟩ := hminC (by omega)
        have ⟨hd1, hdh, hda, hsumA_y⟩ := closed_sumA_lower_by_C_vertex G (by omega) hcl y hCy
        obtain ⟨d, hd_eq⟩ : ∃ d, degG (complGraph G) y = d := ⟨_, rfl⟩
        rw [hd_eq] at hd1 hdh hda hsumA_y hsumC_min
        rw [show (2 * r + 1 - 1) / 2 = r by omega] at hsumA_y hdh
        by_cases hd_max : d = r - 1
        · by_cases hc3 : card (setC G) = 3
          · rw [hc3, hd_max] at hsumC_min
            have h1 : card (setA G) * (card (setA G) - 1) + 3 * r = r * r + 2 := by
              rw [ha1, show r - 1 - 1 = r - 2 by omega]; exact hr1_mul_r2
            exact closed_ham_connected_contradiction G (by omega) (by omega) hcl hmin (by omega) (by simp [hc3]; omega)
          · have hc4 : 4 * (r - 1) ≤ card (setC G) * d := by rw [hd_max]; exact Nat.mul_le_mul_right (r - 1) (by omega)
            rw [ha1] at hsumA_ge
            have h1 : (r - 1) * r = r * (r - 1) := Nat.mul_comm _ _
            omega
        · rw [ha1] at hsumA_y h2sumA hda
          rw [show r - 1 - 1 = r - 2 by omega] at h2sumA
          rw [show 2 * r + 1 - 2 - d = r + (r - 1 - d) by omega] at hsumA_y
          rw [lin_comb_gen (r - 1) r (r - 1 - d) d hda] at hsumA_y
          have hq := mul_sub_ge_pred (r - 2) d hd1 (by omega)
          rw [show r - 2 + 1 - d = r - 1 - d by omega] at hq
          have h1 : (r - 1) * r = r * (r - 1) := Nat.mul_comm _ _
          omega
    · by_cases ha2 : card (setA G) = r
      · have hc_ge1 : 1 ≤ card (setC G) := by
          obtain ⟨x0, hx0A⟩ := exists_mem_of_card_pos (setA G) (by omega)
          have hge := of_decide_eq_true hx0A
          have hsp := hA_split x0 hx0A
          have hco := hA_compl x0 hx0A
          have hleC : (List.finRange (2 * r + 1)).countP (fun y => setC G y && (complGraph G).adj x0 y) ≤ card (setC G) :=
            countP_mono_list _ _ _ (fun y _ hy => (Bool.and_eq_true_iff.mp hy).1)
          omega
        have hc_ge2 : 2 ≤ card (setC G) := by
          apply Classical.byContradiction; intro hnot
          have hc1 : card (setC G) = 1 := by omega
          have hsumC_ge_a : card (setA G) ≤ sumDegS (complGraph G) (setC G) := by
            have ⟨_, _, _, hsumC_eq, _, _, _⟩ := closed_identities G (by omega) hcl
            rw [hsumC_eq]
            have h1 : card (setA G) * 1 = ((List.finRange (2 * r + 1)).map (fun x => if setA G x then 1 else 0)).sum :=
              (sum_map_if_finRange (setA G) 1).symm
            rw [Nat.mul_one] at h1; rw [h1]
            apply sum_map_le; intro x _
            cases hAx : setA G x
            · exact Nat.le_refl 0
            · simp only [↓reduceIte]
              have hge := of_decide_eq_true hAx
              have hsp := hA_split x hAx
              have hco := hA_compl x hAx
              omega
          have hsumC_lt_r : sumDegS (complGraph G) (setC G) ≤ card (setC G) * (r - 1) := by
            rw [← sum_map_if_finRange (setC G) (r - 1)]
            unfold sumDegS; apply sum_map_le; intro y _
            cases hCy : setC G y
            · exact Nat.le_refl 0
            · simp only [↓reduceIte]; have := (of_decide_eq_true hCy).2; omega
          rw [hc1, Nat.one_mul] at hsumC_lt_r
          omega
        obtain ⟨y, hCy, hsumC_min, _⟩ := hminC (by omega)
        have ⟨hd1, hdh, hda, hsumA_y⟩ := closed_sumA_lower_by_C_vertex G (by omega) hcl y hCy
        obtain ⟨d, hd_eq⟩ : ∃ d, degG (complGraph G) y = d := ⟨_, rfl⟩
        rw [hd_eq] at hd1 hdh hda hsumA_y hsumC_min
        rw [show (2 * r + 1 - 1) / 2 = r by omega] at hsumA_y hdh
        by_cases hd_max : d = r - 1
        · by_cases hc2 : card (setC G) = 2
          · rw [hc2, hd_max] at hsumC_min
            have h1 : card (setA G) * (card (setA G) - 1) + r = r * r := by rw [ha2]; exact hr_mul_sub1
            exact closed_ham_connected_contradiction G (by omega) (by omega) hcl hmin (by omega) (by simp [hc2]; omega)
          · have hc3 : 3 * (r - 1) ≤ card (setC G) * d := by rw [hd_max]; exact Nat.mul_le_mul_right (r - 1) (by omega)
            rw [ha2] at hsumA_ge
            omega
        · rw [ha2] at hsumA_y h2sumA hda
          rw [show 2 * r + 1 - 2 - d = r + (r - 1 - d) by omega] at hsumA_y
          rw [lin_comb_gen r r (r - 1 - d) d hda] at hsumA_y
          have hq := mul_sub_ge_pred (r - 2) d hd1 (by omega)
          rw [show r - 2 + 1 - d = r - 1 - d by omega] at hq
          omega
      · by_cases ha3 : card (setA G) = r + 1
        · by_cases hc0 : card (setC G) = 0
          · have hfull : ∀ x : Fin (2 * r + 1), setA G x = true → degG (complGraph G) x = card (setA G) - 1 + card (setC G) := by
              intro x hAx
              have hge := of_decide_eq_true hAx
              have hsp := hA_split x hAx
              have hco := hA_compl x hAx
              have hleC : (List.finRange (2 * r + 1)).countP (fun y => setC G y && (complGraph G).adj x y) ≤ card (setC G) :=
                countP_mono_list _ _ _ (fun y _ hy => (Bool.and_eq_true_iff.mp hy).1)
              omega
            have hcut := (closed_cut_no_edges_out_of_A G (by omega) hcl hfull).2
            obtain ⟨u, huB⟩ := exists_mem_of_card_pos (setB G) (by omega)
            have h0 := hcut (by simp [hc0]; omega) u huB
            have hge := hmin.1 u
            omega
          · by_cases hc1 : card (setC G) = 1
            · obtain ⟨y, hCy, hsumC_min, _⟩ := hminC (by omega)
              have ⟨hd1, hdh, hda, hsumA_y⟩ := closed_sumA_lower_by_C_vertex G (by omega) hcl y hCy
              obtain ⟨d, hd_eq⟩ : ∃ d, degG (complGraph G) y = d := ⟨_, rfl⟩
              rw [hd_eq] at hd1 hdh hda hsumA_y hsumC_min
              rw [show (2 * r + 1 - 1) / 2 = r by omega] at hsumA_y hdh
              have hd_ge : r - 2 ≤ d := by
                have hpos : 0 < (List.finRange (2 * r + 1)).countP (fun x => setA G x && (complGraph G).adj y x) := by
                  rw [← hC_nbrA y hCy, hd_eq]; exact hd1
                obtain ⟨x0, _, hx0⟩ := exists_mem_of_countP_pos (List.finRange (2 * r + 1)) (fun x => setA G x && (complGraph G).adj y x) hpos
                have ⟨hx0A, hyx0⟩ := Bool.and_eq_true_iff.mp hx0
                have hsum := closed_H_edge_deg_sum G hcl y x0 hyx0
                rw [hd_eq] at hsum
                have hsp := hA_split x0 hx0A
                have hco := hA_compl x0 hx0A
                have hleC : (List.finRange (2 * r + 1)).countP (fun z => setC G z && (complGraph G).adj x0 z) ≤ card (setC G) :=
                  countP_mono_list _ _ _ (fun z _ hz => (Bool.and_eq_true_iff.mp hz).1)
                omega
              by_cases hd_max : d = r - 1
              · rw [hc1, hd_max, Nat.one_mul] at hsumC_min
                have h1 : card (setA G) * (card (setA G) - 1) = r * r + r := by
                  rw [ha3, show r + 1 - 1 = r by omega, Nat.add_mul, Nat.one_mul]
                exact closed_ham_connected_contradiction G (by omega) (by omega) hcl hmin (by omega) (by simp [hc1]; omega)
              · have hd_eq2 : d = r - 2 := by omega
                rw [hc1, hd_eq2, Nat.one_mul] at hsumC_min
                rw [ha3] at hsumA_y
                rw [show 2 * r + 1 - 2 - d = r + 1 by omega, show r + 1 - d = 3 by omega, hd_eq2] at hsumA_y
                have hexp := rm2_mul_r1_add r (by omega)
                omega
            · obtain ⟨y, hCy, hsumC_min, _⟩ := hminC (by omega)
              have ⟨hd1, hdh, hda, hsumA_y⟩ := closed_sumA_lower_by_C_vertex G (by omega) hcl y hCy
              obtain ⟨d, hd_eq⟩ : ∃ d, degG (complGraph G) y = d := ⟨_, rfl⟩
              rw [hd_eq] at hd1 hdh hda hsumA_y hsumC_min
              rw [show (2 * r + 1 - 1) / 2 = r by omega] at hsumA_y hdh
              have hc_ge_gap : r - 1 - d ≤ card (setC G) := by
                have hpos : 0 < (List.finRange (2 * r + 1)).countP (fun x => setA G x && (complGraph G).adj y x) := by
                  rw [← hC_nbrA y hCy, hd_eq]; exact hd1
                obtain ⟨x0, _, hx0⟩ := exists_mem_of_countP_pos (List.finRange (2 * r + 1)) (fun x => setA G x && (complGraph G).adj y x) hpos
                have ⟨hx0A, hyx0⟩ := Bool.and_eq_true_iff.mp hx0
                have hsum := closed_H_edge_deg_sum G hcl y x0 hyx0
                rw [hd_eq] at hsum
                have hsp := hA_split x0 hx0A
                have hco := hA_compl x0 hx0A
                have hleC : (List.finRange (2 * r + 1)).countP (fun z => setC G z && (complGraph G).adj x0 z) ≤ card (setC G) :=
                  countP_mono_list _ _ _ (fun z _ hz => (Bool.and_eq_true_iff.mp hz).1)
                omega
              rw [ha3] at hsumA_y hda
              rw [show 2 * r + 1 - 2 - d = r + (r - 1 - d) by omega] at hsumA_y
              rw [lin_comb_gen (r + 1) r (r - 1 - d) d hda] at hsumA_y
              have hr1r : (r + 1) * r = r * r + r := by rw [Nat.add_mul, Nat.one_mul]
              by_cases hd_max : d = r - 1
              · have hc2 : 2 * (r - 1) ≤ card (setC G) * d := by rw [hd_max]; exact Nat.mul_le_mul_right (r - 1) (by omega)
                omega
              · have hq := mul_sub_ge_pred (r - 2) d hd1 (by omega)
                rw [show r - 2 + 1 - d = r - 1 - d by omega] at hq
                have hcd : d * (r - 1 - d) ≤ card (setC G) * d := by
                  rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right d hc_ge_gap
                omega
        · by_cases ha4 : card (setA G) = r + 2
          · by_cases hc0 : card (setC G) = 0
            · have h1 : card (setA G) * (card (setA G) - 1) = r * r + 3 * r + 2 := by
                rw [ha4, show r + 2 - 1 = r + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
              exact closed_ham_connected_contradiction G (by omega) (by omega) hcl hmin (by omega) (by simp [hc0]; omega)
            · obtain ⟨y, hCy⟩ := exists_mem_of_card_pos (setC G) (by omega)
              have ⟨hd1, hdh, hda, hsumA_y⟩ := closed_sumA_lower_by_C_vertex G (by omega) hcl y hCy
              have hsumC_ge := sumDegS_single_le (complGraph G) (setC G) y hCy
              obtain ⟨d, hd_eq⟩ : ∃ d, degG (complGraph G) y = d := ⟨_, rfl⟩
              rw [hd_eq] at hd1 hdh hda hsumA_y hsumC_ge
              rw [ha4] at hsumA_y hda
              rw [show (2 * r + 1 - 1) / 2 = r by omega] at hsumA_y hdh
              rw [show 2 * r + 1 - 2 - d = r + (r - 1 - d) by omega] at hsumA_y
              rw [lin_comb_gen (r + 2) r (r - 1 - d) d hda] at hsumA_y
              have hd_step : d * (r - d) = d * (r - 1 - d) + d := by
                calc d * (r - d) = d * ((r - 1 - d) + 1) := congrArg (d * ·) (by omega)
                  _ = d * (r - 1 - d) + d := by rw [Nat.mul_add, Nat.mul_one]
              have hq := mul_sub_ge_pred (r - 1) d hd1 (by omega)
              rw [show r - 1 + 1 - d = r - d by omega] at hq
              have hr2r : (r + 2) * r = r * r + 2 * r := by rw [Nat.add_mul]
              omega
          · have ha5 : r + 3 ≤ card (setA G) := by omega
            have hmul : (r + 3) * r ≤ card (setA G) * r := Nat.mul_le_mul_right r ha5
            have hexp : (r + 3) * r = r * r + 3 * r := by rw [Nat.add_mul]
            omega

/-! ### Section 7e: Concrete Open-Case Corollaries (ALL Open Cases of Hendry 1988 with `p ≤ 17`) -/

theorem m_9_5_eq_27   : IsExactMaxEdges  9  5  27 := hendry_odd_half_plus_one  4 (by decide)
theorem m_11_6_eq_41  : IsExactMaxEdges 11  6  41 := hendry_odd_half_plus_one  5 (by decide)
theorem m_12_7_eq_48  : IsExactMaxEdges 12  7  48 := hendry_even_half_plus_one 6 (by decide)
theorem m_13_7_eq_58  : IsExactMaxEdges 13  7  58 := hendry_odd_half_plus_one  6 (by decide)
theorem m_14_8_eq_66  : IsExactMaxEdges 14  8  66 := hendry_even_half_plus_one 7 (by decide)
theorem m_15_8_eq_78  : IsExactMaxEdges 15  8  78 := hendry_odd_half_plus_one  7 (by decide)
theorem m_15_9_eq_75  : IsExactMaxEdges 15  9  75 := hendry_odd_half_plus_two  7 (by decide)
theorem m_16_9_eq_87  : IsExactMaxEdges 16  9  87 := hendry_even_half_plus_one 8 (by decide)
theorem m_17_9_eq_101 : IsExactMaxEdges 17  9 101 := hendry_odd_half_plus_one  8 (by decide)
theorem m_17_10_eq_97 : IsExactMaxEdges 17 10  97 := hendry_odd_half_plus_two  8 (by decide)

/-- Combined headline corollary: resolves EVERY open case `(p, s)` with `p / 2 < s < (2p - 2) / 3`
    of Hendry (1988) for all `p ≤ 17` (first remaining open case is `(18, 11)`). -/
theorem hendry_all_open_up_to_17 :
    IsExactMaxEdges  9  5  27 ∧
    IsExactMaxEdges 11  6  41 ∧
    IsExactMaxEdges 12  7  48 ∧
    IsExactMaxEdges 13  7  58 ∧
    IsExactMaxEdges 14  8  66 ∧
    IsExactMaxEdges 15  8  78 ∧
    IsExactMaxEdges 15  9  75 ∧
    IsExactMaxEdges 16  9  87 ∧
    IsExactMaxEdges 17  9 101 ∧
    IsExactMaxEdges 17 10  97 :=
  ⟨m_9_5_eq_27, m_11_6_eq_41, m_12_7_eq_48, m_13_7_eq_58, m_14_8_eq_66,
   m_15_8_eq_78, m_15_9_eq_75, m_16_9_eq_87, m_17_9_eq_101, m_17_10_eq_97⟩

end HendryHamPath

#print axioms HendryHamPath.bondy_chvatal_H_invariant
#print axioms HendryHamPath.clique_complement_gap
#print axioms HendryHamPath.path_cover_join_ham_connected
#print axioms HendryHamPath.matching_clique_join_ham_connected
#print axioms HendryHamPath.hpDeg_le_of_cut
#print axioms HendryHamPath.hpDeg_zero_of_cut
#print axioms HendryHamPath.hendry_lower_bound_G2
#print axioms HendryHamPath.hendry_odd_half_plus_one
#print axioms HendryHamPath.hendry_even_half_plus_one
#print axioms HendryHamPath.hendry_odd_half_plus_two
#print axioms HendryHamPath.hendry_all_open_up_to_17
