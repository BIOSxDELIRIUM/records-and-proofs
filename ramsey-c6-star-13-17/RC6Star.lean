/-
  Zero-import Lean 4.36 formal proof of five exact cycle-versus-star Ramsey numbers:
    R(C_6, K_{1,13}) = 18
    R(C_6, K_{1,14}) = 19
    R(C_6, K_{1,15}) = 20
    R(C_6, K_{1,16}) = 21
    R(C_6, K_{1,17}) = 22

  (Extends Zhang-Broersma-Chen 2016 [n <= 11] and Sun-Shao 2018 [R(C_6, K_{1,12}) = 17],
   confirmed open in Radziszowski Dynamic Survey DS1 Rev. #18, April 24, 2026.)

  ZERO imports, ZERO sorry, ZERO axiom, ZERO native_decide.
  Compile with: /opt/homebrew/bin/lean RC6Star.lean
-/

namespace RC6Star

macro "by_contra" h:ident : tactic =>
  `(tactic| refine Classical.byContradiction fun $h:ident => ?_)

macro "push_neg" "at" h:ident : tactic =>
  `(tactic| simp only [Classical.not_forall, Classical.not_not, not_exists, not_and, not_or, Nat.not_le, Nat.not_lt, Bool.not_eq_true] at $h:ident)

theorem bne_comm_eq {α : Type} [BEq α] [LawfulBEq α] (a b : α) : (a != b) = (b != a) := by
  by_cases h : a = b
  · subst h; simp
  · have hba : b ≠ a := Ne.symm h
    have h1 : (a != b) = true := by rw [bne_iff_ne]; exact h
    have h2 : (b != a) = true := by rw [bne_iff_ne]; exact hba
    rw [h1, h2]

theorem beq_comm_eq {α : Type} [BEq α] [LawfulBEq α] (a b : α) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have hba : b ≠ a := Ne.symm h
    have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne hba
    rw [h1, h2]

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on hxs (fun a ha b hb h =>
      hinj a (by simp [ha]) b (by simp [hb]) h)⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hyx : y = x := hinj y (by simp [hy]) x (by simp) hfy
    exact hx (hyx ▸ hy)

theorem nodup_get_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ (i j : Fin xs.length), xs.get i = xs.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hnd, i, j, heq => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ] at heq
        exact False.elim (hx (heq ▸ List.getElem_mem j'.isLt))
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ] at heq
        exact False.elim (hx (heq.symm ▸ List.getElem_mem i'.isLt))
      | succ j' =>
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at heq
        have hij := nodup_get_inj hxs i' j' heq
        exact congrArg Fin.succ hij

/-! ## 1. Exact 2-coloring definitions -/

def AllDistinct6 {α : Type} (a b c d e f : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
  b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
  c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
  d ≠ e ∧ d ≠ f ∧
  e ≠ f

def HasC6 {N : Nat} (G : Fin N → Fin N → Bool) : Prop :=
  ∃ a b c d e f : Fin N,
    AllDistinct6 a b c d e f ∧
    G a b = true ∧ G b c = true ∧ G c d = true ∧
    G d e = true ∧ G e f = true ∧ G f a = true

/-- A blue star K_{1,n} in a 2-coloring where `true` = red and `false` = blue:
    a center vertex `v` with `n` distinct neighbors `≠ v` all joined by `false` edges. -/
def HasBlueStar {N : Nat} (G : Fin N → Fin N → Bool) (n : Nat) : Prop :=
  ∃ v : Fin N, ∃ leaves : List (Fin N),
    leaves.length = n ∧ leaves.Nodup ∧ v ∉ leaves ∧ ∀ u ∈ leaves, G v u = false

/-- Exact Ramsey number statement: R(C_6, K_{1,n}) = N.
    Note: the upper bound holds for ALL symmetric `color : Fin N → Fin N → Bool`
    (no irreflexivity assumption needed); the lower bound also provides irreflexivity. -/
def IsRamseyC6Star (n N : Nat) : Prop :=
  (∃ color : Fin (N - 1) → Fin (N - 1) → Bool,
     (∀ u v, color u v = color v u) ∧ (∀ u, color u u = false) ∧
     ¬ HasC6 color ∧ ¬ HasBlueStar color n) ∧
  (∀ color : Fin N → Fin N → Bool,
     (∀ u v, color u v = color v u) → HasC6 color ∨ HasBlueStar color n)

/-! ## 2. Basic list & finite-counting lemmas (pure Init) -/

def allFin (N : Nat) : List (Fin N) := List.finRange N

def degIn {N : Nat} (G : Fin N → Fin N → Bool) (A : List (Fin N)) (v : Fin N) : Nat :=
  (A.filter (fun u => u != v && G v u)).length

def deg {N : Nat} (G : Fin N → Fin N → Bool) (v : Fin N) : Nat :=
  degIn G (allFin N) v

def nbhdIn {N : Nat} (G : Fin N → Fin N → Bool) (A : List (Fin N)) (v : Fin N) : List (Fin N) :=
  A.filter (fun u => u != v && G v u)

def sumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumNat f xs

theorem sumNat_congr {α : Type} {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → sumNat f xs = sumNat g xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [sumNat]
    rw [h x (by simp), sumNat_congr (fun y hy => h y (by simp [hy]))]

theorem sumNat_le_sumNat {α : Type} {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → sumNat f xs ≤ sumNat g xs
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [sumNat]
    have h1 := h x (by simp)
    have h2 := sumNat_le_sumNat (xs := xs) (fun y hy => h y (by simp [hy]))
    omega

theorem sumNat_add {α : Type} (f g : α → Nat) :
    ∀ xs : List α, sumNat (fun x => f x + g x) xs = sumNat f xs + sumNat g xs
  | [] => by simp [sumNat]
  | x :: xs => by
    simp only [sumNat, sumNat_add f g xs]
    omega

theorem sumNat_const {α : Type} (c : Nat) :
    ∀ xs : List α, sumNat (fun _ => c) xs = c * xs.length
  | [] => by simp [sumNat]
  | x :: xs => by
    simp only [sumNat, List.length_cons, sumNat_const c xs]
    rw [Nat.mul_succ]
    omega

theorem sumNat_append {α : Type} (f : α → Nat) :
    ∀ xs ys : List α, sumNat f (xs ++ ys) = sumNat f xs + sumNat f ys
  | [], ys => by simp [sumNat]
  | x :: xs, ys => by
    simp only [List.cons_append, sumNat, sumNat_append f xs ys]
    omega

theorem sumNat_sub_add_le {α : Type} (f g : α → Nat) :
    ∀ xs : List α, sumNat (fun x => f x - g x) xs + sumNat g xs ≥ sumNat f xs
  | [] => by simp [sumNat]
  | x :: xs => by
    simp only [sumNat]
    have ih := sumNat_sub_add_le f g xs
    omega

theorem sumNat_ge_single {α : Type} (f : α → Nat) {x : α} :
    ∀ {xs : List α}, x ∈ xs → f x ≤ sumNat f xs
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [sumNat]
    cases h with
    | head => omega
    | tail _ hmem =>
      have ih := sumNat_ge_single f hmem
      omega

theorem sumNat_swap {α β : Type} (f : α → β → Nat) :
    ∀ (xs : List α) (ys : List β),
      sumNat (fun x => sumNat (fun y => f x y) ys) xs =
      sumNat (fun y => sumNat (fun x => f x y) xs) ys
  | [], ys => by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [sumNat] at *; omega
  | x :: xs, ys => by
    simp only [sumNat, sumNat_swap f xs ys]
    rw [← sumNat_add]

theorem sumNat_indicator_eq_filter_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, sumNat (fun x => if p x then 1 else 0) xs = (xs.filter p).length
  | [] => by simp [sumNat]
  | x :: xs => by
    simp only [sumNat, List.filter_cons]
    cases hpx : p x <;> simp [sumNat_indicator_eq_filter_length p xs] <;> omega

theorem nodup_len_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hx : x ∈ ys := hsub x (by simp)
    have hnd' := (List.nodup_cons.mp hnd)
    have ih : xs.length ≤ (ys.erase x).length :=
      nodup_len_le_of_subset hnd'.2 (fun y hy => by
        have hyys : y ∈ ys := hsub y (by simp [hy])
        have hyx : y ≠ x := fun heq => hnd'.1 (heq ▸ hy)
        exact List.mem_erase_of_ne hyx |>.mpr hyys)
    have her : (ys.erase x).length + 1 = ys.length := by
      have := List.length_erase_of_mem hx
      have hpos : 0 < ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

theorem mem_nbhdIn {N : Nat} {G : Fin N → Fin N → Bool} {A : List (Fin N)} {v u : Fin N} :
    u ∈ nbhdIn G A v ↔ u ∈ A ∧ u ≠ v ∧ G v u = true := by
  simp [nbhdIn, List.mem_filter, bne_iff_ne]

theorem degIn_eq_sum {N : Nat} (G : Fin N → Fin N → Bool) (A : List (Fin N)) (v : Fin N) :
    degIn G A v = sumNat (fun u => if u != v && G v u then 1 else 0) A := by
  unfold degIn
  rw [sumNat_indicator_eq_filter_length]

theorem degIn_symm_sum {N : Nat} {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (A B : List (Fin N)) :
    sumNat (fun u => degIn G B u) A = sumNat (fun v => degIn G A v) B := by
  conv =>
    lhs
    arg 1
    ext u
    rw [degIn_eq_sum]
  conv =>
    rhs
    arg 1
    ext v
    rw [degIn_eq_sum]
  rw [sumNat_swap]
  apply sumNat_congr
  intro v _
  apply sumNat_congr
  intro u _
  have heq : (v != u) = (u != v) := bne_comm_eq v u
  rw [heq, hsym u v]

theorem filter_length_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => by simp
  | x :: xs => by
    have ih := filter_length_add_not p xs
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem filter_length_eq_of_iff {α : Type} {p q : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = q x) : (xs.filter p).length = (xs.filter q).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have htl := ih (fun x hx => h x (by simp [hx]))
    simp only [List.filter_cons, ha]
    cases q a <;> simp [htl]

theorem degIn_partition {N : Nat} (G : Fin N → Fin N → Bool) (A B : List (Fin N))
    (p : Fin N → Bool) (v : Fin N)
    (hpart : ∀ u ∈ A, (p u = true → u ∈ B) ∧ (p u = false → u ∉ B))
    (hsub : ∀ u ∈ B, u ∈ A) (hndA : A.Nodup) (hndB : B.Nodup) :
    degIn G A v = degIn G B v + degIn G (A.filter (fun u => !p u)) v := by
  have h1 : (A.filter (fun u => (u != v && G v u) && p u)).length +
            (A.filter (fun u => (u != v && G v u) && !p u)).length =
            (A.filter (fun u => u != v && G v u)).length := by
    have := filter_length_add_not p (A.filter (fun u => u != v && G v u))
    have ha : (A.filter (fun u => u != v && G v u)).filter p =
              A.filter (fun u => (u != v && G v u) && p u) := by
      rw [List.filter_filter]; apply List.filter_congr; intro u _; exact Bool.and_comm _ _
    have hb : (A.filter (fun u => u != v && G v u)).filter (fun u => !p u) =
              A.filter (fun u => (u != v && G v u) && !p u) := by
      rw [List.filter_filter]; apply List.filter_congr; intro u _; exact Bool.and_comm _ _
    rw [ha, hb] at this; exact this
  have hB : (A.filter (fun u => (u != v && G v u) && p u)).length = degIn G B v := by
    unfold degIn
    have hle1 : (A.filter (fun u => (u != v && G v u) && p u)).length ≤
                (B.filter (fun u => u != v && G v u)).length := by
      apply nodup_len_le_of_subset (hndA.filter _)
      intro u hu
      simp only [List.mem_filter, Bool.and_eq_true] at hu ⊢
      exact ⟨(hpart u hu.1).1 hu.2.2, hu.2.1⟩
    have hle2 : (B.filter (fun u => u != v && G v u)).length ≤
                (A.filter (fun u => (u != v && G v u) && p u)).length := by
      apply nodup_len_le_of_subset (hndB.filter _)
      intro u hu
      simp only [List.mem_filter, Bool.and_eq_true] at hu ⊢
      have huA := hsub u hu.1
      have hpu : p u = true := by
        cases hp : p u
        · exact False.elim ((hpart u huA).2 hp hu.1)
        · rfl
      exact ⟨huA, hu.2, hpu⟩
    omega
  have hC : (A.filter (fun u => (u != v && G v u) && !p u)).length =
            degIn G (A.filter (fun u => !p u)) v := by
    unfold degIn
    rw [List.filter_filter]
  unfold degIn at *
  omega

theorem degIn_le_length {N : Nat} (G : Fin N → Fin N → Bool) (A : List (Fin N)) (v : Fin N) :
    degIn G A v ≤ A.length := by
  exact List.length_filter_le _ _

theorem degIn_le_length_sub_one {N : Nat} (G : Fin N → Fin N → Bool) {A : List (Fin N)}
    (hnd : A.Nodup) {v : Fin N} (hv : v ∈ A) :
    degIn G A v + 1 ≤ A.length := by
  have hsub : degIn G A v ≤ (A.erase v).length := by
    apply nodup_len_le_of_subset (hnd.filter _)
    intro u hu
    simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hu
    exact List.mem_erase_of_ne hu.2.1 |>.mpr hu.1
  have := List.length_erase_of_mem hv
  have := List.length_pos_of_mem hv
  omega

theorem degIn_filter_split {N : Nat} (G : Fin N → Fin N → Bool) (A : List (Fin N))
    (p : Fin N → Bool) (v : Fin N) :
    degIn G A v = degIn G (A.filter p) v + degIn G (A.filter (fun u => !p u)) v := by
  have := filter_length_add_not p (A.filter (fun u => u != v && G v u))
  have ha : (A.filter (fun u => u != v && G v u)).filter p =
            (A.filter p).filter (fun u => u != v && G v u) := by
    rw [List.filter_filter, List.filter_filter]; apply List.filter_congr; intro u _; exact Bool.and_comm _ _
  have hb : (A.filter (fun u => u != v && G v u)).filter (fun u => !p u) =
            (A.filter (fun u => !p u)).filter (fun u => u != v && G v u) := by
    rw [List.filter_filter, List.filter_filter]; apply List.filter_congr; intro u _; exact Bool.and_comm _ _
  rw [ha, hb] at this; unfold degIn; exact this.symm

theorem sum_deg_even {N : Nat} {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (A : List (Fin N)) :
    sumNat (fun u => degIn G A u) A % 2 = 0 := by
  induction A with
  | nil => simp [sumNat]
  | cons a as ih =>
    simp only [sumNat]
    have hsplit : ∀ u, degIn G (a :: as) u = (if u != a && G u a then 1 else 0) + degIn G as u := by
      intro u
      have heq_ne : (a != u) = (u != a) := bne_comm_eq a u
      unfold degIn
      rw [List.filter_cons, heq_ne]
      cases (u != a && G u a) <;> simp <;> omega
    have htail : sumNat (fun u => degIn G (a :: as) u) as =
                 sumNat (fun u => if u != a && G u a then 1 else 0) as +
                 sumNat (fun u => degIn G as u) as := by
      rw [← sumNat_add]
      exact sumNat_congr (fun u _ => hsplit u)
    have hhead : degIn G (a :: as) a = degIn G as a := by
      simp [degIn, List.filter_cons]
    have hcross : sumNat (fun u => if u != a && G u a then 1 else 0) as = degIn G as a := by
      rw [degIn_eq_sum]
      apply sumNat_congr
      intro u _
      rw [hsym u a]
    rw [hhead, htail, hcross]
    omega

theorem sum_pair_disjoint_le {α β : Type} [DecidableEq β] (f : α → List β) (B : List β)
    (hndB : B.Nodup) :
    ∀ {S : List α}, S.Nodup →
      (∀ x ∈ S, (f x).Nodup) →
      (∀ x ∈ S, ∀ y ∈ f x, y ∈ B) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ z ∈ f x, z ∉ f y) →
      sumNat (fun x => (f x).length) S ≤ B.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, hndS, hndf, hsub, hdisj => by
    have hxs := List.nodup_cons.mp hndS
    have hfx_nd := hndf x (by simp)
    have hfx_sub : ∀ y ∈ f x, y ∈ B := fun y hy => hsub x (by simp) y hy
    have h1 : (f x).length ≤ B.length := nodup_len_le_of_subset hfx_nd hfx_sub
    let B' := B.filter (fun z => decide (z ∉ f x))
    have hB' : B'.length + (f x).length = B.length := by
      have hp := filter_length_add_not (fun z => decide (z ∈ f x)) B
      have heq1 : (B.filter (fun z => decide (z ∈ f x))).length = (f x).length := by
        have ha : (B.filter (fun z => decide (z ∈ f x))).length ≤ (f x).length :=
          nodup_len_le_of_subset (hndB.filter _) (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz; exact hz.2)
        have hb : (f x).length ≤ (B.filter (fun z => decide (z ∈ f x))).length :=
          nodup_len_le_of_subset hfx_nd (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq]
            exact ⟨hfx_sub z hz, hz⟩)
        omega
      have heq2 : (B.filter (fun z => !decide (z ∈ f x))).length = B'.length := by
        apply filter_length_eq_of_iff
        intro z _; by_cases h : z ∈ f x <;> simp [h]
      omega
    have ih : sumNat (fun y => (f y).length) xs ≤ B'.length :=
      sum_pair_disjoint_le f B' (hndB.filter _) hxs.2
        (fun y hy => hndf y (by simp [hy]))
        (fun y hy z hz => by
          simp only [B', List.mem_filter, decide_eq_true_eq]
          exact ⟨hsub y (by simp [hy]) z hz,
                 fun hzx => hdisj x (by simp) y (by simp [hy])
                   (fun heq => hxs.1 (heq ▸ hy)) z hzx hz⟩)
        (fun y1 hy1 y2 hy2 hne z hz1 hz2 =>
          hdisj y1 (by simp [hy1]) y2 (by simp [hy2]) hne z hz1 hz2)
    simp only [sumNat]
    omega

/-! ## 3. Lower bound: R(C_6, K_{1,n}) ≥ n + 5 for n = 13..17 -/

/-- A block graph of K_5 cliques: vertices sharing `comp` are connected iff they share `blk`,
    or at least one of them is the designated hub of `comp`. -/
def blockColor {N : Nat} (comp blk : Fin N → Nat) (isHub : Fin N → Bool)
    (u v : Fin N) : Bool :=
  (u != v) && (comp u == comp v) && (isHub u || isHub v || (blk u == blk v))

theorem blockColor_symm {N : Nat} (comp blk : Fin N → Nat) (isHub : Fin N → Bool) :
    ∀ u v, blockColor comp blk isHub u v = blockColor comp blk isHub v u := by
  intro u v
  unfold blockColor
  have h1 : (u != v) = (v != u) := bne_comm_eq u v
  have h2 : (comp u == comp v) = (comp v == comp u) := beq_comm_eq (comp u) (comp v)
  have h3 : (blk u == blk v) = (blk v == blk u) := beq_comm_eq (blk u) (blk v)
  rw [h1, h2, h3, Bool.or_comm (isHub u) (isHub v)]

theorem blockColor_irrefl {N : Nat} (comp blk : Fin N → Nat) (isHub : Fin N → Bool) :
    ∀ u, blockColor comp blk isHub u u = false := by
  intro u; simp [blockColor]

theorem blockColor_no_c6 {N : Nat} (comp blk : Fin N → Nat) (isHub : Fin N → Bool)
    (huniq : ∀ u v, comp u = comp v → isHub u = true → isHub v = true → u = v)
    (hsz : ∀ c b, ((allFin N).filter (fun v => comp v == c && blk v == b && !isHub v)).length ≤ 4) :
    ¬ HasC6 (blockColor comp blk isHub) := by
  intro ⟨a, b, c, d, e, f, hdist, hab, hbc, hcd, hde, hef, hfa⟩
  unfold AllDistinct6 at hdist
  obtain ⟨h_ab, h_ac, h_ad, h_ae, h_af, h_bc, h_bd, h_be, h_bf, h_cd, h_ce, h_cf, h_de, h_df, h_ef⟩ := hdist
  have edge_info : ∀ x y, blockColor comp blk isHub x y = true →
      comp x = comp y ∧ (isHub x = true ∨ isHub y = true ∨ blk x = blk y) := by
    intro x y hxy
    simp [blockColor, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hxy
    exact ⟨hxy.1.2, by rcases hxy.2 with (h | h) | h <;> simp [h]⟩
  have ⟨cab, eab⟩ := edge_info a b hab
  have ⟨cbc, ebc⟩ := edge_info b c hbc
  have ⟨ccd, ecd⟩ := edge_info c d hcd
  have ⟨cde, ede⟩ := edge_info d e hde
  have ⟨cef, eef⟩ := edge_info e f hef
  have ⟨cfa, efa⟩ := edge_info f a hfa
  -- Five distinct non-hubs in the same (comp, blk) contradict hsz ≤ 4
  have five_contra : ∀ v1 v2 v3 v4 v5 : Fin N,
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 →
      v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 →
      v3 ≠ v4 → v3 ≠ v5 → v4 ≠ v5 →
      isHub v1 = false → isHub v2 = false → isHub v3 = false → isHub v4 = false → isHub v5 = false →
      comp v2 = comp v1 → comp v3 = comp v1 → comp v4 = comp v1 → comp v5 = comp v1 →
      blk v2 = blk v1 → blk v3 = blk v1 → blk v4 = blk v1 → blk v5 = blk v1 → False := by
    intro v1 v2 v3 v4 v5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 ih1 ih2 ih3 ih4 ih5 c2 c3 c4 c5 b2 b3 b4 b5
    let L : List (Fin N) := [v1, v2, v3, v4, v5]
    have hnd : L.Nodup := by simp [L, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    have hsub : ∀ x ∈ L, x ∈ (allFin N).filter (fun v => comp v == comp v1 && blk v == blk v1 && !isHub v) := by
      intro x hx
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.mem_filter, allFin, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨rfl, rfl⟩, ih1⟩
      · exact ⟨⟨c2, b2⟩, ih2⟩
      · exact ⟨⟨c3, b3⟩, ih3⟩
      · exact ⟨⟨c4, b4⟩, ih4⟩
      · exact ⟨⟨c5, b5⟩, ih5⟩
    have hlen := nodup_len_le_of_subset hnd hsub
    have hbd := hsz (comp v1) (blk v1)
    simp [L] at hlen; omega
  -- Case split on whether any of the 6 vertices is a hub
  have no_other_hub : ∀ x y, comp x = comp y → isHub x = true → x ≠ y → isHub y = false := by
    intro x y hxy hx hne
    cases hy : isHub y
    · rfl
    · exact False.elim (hne (huniq x y hxy hx hy))
  -- Chain helper for 6-cycle component equality
  have hcb : comp b = comp a := cab.symm
  have hcc : comp c = comp a := cbc.symm.trans hcb
  have hcd_c : comp d = comp a := ccd.symm.trans hcc
  have hce_c : comp e = comp a := cde.symm.trans hcd_c
  have hcf_c : comp f = comp a := cef.symm.trans hce_c
  cases ha : isHub a
  · cases hb : isHub b
    · cases hc : isHub c
      · cases hd : isHub d
        · cases he : isHub e
          · have h1 : blk a = blk b := by simp [ha, hb] at eab; exact eab
            have h2 : blk b = blk c := by simp [hb, hc] at ebc; exact ebc
            have h3 : blk c = blk d := by simp [hc, hd] at ecd; exact ecd
            have h4 : blk d = blk e := by simp [hd, he] at ede; exact ede
            exact five_contra a b c d e h_ab h_ac h_ad h_ae h_bc h_bd h_be h_cd h_ce h_de
              ha hb hc hd he hcb hcc hcd_c hce_c
              h1.symm (h2.symm.trans h1.symm) (h3.symm.trans (h2.symm.trans h1.symm))
              (h4.symm.trans (h3.symm.trans (h2.symm.trans h1.symm)))
          · have hf0 := no_other_hub e f cef he h_ef
            have h1 : blk f = blk a := by simp [hf0, ha] at efa; exact efa
            have h2 : blk a = blk b := by simp [ha, hb] at eab; exact eab
            have h3 : blk b = blk c := by simp [hb, hc] at ebc; exact ebc
            have h4 : blk c = blk d := by simp [hc, hd] at ecd; exact ecd
            exact five_contra f a b c d h_af.symm h_bf.symm h_cf.symm h_df.symm h_ab h_ac h_ad h_bc h_bd h_cd
              hf0 ha hb hc hd
              hcf_c.symm (hcb.trans hcf_c.symm) (hcc.trans hcf_c.symm) (hcd_c.trans hcf_c.symm)
              h1.symm (h2.symm.trans h1.symm) (h3.symm.trans (h2.symm.trans h1.symm))
              (h4.symm.trans (h3.symm.trans (h2.symm.trans h1.symm)))
        · have he0 := no_other_hub d e cde hd h_de
          have hf0 := no_other_hub d f (cde.trans cef) hd h_df
          have h1 : blk e = blk f := by simp [he0, hf0] at eef; exact eef
          have h2 : blk f = blk a := by simp [hf0, ha] at efa; exact efa
          have h3 : blk a = blk b := by simp [ha, hb] at eab; exact eab
          have h4 : blk b = blk c := by simp [hb, hc] at ebc; exact ebc
          exact five_contra e f a b c h_ef h_ae.symm h_be.symm h_ce.symm h_af.symm h_bf.symm h_cf.symm h_ab h_ac h_bc
            he0 hf0 ha hb hc
            (hcf_c.trans hce_c.symm) hce_c.symm (hcb.trans hce_c.symm) (hcc.trans hce_c.symm)
            h1.symm (h2.symm.trans h1.symm) (h3.symm.trans (h2.symm.trans h1.symm))
            (h4.symm.trans (h3.symm.trans (h2.symm.trans h1.symm)))
      · have hd0 := no_other_hub c d ccd hc h_cd
        have he0 := no_other_hub c e (ccd.trans cde) hc h_ce
        have hf0 := no_other_hub c f ((ccd.trans cde).trans cef) hc h_cf
        have h1 : blk d = blk e := by simp [hd0, he0] at ede; exact ede
        have h2 : blk e = blk f := by simp [he0, hf0] at eef; exact eef
        have h3 : blk f = blk a := by simp [hf0, ha] at efa; exact efa
        have h4 : blk a = blk b := by simp [ha, hb] at eab; exact eab
        exact five_contra d e f a b h_de h_df h_ad.symm h_bd.symm h_ef h_ae.symm h_be.symm h_af.symm h_bf.symm h_ab
          hd0 he0 hf0 ha hb
          (hce_c.trans hcd_c.symm) (hcf_c.trans hcd_c.symm) hcd_c.symm (hcb.trans hcd_c.symm)
          h1.symm (h2.symm.trans h1.symm) (h3.symm.trans (h2.symm.trans h1.symm))
          (h4.symm.trans (h3.symm.trans (h2.symm.trans h1.symm)))
    · have hc0 := no_other_hub b c cbc hb h_bc
      have hd0 := no_other_hub b d (cbc.trans ccd) hb h_bd
      have he0 := no_other_hub b e ((cbc.trans ccd).trans cde) hb h_be
      have hf0 := no_other_hub b f (((cbc.trans ccd).trans cde).trans cef) hb h_bf
      have h1 : blk c = blk d := by simp [hc0, hd0] at ecd; exact ecd
      have h2 : blk d = blk e := by simp [hd0, he0] at ede; exact ede
      have h3 : blk e = blk f := by simp [he0, hf0] at eef; exact eef
      have h4 : blk f = blk a := by simp [hf0, ha] at efa; exact efa
      exact five_contra c d e f a h_cd h_ce h_cf h_ac.symm h_de h_df h_ad.symm h_ef h_ae.symm h_af.symm
        hc0 hd0 he0 hf0 ha
        (hcd_c.trans hcc.symm) (hce_c.trans hcc.symm) (hcf_c.trans hcc.symm) hcc.symm
        h1.symm (h2.symm.trans h1.symm) (h3.symm.trans (h2.symm.trans h1.symm))
        (h4.symm.trans (h3.symm.trans (h2.symm.trans h1.symm)))
  · have hb0 := no_other_hub a b cab ha h_ab
    have hc0 := no_other_hub a c (cab.trans cbc) ha h_ac
    have hd0 := no_other_hub a d ((cab.trans cbc).trans ccd) ha h_ad
    have he0 := no_other_hub a e (((cab.trans cbc).trans ccd).trans cde) ha h_ae
    have hf0 := no_other_hub a f ((((cab.trans cbc).trans ccd).trans cde).trans cef) ha h_af
    have h1 : blk b = blk c := by simp [hb0, hc0] at ebc; exact ebc
    have h2 : blk c = blk d := by simp [hc0, hd0] at ecd; exact ecd
    have h3 : blk d = blk e := by simp [hd0, he0] at ede; exact ede
    have h4 : blk e = blk f := by simp [he0, hf0] at eef; exact eef
    exact five_contra b c d e f h_bc h_bd h_be h_bf h_cd h_ce h_cf h_de h_df h_ef
      hb0 hc0 hd0 he0 hf0
      (hcc.trans hcb.symm) (hcd_c.trans hcb.symm) (hce_c.trans hcb.symm) (hcf_c.trans hcb.symm)
      h1.symm (h2.symm.trans h1.symm) (h3.symm.trans (h2.symm.trans h1.symm))
      (h4.symm.trans (h3.symm.trans (h2.symm.trans h1.symm)))

theorem no_blue_star_of_min_deg {N n : Nat} {G : Fin N → Fin N → Bool}
    (hmin : ∀ v : Fin N, deg G v ≥ N - n) (hn : N ≥ n) : ¬ HasBlueStar G n := by
  intro ⟨v, leaves, hlen, hnd, hnotin, hfalse⟩
  let nonN := (allFin N).filter (fun u => u != v && !G v u)
  have hsub : ∀ u ∈ leaves, u ∈ nonN := by
    intro u hu
    have hne : u ≠ v := fun heq => hnotin (heq ▸ hu)
    simp only [nonN, List.mem_filter, allFin, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    exact ⟨hne, hfalse u hu⟩
  have hle : leaves.length ≤ nonN.length := nodup_len_le_of_subset hnd hsub
  have hpart : deg G v + nonN.length = N - 1 := by
    have hrem := (allFin N).filter (fun u => u != v)
    have hlen_rem : ((allFin N).filter (fun u => u != v)).length = N - 1 := by
      have h1 := filter_length_add_not (fun u : Fin N => u != v) (allFin N)
      have h2 : ((allFin N).filter (fun u => !(u != v))).length = 1 := by
        have h1' : ((allFin N).filter (fun u => !(u != v))).length ≤ 1 := by
          apply nodup_len_le_of_subset ((List.nodup_finRange N).filter _) (ys := [v])
          intro u hu
          simp only [List.mem_filter, Bool.not_eq_true', bne_eq_false_iff_eq, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
          exact hu.2
        have h2' : 1 ≤ ((allFin N).filter (fun u => !(u != v))).length := by
          have : v ∈ (allFin N).filter (fun u => !(u != v)) := by simp [allFin]
          exact List.length_pos_of_mem this
        omega
      have hall_len : (allFin N).length = N := List.length_finRange
      change ((allFin N).filter (fun u => u != v)).length + ((allFin N).filter (fun u => !(u != v))).length = (allFin N).length at h1
      omega
    have hsplit := filter_length_add_not (fun u => G v u) ((allFin N).filter (fun u => u != v))
    have hd : deg G v = (((allFin N).filter (fun u => u != v)).filter (fun u => G v u)).length := by
      unfold deg degIn
      rw [List.filter_filter]
      exact filter_length_eq_of_iff (fun u _ => by rw [Bool.and_comm])
    have hnn : nonN.length = (((allFin N).filter (fun u => u != v)).filter (fun u => !G v u)).length := by
      unfold nonN
      rw [List.filter_filter]
      exact filter_length_eq_of_iff (fun u _ => by rw [Bool.and_comm])
    omega
  have h1 := hmin v
  have h2 : leaves.length = n := hlen
  have h3 : leaves.length ≤ nonN.length := hle
  have h4 : deg G v + nonN.length = N - 1 := hpart
  have h5 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  clear hsub hlen hle hpart hmin hfalse hnd hnotin
  omega

theorem lower_bound_from_blocks {n N : Nat} (hN : N - 1 ≥ n)
    (comp blk : Fin (N - 1) → Nat) (isHub : Fin (N - 1) → Bool)
    (huniq : ∀ u v, comp u = comp v → isHub u = true → isHub v = true → u = v)
    (hsz : ∀ c b, ((allFin (N - 1)).filter (fun v => comp v == c && blk v == b && !isHub v)).length ≤ 4)
    (hmin : ∀ v : Fin (N - 1), deg (blockColor comp blk isHub) v ≥ (N - 1) - n) :
    ∃ color : Fin (N - 1) → Fin (N - 1) → Bool,
      (∀ u v, color u v = color v u) ∧ (∀ u, color u u = false) ∧
      ¬ HasC6 color ∧ ¬ HasBlueStar color n :=
  ⟨blockColor comp blk isHub,
   blockColor_symm comp blk isHub,
   blockColor_irrefl comp blk isHub,
   blockColor_no_c6 comp blk isHub huniq hsz,
   no_blue_star_of_min_deg hmin hN⟩

-- 17 vertices, δ=4: four K_5s sharing vertex 0
theorem lb_13 : ∃ c : Fin 17 → Fin 17 → Bool,
    (∀ u v, c u v = c v u) ∧ (∀ u, c u u = false) ∧ ¬ HasC6 c ∧ ¬ HasBlueStar c 13 :=
  lower_bound_from_blocks (n := 13) (N := 18) (by omega)
    (fun _ => 0) (fun u => (u.val - 1) / 4) (fun u => u.val == 0)
    (by decide)
    (fun c b => by
      cases c with
      | zero =>
        by_cases hb : b < 4
        · have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        · have hempty : (allFin 17).filter (fun v => (0 : Nat) == 0 && (v.val - 1) / 4 == b && !(v.val == 0)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v _
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
            intro ⟨_, hdiv⟩
            omega
          rw [hempty]; exact Nat.zero_le 4
      | succ c' =>
        have : (allFin 17).filter (fun v => (0 : Nat) == c' + 1 && (v.val - 1) / 4 == b && !(v.val == 0)) = [] := by
          rw [List.filter_eq_nil_iff]; intro v _; simp
        rw [this]; exact Nat.zero_le 4)
    (by decide)

-- 18 vertices, δ=4: K_5 ({0..4}) ⊔ three K_5s sharing vertex 5 ({5..17})
theorem lb_14 : ∃ c : Fin 18 → Fin 18 → Bool,
    (∀ u v, c u v = c v u) ∧ (∀ u, c u u = false) ∧ ¬ HasC6 c ∧ ¬ HasBlueStar c 14 :=
  lower_bound_from_blocks (n := 14) (N := 19) (by omega)
    (fun u => if u.val < 5 then 0 else 1)
    (fun u => if u.val < 5 then 0 else (u.val - 6) / 4)
    (fun u => u.val == 0 || u.val == 5)
    (by decide)
    (fun c b => by
      by_cases hc : c < 2
      · by_cases hb : b < 3
        · have : (c = 0 ∨ c = 1) ∧ (b = 0 ∨ b = 1 ∨ b = 2) := by omega
          rcases this with ⟨rfl | rfl, rfl | rfl | rfl⟩ <;> decide
        · have hempty : (allFin 18).filter (fun v =>
              (if v.val < 5 then 0 else 1) == c &&
              (if v.val < 5 then 0 else (v.val - 6) / 4) == b && !(v.val == 0 || v.val == 5)) = [] := by
            rw [List.filter_eq_nil_iff]; intro v _
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
            intro ⟨_, h2⟩; split at h2 <;> omega
          rw [hempty]; decide
      · have hempty : (allFin 18).filter (fun v =>
            (if v.val < 5 then 0 else 1) == c &&
            (if v.val < 5 then 0 else (v.val - 6) / 4) == b && !(v.val == 0 || v.val == 5)) = [] := by
          rw [List.filter_eq_nil_iff]; intro v _
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
          intro ⟨h1, _⟩; split at h1 <;> omega
        rw [hempty]; decide)
    (by decide)

-- 19 vertices, δ=4: K_5 ({0..4}) ⊔ K_5 ({5..9}) ⊔ two K_5s sharing vertex 10 ({10..18})
theorem lb_15 : ∃ c : Fin 19 → Fin 19 → Bool,
    (∀ u v, c u v = c v u) ∧ (∀ u, c u u = false) ∧ ¬ HasC6 c ∧ ¬ HasBlueStar c 15 :=
  lower_bound_from_blocks (n := 15) (N := 20) (by omega)
    (fun u => if u.val < 5 then 0 else if u.val < 10 then 1 else 2)
    (fun u => if u.val < 10 then 0 else (u.val - 11) / 4)
    (fun u => u.val == 0 || u.val == 5 || u.val == 10)
    (by decide)
    (fun c b => by
      by_cases hc : c < 3
      · by_cases hb : b < 2
        · have : (c = 0 ∨ c = 1 ∨ c = 2) ∧ (b = 0 ∨ b = 1) := by omega
          rcases this with ⟨rfl | rfl | rfl, rfl | rfl⟩ <;> decide
        · have hempty : (allFin 19).filter (fun v =>
              (if v.val < 5 then 0 else if v.val < 10 then 1 else 2) == c &&
              (if v.val < 10 then 0 else (v.val - 11) / 4) == b && !(v.val == 0 || v.val == 5 || v.val == 10)) = [] := by
            rw [List.filter_eq_nil_iff]; intro v _
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
            intro ⟨_, h2⟩; split at h2 <;> omega
          rw [hempty]; decide
      · have hempty : (allFin 19).filter (fun v =>
            (if v.val < 5 then 0 else if v.val < 10 then 1 else 2) == c &&
            (if v.val < 10 then 0 else (v.val - 11) / 4) == b && !(v.val == 0 || v.val == 5 || v.val == 10)) = [] := by
          rw [List.filter_eq_nil_iff]; intro v _
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
          intro ⟨h1, _⟩; split at h1 <;> (try split at h1) <;> omega
        rw [hempty]; decide)
    (by decide)

-- 20 vertices, δ=4: four disjoint K_5s ({0..4}, {5..9}, {10..14}, {15..19})
theorem lb_16 : ∃ c : Fin 20 → Fin 20 → Bool,
    (∀ u v, c u v = c v u) ∧ (∀ u, c u u = false) ∧ ¬ HasC6 c ∧ ¬ HasBlueStar c 16 :=
  lower_bound_from_blocks (n := 16) (N := 21) (by omega)
    (fun u => u.val / 5) (fun _ => 0) (fun u => u.val % 5 == 0)
    (by decide)
    (fun c b => by
      by_cases hc : c < 4
      · by_cases hb : b = 0
        · subst hb
          have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        · have hempty : (allFin 20).filter (fun v => v.val / 5 == c && (0 : Nat) == b && !(v.val % 5 == 0)) = [] := by
            rw [List.filter_eq_nil_iff]; intro v _
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
            intro ⟨_, h2⟩; omega
          rw [hempty]; exact Nat.zero_le 4
      · have hempty : (allFin 20).filter (fun v => v.val / 5 == c && (0 : Nat) == b && !(v.val % 5 == 0)) = [] := by
          rw [List.filter_eq_nil_iff]; intro v _
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
          intro ⟨h1, _⟩; omega
        rw [hempty]; exact Nat.zero_le 4)
    (by decide)

-- 21 vertices, δ=4: five K_5s sharing vertex 0
theorem lb_17 : ∃ c : Fin 21 → Fin 21 → Bool,
    (∀ u v, c u v = c v u) ∧ (∀ u, c u u = false) ∧ ¬ HasC6 c ∧ ¬ HasBlueStar c 17 :=
  lower_bound_from_blocks (n := 17) (N := 22) (by omega)
    (fun _ => 0) (fun u => (u.val - 1) / 4) (fun u => u.val == 0)
    (by decide)
    (fun c b => by
      cases c with
      | zero =>
        by_cases hb : b < 5
        · have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        · have hempty : (allFin 21).filter (fun v => (0 : Nat) == 0 && (v.val - 1) / 4 == b && !(v.val == 0)) = [] := by
            rw [List.filter_eq_nil_iff]; intro v _
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
            intro ⟨_, hdiv⟩; omega
          rw [hempty]; exact Nat.zero_le 4
      | succ c' =>
        have hempty : (allFin 21).filter (fun v => (0 : Nat) == c' + 1 && (v.val - 1) / 4 == b && !(v.val == 0)) = [] := by
          rw [List.filter_eq_nil_iff]; intro v _; simp
        rw [hempty]; exact Nat.zero_le 4)
    (by decide)

/-! ## 4. Upper bound: minimum-degree normalization -/

theorem min_deg_of_not_blue_star {N n : Nat} {G : Fin N → Fin N → Bool}
    (hnb : ¬ HasBlueStar G n) : ∀ v : Fin N, deg G v ≥ N - n := by
  intro v
  by_contra hlt
  have hlt' : deg G v < N - n := Nat.lt_of_not_ge hlt
  let nonN := (allFin N).filter (fun u => u != v && !G v u)
  have hpart : deg G v + nonN.length = N - 1 := by
    have h1 := filter_length_add_not (fun u : Fin N => u != v) (allFin N)
    have h2 : ((allFin N).filter (fun u => !(u != v))).length = 1 := by
      have ha : ((allFin N).filter (fun u => !(u != v))).length ≤ 1 := by
        apply nodup_len_le_of_subset ((List.nodup_finRange N).filter _) (ys := [v])
        intro u hu
        simp only [List.mem_filter, Bool.not_eq_true', bne_eq_false_iff_eq, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        exact hu.2
      have hb : 1 ≤ ((allFin N).filter (fun u => !(u != v))).length := by
        have hv_mem : v ∈ (allFin N).filter (fun u => !(u != v)) := by simp [allFin]
        exact List.length_pos_of_mem hv_mem
      omega
    have hlen_rem : ((allFin N).filter (fun u => u != v)).length = N - 1 := by
      have hall_len : (allFin N).length = N := List.length_finRange
      change ((allFin N).filter (fun u => u != v)).length + ((allFin N).filter (fun u => !(u != v))).length = (allFin N).length at h1
      omega
    have hsplit := filter_length_add_not (fun u => G v u) ((allFin N).filter (fun u => u != v))
    have hd : deg G v = (((allFin N).filter (fun u => u != v)).filter (fun u => G v u)).length := by
      unfold deg degIn; rw [List.filter_filter]
      exact filter_length_eq_of_iff (fun u _ => by rw [Bool.and_comm])
    have hnn : nonN.length = (((allFin N).filter (fun u => u != v)).filter (fun u => !G v u)).length := by
      unfold nonN; rw [List.filter_filter]
      exact filter_length_eq_of_iff (fun u _ => by rw [Bool.and_comm])
    omega
  have hge : nonN.length ≥ n := by omega
  let leaves := nonN.take n
  apply hnb
  refine ⟨v, leaves, ?_, ?_, ?_, ?_⟩
  · simp [leaves, List.length_take]; omega
  · exact ((List.nodup_finRange N).filter _).take
  · intro hv
    have hv' := List.mem_of_mem_take hv
    simp [nonN, List.mem_filter] at hv'
  · intro u hu
    have hu' := List.mem_of_mem_take hu
    simp [nonN, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hu'
    exact hu'.2.2

theorem exists_min_elem {α : Type} (f : α → Nat) :
    ∀ (xs : List α), xs ≠ [] → ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, fun y hy => by simp at hy; subst hy; omega⟩
  | x :: y :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_elem f (y :: rest) (by simp)
    by_cases hxm : f x ≤ f m
    · refine ⟨x, by simp, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Nat.le_refl _
      · exact Nat.le_trans hxm (hmin z hz')
    · refine ⟨m, by simp [hm], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · omega
      · exact hmin z hz'

/-- Relabel `G` so vertex 0 achieves minimum degree `d0`, `N(0) = {1..d0}`,
    and `R = {d0+1..N-1}` are the non-neighbors of 0. -/
theorem relabel_min_deg {N dmin : Nat} (hN : 0 < N) {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hmin : ∀ v : Fin N, deg G v ≥ dmin) :
    ∃ (G' : Fin N → Fin N → Bool) (d0 : Nat),
      d0 ≥ dmin ∧ d0 < N ∧
      (∀ u v, G' u v = G' v u) ∧
      (∀ u, G' u u = false) ∧
      (∀ v : Fin N, deg G' v ≥ d0) ∧
      (∀ u : Fin N, G' ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ d0)) ∧
      (HasC6 G' → HasC6 G) := by
  have hne : allFin N ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp [allFin] at this; omega
  obtain ⟨v0, _, hv0_min⟩ := exists_min_elem (deg G) (allFin N) hne
  let d0 := deg G v0
  let U0 := nbhdIn G (allFin N) v0
  let R0 := (allFin N).filter (fun u => u != v0 && !G v0 u)
  let ord : List (Fin N) := v0 :: (U0 ++ R0)
  have hU0_nd : U0.Nodup := (List.nodup_finRange N).filter _
  have hR0_nd : R0.Nodup := (List.nodup_finRange N).filter _
  have hU0_len : U0.length = d0 := rfl
  have hR0_len : R0.length = N - 1 - d0 := by
    have h1 := filter_length_add_not (fun u : Fin N => u != v0) (allFin N)
    have h2 : ((allFin N).filter (fun u => !(u != v0))).length = 1 := by
      have ha : ((allFin N).filter (fun u => !(u != v0))).length ≤ 1 := by
        apply nodup_len_le_of_subset ((List.nodup_finRange N).filter _) (ys := [v0])
        intro u hu
        simp only [List.mem_filter, Bool.not_eq_true', bne_eq_false_iff_eq, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        exact hu.2
      have hb : 1 ≤ ((allFin N).filter (fun u => !(u != v0))).length := by
        have hv_mem : v0 ∈ (allFin N).filter (fun u => !(u != v0)) := by simp [allFin]
        exact List.length_pos_of_mem hv_mem
      omega
    have hlen_rem : ((allFin N).filter (fun u => u != v0)).length = N - 1 := by
      have hall_len : (allFin N).length = N := List.length_finRange
      change ((allFin N).filter (fun u => u != v0)).length + ((allFin N).filter (fun u => !(u != v0))).length = (allFin N).length at h1
      omega
    have hsplit := filter_length_add_not (fun u => G v0 u) ((allFin N).filter (fun u => u != v0))
    have hu : U0.length = (((allFin N).filter (fun u => u != v0)).filter (fun u => G v0 u)).length := by
      unfold U0 nbhdIn; rw [List.filter_filter]
      exact filter_length_eq_of_iff (fun u _ => by rw [Bool.and_comm])
    have hr : R0.length = (((allFin N).filter (fun u => u != v0)).filter (fun u => !G v0 u)).length := by
      unfold R0; rw [List.filter_filter]
      exact filter_length_eq_of_iff (fun u _ => by rw [Bool.and_comm])
    omega
  have hd0_lt : d0 < N := by
    have h := degIn_le_length_sub_one G (List.nodup_finRange N) (v := v0) (by simp [allFin])
    simp only [List.length_finRange] at h
    exact Nat.lt_of_succ_le h
  have hord_len : ord.length = N := by
    simp only [ord, List.length_cons, List.length_append, hU0_len, hR0_len]; omega
  have hord_nd : ord.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun h => by simp [U0, nbhdIn, List.mem_filter] at h,
             fun h => by simp [R0, List.mem_filter] at h⟩
    · rw [List.nodup_append]
      refine ⟨hU0_nd, hR0_nd, ?_⟩
      intro x hx y hy heq
      rw [heq] at hx
      simp [U0, nbhdIn, List.mem_filter, Bool.and_eq_true] at hx
      simp [R0, List.mem_filter, Bool.and_eq_true] at hy
      rw [hx.2.2] at hy; simp at hy
  let perm : Fin N → Fin N := fun i => ord.get (i.cast hord_len.symm)
  have hperm_inj : ∀ i j : Fin N, perm i = perm j → i = j := by
    intro i j heq
    have := nodup_get_inj hord_nd (i.cast hord_len.symm) (j.cast hord_len.symm) heq
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hperm_surj : ∀ y : Fin N, ∃ i : Fin N, perm i = y := by
    intro y
    have hy : y ∈ ord := by
      by_cases h0 : y = v0
      · subst h0; simp [ord]
      · cases hg : G v0 y
        · have : y ∈ R0 := by simp [R0, List.mem_filter, allFin, h0, hg]
          simp [ord, this]
        · have : y ∈ U0 := by simp [U0, nbhdIn, List.mem_filter, allFin, h0, hg]
          simp [ord, this]
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hy
    exact ⟨idx.cast hord_len, hidx⟩
  let G' : Fin N → Fin N → Bool := fun i j => (i != j) && G (perm i) (perm j)
  refine ⟨G', d0, hmin v0, hd0_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [G', bne_comm_eq i j, hsym (perm i) (perm j)]
  · intro i; simp [G']
  · intro i
    have hdeg_eq : deg G' i = deg G (perm i) := by
      unfold deg degIn
      have hfilt : (allFin N).filter (fun j => j != i && G' i j) =
                   (allFin N).filter (fun j => j != i && G (perm i) (perm j)) := by
        apply List.filter_congr
        intro j _
        by_cases h : j = i
        · simp [h, G']
        · have h' : i ≠ j := Ne.symm h
          have h1 : (j != i) = true := bne_iff_ne.mpr h
          have h2 : (i != j) = true := bne_iff_ne.mpr h'
          simp [G', h1, h2]
      rw [hfilt]
      have h1 : ((allFin N).filter (fun j => j != i && G (perm i) (perm j))).length ≤
                ((allFin N).filter (fun y => y != perm i && G (perm i) y)).length := by
        let mapped := ((allFin N).filter (fun j => j != i && G (perm i) (perm j))).map perm
        have hlen_m : mapped.length = ((allFin N).filter (fun j => j != i && G (perm i) (perm j))).length :=
          List.length_map _
        rw [← hlen_m]
        have hndm : mapped.Nodup :=
          nodup_map_on ((List.nodup_finRange N).filter _) (fun a _ b _ h => hperm_inj a b h)
        apply nodup_len_le_of_subset hndm
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        simp only [List.mem_filter, allFin, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne] at hj ⊢
        exact ⟨fun heq => hj.1 (hperm_inj j i heq), hj.2⟩
      have h2 : ((allFin N).filter (fun y => y != perm i && G (perm i) y)).length ≤
                ((allFin N).filter (fun j => j != i && G (perm i) (perm j))).length := by
        have hlen_m : (((allFin N).filter (fun j => j != i && G (perm i) (perm j))).map perm).length =
            ((allFin N).filter (fun j => j != i && G (perm i) (perm j))).length := List.length_map _
        rw [← hlen_m]
        apply nodup_len_le_of_subset ((List.nodup_finRange N).filter _)
        intro y hy
        obtain ⟨j, rfl⟩ := hperm_surj y
        simp only [List.mem_filter, allFin, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne] at hy
        refine List.mem_map.mpr ⟨j, ?_, rfl⟩
        simp only [List.mem_filter, allFin, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun heq => hy.1 (congrArg perm heq), hy.2⟩
      omega
    rw [hdeg_eq]
    exact hv0_min (perm i) (by simp [allFin])
  · intro u
    have hp0 : perm ⟨0, hN⟩ = v0 := by simp [perm, ord]
    by_cases hz : u.val = 0
    · have : u = ⟨0, hN⟩ := Fin.ext hz
      subst this; simp [G']
    · have hne : (⟨0, hN⟩ : Fin N) ≠ u := fun h => hz (congrArg Fin.val h).symm
      have hbne : ((⟨0, hN⟩ : Fin N) != u) = true := bne_iff_ne.mpr hne
      simp only [G', hbne, Bool.true_and, hp0]
      by_cases h1 : 1 ≤ u.val ∧ u.val ≤ d0
      · have hmem : perm u ∈ U0 := by
          have hlt : u.val - 1 < U0.length := by omega
          have heq : perm u = U0.get ⟨u.val - 1, hlt⟩ := by
            simp only [perm, ord, List.get_eq_getElem]
            have hu1 : u.val ≠ 0 := hz
            simp [List.getElem_cons, hu1, List.getElem_append_left hlt]
          rw [heq]; exact List.get_mem _ _
        simp only [U0, nbhdIn, List.mem_filter, Bool.and_eq_true] at hmem
        simp [h1, hmem.2.2]
      · simp only [h1, decide_false]
        have hgt : d0 < u.val := by omega
        have hmem : perm u ∈ R0 := by
          have hlt : u.val - 1 - d0 < R0.length := by omega
          have heq : perm u = R0.get ⟨u.val - 1 - d0, hlt⟩ := by
            simp only [perm, ord, List.get_eq_getElem]
            have hu1 : u.val ≠ 0 := hz
            have hge : U0.length ≤ u.val - 1 := by omega
            have hsub : u.val - 1 - U0.length = u.val - 1 - d0 := by omega
            simp [List.getElem_cons, hu1, List.getElem_append_right hge, hsub]
          rw [heq]; exact List.get_mem _ _
        simp only [R0, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hmem
        exact hmem.2.2
  · intro ⟨a, b, c, d, e, f, hd, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨h_ab, h_ac, h_ad, h_ae, h_af, h_bc, h_bd, h_be, h_bf, h_cd, h_ce, h_cf, h_de, h_df, h_ef⟩ := hd
    have ne_p : ∀ x y, x ≠ y → perm x ≠ perm y := fun x y h heq => h (hperm_inj x y heq)
    have un_g : ∀ x y, G' x y = true → G (perm x) (perm y) = true := fun x y h => by
      simp [G', Bool.and_eq_true] at h; exact h.2
    exact ⟨perm a, perm b, perm c, perm d, perm e, perm f,
      ⟨ne_p a b h_ab, ne_p a c h_ac, ne_p a d h_ad, ne_p a e h_ae, ne_p a f h_af,
       ne_p b c h_bc, ne_p b d h_bd, ne_p b e h_be, ne_p b f h_bf,
       ne_p c d h_cd, ne_p c e h_ce, ne_p c f h_cf,
       ne_p d e h_de, ne_p d f h_df, ne_p e f h_ef⟩,
      un_g a b h1, un_g b c h2, un_g c d h3, un_g d e h4, un_g e f h5, un_g f a h6⟩

/-! ## 5. Golden Disjoint-R Lemma, Big-Partition Lemma, and Erdős-Gallai for P_5 -/

def listU (N d0 : Nat) : List (Fin N) :=
  (allFin N).filter (fun u => decide (1 ≤ u.val ∧ u.val ≤ d0))

def listR (N d0 : Nat) : List (Fin N) :=
  (allFin N).filter (fun u => decide (d0 < u.val))

theorem mem_listU {N d0 : Nat} {u : Fin N} : u ∈ listU N d0 ↔ 1 ≤ u.val ∧ u.val ≤ d0 := by
  simp [listU, allFin, List.mem_filter]

theorem mem_listR {N d0 : Nat} {w : Fin N} : w ∈ listR N d0 ↔ d0 < w.val := by
  simp [listR, allFin, List.mem_filter]

theorem listU_nodup (N d0 : Nat) : (listU N d0).Nodup := (List.nodup_finRange N).filter _
theorem listR_nodup (N d0 : Nat) : (listR N d0).Nodup := (List.nodup_finRange N).filter _

theorem listU_length {N d0 : Nat} (hd : d0 < N) : (listU N d0).length = d0 := by
  by_cases hd0 : d0 = 0
  · subst hd0
    have : listU N 0 = [] := by
      rw [listU, List.filter_eq_nil_iff]; intro u _; simp; omega
    rw [this]; rfl
  · let f : Fin d0 → Fin N := fun i => ⟨i.val + 1, by omega⟩
    have hlen1 : ((List.finRange d0).map f).length = d0 := by simp
    have h1 : d0 ≤ (listU N d0).length := by
      rw [← hlen1]
      have hnd : ((List.finRange d0).map f).Nodup :=
        nodup_map_on (List.nodup_finRange d0) (fun a _ b _ h => by
          simp [f, Fin.ext_iff] at h; exact Fin.ext (by omega))
      apply nodup_len_le_of_subset hnd
      intro u hu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      exact mem_listU.mpr ⟨by simp [f], by simp [f]; have := i.isLt; omega⟩
    let g : Fin N → Fin d0 := fun u => if h : 1 ≤ u.val ∧ u.val ≤ d0 then ⟨u.val - 1, by omega⟩ else ⟨0, by omega⟩
    have h2 : (listU N d0).length ≤ d0 := by
      have hnd : ((listU N d0).map g).Nodup :=
        nodup_map_on (listU_nodup N d0) (fun x hx y hy hxy => by
          have hx' := mem_listU.mp hx; have hy' := mem_listU.mp hy
          simp [g, hx', hy', Fin.ext_iff] at hxy
          exact Fin.ext (by omega))
      have := nodup_len_le_of_subset hnd (ys := List.finRange d0) (fun _ _ => by simp)
      simpa using this
    omega

theorem listR_length {N d0 : Nat} (hN : 0 < N) (hd : d0 < N) :
    (listR N d0).length = N - 1 - d0 := by
  have h1 := filter_length_add_not (fun u : Fin N => decide (d0 < u.val)) (allFin N)
  have hle : ((allFin N).filter (fun u => !decide (d0 < u.val))).length = d0 + 1 := by
    have hsp := filter_length_add_not (fun u : Fin N => decide (u.val = 0))
      ((allFin N).filter (fun u => !decide (d0 < u.val)))
    have hz : (((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0))).length = 1 := by
      have ha : (((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0))).length ≤ 1 := by
        apply nodup_len_le_of_subset (((List.nodup_finRange N).filter _).filter _) (ys := [⟨0, hN⟩])
        intro u hu
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        exact Fin.ext hu.2
      have hb : 1 ≤ (((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0))).length := by
        have hmem0 : (⟨0, hN⟩ : Fin N) ∈ ((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0)) := by
          simp [allFin, List.mem_filter]
        exact List.length_pos_of_mem hmem0
      omega
    have hu : (((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => !decide (u.val = 0))).length = (listU N d0).length := by
      rw [List.filter_filter]
      apply filter_length_eq_of_iff
      intro u _
      by_cases h1' : 1 ≤ u.val ∧ u.val ≤ d0 <;> simp [h1'] <;> omega
    have hulen := listU_length hd
    omega
  have hall_len : (allFin N).length = N := List.length_finRange
  rw [hall_len] at h1
  change ((allFin N).filter (fun u => decide (d0 < u.val))).length = N - 1 - d0
  omega

theorem deg_split_U_R {N d0 : Nat} (hN : 0 < N) {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ d0)) :
    (∀ u ∈ listU N d0, deg G u = 1 + degIn G (listU N d0) u + degIn G (listR N d0) u) ∧
    (∀ w ∈ listR N d0, deg G w = degIn G (listU N d0) w + degIn G (listR N d0) w) := by
  have split_all : ∀ v : Fin N,
      deg G v = (if G v ⟨0, hN⟩ then 1 else 0) + degIn G (listU N d0) v + degIn G (listR N d0) v := by
    intro v
    have h1 := degIn_filter_split G (allFin N) (fun u => decide (d0 < u.val)) v
    have h2 := degIn_filter_split G ((allFin N).filter (fun u => !decide (d0 < u.val))) (fun u => decide (u.val = 0)) v
    have hR : degIn G ((allFin N).filter (fun u => decide (d0 < u.val))) v = degIn G (listR N d0) v := rfl
    have hU : degIn G (((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => !decide (u.val = 0))) v =
              degIn G (listU N d0) v := by
      unfold degIn listU
      rw [List.filter_filter, List.filter_filter, List.filter_filter]
      exact filter_length_eq_of_iff (fun u _ => by
        have hu_lt := u.isLt
        by_cases hu : 1 ≤ u.val ∧ u.val ≤ d0
        · simp only [hu, decide_true, Bool.true_and, Bool.and_true]
          have h1' : ¬ d0 < u.val := Nat.not_lt.mpr hu.2
          have h2' : u.val ≠ 0 := Nat.ne_of_gt hu.1
          simp [h1', h2']
        · by_cases h0u : u.val = 0
          · simp [h0u]
          · have hgt : d0 < u.val := by omega
            simp [hgt, hu])
    have hZ : degIn G (((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0))) v =
              (if G v ⟨0, hN⟩ then 1 else 0) := by
      unfold degIn
      cases hgv : G v ⟨0, hN⟩
      · have hnil : (((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0))).filter (fun u => u != v && G v u) = [] := by
          rw [List.filter_eq_nil_iff]; intro u hu
          simp only [List.mem_filter, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, not_and] at hu ⊢
          intro _ hg; have hu0 : u = ⟨0, hN⟩ := Fin.ext hu.2; rw [hu0, hgv] at hg; cases hg
        rw [hnil]; simp
      · have hne : (⟨0, hN⟩ : Fin N) ≠ v := by
          intro heq; rw [heq, hirr] at hgv; cases hgv
        have ha : ((((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0))).filter (fun u => u != v && G v u)).length ≤ 1 := by
          apply nodup_len_le_of_subset ((((List.nodup_finRange N).filter _).filter _).filter _) (ys := [⟨0, hN⟩])
          intro u hu
          simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
          exact Fin.ext hu.1.2
        have hb : 1 ≤ ((((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0))).filter (fun u => u != v && G v u)).length := by
          have hmem0 : (⟨0, hN⟩ : Fin N) ∈ (((allFin N).filter (fun u => !decide (d0 < u.val))).filter (fun u => decide (u.val = 0))).filter (fun u => u != v && G v u) := by
            simp [allFin, List.mem_filter, hne, hgv]
          exact List.length_pos_of_mem hmem0
        simp only [↓reduceIte]; omega
    change degIn G (allFin N) v = _
    omega
  constructor
  · intro u hu
    have hu' := mem_listU.mp hu
    have hgu : G u ⟨0, hN⟩ = true := by rw [hsym, h0 u]; simp [hu']
    have := split_all u; simp [hgu] at this; exact this
  · intro w hw
    have hw' := mem_listR.mp hw
    have hgw : G w ⟨0, hN⟩ = false := by rw [hsym, h0 w]; simp; omega
    have := split_all w; simp [hgw] at this; exact this

/-- **Golden Disjoint-R Lemma:**
    In any C_6-free graph with min degree ≥ d0 and N(0) = U, R = V \ ({0} ∪ U):
    For any duplicate-free list `S ⊆ R` whose vertices each have ≥ 1 neighbor in U
    and such that every pair `w1 ≠ w2 ∈ S` has two distinct neighbors `u1 ∈ N_U(w1), u2 ∈ N_U(w2)`,
    the neighborhoods `N_R(w) \ S` are pairwise disjoint and `G[S]` has max degree ≤ 1, yielding:
      `|R| ≥ ∑_{w ∈ S} (d0 - deg_U(w)) + (|S| % 2)`. -/
theorem golden_disjoint_r {N d0 : Nat} (hN : 0 < N) {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ d0))
    (hmin : ∀ v : Fin N, deg G v ≥ d0)
    (hno6 : ¬ HasC6 G)
    (S : List (Fin N)) (hS_nd : S.Nodup)
    (hS_sub : ∀ w ∈ S, w ∈ listR N d0)
    (hS_pair : ∀ w1 ∈ S, ∀ w2 ∈ S, w1 ≠ w2 →
      ∃ u1 ∈ listU N d0, ∃ u2 ∈ listU N d0, u1 ≠ u2 ∧ G w1 u1 = true ∧ G w2 u2 = true) :
    (listR N d0).length ≥ sumNat (fun w => d0 - degIn G (listU N d0) w) S + S.length % 2 := by
  let U := listU N d0
  let R := listR N d0
  let RminusS := R.filter (fun z => decide (z ∉ S))
  have hRmS_len : RminusS.length + S.length = R.length := by
    have h1 := filter_length_add_not (fun z => decide (z ∈ S)) R
    have heq1 : (R.filter (fun z => decide (z ∈ S))).length = S.length := by
      have ha : (R.filter (fun z => decide (z ∈ S))).length ≤ S.length :=
        nodup_len_le_of_subset ((listR_nodup N d0).filter _) (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz; exact hz.2)
      have hb : S.length ≤ (R.filter (fun z => decide (z ∈ S))).length :=
        nodup_len_le_of_subset hS_nd (fun z hz =>
          List.mem_filter.mpr ⟨hS_sub z hz, decide_eq_true hz⟩)
      omega
    have heq2 : (R.filter (fun z => !decide (z ∈ S))).length = RminusS.length :=
      filter_length_eq_of_iff (fun z _ => by by_cases h : z ∈ S <;> simp [h])
    omega
  -- Helper: forbidden 6-cycle 0 - u1 - w1 - z - w2 - u2 - 0
  have no_common : ∀ w1 ∈ S, ∀ w2 ∈ S, w1 ≠ w2 → ∀ z ∈ RminusS,
      G w1 z = true → G w2 z = true → False := by
    intro w1 hw1 w2 hw2 hne z hz hw1z hw2z
    obtain ⟨u1, hu1, u2, hu2, hu12, h1, h2⟩ := hS_pair w1 hw1 w2 hw2 hne
    have hu1' := mem_listU.mp hu1; have hu2' := mem_listU.mp hu2
    have hw1' := mem_listR.mp (hS_sub w1 hw1)
    have hw2' := mem_listR.mp (hS_sub w2 hw2)
    have hz' : d0 < z.val ∧ z ∉ S := by simpa [RminusS, R, List.mem_filter] using mem_listR.mp (by
      exact (List.mem_filter.mp hz).1) |> fun h => ⟨h, by
        have := (List.mem_filter.mp hz).2; simpa using this⟩
    have hz1 : z ≠ w1 := fun h => hz'.2 (h ▸ hw1)
    have hz2 : z ≠ w2 := fun h => hz'.2 (h ▸ hw2)
    apply hno6
    refine ⟨⟨0, hN⟩, u1, w1, z, w2, u2, ?_, ?_, ?_, hw1z, ?_, h2, ?_⟩
    · unfold AllDistinct6
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact hu12 | exact hne | exact hz1 | exact Ne.symm hz1 | exact hz2 | exact Ne.symm hz2 |
                (intro h; have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; omega) |
                (intro h; have hv := congrArg Fin.val h; omega)
    · rw [h0 u1]; simp [hu1']
    · rw [hsym]; exact h1
    · rw [hsym]; exact hw2z
    · rw [hsym, h0 u2]; simp [hu2']
  -- Helper: G[S] has max degree ≤ 1 (no P_3 w1 - w - w2 in S)
  have degS_le_1 : ∀ w ∈ S, degIn G S w ≤ 1 := by
    intro w hw
    by_contra hgt
    have hge2 : (nbhdIn G S w).length ≥ 2 := by unfold degIn nbhdIn at *; omega
    cases hn : nbhdIn G S w with
    | nil => rw [hn] at hge2; simp at hge2
    | cons w1 rest =>
      cases rest with
      | nil => rw [hn] at hge2; simp at hge2
      | cons w2 rest2 =>
        have hndN : (nbhdIn G S w).Nodup := hS_nd.filter _
        rw [hn] at hndN
        have h12 : w1 ≠ w2 := by
          intro heq; subst heq; simp [List.nodup_cons] at hndN
        have hw1_m : w1 ∈ nbhdIn G S w := by rw [hn]; simp
        have hw2_m : w2 ∈ nbhdIn G S w := by rw [hn]; simp
        obtain ⟨hw1S, hw1w, hww1⟩ := mem_nbhdIn.mp hw1_m
        obtain ⟨hw2S, hw2w, hww2⟩ := mem_nbhdIn.mp hw2_m
        obtain ⟨u1, hu1, u2, hu2, hu12, h1, h2⟩ := hS_pair w1 hw1S w2 hw2S h12
        have hu1' := mem_listU.mp hu1; have hu2' := mem_listU.mp hu2
        have hw1' := mem_listR.mp (hS_sub w1 hw1S)
        have hw2' := mem_listR.mp (hS_sub w2 hw2S)
        have hw' := mem_listR.mp (hS_sub w hw)
        apply hno6
        refine ⟨⟨0, hN⟩, u1, w1, w, w2, u2, ?_, ?_, ?_, ?_, hww2, h2, ?_⟩
        · unfold AllDistinct6
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first | exact hu12 | exact h12 | exact hw1w | exact Ne.symm hw1w | exact hw2w | exact Ne.symm hw2w |
                    (intro h; have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; omega) |
                    (intro h; have hv := congrArg Fin.val h; omega)
        · rw [h0 u1]; simp [hu1']
        · rw [hsym]; exact h1
        · rw [hsym]; exact hww1
        · rw [hsym, h0 u2]; simp [hu2']
  -- Pairwise disjointness of nbhdIn G RminusS w
  have hsum_disj : sumNat (fun w => degIn G RminusS w) S ≤ RminusS.length := by
    apply sum_pair_disjoint_le (fun w => nbhdIn G RminusS w) RminusS ((listR_nodup N d0).filter _)
      hS_nd
      (fun w _ => ((listR_nodup N d0).filter _).filter _)
      (fun w _ z hz => (mem_nbhdIn.mp hz).1)
      (fun w1 hw1 w2 hw2 hne z hz1 hz2 =>
        no_common w1 hw1 w2 hw2 hne z (mem_nbhdIn.mp hz1).1 (mem_nbhdIn.mp hz1).2.2 (mem_nbhdIn.mp hz2).2.2)
  -- Sum deg_S ≤ 2 * (|S| / 2)
  have hsum_S_le : sumNat (fun w => degIn G S w) S ≤ 2 * (S.length / 2) := by
    have hle : sumNat (fun w => degIn G S w) S ≤ S.length := by
      calc sumNat (fun w => degIn G S w) S
          ≤ sumNat (fun _ => 1) S := sumNat_le_sumNat degS_le_1
        _ = S.length := by rw [sumNat_const, Nat.one_mul]
    have hev : sumNat (fun w => degIn G S w) S % 2 = 0 := sum_deg_even hsym S
    omega
  -- Per-vertex degree split: deg G w = degU w + degS w + deg_{R\S} w
  have hsplit_R := (deg_split_U_R hN hsym hirr h0).2
  have hper_w : ∀ w ∈ S, d0 - degIn G U w ≤ degIn G RminusS w + degIn G S w := by
    intro w hw
    have hd := hsplit_R w (hS_sub w hw)
    have hpart := degIn_partition G R S (fun z => decide (z ∈ S)) w
      (fun z _ => ⟨fun h => by simpa using h, fun h => by simpa using h⟩)
      hS_sub (listR_nodup N d0) hS_nd
    have hRmS_eq : degIn G (R.filter (fun z => !decide (z ∈ S))) w = degIn G RminusS w := by
      unfold degIn
      congr 1
    have hge := hmin w
    change deg G w = degIn G U w + degIn G R w at hd
    omega
  have hsum_lb : sumNat (fun w => d0 - degIn G U w) S ≤ sumNat (fun w => degIn G RminusS w) S + sumNat (fun w => degIn G S w) S := by
    have := sumNat_le_sumNat hper_w
    rw [sumNat_add] at this
    exact this
  change R.length ≥ sumNat (fun w => d0 - degIn G U w) S + S.length % 2
  omega

/-- **Big-Partition Lemma:**
    Any two vertices `w1, w2 ∈ R` with `deg_U(w1) ≥ 2` and `deg_U(w2) ≥ 2`
    either have disjoint neighborhoods in `U`, or identical neighborhoods of size exactly `2`. -/
theorem big_partition_lemma {N d0 : Nat} (hN : 0 < N) {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ d0))
    (hno6 : ¬ HasC6 G)
    {w1 w2 : Fin N} (hw1 : w1 ∈ listR N d0) (hw2 : w2 ∈ listR N d0) (hne : w1 ≠ w2)
    (hbig1 : degIn G (listU N d0) w1 ≥ 2) (hbig2 : degIn G (listU N d0) w2 ≥ 2) :
    (∀ u ∈ listU N d0, ¬ (G w1 u = true ∧ G w2 u = true)) ∨
    ((∀ u ∈ listU N d0, G w1 u = G w2 u) ∧ degIn G (listU N d0) w1 = 2) := by
  let U := listU N d0
  have hw1' := mem_listR.mp hw1
  have hw2' := mem_listR.mp hw2
  by_cases hshare : ∃ u ∈ U, G w1 u = true ∧ G w2 u = true
  · right
    obtain ⟨u, hu, h1u, h2u⟩ := hshare
    have hu' := mem_listU.mp hu
    -- Helper: if u1 ≠ u in N_U(w1) and u2 ≠ u in N_U(w2) and u1 ≠ u2, we get C_6!
    have no_diff : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u → u2 ≠ u → u1 ≠ u2 →
        G w1 u1 = true → G w2 u2 = true → False := by
      intro u1 hu1 u2 hu2 h1ne h2ne h12ne h1e h2e
      have hu1' := mem_listU.mp hu1; have hu2' := mem_listU.mp hu2
      apply hno6
      refine ⟨⟨0, hN⟩, u1, w1, u, w2, u2, ?_, ?_, ?_, h1u, ?_, h2e, ?_⟩
      · unfold AllDistinct6
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | exact h1ne | exact Ne.symm h1ne | exact h2ne | exact Ne.symm h2ne |
                  exact h12ne | exact hne |
                  (intro h; have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; omega) |
                  (intro h; have hv := congrArg Fin.val h; omega)
      · rw [h0 u1]; simp [hu1']
      · rw [hsym]; exact h1e
      · rw [hsym]; exact h2u
      · rw [hsym, h0 u2]; simp [hu2']
    -- Find u1 ∈ N_U(w1) \ {u} and u2 ∈ N_U(w2) \ {u}
    have exists_other : ∀ w ∈ listR N d0, degIn G U w ≥ 2 → ∃ x ∈ U, x ≠ u ∧ G w x = true := by
      intro w hw hdg
      by_contra hall
      push_neg at hall
      have hle : (nbhdIn G U w).length ≤ 1 := by
        apply nodup_len_le_of_subset ((listU_nodup N d0).filter _) (ys := [u])
        intro x hx
        have hx' := mem_nbhdIn.mp hx
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_contra hxu
        exact absurd hx'.2.2 (by simp [hall x hx'.1 hxu])
      have hdg' : (nbhdIn G U w).length ≥ 2 := hdg
      omega
    obtain ⟨u1, hu1, hu1ne, hw1u1⟩ := exists_other w1 hw1 hbig1
    obtain ⟨u2, hu2, hu2ne, hw2u2⟩ := exists_other w2 hw2 hbig2
    have hu12 : u1 = u2 := by
      by_contra hne12
      exact no_diff u1 hu1 u2 hu2 hu1ne hu2ne hne12 hw1u1 hw2u2
    subst hu12
    -- Every neighbor of w1 in U must be u or u1, and same for w2!
    have only1 : ∀ x ∈ U, G w1 x = true → x = u ∨ x = u1 := by
      intro x hx hwx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxu1 : x = u1
        · exact Or.inr hxu1
        · exact False.elim (no_diff x hx u1 hu1 hxu hu1ne hxu1 hwx hw2u2)
    have only2 : ∀ x ∈ U, G w2 x = true → x = u ∨ x = u1 := by
      intro x hx hwx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxu1 : x = u1
        · exact Or.inr hxu1
        · exact False.elim (no_diff u1 hu1 x hx hu1ne hxu (Ne.symm hxu1) hw1u1 hwx)
    refine ⟨?_, ?_⟩
    · intro x hx
      cases h1x : G w1 x <;> cases h2x : G w2 x
      · rfl
      · rcases only2 x hx h2x with rfl | rfl
        · rw [h1u] at h1x; cases h1x
        · rw [hw1u1] at h1x; cases h1x
      · rcases only1 x hx h1x with rfl | rfl
        · rw [h2u] at h2x; cases h2x
        · rw [hw2u2] at h2x; cases h2x
      · rfl
    · have hle : degIn G U w1 ≤ 2 := by
        apply nodup_len_le_of_subset ((listU_nodup N d0).filter _) (ys := [u, u1])
        intro x hx
        have hx' := mem_nbhdIn.mp hx
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact only1 x hx'.1 hx'.2.2
      have hbig1' : degIn G U w1 ≥ 2 := hbig1
      exact Nat.le_antisymm hle hbig1'
  · left
    intro u hu hboth
    exact hshare ⟨u, hu, hboth⟩

/-! ## 6. Erdős-Gallai bound for P_5-free graphs: ∑ deg_H ≤ 3 * |U| -/

def HasP5In {N : Nat} (G : Fin N → Fin N → Bool) (A : List (Fin N)) : Prop :=
  ∃ a b c d e : Fin N,
    a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧ e ∈ A ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
    b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
    c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    G a b = true ∧ G b c = true ∧ G c d = true ∧ G d e = true

theorem no_p5_in_U {N d0 : Nat} (hN : 0 < N) {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ d0))
    (hno6 : ¬ HasC6 G) : ¬ HasP5In G (listU N d0) := by
  intro ⟨a, b, c, d, e, ha, hb, hc, hd, he, h_ab, h_ac, h_ad, h_ae, h_bc, h_bd, h_be, h_cd, h_ce, h_de,
         hab, hbc, hcd, hde⟩
  have ha' := mem_listU.mp ha; have hb' := mem_listU.mp hb
  have hc' := mem_listU.mp hc; have hd' := mem_listU.mp hd; have he' := mem_listU.mp he
  apply hno6
  refine ⟨⟨0, hN⟩, a, b, c, d, e, ?_, ?_, hab, hbc, hcd, hde, ?_⟩
  · unfold AllDistinct6
    refine ⟨?_, ?_, ?_, ?_, ?_, h_ab, h_ac, h_ad, h_ae, h_bc, h_bd, h_be, h_cd, h_ce, h_de⟩ <;>
      intro h <;> (have := congrArg Fin.val h; simp at this; omega)
  · rw [h0 a]; simp [ha']
  · rw [hsym, h0 e]; simp [he']

/-- Key step of Erdős-Gallai for P_5: in a P_5-free induced subgraph on `A` with `|A| ≥ 5`,
    if there is no proper nonempty cut (i.e., `A` is connected), then `∑_{v ∈ A} deg_A(v) ≤ 2 * |A|`. -/
theorem p5_free_connected_deg_sum {N : Nat} {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (A : List (Fin N)) (hnd : A.Nodup) (hlen : A.length ≥ 5)
    (hno5 : ¬ HasP5In G A)
    (hconn : ∀ (B : List (Fin N)), (∀ x ∈ B, x ∈ A) → (∃ x ∈ B, True) →
      (∃ y ∈ A, y ∉ B) → ∃ x ∈ B, ∃ y ∈ A, y ∉ B ∧ G x y = true) :
    sumNat (fun v => degIn G A v) A ≤ 2 * A.length := by
  -- Check whether A contains a P_4: a-b-c-d
  by_cases hP4 : ∃ a b c d : Fin N, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G a b = true ∧ G b c = true ∧ G c d = true
  · obtain ⟨a, b, c, d, ha, hb, hc, hd, h_ab, h_ac, h_ad, h_bc, h_bd, h_cd, hab, hbc, hcd⟩ := hP4
    let P : List (Fin N) := [a, b, c, d]
    let I : List (Fin N) := A.filter (fun x => decide (x ∉ P))
    have hP_nd : P.Nodup := by simp [P, h_ab, h_ac, h_ad, h_bc, h_bd, h_cd]
    have hI_nd : I.Nodup := hnd.filter _
    have hlen_split : I.length + 4 = A.length := by
      have h1 := filter_length_add_not (fun x => decide (x ∈ P)) A
      have h2 : (A.filter (fun x => decide (x ∈ P))).length = 4 := by
        have ha' : (A.filter (fun x => decide (x ∈ P))).length ≤ 4 := by
          apply nodup_len_le_of_subset (hnd.filter _) (ys := P)
          intro x hx
          simp only [List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
        have hb' : 4 ≤ _ := nodup_len_le_of_subset hP_nd (ys := A.filter (fun x => decide (x ∈ P)))
          (fun x hx => by
            simp only [List.mem_filter, decide_eq_true_eq]
            refine ⟨?_, hx⟩
            simp [P] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        omega
      have h3 : (A.filter (fun x => !decide (x ∈ P))).length = I.length :=
        filter_length_eq_of_iff (fun x _ => by by_cases h : x ∈ P <;> simp [h])
      omega
    have hI_pos : ∃ x ∈ I, True := by
      have : I.length > 0 := by omega
      cases hi : I with
      | nil => rw [hi] at this; simp at this
      | cons x xs => exact ⟨x, by simp, trivial⟩
    -- No vertex in I attaches to a or d
    have no_a : ∀ y ∈ I, G y a = false := by
      intro y hy
      cases hya : G y a
      · rfl
      · have hyA := (List.mem_filter.mp hy).1
        have hyP : y ∉ P := by simpa using (List.mem_filter.mp hy).2
        simp [P] at hyP
        exact False.elim (hno5 ⟨y, a, b, c, d, hyA, ha, hb, hc, hd,
          hyP.1, hyP.2.1, hyP.2.2.1, hyP.2.2.2, h_ab, h_ac, h_ad, h_bc, h_bd, h_cd, hya, hab, hbc, hcd⟩)
    have no_d : ∀ y ∈ I, G y d = false := by
      intro y hy
      cases hyd : G y d
      · rfl
      · have hyA := (List.mem_filter.mp hy).1
        have hyP : y ∉ P := by simpa using (List.mem_filter.mp hy).2
        simp [P] at hyP
        have hdy : G d y = true := by rw [hsym]; exact hyd
        exact False.elim (hno5 ⟨a, b, c, d, y, ha, hb, hc, hd, hyA,
          h_ab, h_ac, h_ad, Ne.symm hyP.1, h_bc, h_bd, Ne.symm hyP.2.1, h_cd, Ne.symm hyP.2.2.1, Ne.symm hyP.2.2.2,
          hab, hbc, hcd, hdy⟩)
    -- No vertex in I attaches to both b and c
    have no_bc : ∀ y ∈ I, ¬ (G y b = true ∧ G y c = true) := by
      intro y hy ⟨hyb, hyc⟩
      have hyA := (List.mem_filter.mp hy).1
      have hyP : y ∉ P := by simpa using (List.mem_filter.mp hy).2
      simp [P] at hyP
      have hby : G b y = true := by rw [hsym]; exact hyb
      exact False.elim (hno5 ⟨a, b, y, c, d, ha, hb, hyA, hc, hd,
        h_ab, Ne.symm hyP.1, h_ac, h_ad, Ne.symm hyP.2.1, h_bc, h_bd, hyP.2.2.1, hyP.2.2.2, h_cd,
        hab, hby, hyc, hcd⟩)
    -- I is an independent set (no edge y - y' in I)
    -- Every connected component of I attaches to {b, c} by hconn!
    have no_I_edge : ∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → G y y' = false := by
      intro y hy y' hy' hyne
      cases hyy : G y y'
      · rfl
      · -- Check if either y or y' attaches to b or c; if neither, consider component containing {y, y'}
        -- Direct: take any vertex in I that has an edge to {b, c}? Better: take BFS/minimal closed set B ⊆ I
        -- Simple: no edge between any x ∈ I and x' ∈ I attached to {b, c}
        have no_attach_edge : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → G u v = true →
            G u b = false ∧ G u c = false := by
          intro u hu v hv huv h_uv
          have huA := (List.mem_filter.mp hu).1; have hvA := (List.mem_filter.mp hv).1
          have huP : u ∉ P := by simpa using (List.mem_filter.mp hu).2
          have hvP : v ∉ P := by simpa using (List.mem_filter.mp hv).2
          simp [P] at huP hvP
          constructor
          · cases hub : G u b
            · rfl
            · exact False.elim (hno5 ⟨v, u, b, c, d, hvA, huA, hb, hc, hd,
                Ne.symm huv, hvP.2.1, hvP.2.2.1, hvP.2.2.2,
                huP.2.1, huP.2.2.1, huP.2.2.2, h_bc, h_bd, h_cd,
                by rw [hsym]; exact h_uv, hub, hbc, hcd⟩)
          · cases huc : G u c
            · rfl
            · exact False.elim (hno5 ⟨a, b, c, u, v, ha, hb, hc, huA, hvA,
                h_ab, h_ac, Ne.symm huP.1, Ne.symm hvP.1, h_bc, Ne.symm huP.2.1, Ne.symm hvP.2.1,
                Ne.symm huP.2.2.1, Ne.symm hvP.2.2.1, huv,
                hab, hbc, by rw [hsym]; exact huc, h_uv⟩)
        -- Grow a set B ⊆ I starting from [y, y'] closing under edges in I:
        let rec grow (k : Nat) (B : List (Fin N)) : List (Fin N) :=
          match k with
          | 0 => B
          | k + 1 =>
            match I.find? (fun w => !decide (w ∈ B) && B.any (fun z => G z w)) with
            | none => B
            | some w => grow k (w :: B)
        -- Wait: cleaner! Just notice if B ⊆ I is closed under I-edges and contains {y, y'},
        -- hconn gives an edge from B to A \ B = P ∪ (I \ B); since B is closed in I, the edge goes to P!
        -- Every vertex in B has ≥ 1 neighbor in B (since connected from {y, y'}!), contradicting no_attach_edge!
        have hgrow_prop : ∀ k (B : List (Fin N)), (∀ x ∈ B, x ∈ I) →
            (∀ x ∈ B, ∃ z ∈ B, z ≠ x ∧ G x z = true) →
            ∃ B' : List (Fin N), (∀ x ∈ B', x ∈ I) ∧ (∀ x ∈ B, x ∈ B') ∧
                  (∀ x ∈ B', ∃ z ∈ B', z ≠ x ∧ G x z = true) ∧
                  ((∀ x ∈ B', ∀ w ∈ I, G x w = true → w ∈ B') ∨ B'.length ≥ B.length + k) := by
          intro k
          induction k with
          | zero => intro B h1 h2; exact ⟨B, h1, fun _ h => h, h2, Or.inr (by omega)⟩
          | succ k ih =>
            intro B h1 h2
            by_cases hex : ∃ w ∈ I, w ∉ B ∧ ∃ z ∈ B, G z w = true
            · obtain ⟨w, hwI, hwB, z, hzB, hzw⟩ := hex
              have hwz : w ≠ z := fun heq => hwB (heq ▸ hzB)
              have h1' : ∀ x ∈ w :: B, x ∈ I := fun x hx => by
                simp at hx; rcases hx with rfl | hx; exact hwI; exact h1 x hx
              have h2' : ∀ x ∈ w :: B, ∃ z' ∈ w :: B, z' ≠ x ∧ G x z' = true := fun x hx => by
                simp at hx
                rcases hx with rfl | hx
                · exact ⟨z, by simp [hzB], hwz.symm, by rw [hsym]; exact hzw⟩
                · obtain ⟨z', hz', hne', he'⟩ := h2 x hx
                  exact ⟨z', by simp [hz'], hne', he'⟩
              obtain ⟨B', ha1, ha2, ha3, ha4⟩ := ih (w :: B) h1' h2'
              refine ⟨B', ha1, fun x hx => ha2 x (by simp [hx]), ha3, ?_⟩
              rcases ha4 with hcl | hln
              · exact Or.inl hcl
              · refine Or.inr ?_
                have hbl : (w :: B).length = B.length + 1 := rfl
                omega
            · push_neg at hex
              refine ⟨B, h1, fun _ h => h, h2, Or.inl ?_⟩
              intro x hx w hw hxw
              by_contra hwB
              exact absurd hxw (by simp [hex w hw hwB x hx])
        have hB0_sub : ∀ x ∈ [y, y'], x ∈ I := fun x hx => by
          simp at hx; rcases hx with rfl | rfl <;> assumption
        have hB0_deg : ∀ x ∈ [y, y'], ∃ z ∈ [y, y'], z ≠ x ∧ G x z = true := fun x hx => by
          simp at hx
          rcases hx with rfl | rfl
          · exact ⟨y', by simp, hyne.symm, hyy⟩
          · exact ⟨y, by simp, hyne, by rw [hsym]; exact hyy⟩
        -- Take k = I.length + 1 with B'.Nodup? Just use dedup or prove length bound!
        have hgrow_nd : ∀ k (B : List (Fin N)), B.Nodup → (∀ x ∈ B, x ∈ I) →
            (∀ x ∈ B, ∃ z ∈ B, z ≠ x ∧ G x z = true) →
            ∃ B' : List (Fin N), B'.Nodup ∧ (∀ x ∈ B', x ∈ I) ∧ (∀ x ∈ B, x ∈ B') ∧
                  (∀ x ∈ B', ∃ z ∈ B', z ≠ x ∧ G x z = true) ∧
                  ((∀ x ∈ B', ∀ w ∈ I, G x w = true → w ∈ B') ∨ B'.length ≥ B.length + k) := by
          intro k
          induction k with
          | zero => intro B hndB h1 h2; exact ⟨B, hndB, h1, fun _ h => h, h2, Or.inr (by omega)⟩
          | succ k ih =>
            intro B hndB h1 h2
            by_cases hex : ∃ w ∈ I, w ∉ B ∧ ∃ z ∈ B, G z w = true
            · obtain ⟨w, hwI, hwB, z, hzB, hzw⟩ := hex
              have hwz : w ≠ z := fun heq => hwB (heq ▸ hzB)
              have hnd' : (w :: B).Nodup := List.nodup_cons.mpr ⟨hwB, hndB⟩
              have h1' : ∀ x ∈ w :: B, x ∈ I := fun x hx => by
                simp at hx; rcases hx with rfl | hx; exact hwI; exact h1 x hx
              have h2' : ∀ x ∈ w :: B, ∃ z' ∈ w :: B, z' ≠ x ∧ G x z' = true := fun x hx => by
                simp at hx
                rcases hx with rfl | hx
                · exact ⟨z, by simp [hzB], hwz.symm, by rw [hsym]; exact hzw⟩
                · obtain ⟨z', hz', hne', he'⟩ := h2 x hx
                  exact ⟨z', by simp [hz'], hne', he'⟩
              obtain ⟨B', hndB', ha1, ha2, ha3, ha4⟩ := ih (w :: B) hnd' h1' h2'
              refine ⟨B', hndB', ha1, fun x hx => ha2 x (by simp [hx]), ha3, ?_⟩
              rcases ha4 with hcl | hln
              · exact Or.inl hcl
              · exact Or.inr (by simp at hln; omega)
            · push_neg at hex
              refine ⟨B, hndB, h1, fun _ h => h, h2, Or.inl ?_⟩
              intro x hx w hw hxw
              by_contra hwB
              exact absurd hxw (by simp [hex w hw hwB x hx])
        obtain ⟨B', hndB', hB'I, hB'y, hB'deg, hB'end⟩ := hgrow_nd (I.length + 1) [y, y']
          (by simp [hyne]) hB0_sub hB0_deg
        have hB'cl : ∀ x ∈ B', ∀ w ∈ I, G x w = true → w ∈ B' := by
          rcases hB'end with hcl | hbig
          · exact hcl
          · have hle := nodup_len_le_of_subset hndB' hB'I
            omega
        have hB'A : ∀ x ∈ B', x ∈ A := fun x hx => (List.mem_filter.mp (hB'I x hx)).1
        have ha_out : a ∉ B' := fun h => by
          have := (List.mem_filter.mp (hB'I a h)).2; simp [P] at this
        obtain ⟨x, hxB, w, hwA, hwB, hxw⟩ := hconn B' hB'A ⟨y, hB'y y (by simp), trivial⟩ ⟨a, ha, ha_out⟩
        have hwP : w ∈ P := by
          by_contra hwnP
          have hwI : w ∈ I := by simp [I, List.mem_filter, hwA, hwnP]
          exact hwB (hB'cl x hxB w hwI hxw)
        obtain ⟨z, hzB, hzx, hxz⟩ := hB'deg x hxB
        obtain ⟨hxb, hxc⟩ := no_attach_edge x (hB'I x hxB) z (hB'I z hzB) hzx.symm hxz
        have hxa := no_a x (hB'I x hxB)
        have hxd := no_d x (hB'I x hxB)
        simp [P] at hwP
        rcases hwP with rfl | rfl | rfl | rfl
        · rw [hxa] at hxw; cases hxw
        · rw [hxb] at hxw; cases hxw
        · rw [hxc] at hxw; cases hxw
        · rw [hxd] at hxw; cases hxw
    -- Every vertex in I has deg_A(y) = 1 (attaches to b xor c, nothing else in I or {a, d})
    have hI_deg_le : ∀ y ∈ I, degIn G A y ≤ 1 := by
      intro y hy
      have hsub : degIn G A y ≤ ((if G y b then [b] else if G y c then [c] else [])).length := by
        apply nodup_len_le_of_subset (hnd.filter _)
        intro z hz
        have ⟨hzA, hzy, hyz⟩ := mem_nbhdIn.mp hz
        by_cases hzP : z ∈ P
        · simp [P] at hzP
          rcases hzP with rfl | rfl | rfl | rfl
          · rw [no_a y hy] at hyz; cases hyz
          · simp [hyz]
          · have hnb : G y b = false := by
              cases hb' : G y b
              · rfl
              · exact False.elim (no_bc y hy ⟨hb', hyz⟩)
            simp [hnb, hyz]
          · rw [no_d y hy] at hyz; cases hyz
        · have hzI : z ∈ I := by simp [I, List.mem_filter, hzA, hzP]
          rw [no_I_edge y hy z hzI hzy.symm] at hyz; cases hyz
      split at hsub
      · exact hsub
      · split at hsub
        · exact hsub
        · exact Nat.le_trans hsub (by simp)
    -- Split sum over A into P and I
    have hsum_split : sumNat (fun v => degIn G A v) A =
        sumNat (fun v => degIn G P v) P + 2 * sumNat (fun v => degIn G P v) I + sumNat (fun v => degIn G I v) I := by
      have h1 : ∀ v, degIn G A v = degIn G P v + degIn G I v := fun v =>
        degIn_partition G A P (fun x => decide (x ∈ P)) v
          (fun x _ => ⟨fun h => by simpa using h, fun h => by simpa using h⟩)
          (fun x hx => by simp [P] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
          hnd hP_nd
      have hsplit_sum : ∀ f : Fin N → Nat, sumNat f A = sumNat f P + sumNat f I := by
        intro f
        have hpart := sumNat_congr (xs := A) (f := f) (g := fun x => (if decide (x ∈ P) then f x else 0) + (if !decide (x ∈ P) then f x else 0))
          (fun x _ => by by_cases h : x ∈ P <;> simp [h])
        rw [hpart, sumNat_add]
        have hs1 : sumNat (fun x => if decide (x ∈ P) then f x else 0) A = sumNat f P := by
          clear hpart h1
          have hP_sub : ∀ x ∈ P, x ∈ A := fun x hx => by simp [P] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have : ∀ (L : List (Fin N)), L.Nodup → (∀ x ∈ P, x ∈ L) →
              sumNat (fun x => if decide (x ∈ P) then f x else 0) L = sumNat f P := by
            intro L hndL hsubL
            -- Filter L to P
            have heq_f : ∀ (M : List (Fin N)),
                sumNat (fun x => if decide (x ∈ P) then f x else 0) M = sumNat f (M.filter (fun x => decide (x ∈ P))) := by
              intro M; induction M with
              | nil => rfl
              | cons m ms ih =>
                simp only [sumNat, List.filter_cons]
                by_cases hm : m ∈ P
                · simp only [hm, decide_true, ↓reduceIte, sumNat]; exact congrArg (f m + ·) ih
                · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, sumNat, Nat.zero_add]; exact ih
            rw [heq_f L]
            -- L.filter (· ∈ P) is a permutation of P!
            have perm_sum : ∀ (X Y : List (Fin N)), X.Nodup → Y.Nodup → (∀ x, x ∈ X ↔ x ∈ Y) →
                sumNat f X = sumNat f Y := by
              intro X
              induction X with
              | nil =>
                intro Y _ _ hiff
                cases Y with
                | nil => rfl
                | cons y ys => exact absurd ((hiff y).mpr (by simp)) (by simp)
              | cons x xs ih =>
                intro Y hndX hndY hiff
                have hxY : x ∈ Y := (hiff x).mp (by simp)
                have hndX' := List.nodup_cons.mp hndX
                have her_sum : ∀ (Z : List (Fin N)), x ∈ Z → Z.Nodup → sumNat f Z = f x + sumNat f (Z.erase x) := by
                  intro Z; induction Z with
                  | nil => intro h; nomatch h
                  | cons z zs ihz =>
                    intro hxZ hndZ
                    by_cases hzx : z = x
                    · subst hzx; simp [List.erase_cons_head, sumNat]
                    · have hxzs : x ∈ zs := (List.mem_cons.mp hxZ).resolve_left (Ne.symm hzx)
                      have hne_b : (z == x) = false := beq_false_of_ne hzx
                      have her : (z :: zs).erase x = z :: zs.erase x := by
                        simp [List.erase_cons, hne_b]
                      rw [her, sumNat, sumNat, ihz hxzs (List.nodup_cons.mp hndZ).2]
                      omega
                have hih := ih (Y.erase x) hndX'.2 (hndY.erase x) (fun z => by
                  constructor
                  · intro hz
                    have hzx : z ≠ x := fun h => hndX'.1 (h ▸ hz)
                    exact (List.mem_erase_of_ne hzx).mpr ((hiff z).mp (by simp [hz]))
                  · intro hz
                    have hzx : z ≠ x := fun h => hndY.not_mem_erase (h ▸ hz)
                    have hzY := List.mem_of_mem_erase hz
                    have := (hiff z).mpr hzY
                    simp [hzx] at this; exact this)
                rw [sumNat, her_sum Y hxY hndY, hih]
            exact perm_sum _ P (hndL.filter _) hP_nd (fun x => by
              simp only [List.mem_filter, decide_eq_true_eq]
              exact ⟨fun h => h.2, fun h => ⟨hsubL x h, h⟩⟩)
          exact this A hnd hP_sub
        have hs2 : sumNat (fun x => if !decide (x ∈ P) then f x else 0) A = sumNat f I := by
          have heq_f : ∀ (M : List (Fin N)),
              sumNat (fun x => if !decide (x ∈ P) then f x else 0) M = sumNat f (M.filter (fun x => !decide (x ∈ P))) := by
            intro M; induction M with
            | nil => rfl
            | cons m ms ih =>
              simp only [sumNat, List.filter_cons]
              by_cases hm : m ∈ P
              · simp only [hm, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sumNat, Nat.zero_add]; exact ih
              · simp only [hm, decide_false, Bool.not_false, ↓reduceIte, sumNat]; exact congrArg (f m + ·) ih
          rw [heq_f A]
          have : A.filter (fun x => !decide (x ∈ P)) = I :=
            List.filter_congr (fun x _ => by by_cases h : x ∈ P <;> simp [h])
          rw [this]
        rw [hs1, hs2]
      rw [sumNat_congr (fun v _ => h1 v), sumNat_add, hsplit_sum (degIn G P), hsplit_sum (degIn G I)]
      have hcross : sumNat (degIn G I) P = sumNat (degIn G P) I := degIn_symm_sum hsym P I
      rw [hcross]
      show sumNat (degIn G P) P + sumNat (degIn G P) I + (sumNat (degIn G P) I + sumNat (degIn G I) I) =
           sumNat (degIn G P) P + 2 * sumNat (degIn G P) I + sumNat (degIn G I) I
      omega
    -- No I-edge means sumNat (degIn G I) I = 0
    have hII_zero : sumNat (fun v => degIn G I v) I = 0 := by
      have : ∀ x ∈ I, degIn G I x = 0 := fun x hx => by
        unfold degIn
        have : I.filter (fun y => y != x && G x y) = [] := by
          rw [List.filter_eq_nil_iff]; intro y hy
          simp only [Bool.and_eq_true, bne_iff_ne, not_and]
          intro hyx; rw [no_I_edge x hx y hy hyx.symm]; simp
        simp [this]
      rw [sumNat_congr this, sumNat_const, Nat.zero_mul]
    -- sumNat (degIn G P) I ≤ I.length
    have hPI_le : sumNat (fun v => degIn G P v) I ≤ I.length := by
      calc sumNat (fun v => degIn G P v) I
          ≤ sumNat (fun _ => 1) I := sumNat_le_sumNat (fun y hy => by
            have := hI_deg_le y hy
            have h1 := degIn_partition G A P (fun x => decide (x ∈ P)) y
              (fun x _ => ⟨fun h => by simpa using h, fun h => by simpa using h⟩)
              (fun x hx => by simp [P] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
              hnd hP_nd
            omega)
        _ = I.length := by rw [sumNat_const]; omega
    -- No edge a-d (pick x ∈ I attached to b or c)
    obtain ⟨x0, hx0I, _⟩ := hI_pos
    have hx0_att : G x0 b = true ∨ G x0 c = true := by
      by_contra hno
      push_neg at hno
      have hx0A := (List.mem_filter.mp hx0I).1
      have hx0P : x0 ∉ P := by simpa using (List.mem_filter.mp hx0I).2
      have hxb : G x0 b = false := hno.1
      have hxc : G x0 c = false := hno.2
      have hxa := no_a x0 hx0I
      have hxd := no_d x0 hx0I
      have hx0_out : ∀ y ∈ A, y ≠ x0 → G x0 y = false := by
        intro y hy hyne
        by_cases hyP : y ∈ P
        · simp [P] at hyP
          rcases hyP with rfl | rfl | rfl | rfl <;> assumption
        · exact no_I_edge x0 hx0I y (by simp [I, List.mem_filter, hy, hyP]) hyne.symm
      obtain ⟨u, huB, w, hwA, hwB, huw⟩ := hconn [x0] (fun z hz => by simp at hz; exact hz ▸ hx0A)
        ⟨x0, by simp, trivial⟩ ⟨a, ha, fun h => by simp at h; exact hx0P (h ▸ by simp [P])⟩
      simp at huB; rw [huB] at huw
      have hne : w ≠ x0 := fun h => hwB (by simp [h])
      rw [hx0_out w hwA hne] at huw; cases huw
    have no_ad : G a d = false := by
      cases had : G a d
      · rfl
      · have hx0A := (List.mem_filter.mp hx0I).1
        have hx0P : x0 ∉ P := by simpa using (List.mem_filter.mp hx0I).2
        simp [P] at hx0P
        rcases hx0_att with hxb | hxc
        · exact False.elim (hno5 ⟨x0, b, a, d, c, hx0A, hb, ha, hd, hc,
            hx0P.2.1, hx0P.1, hx0P.2.2.2, hx0P.2.2.1,
            h_ab.symm, h_bd, h_bc, h_ad, h_ac, h_cd.symm,
            hxb, by rw [hsym]; exact hab, had, by rw [hsym]; exact hcd⟩)
        · exact False.elim (hno5 ⟨b, a, d, c, x0, hb, ha, hd, hc, hx0A,
            h_ab.symm, h_bd, h_bc, Ne.symm hx0P.2.1,
            h_ad, h_ac, Ne.symm hx0P.1, h_cd.symm, Ne.symm hx0P.2.2.2, Ne.symm hx0P.2.2.1,
            by rw [hsym]; exact hab, had, by rw [hsym]; exact hcd, by rw [hsym]; exact hxc⟩)
    -- At least one of a-c or b-d is false, so sumNat (degIn G P) P ≤ 8!
    have no_both_ac_bd : ¬ (G a c = true ∧ G b d = true) := by
      intro ⟨hac, hbd⟩
      have hx0A := (List.mem_filter.mp hx0I).1
      have hx0P : x0 ∉ P := by simpa using (List.mem_filter.mp hx0I).2
      simp [P] at hx0P
      rcases hx0_att with hxb | hxc
      · exact False.elim (hno5 ⟨x0, b, a, c, d, hx0A, hb, ha, hc, hd,
          hx0P.2.1, hx0P.1, hx0P.2.2.1, hx0P.2.2.2,
          h_ab.symm, h_bc, h_bd, h_ac, h_ad, h_cd,
          hxb, by rw [hsym]; exact hab, hac, hcd⟩)
      · exact False.elim (hno5 ⟨a, b, d, c, x0, ha, hb, hd, hc, hx0A,
          h_ab, h_ad, h_ac, Ne.symm hx0P.1,
          h_bd, h_bc, Ne.symm hx0P.2.1, h_cd.symm, Ne.symm hx0P.2.2.2, Ne.symm hx0P.2.2.1,
          hab, hbd, by rw [hsym]; exact hcd, by rw [hsym]; exact hxc⟩)
    have hPP_le : sumNat (fun v => degIn G P v) P ≤ 8 := by
      have deg_val : ∀ u, degIn G P u =
          (if u != a && G u a then 1 else 0) + (if u != b && G u b then 1 else 0) +
          (if u != c && G u c then 1 else 0) + (if u != d && G u d then 1 else 0) := by
        intro u; simp only [degIn_eq_sum, P, sumNat, Nat.add_assoc, Nat.add_zero,
          bne_comm_eq a u, bne_comm_eq b u, bne_comm_eq c u, bne_comm_eq d u]
      simp only [P, sumNat, deg_val, bne_self_eq_false, hirr, Bool.and_false,
        bne_iff_ne, hab, hbc, hcd, no_ad,
        show G b a = true by rw [hsym]; exact hab,
        show G c b = true by rw [hsym]; exact hbc,
        show G d c = true by rw [hsym]; exact hcd,
        show G d a = false by rw [hsym]; exact no_ad,
        show G c a = G a c by rw [hsym],
        show G d b = G b d by rw [hsym]]
      cases hac : G a c <;> cases hbd : G b d
      · simp [h_ab, h_ab.symm, h_bc, h_bc.symm, h_cd, h_cd.symm]
      · simp [h_ab, h_ab.symm, h_bc, h_bc.symm, h_cd, h_cd.symm, h_bd, h_bd.symm]
      · simp [h_ab, h_ab.symm, h_bc, h_bc.symm, h_cd, h_cd.symm, h_ac, h_ac.symm]
      · exact False.elim (no_both_ac_bd ⟨hac, hbd⟩)
    rw [hsum_split, hII_zero]
    omega
  · -- A has NO P_4! Since |A| ≥ 5 and A is connected, A is a star K_{1, |A|-1}, so ∑ deg = 2*(|A|-1) ≤ 2*|A|!
    have hP3 : ∃ a b c : Fin N, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G a b = true ∧ G b c = true := by
      have hneA : ∃ x ∈ A, True := by
        cases ha : A with | nil => simp [ha] at hlen | cons x xs => exact ⟨x, by simp, trivial⟩
      obtain ⟨x, hxA, _⟩ := hneA
      obtain ⟨u, hu, y, hyA, hyu, huy⟩ := hconn [x] (fun z hz => by simp at hz; exact hz ▸ hxA)
        ⟨x, by simp, trivial⟩ (by
          -- |A| ≥ 5 > 1
          by_contra hall; push_neg at hall
          have := nodup_len_le_of_subset hnd (ys := [x]) (fun z hz => by simp [hall z hz])
          simp at this; omega)
      simp at hu; rw [hu] at huy
      have hyx : y ≠ x := fun h => hyu (by simp [h])
      obtain ⟨w, hw, z, hzA, hzw, hwz⟩ := hconn [x, y] (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
        ⟨x, by simp, trivial⟩ (by
          by_contra hall; push_neg at hall
          have := nodup_len_le_of_subset hnd (ys := [x, y]) (fun q hq => by simp [hall q hq])
          simp at this; omega)
      have hzx : z ≠ x := fun h => hzw (by simp [h])
      have hzy : z ≠ y := fun h => hzw (by simp [h])
      simp at hw
      rcases hw with hw' | hw'
      · rw [hw'] at hwz; exact ⟨z, x, y, hzA, hxA, hyA, hzx, hzy, Ne.symm hyx, by rw [hsym]; exact hwz, huy⟩
      · rw [hw'] at hwz; exact ⟨x, y, z, hxA, hyA, hzA, Ne.symm hyx, Ne.symm hzx, Ne.symm hzy, huy, hwz⟩
    obtain ⟨a, b, c, ha, hb, hc, h_ab, h_ac, h_bc, hab, hbc⟩ := hP3
    -- No vertex outside {b} can attach to a or c (else P_4!), and no edge between two vertices outside {b}!
    have no_other_a : ∀ z ∈ A, z ≠ b → z ≠ c → G a z = false := by
      intro z hz hzb hzc
      cases haz : G a z
      · rfl
      · have hza : z ≠ a := fun h => by subst h; rw [hirr] at haz; cases haz
        exact False.elim (hP4 ⟨z, a, b, c, hz, ha, hb, hc, hza, hzb, hzc, h_ab, h_ac, h_bc,
          by rw [hsym]; exact haz, hab, hbc⟩)
    have no_other_c : ∀ z ∈ A, z ≠ a → z ≠ b → G c z = false := by
      intro z hz hza hzb
      cases hcz : G c z
      · rfl
      · have hzc : z ≠ c := fun h => by subst h; rw [hirr] at hcz; cases hcz
        exact False.elim (hP4 ⟨a, b, c, z, ha, hb, hc, hz, h_ab, h_ac, hza.symm, h_bc, hzb.symm, hzc.symm,
          hab, hbc, hcz⟩)
    -- Every vertex in A \ {b} has no neighbor in A \ {b}!
    have no_ac : G a c = false := by
      cases hac : G a c
      · rfl
      · -- Since |A| ≥ 5, pick z ∈ A \ {a, b, c}
        have hlen4 : ∃ z ∈ A, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
          by_contra hall; push_neg at hall
          have := nodup_len_le_of_subset hnd (ys := [a, b, c]) (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_cases h1 : z = a; exact Or.inl h1
            by_cases h2 : z = b; exact Or.inr (Or.inl h2)
            exact Or.inr (Or.inr (hall z hz h1 h2)))
          simp at this; omega
        obtain ⟨z, hzA, hza, hzb, hzc⟩ := hlen4
        -- Connectedness: grow from {a, b, c} -> some z ∉ {a, b, c} attaches to {a, b, c}
        obtain ⟨w, hw, q, hqA, hqout, hwq⟩ := hconn [a, b, c]
          (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
          ⟨a, by simp, trivial⟩ ⟨z, hzA, by simp [hza, hzb, hzc]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hqout
        simp at hw
        rcases hw with hw' | hw' | hw'
        · rw [hw'] at hwq; rw [no_other_a q hqA hqout.2.1 hqout.2.2] at hwq; cases hwq
        · rw [hw'] at hwq
          exact False.elim (hP4 ⟨q, b, a, c, hqA, hb, ha, hc, hqout.2.1, hqout.1, hqout.2.2,
            Ne.symm h_ab, h_bc, h_ac, by rw [hsym]; exact hwq, by rw [hsym]; exact hab, hac⟩)
        · rw [hw'] at hwq; rw [no_other_c q hqA hqout.1 hqout.2.1] at hwq; cases hwq
    have deg_nonb : ∀ x ∈ A, x ≠ b → degIn G A x ≤ 1 := by
      intro x hx hxb
      -- If x has a neighbor y ≠ b, then pick edge x - y; if x attaches to b, y-x-b-a or y-x-b-c is P_4!
      have no_y_if_xb : ∀ y ∈ A, y ≠ b → y ≠ x → G x b = true → G x y = false := by
        intro y hy hyb hyx hxb_e
        cases hxy : G x y
        · rfl
        · by_cases hxa : x = a
          · rw [hxa] at hxy
            by_cases hyc : y = c
            · rw [hyc] at hxy; rw [no_ac] at hxy; cases hxy
            · rw [no_other_a y hy hyb hyc] at hxy; cases hxy
          · exact False.elim (hP4 ⟨y, x, b, a, hy, hx, hb, ha, hyx, hyb,
              (by intro h; rw [h] at hxy
                  by_cases hxc : x = c
                  · rw [hxc, hsym c a, no_ac] at hxy; cases hxy
                  · rw [hsym x a, no_other_a x hx hxb hxc] at hxy; cases hxy),
              hxb, hxa, Ne.symm h_ab, by rw [hsym]; exact hxy, hxb_e, by rw [hsym]; exact hab⟩)
      -- Wait: if x is in A \ {b}, G x b must be true (else component of x in A \ {b} cannot reach b!)
      have hxb_true : G x b = true := by
        by_contra hxf
        have hxf' : G x b = false := by
          cases h : G x b
          · rfl
          · exact False.elim (hxf h)
        -- Every vertex y reachable from x in A \ {b} has no edge to b (else y - ... - x gives P_4 with a or c!)
        have no_edge_from_nbr : ∀ u ∈ A, u ≠ b → G u b = false →
            ∀ v ∈ A, v ≠ b → v ≠ u → G u v = true → G v b = false := by
          intro u hu hub _ v hv hvb hvu huv
          cases hvb_e : G v b
          · rfl
          · have hchoice : (a ≠ u ∧ a ≠ v) ∨ (c ≠ u ∧ c ≠ v) := by
              by_cases hau : a = u
              · subst hau
                have hca : c ≠ a := h_ac.symm
                have hcv : c ≠ v := by
                  intro hcv'; subst hcv'
                  rw [no_ac] at huv; cases huv
                exact Or.inr ⟨hca, hcv⟩
              · by_cases hav : a = v
                · subst hav
                  have hca : c ≠ a := h_ac.symm
                  have hcu : c ≠ u := by
                    intro hcu'; subst hcu'
                    rw [hsym, no_ac] at huv; cases huv
                  exact Or.inr ⟨hcu, hca⟩
                · exact Or.inl ⟨hau, hav⟩
            rcases hchoice with ⟨hau, hav⟩ | ⟨hcu, hcv⟩
            · exact False.elim (hP4 ⟨u, v, b, a, hu, hv, hb, ha, hvu.symm, hub, hau.symm,
                hvb, hav.symm, h_ab.symm, huv, hvb_e, by rw [hsym]; exact hab⟩)
            · exact False.elim (hP4 ⟨u, v, b, c, hu, hv, hb, hc, hvu.symm, hub, hcu.symm,
                hvb, hcv.symm, h_bc, huv, hvb_e, hbc⟩)
        let Ab := A.filter (fun z => decide (z ≠ b))
        have hgrow : ∀ k (B : List (Fin N)), B.Nodup → (∀ t ∈ B, t ∈ Ab) →
            (∀ t ∈ B, G t b = false) →
            ∃ B' : List (Fin N), B'.Nodup ∧ (∀ t ∈ B', t ∈ Ab) ∧ (∀ t ∈ B, t ∈ B') ∧
                  (∀ t ∈ B', G t b = false) ∧
                  ((∀ t ∈ B', ∀ w ∈ Ab, G t w = true → w ∈ B') ∨ B'.length ≥ B.length + k) := by
          intro k
          induction k with
          | zero => intro B h1 h2 h3; exact ⟨B, h1, h2, fun _ h => h, h3, Or.inr (by omega)⟩
          | succ k ih =>
            intro B h1 h2 h3
            by_cases hex : ∃ w ∈ Ab, w ∉ B ∧ ∃ z ∈ B, G z w = true
            · obtain ⟨w, hwAb, hwB, z, hzB, hzw⟩ := hex
              have hw_info : w ∈ A ∧ w ≠ b := by simpa [Ab, List.mem_filter] using hwAb
              have hz_info : z ∈ A ∧ z ≠ b := by simpa [Ab, List.mem_filter] using h2 z hzB
              have hwz : w ≠ z := fun heq => hwB (heq ▸ hzB)
              have hwb : G w b = false := no_edge_from_nbr z hz_info.1 hz_info.2 (h3 z hzB)
                w hw_info.1 hw_info.2 hwz hzw
              obtain ⟨B', a1, a2, a3, a4, a5⟩ := ih (w :: B) (List.nodup_cons.mpr ⟨hwB, h1⟩)
                (fun t ht => by simp at ht; rcases ht with rfl | ht; exact hwAb; exact h2 t ht)
                (fun t ht => by simp at ht; rcases ht with rfl | ht; exact hwb; exact h3 t ht)
              refine ⟨B', a1, a2, fun t ht => a3 t (by simp [ht]), a4, ?_⟩
              rcases a5 with hcl | hln
              · exact Or.inl hcl
              · exact Or.inr (by simp at hln; omega)
            · push_neg at hex
              refine ⟨B, h1, h2, fun _ h => h, h3, Or.inl ?_⟩
              intro t ht w hw htw
              by_contra hwB
              exact absurd htw (by simp [hex w hw hwB t ht])
        obtain ⟨B', hndB', hB'Ab, hB'x, hB'fb, hB'end⟩ := hgrow (Ab.length + 1) [x]
          (by simp) (fun t ht => by simp at ht; subst ht; simp [Ab, List.mem_filter, hx, hxb])
          (fun t ht => by simp at ht; subst ht; exact hxf')
        have hB'cl : ∀ t ∈ B', ∀ w ∈ Ab, G t w = true → w ∈ B' := by
          rcases hB'end with hcl | hbig
          · exact hcl
          · have := nodup_len_le_of_subset hndB' hB'Ab; omega
        have hb_out : b ∉ B' := fun h => by
          have := hB'Ab b h; simp [Ab, List.mem_filter] at this
        obtain ⟨u, huB, w, hwA, hwB, huw⟩ := hconn B'
          (fun t ht => (List.mem_filter.mp (hB'Ab t ht)).1)
          ⟨x, hB'x x (by simp), trivial⟩ ⟨b, hb, hb_out⟩
        by_cases hwb : w = b
        · subst hwb; rw [hB'fb u huB] at huw; cases huw
        · exact hwB (hB'cl u huB w (by simp [Ab, List.mem_filter, hwA, hwb]) huw)
      apply nodup_len_le_of_subset (hnd.filter _) (ys := [b])
      intro y hy
      have ⟨hyA, hyx, hxy⟩ := mem_nbhdIn.mp hy
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_contra hyb
      rw [no_y_if_xb y hyA hyb hyx hxb_true] at hxy; cases hxy
    -- Sum: deg_A(b) ≤ |A| - 1, others ≤ 1 => total ≤ 2*(|A| - 1) ≤ 2*|A|!
    have hb_le := degIn_le_length_sub_one G hnd hb
    have hsplit_sum : sumNat (fun v => degIn G A v) A ≤
        sumNat (fun v => if v == b then A.length - 1 else 1) A := by
      apply sumNat_le_sumNat
      intro v hv
      by_cases hvb : v = b
      · subst hvb; simp; omega
      · simp [hvb]; exact deg_nonb v hv hvb
    have hcalc : sumNat (fun v => if v == b then A.length - 1 else 1) A = (A.length - 1) + (A.length - 1) := by
      have h1 := sumNat_congr (xs := A) (f := fun v => if v == b then A.length - 1 else 1)
        (g := fun v => 1 + (if v == b then A.length - 2 else 0))
        (fun v _ => by by_cases h : v = b <;> simp [h] <;> omega)
      rw [h1, sumNat_add, sumNat_const]
      have h2 : sumNat (fun v => if v == b then A.length - 2 else 0) A = A.length - 2 := by
        have hpos : ∀ L : List (Fin N), L.Nodup → (b ∈ L → sumNat (fun v => if v == b then A.length - 2 else 0) L = A.length - 2) ∧
                                       (b ∉ L → sumNat (fun v => if v == b then A.length - 2 else 0) L = 0) := by
          intro L; induction L with
          | nil => intro _; exact ⟨(fun h => by cases h), fun _ => rfl⟩
          | cons t ts ih =>
            intro hndL
            have ⟨ht, hts⟩ := List.nodup_cons.mp hndL
            obtain ⟨ih1, ih2⟩ := ih hts
            constructor
            · intro hmem
              simp at hmem
              rcases hmem with rfl | hmem
              · simp only [sumNat, beq_self_eq_true, ↓reduceIte]; rw [ih2 ht]; omega
              · have htb : t ≠ b := fun h => ht (h ▸ hmem)
                simp only [sumNat, beq_false_of_ne htb, Bool.false_eq_true, ↓reduceIte]; rw [ih1 hmem]; omega
            · intro hnot
              simp at hnot
              simp only [sumNat, beq_false_of_ne (Ne.symm hnot.1), Bool.false_eq_true, ↓reduceIte]; rw [ih2 hnot.2]
        exact (hpos A hnd).1 hb
      rw [h2]; omega
    omega

/-- **Erdős-Gallai for P_5 (1959):** Every P_5-free simple graph on `A` satisfies `∑_{v ∈ A} deg_A(v) ≤ 3 * |A|`. -/
theorem erdos_gallai_p5 {N : Nat} {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false) :
    ∀ (k : Nat) (A : List (Fin N)), A.length ≤ k → A.Nodup → ¬ HasP5In G A →
      sumNat (fun v => degIn G A v) A ≤ 3 * A.length
  | k, A, hlk, hnd, hno5 => by
    by_cases h4 : A.length ≤ 4
    · calc sumNat (fun v => degIn G A v) A
          ≤ sumNat (fun _ => A.length - 1) A := sumNat_le_sumNat (fun v hv => by
            have := degIn_le_length_sub_one G hnd hv; omega)
        _ = (A.length - 1) * A.length := sumNat_const _ _
        _ ≤ 3 * A.length := Nat.mul_le_mul_right _ (by omega)
    · have hge5 : A.length ≥ 5 := by omega
      -- Either A is connected (done by p5_free_connected_deg_sum) or splits into two nonempty disconnected parts!
      by_cases hconn : ∀ (B : List (Fin N)), (∀ x ∈ B, x ∈ A) → (∃ x ∈ B, True) →
          (∃ y ∈ A, y ∉ B) → ∃ x ∈ B, ∃ y ∈ A, y ∉ B ∧ G x y = true
      · have := p5_free_connected_deg_sum hsym hirr A hnd hge5 hno5 hconn
        omega
      · push_neg at hconn
        obtain ⟨B0, hB0A, ⟨bx, hbxB, _⟩, ⟨ay, hayA, hayB⟩, hcut⟩ := hconn
        let B := A.filter (fun x => decide (x ∈ B0))
        let C := A.filter (fun x => !decide (x ∈ B0))
        have hB_nd : B.Nodup := hnd.filter _
        have hC_nd : C.Nodup := hnd.filter _
        have hlen_sum : B.length + C.length = A.length := filter_length_add_not (fun x => decide (x ∈ B0)) A
        have hB_pos : 0 < B.length := by
          have hmemB : bx ∈ B := List.mem_filter.mpr ⟨hB0A bx hbxB, decide_eq_true hbxB⟩
          exact List.length_pos_of_mem hmemB
        have hC_pos : 0 < C.length := by
          have hmemC : ay ∈ C := List.mem_filter.mpr ⟨hayA, by simp [hayB]⟩
          exact List.length_pos_of_mem hmemC
        have hB_lt : B.length < A.length := by omega
        have hC_lt : C.length < A.length := by omega
        have hno5_B : ¬ HasP5In G B := fun ⟨a,b,c,d,e,ha,hb,hc,hd,he,r⟩ =>
          hno5 ⟨a,b,c,d,e,(List.mem_filter.mp ha).1,(List.mem_filter.mp hb).1,
            (List.mem_filter.mp hc).1,(List.mem_filter.mp hd).1,(List.mem_filter.mp he).1,r⟩
        have hno5_C : ¬ HasP5In G C := fun ⟨a,b,c,d,e,ha,hb,hc,hd,he,r⟩ =>
          hno5 ⟨a,b,c,d,e,(List.mem_filter.mp ha).1,(List.mem_filter.mp hb).1,
            (List.mem_filter.mp hc).1,(List.mem_filter.mp hd).1,(List.mem_filter.mp he).1,r⟩
        cases k with
        | zero => omega
        | succ k' =>
          have ihB := erdos_gallai_p5 hsym hirr k' B (by omega) hB_nd hno5_B
          have ihC := erdos_gallai_p5 hsym hirr k' C (by omega) hC_nd hno5_C
          have hdeg_B : ∀ v ∈ B, degIn G A v = degIn G B v := fun v hv => by
            have hsp := degIn_filter_split G A (fun x => decide (x ∈ B0)) v
            have hvB0 : v ∈ B0 := by simpa [B, List.mem_filter] using (List.mem_filter.mp hv).2
            have hz : degIn G C v = 0 := by
              unfold degIn
              have : C.filter (fun u => u != v && G v u) = [] := by
                rw [List.filter_eq_nil_iff]; intro u hu
                have huA := (List.mem_filter.mp hu).1
                have huB0 : u ∉ B0 := by simpa [C, List.mem_filter] using (List.mem_filter.mp hu).2
                simp [hcut v hvB0 u huA huB0]
              simp [this]
            change degIn G A v = degIn G B v + degIn G C v at hsp
            omega
          have hdeg_C : ∀ v ∈ C, degIn G A v = degIn G C v := fun v hv => by
            have hsp := degIn_filter_split G A (fun x => decide (x ∈ B0)) v
            have hvA := (List.mem_filter.mp hv).1
            have hvB0 : v ∉ B0 := by simpa [C, List.mem_filter] using (List.mem_filter.mp hv).2
            have hz : degIn G B v = 0 := by
              unfold degIn
              have : B.filter (fun u => u != v && G v u) = [] := by
                rw [List.filter_eq_nil_iff]; intro u hu
                have huB0 : u ∈ B0 := by simpa [B, List.mem_filter] using (List.mem_filter.mp hu).2
                rw [hsym]; simp [hcut u huB0 v hvA hvB0]
              simp [this]
            change degIn G A v = degIn G B v + degIn G C v at hsp
            omega
          have hsum_A : sumNat (fun v => degIn G A v) A =
              sumNat (fun v => degIn G B v) B + sumNat (fun v => degIn G C v) C := by
            have hsplit : ∀ f : Fin N → Nat, sumNat f A = sumNat f B + sumNat f C := by
              intro f
              have heq : ∀ M : List (Fin N),
                  sumNat f M = sumNat f (M.filter (fun x => decide (x ∈ B0))) +
                               sumNat f (M.filter (fun x => !decide (x ∈ B0))) := by
                intro M; induction M with
                | nil => rfl
                | cons m ms ih =>
                  simp only [sumNat, List.filter_cons]
                  cases decide (m ∈ B0) <;> simp [sumNat, ih] <;> omega
              exact heq A
            rw [hsplit (degIn G A), sumNat_congr hdeg_B, sumNat_congr hdeg_C]
          omega

/-! ## 7. Distinct-neighborhood extraction from `Big = {w ∈ R : deg_U(w) ≥ 2}` -/

/-- Extract the deduplicated list of neighborhood masks (encoded as `Nat` bitsets over `U`)
    of all vertices in `Big = {w ∈ R : deg_U(w) ≥ 2}`, together with each mask's multiplicity `≥ 1`. -/
def maskOf {N d0 : Nat} (G : Fin N → Fin N → Bool) (w : Fin N) : Nat :=
  sumNat (fun u => if G w u then 1 <<< (u.val - 1) else 0) (listU N d0)

def popcountMask (d0 m : Nat) : Nat :=
  ((List.finRange d0).filter (fun i => m.testBit i.val)).length

theorem testBit_sum_pow2 {α : Type} (idx : α → Nat) (p : α → Bool) :
    ∀ (xs : List α), (xs.map idx).Nodup →
      ∀ k : Nat, (sumNat (fun x => if p x then 1 <<< idx x else 0) xs).testBit k = true ↔
        ∃ x ∈ xs, p x = true ∧ idx x = k
  | [], _, k => by simp [sumNat]
  | x :: xs, hnd, k => by
    have hnd_cons : (idx x :: xs.map idx).Nodup := hnd
    have hnd' := List.nodup_cons.mp hnd_cons
    have hnot : ∀ y ∈ xs, idx y ≠ idx x := fun y hy heq =>
      hnd'.1 (List.mem_map.mpr ⟨y, hy, heq⟩)
    -- Two disjoint bitsets satisfy (a + b).testBit k = (a.testBit k || b.testBit k)
    have disjoint_add : ∀ k' a b : Nat, (∀ j, a.testBit j = true → b.testBit j = false) →
        (a + b).testBit k' = (a.testBit k' || b.testBit k') := by
      intro k'
      induction k' with
      | zero =>
        intro a b hdisj
        have h0 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨ha1, hb1⟩
          have ha0 : a.testBit 0 = true := by simp [Nat.testBit, ha1]
          have hb0 : b.testBit 0 = true := by simp [Nat.testBit, hb1]
          rw [hdisj 0 ha0] at hb0; cases hb0
        have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
        have tb0 : ∀ m : Nat, m.testBit 0 = decide (m % 2 = 1) := fun m => by
          unfold Nat.testBit
          cases Nat.mod_two_eq_zero_or_one m with
          | inl h => simp [h]
          | inr h => simp [h]
        rw [tb0 (a + b), tb0 a, tb0 b, hmod]
        cases ha : Nat.mod_two_eq_zero_or_one a <;> cases hb : Nat.mod_two_eq_zero_or_one b <;> simp_all
      | succ k' ih =>
        intro a b hdisj
        have h0 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨ha1, hb1⟩
          have ha0 : a.testBit 0 = true := by simp [Nat.testBit, ha1]
          have hb0 : b.testBit 0 = true := by simp [Nat.testBit, hb1]
          rw [hdisj 0 ha0] at hb0; cases hb0
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hstep : ∀ m : Nat, m.testBit (k' + 1) = (m / 2).testBit k' := fun m => by
          rw [Nat.testBit_succ]
        rw [hstep (a + b), hstep a, hstep b, hdiv]
        exact ih (a / 2) (b / 2) (fun j hj => by
          have hj' : a.testBit (j + 1) = true := by rw [Nat.testBit_succ]; exact hj
          have hb' := hdisj (j + 1) hj'
          rw [Nat.testBit_succ] at hb'
          exact hb')
    have one_testBit : ∀ m : Nat, (1 : Nat).testBit m = true ↔ m = 0 := by
      intro m; cases m with
      | zero => simp [Nat.testBit]
      | succ m =>
        rw [Nat.testBit_succ]
        simp [Nat.testBit]
    have htail_disj : ∀ j, (if p x then 1 <<< idx x else 0).testBit j = true →
        (sumNat (fun y => if p y then 1 <<< idx y else 0) xs).testBit j = false := by
      intro j hj
      cases hp : p x
      · simp [hp] at hj
      · simp only [hp, ↓reduceIte, Nat.testBit_shiftLeft, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at hj
        have hjeq : j = idx x := by
          have := (one_testBit (j - idx x)).mp hj.2
          omega
        subst hjeq
        cases ht : (sumNat (fun y => if p y then 1 <<< idx y else 0) xs).testBit (idx x)
        · rfl
        · obtain ⟨y, hy, _, hyidx⟩ := (testBit_sum_pow2 idx p xs hnd'.2 (idx x)).mp ht
          exact False.elim (hnot y hy hyidx)
    simp only [sumNat]
    rw [disjoint_add k _ _ htail_disj, Bool.or_eq_true, testBit_sum_pow2 idx p xs hnd'.2 k]
    constructor
    · intro h
      rcases h with h1 | ⟨y, hy, hpy, hiy⟩
      · cases hp : p x
        · simp [hp] at h1
        · simp only [hp, ↓reduceIte, Nat.testBit_shiftLeft, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h1
          have := (one_testBit (k - idx x)).mp h1.2
          exact ⟨x, by simp, hp, by omega⟩
      · exact ⟨y, by simp [hy], hpy, hiy⟩
    · intro ⟨y, hy, hpy, hiy⟩
      simp at hy
      rcases hy with rfl | hy
      · left; simp [hpy, Nat.testBit_shiftLeft, ← hiy]
      · right; exact ⟨y, hy, hpy, hiy⟩

theorem maskOf_testBit {N d0 : Nat} {G : Fin N → Fin N → Bool} {w u : Fin N}
    (hu : u ∈ listU N d0) :
    (maskOf (d0 := d0) G w).testBit (u.val - 1) = G w u := by
  have hu' := mem_listU.mp hu
  have hnd : ((listU N d0).map (fun x : Fin N => x.val - 1)).Nodup :=
    nodup_map_on (listU_nodup N d0) (fun x hx y hy hxy => by
      have hx' := mem_listU.mp hx; have hy' := mem_listU.mp hy
      exact Fin.ext (by omega))
  have hiff := testBit_sum_pow2 (fun x : Fin N => x.val - 1) (fun x => G w x) (listU N d0) hnd (u.val - 1)
  cases hg : G w u
  · cases ht : (maskOf (d0 := d0) G w).testBit (u.val - 1)
    · rfl
    · obtain ⟨x, hx, hgx, hix⟩ := hiff.mp ht
      have hx' := mem_listU.mp hx
      have hxu : x = u := Fin.ext (by omega)
      subst hxu; rw [hg] at hgx; cases hgx
  · exact hiff.mpr ⟨u, hu, hg, rfl⟩

theorem maskOf_eq_iff {N d0 : Nat} {G : Fin N → Fin N → Bool} {w1 w2 : Fin N} :
    maskOf (d0 := d0) G w1 = maskOf (d0 := d0) G w2 ↔
    ∀ u ∈ listU N d0, G w1 u = G w2 u := by
  have hnd : ((listU N d0).map (fun x : Fin N => x.val - 1)).Nodup :=
    nodup_map_on (listU_nodup N d0) (fun x hx y hy hxy => by
      have hx' := mem_listU.mp hx; have hy' := mem_listU.mp hy
      exact Fin.ext (by omega))
  constructor
  · intro heq u hu
    have h1 := maskOf_testBit (G := G) (w := w1) hu
    have h2 := maskOf_testBit (G := G) (w := w2) hu
    rw [← h1, ← h2, heq]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    have h1 := testBit_sum_pow2 (fun x : Fin N => x.val - 1) (fun x => G w1 x) (listU N d0) hnd k
    have h2 := testBit_sum_pow2 (fun x : Fin N => x.val - 1) (fun x => G w2 x) (listU N d0) hnd k
    cases hb1 : (maskOf (d0 := d0) G w1).testBit k <;> cases hb2 : (maskOf (d0 := d0) G w2).testBit k
    · rfl
    · obtain ⟨x, hx, hx2, hix⟩ := h2.mp hb2
      have : (maskOf (d0 := d0) G w1).testBit k = true := h1.mpr ⟨x, hx, by rw [h x hx]; exact hx2, hix⟩
      rw [hb1] at this; cases this
    · obtain ⟨x, hx, hx1, hix⟩ := h1.mp hb1
      have : (maskOf (d0 := d0) G w2).testBit k = true := h2.mpr ⟨x, hx, by rw [← h x hx]; exact hx1, hix⟩
      rw [hb2] at this; cases this
    · rfl

theorem degU_eq_popcount {N d0 : Nat} (hd : d0 < N) {G : Fin N → Fin N → Bool} {w : Fin N}
    (hw : w ∈ listR N d0) :
    degIn G (listU N d0) w = popcountMask d0 (maskOf (d0 := d0) G w) := by
  by_cases hd0 : d0 = 0
  · subst hd0
    have : listU N 0 = [] := by
      rw [listU, List.filter_eq_nil_iff]; intro u _; simp; omega
    simp [this, degIn, popcountMask]
  · have hw' := mem_listR.mp hw
    unfold degIn popcountMask
    have h1 : ((listU N d0).filter (fun u => u != w && G w u)).length =
              ((listU N d0).filter (fun u => G w u)).length :=
      filter_length_eq_of_iff (fun u hu => by
        have hu' := mem_listU.mp hu
        have hne : u ≠ w := fun h => by have hv := congrArg Fin.val h; omega
        simp [hne])
    rw [h1]
    let f : Fin N → Fin d0 := fun u => if h : 1 ≤ u.val ∧ u.val ≤ d0 then ⟨u.val - 1, by omega⟩ else ⟨0, by omega⟩
    have hle1 : ((listU N d0).filter (fun u => G w u)).length ≤
                ((List.finRange d0).filter (fun i => (maskOf (d0 := d0) G w).testBit i.val)).length := by
      have hnd : (((listU N d0).filter (fun u => G w u)).map f).Nodup :=
        nodup_map_on ((listU_nodup N d0).filter _) (fun x hx y hy hxy => by
          have hx' := mem_listU.mp (List.mem_filter.mp hx).1
          have hy' := mem_listU.mp (List.mem_filter.mp hy).1
          simp [f, hx', hy', Fin.ext_iff] at hxy; exact Fin.ext (by omega))
      rw [← List.length_map f]
      apply nodup_len_le_of_subset hnd
      intro i hi
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
      have ⟨huU, hgu⟩ := List.mem_filter.mp hu
      have hu' := mem_listU.mp huU
      simp only [List.mem_filter, List.mem_finRange, true_and, f, hu', ↓reduceDIte]
      rw [maskOf_testBit huU]; exact hgu
    have hle2 : ((List.finRange d0).filter (fun i => (maskOf (d0 := d0) G w).testBit i.val)).length ≤
                ((listU N d0).filter (fun u => G w u)).length := by
      let g : Fin d0 → Fin N := fun i => ⟨i.val + 1, by omega⟩
      have hnd : (((List.finRange d0).filter (fun i => (maskOf (d0 := d0) G w).testBit i.val)).map g).Nodup :=
        nodup_map_on ((List.nodup_finRange d0).filter _) (fun x _ y _ hxy => by
          have hv := congrArg Fin.val hxy; dsimp [g] at hv; exact Fin.ext (by omega))
      rw [← List.length_map g]
      apply nodup_len_le_of_subset hnd
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      have htb := (List.mem_filter.mp hi).2
      have hgu_m : g i ∈ listU N d0 := mem_listU.mpr ⟨by simp [g], by simp [g]; omega⟩
      simp only [List.mem_filter]
      refine ⟨hgu_m, ?_⟩
      have := maskOf_testBit (G := G) (w := w) hgu_m
      simp only [g, Nat.add_sub_cancel] at this
      rw [← this]; exact htb
    omega

/-- Deduplicate a list of `Nat`s preserving membership. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ dedupNat xs then dedupNat xs else x :: dedupNat xs

theorem mem_dedupNat {x : Nat} : ∀ {xs : List Nat}, x ∈ dedupNat xs ↔ x ∈ xs
  | [] => by simp [dedupNat]
  | y :: ys => by
    simp only [dedupNat]
    split
    · rename_i h
      simp only [mem_dedupNat, List.mem_cons] at h ⊢
      exact ⟨fun hx => Or.inr hx, fun hx => by rcases hx with rfl | hx; exact h; exact hx⟩
    · simp only [List.mem_cons, mem_dedupNat]

theorem dedupNat_nodup : ∀ xs : List Nat, (dedupNat xs).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    simp only [dedupNat]
    split
    · exact dedupNat_nodup ys
    · rename_i h; exact List.nodup_cons.mpr ⟨h, dedupNat_nodup ys⟩

/-! ## 8. Case `d0 ≥ 7` (`N ≤ 22`) -/

theorem upper_d0_ge_7 {N d0 : Nat} (hN : 0 < N) (hNle : N ≤ 22) (hd7 : d0 ≥ 7) (hdlt : d0 < N)
    {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ d0))
    (hmin : ∀ v : Fin N, deg G v ≥ d0)
    (hno6 : ¬ HasC6 G) : False := by
  let U := listU N d0
  let R := listR N d0
  let r := R.length
  have hRlen : r = N - 1 - d0 := listR_length hN hdlt
  have hUlen : U.length = d0 := listU_length hdlt
  -- Lower bound: e(B) ≥ d0 * (d0 - 4)
  have heB_lb : sumNat (fun w => degIn G U w) R ≥ d0 * (d0 - 4) := by
    rw [degIn_symm_sum hsym R U]
    have hsplit_U := (deg_split_U_R hN hsym hirr h0).1
    have hper : ∀ u ∈ U, d0 - 1 ≤ degIn G U u + degIn G R u := fun u hu => by
      have hsp : deg G u = 1 + degIn G U u + degIn G R u := hsplit_U u hu
      have hm := hmin u
      omega
    have h1 := sumNat_le_sumNat hper
    rw [sumNat_add, sumNat_const, hUlen] at h1
    have hEG := erdos_gallai_p5 hsym hirr d0 U (by omega) (listU_nodup N d0) (no_p5_in_U hN hsym h0 hno6)
    rw [hUlen] at hEG
    have hm1 : (d0 - 1) * d0 = d0 * d0 - d0 := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hm2 : d0 * (d0 - 4) = d0 * d0 - d0 * 4 := Nat.mul_sub _ _ _
    have hm3 : 3 * d0 = d0 * 3 := Nat.mul_comm 3 d0
    change d0 * (d0 - 4) ≤ sumNat (degIn G R) U
    change (d0 - 1) * d0 ≤ sumNat (degIn G U) U + sumNat (degIn G R) U at h1
    change sumNat (degIn G U) U ≤ 3 * d0 at hEG
    omega
  -- Upper bound on e(B) from big_partition_lemma + golden_disjoint_r
  let Big := R.filter (fun w => decide (degIn G U w ≥ 2))
  let Small := R.filter (fun w => !decide (degIn G U w ≥ 2))
  let masks := dedupNat (Big.map (maskOf (d0 := d0) G))
  let cntM : Nat → Nat := fun m => (Big.filter (fun w => maskOf (d0 := d0) G w == m)).length
  have hQ_def := r / (d0 - 2)
  -- Helper: each mask m ∈ masks has c(m) ≥ 1, if popcount ≥ 3 then c(m) = 1, if popcount = 2 then c(m) ≤ max 1 (r / (d0 - 2))
  have hm_prop : ∀ m ∈ masks,
      popcountMask d0 m ≥ 2 ∧
      cntM m ≥ 1 ∧
      (popcountMask d0 m ≥ 3 → cntM m = 1) ∧
      (popcountMask d0 m = 2 → cntM m ≤ max 1 (r / (d0 - 2))) := by
    intro m hm
    have hm' := mem_dedupNat.mp hm
    obtain ⟨w0, hw0B, rfl⟩ := List.mem_map.mp hm'
    have ⟨hw0R, hw0big⟩ := List.mem_filter.mp hw0B
    have hpc : popcountMask d0 (maskOf (d0 := d0) G w0) ≥ 2 := by
      rw [← degU_eq_popcount hdlt hw0R]; simpa using hw0big
    have hcnt_pos : cntM (maskOf (d0 := d0) G w0) ≥ 1 := by
      have hw0_in : w0 ∈ Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0) :=
        List.mem_filter.mpr ⟨hw0B, by simp⟩
      exact List.length_pos_of_mem hw0_in
    refine ⟨hpc, hcnt_pos, ?_, ?_⟩
    · intro hge3
      by_contra hne1
      have hge2 : cntM (maskOf (d0 := d0) G w0) ≥ 2 := by omega
      cases hf : Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0) with
      | nil => unfold cntM at hge2; rw [hf] at hge2; simp at hge2
      | cons a rest =>
        cases rest with
        | nil => unfold cntM at hge2; rw [hf] at hge2; simp at hge2
        | cons b rest2 =>
          have hndF : (Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0)).Nodup := ((listR_nodup N d0).filter _).filter _
          rw [hf] at hndF
          have hab : a ≠ b := by intro heq; subst heq; simp [List.nodup_cons] at hndF
          have ha_m : a ∈ Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0) := by rw [hf]; simp
          have hb_m : b ∈ Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0) := by rw [hf]; simp
          have haB := (List.mem_filter.mp ha_m).1; have hbB := (List.mem_filter.mp hb_m).1
          have ha_eq : maskOf (d0 := d0) G a = maskOf (d0 := d0) G w0 := by simpa using (List.mem_filter.mp ha_m).2
          have hb_eq : maskOf (d0 := d0) G b = maskOf (d0 := d0) G w0 := by simpa using (List.mem_filter.mp hb_m).2
          have haR := (List.mem_filter.mp haB).1; have hbR := (List.mem_filter.mp hbB).1
          have hadg : degIn G U a ≥ 2 := by simpa using (List.mem_filter.mp haB).2
          have hbdg : degIn G U b ≥ 2 := by simpa using (List.mem_filter.mp hbB).2
          have hshare_eq := maskOf_eq_iff.mp (ha_eq.trans hb_eq.symm)
          rcases big_partition_lemma hN hsym h0 hno6 haR hbR hab hadg hbdg with hdisj | ⟨_, ha2⟩
          · -- a and b share all ≥ 3 neighbors of w0, contradicting hdisj!
            have hne_n : (nbhdIn G U a).length ≥ 2 := hadg
            cases hna : nbhdIn G U a with
            | nil => rw [hna] at hne_n; simp at hne_n
            | cons u _ =>
              have hu_m : u ∈ nbhdIn G U a := by rw [hna]; simp
              have ⟨huU, _, hau⟩ := mem_nbhdIn.mp hu_m
              exact hdisj u huU ⟨hau, by rw [← hshare_eq u huU]; exact hau⟩
          · rw [degU_eq_popcount hdlt haR, ha_eq] at ha2; omega
    · intro hpc2
      let Sm := Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0)
      by_cases hc1 : Sm.length ≤ 1
      · change Sm.length ≤ _; omega
      · have hpair : ∀ x ∈ Sm, ∀ y ∈ Sm, x ≠ y →
            ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ G x u1 = true ∧ G y u2 = true := by
          intro x hx y hy _
          have hxB := (List.mem_filter.mp hx).1; have hyB := (List.mem_filter.mp hy).1
          have hxR := (List.mem_filter.mp hxB).1; have hyR := (List.mem_filter.mp hyB).1
          have hxg : degIn G U x ≥ 2 := by simpa using (List.mem_filter.mp hxB).2
          have hyg : degIn G U y ≥ 2 := by simpa using (List.mem_filter.mp hyB).2
          have hx_eq : maskOf (d0 := d0) G x = maskOf (d0 := d0) G w0 := by simpa using (List.mem_filter.mp hx).2
          have hy_eq : maskOf (d0 := d0) G y = maskOf (d0 := d0) G w0 := by simpa using (List.mem_filter.mp hy).2
          have hxy_same := maskOf_eq_iff.mp (hx_eq.trans hy_eq.symm)
          cases hnx : nbhdIn G U x with
          | nil =>
            have : (nbhdIn G U x).length = 0 := by rw [hnx]; rfl
            have : (nbhdIn G U x).length ≥ 2 := hxg
            omega
          | cons u1 rest =>
            cases rest with
            | nil =>
              have : (nbhdIn G U x).length = 1 := by rw [hnx]; rfl
              have : (nbhdIn G U x).length ≥ 2 := hxg
              omega
            | cons u2 _ =>
              have hndN : (nbhdIn G U x).Nodup := (listU_nodup N d0).filter _
              rw [hnx] at hndN
              have hu12 : u1 ≠ u2 := by intro heq; subst heq; simp [List.nodup_cons] at hndN
              have ⟨hu1U, _, hxu1⟩ := mem_nbhdIn.mp (show u1 ∈ nbhdIn G U x by rw [hnx]; simp)
              have ⟨hu2U, _, hxu2⟩ := mem_nbhdIn.mp (show u2 ∈ nbhdIn G U x by rw [hnx]; simp)
              exact ⟨u1, hu1U, u2, hu2U, hu12, hxu1, by rw [← hxy_same u2 hu2U]; exact hxu2⟩
        have hgold := golden_disjoint_r hN hsym hirr h0 hmin hno6 Sm
          (((listR_nodup N d0).filter _).filter _)
          (fun x hx => (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
          hpair
        have hsum_Sm : sumNat (fun x => d0 - degIn G U x) Sm = (d0 - 2) * Sm.length := by
          rw [sumNat_congr (fun x hx => by
            have hxR := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
            have hx_eq : maskOf (d0 := d0) G x = maskOf (d0 := d0) G w0 := by simpa using (List.mem_filter.mp hx).2
            rw [degU_eq_popcount hdlt hxR, hx_eq, hpc2])]
          exact sumNat_const _ _
        rw [hsum_Sm] at hgold
        have hle_div : Sm.length ≤ r / (d0 - 2) := by
          have hmul : (d0 - 2) * Sm.length ≤ R.length := by
            have := Nat.le_of_add_right_le hgold; exact this
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
        change Sm.length ≤ _
        omega
  -- Distinct masks in `masks` are pairwise bit-disjoint, so ∑ popcount(m) ≤ d0!
  have hmasks_disj : ∀ m1 ∈ masks, ∀ m2 ∈ masks, m1 ≠ m2 → ∀ i : Fin d0,
      ¬ (m1.testBit i.val = true ∧ m2.testBit i.val = true) := by
    intro m1 hm1 m2 hm2 hne i ⟨hb1, hb2⟩
    obtain ⟨w1, hw1B, rfl⟩ := List.mem_map.mp (mem_dedupNat.mp hm1)
    obtain ⟨w2, hw2B, rfl⟩ := List.mem_map.mp (mem_dedupNat.mp hm2)
    have hw12 : w1 ≠ w2 := fun heq => hne (by rw [heq])
    have hw1R := (List.mem_filter.mp hw1B).1; have hw2R := (List.mem_filter.mp hw2B).1
    have h1g : degIn G U w1 ≥ 2 := by simpa using (List.mem_filter.mp hw1B).2
    have h2g : degIn G U w2 ≥ 2 := by simpa using (List.mem_filter.mp hw2B).2
    rcases big_partition_lemma hN hsym h0 hno6 hw1R hw2R hw12 h1g h2g with hdisj | ⟨hsame, _⟩
    · let u : Fin N := ⟨i.val + 1, by omega⟩
      have huU : u ∈ U := mem_listU.mpr ⟨by simp [u], by simp [u]; omega⟩
      have h1u : G w1 u = true := by
        have := maskOf_testBit (G := G) (w := w1) huU
        simp only [u, Nat.add_sub_cancel] at this; rw [← this]; exact hb1
      have h2u : G w2 u = true := by
        have := maskOf_testBit (G := G) (w := w2) huU
        simp only [u, Nat.add_sub_cancel] at this; rw [← this]; exact hb2
      exact hdisj u huU ⟨h1u, h2u⟩
    · exact hne (maskOf_eq_iff.mpr hsame)
  have hsum_pop_le : sumNat (popcountMask d0) masks ≤ d0 := by
    have h := sum_pair_disjoint_le
      (fun (m : Nat) => (List.finRange d0).filter (fun i => m.testBit i.val))
      (List.finRange d0) (List.nodup_finRange d0) (dedupNat_nodup _)
      (fun _ _ => (List.nodup_finRange d0).filter _)
      (fun _ _ _ _ => by simp)
      (fun m1 hm1 m2 hm2 hne i hi1 hi2 =>
        hmasks_disj m1 hm1 m2 hm2 hne i ⟨(List.mem_filter.mp hi1).2, (List.mem_filter.mp hi2).2⟩)
    rw [List.length_finRange] at h
    exact h
  -- Rewrite ∑_{w ∈ R} degU w ≤ r + ∑_{m ∈ masks} cntM m * (popcount m - 1)
  have hsum_excess : sumNat (fun w => degIn G U w) R ≤
      r + sumNat (fun m => cntM m * (popcountMask d0 m - 1)) masks := by
    have hsp : sumNat (fun w => degIn G U w) R =
        sumNat (fun w => degIn G U w) Big + sumNat (fun w => degIn G U w) Small := by
      have : ∀ M : List (Fin N),
          sumNat (fun w => degIn G U w) M =
          sumNat (fun w => degIn G U w) (M.filter (fun w => decide (degIn G U w ≥ 2))) +
          sumNat (fun w => degIn G U w) (M.filter (fun w => !decide (degIn G U w ≥ 2))) := by
        intro M; induction M with
        | nil => rfl
        | cons x xs ih =>
          simp only [sumNat, List.filter_cons]
          cases decide (degIn G U x ≥ 2) <;> simp [sumNat, ih] <;> omega
      exact this R
    have hsmall_le : sumNat (fun w => degIn G U w) Small ≤ Small.length := by
      calc sumNat (fun w => degIn G U w) Small
          ≤ sumNat (fun _ => 1) Small := sumNat_le_sumNat (fun w hw => by
            have := (List.mem_filter.mp hw).2; simp at this; omega)
        _ = Small.length := by rw [sumNat_const]; omega
    have hbig_eq : sumNat (fun w => degIn G U w) Big =
        Big.length + sumNat (fun w => degIn G U w - 1) Big := by
      have : ∀ w ∈ Big, degIn G U w = 1 + (degIn G U w - 1) := fun w hw => by
        have := (List.mem_filter.mp hw).2; simp at this; omega
      rw [sumNat_congr this, sumNat_add, sumNat_const]; omega
    have hex_eq : sumNat (fun w => degIn G U w - 1) Big =
        sumNat (fun m => cntM m * (popcountMask d0 m - 1)) masks := by
      have h1 : sumNat (fun w => degIn G U w - 1) Big =
                sumNat (fun w => sumNat (fun m => if maskOf (d0 := d0) G w == m then popcountMask d0 m - 1 else 0) masks) Big := by
        apply sumNat_congr; intro w hw
        have hwR := (List.mem_filter.mp hw).1
        rw [degU_eq_popcount hdlt hwR]
        have hmem : maskOf (d0 := d0) G w ∈ masks := mem_dedupNat.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
        have hpick : ∀ (ms : List Nat), ms.Nodup →
            (maskOf (d0 := d0) G w ∈ ms → sumNat (fun m => if maskOf (d0 := d0) G w == m then popcountMask d0 m - 1 else 0) ms = popcountMask d0 (maskOf (d0 := d0) G w) - 1) ∧
            (maskOf (d0 := d0) G w ∉ ms → sumNat (fun m => if maskOf (d0 := d0) G w == m then popcountMask d0 m - 1 else 0) ms = 0) := by
          intro ms; induction ms with
          | nil => intro _; exact ⟨(fun h => by cases h), fun _ => rfl⟩
          | cons m ms ih =>
            intro hndM; have ⟨hm, hms⟩ := List.nodup_cons.mp hndM
            obtain ⟨ih1, ih2⟩ := ih hms
            constructor
            · intro h; simp at h
              rcases h with h | h
              · subst h; simp only [sumNat, beq_self_eq_true, ↓reduceIte]; rw [ih2 hm]; omega
              · have hne : maskOf (d0 := d0) G w ≠ m := fun heq => hm (heq ▸ h)
                simp only [sumNat, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; rw [ih1 h]; omega
            · intro h; simp at h
              simp only [sumNat, beq_false_of_ne h.1, Bool.false_eq_true, ↓reduceIte]; rw [ih2 h.2]
        exact ((hpick masks (dedupNat_nodup _)).1 hmem).symm
      rw [h1, sumNat_swap]
      apply sumNat_congr; intro m _
      have : ∀ (L : List (Fin N)),
          sumNat (fun w => if maskOf (d0 := d0) G w == m then popcountMask d0 m - 1 else 0) L =
          (L.filter (fun w => maskOf (d0 := d0) G w == m)).length * (popcountMask d0 m - 1) := by
        intro L; induction L with
        | nil => simp [sumNat]
        | cons w ws ih =>
          simp only [sumNat, List.filter_cons, ih]
          cases maskOf (d0 := d0) G w == m <;> simp [Nat.add_mul] <;> omega
      exact this Big
    have hlen_BS : Big.length + Small.length = r := filter_length_add_not _ R
    omega
  -- Bound excess ≤ max (d0 - 1) ((d0 / 2) * (r / (d0 - 2)))
  have hex_ub : sumNat (fun m => cntM m * (popcountMask d0 m - 1)) masks ≤
      max (d0 - 1) ((d0 / 2) * (r / (d0 - 2))) := by
    let Q := r / (d0 - 2)
    by_cases hQ1 : Q ≤ 1
    · have hper : ∀ m ∈ masks, cntM m * (popcountMask d0 m - 1) ≤ popcountMask d0 m - 1 := fun m hm => by
        obtain ⟨hpc, _, hge3, heq2⟩ := hm_prop m hm
        have hc1 : cntM m ≤ 1 := by
          by_cases h2 : popcountMask d0 m = 2
          · have := heq2 h2; omega
          · have := hge3 (by omega); omega
        simpa using Nat.mul_le_mul_right (popcountMask d0 m - 1) hc1
      have h1 := sumNat_le_sumNat hper
      cases hm : masks with
      | nil => simp [hm, sumNat]
      | cons m0 ms =>
        have hpos : ∀ xs : List Nat, xs ≠ [] → (∀ m ∈ xs, popcountMask d0 m ≥ 2) →
            sumNat (fun m => popcountMask d0 m - 1) xs + 1 ≤ sumNat (popcountMask d0) xs := by
          intro xs; induction xs with
          | nil => intro h; exact absurd rfl h
          | cons x xs ih =>
            intro _ hall
            simp only [sumNat]
            have hx := hall x (by simp)
            cases xs with
            | nil => simp [sumNat]; omega
            | cons y ys =>
              have ihy := ih (by simp) (fun m hm' => hall m (by simp [hm']))
              omega
        have h2 := hpos masks (by simp [hm]) (fun m hm' => (hm_prop m hm').1)
        have hle_max : d0 - 1 ≤ max (d0 - 1) ((d0 / 2) * (r / (d0 - 2))) := Nat.le_max_left _ _
        have hsum_le : sumNat (fun m => cntM m * (popcountMask d0 m - 1)) masks ≤ d0 - 1 := by omega
        rw [← hm]
        exact Nat.le_trans hsum_le hle_max
    · have hQ2 : Q ≥ 2 := by omega
      have hper : ∀ m ∈ masks, cntM m * (popcountMask d0 m - 1) ≤ (popcountMask d0 m / 2) * Q := fun m hm => by
        obtain ⟨hpc, _, hge3, heq2⟩ := hm_prop m hm
        by_cases h2 : popcountMask d0 m = 2
        · have hc : cntM m ≤ Q := by have := heq2 h2; omega
          rw [h2]; simp; exact hc
        · have hc : cntM m = 1 := hge3 (by omega)
          rw [hc, Nat.one_mul]
          calc popcountMask d0 m - 1
              ≤ 2 * (popcountMask d0 m / 2) := by omega
            _ ≤ Q * (popcountMask d0 m / 2) := Nat.mul_le_mul_right _ hQ2
            _ = (popcountMask d0 m / 2) * Q := Nat.mul_comm _ _
      have h1 := sumNat_le_sumNat hper
      have hfactor : sumNat (fun m => (popcountMask d0 m / 2) * Q) masks =
                     sumNat (fun m => popcountMask d0 m / 2) masks * Q := by
        induction masks with
        | nil => simp [sumNat]
        | cons x xs ih => simp [sumNat, ih, Nat.add_mul]
      have hdiv2 : ∀ xs : List Nat, sumNat (fun m => popcountMask d0 m / 2) xs ≤ sumNat (popcountMask d0) xs / 2 := by
        intro xs; induction xs with
        | nil => simp [sumNat]
        | cons x xs ih => simp [sumNat]; omega
      have h2 := hdiv2 masks
      have h3 : sumNat (fun m => popcountMask d0 m / 2) masks ≤ d0 / 2 := by omega
      have h4 : sumNat (fun m => popcountMask d0 m / 2) masks * Q ≤ (d0 / 2) * Q :=
        Nat.mul_le_mul_right Q h3
      have hle_max : (d0 / 2) * Q ≤ max (d0 - 1) ((d0 / 2) * Q) := Nat.le_max_right _ _
      change sumNat (fun m => cntM m * (popcountMask d0 m - 1)) masks ≤ max (d0 - 1) ((d0 / 2) * Q)
      omega
  have hcomb : d0 * (d0 - 4) ≤ r + max (d0 - 1) ((d0 / 2) * (r / (d0 - 2))) := by omega
  -- Pure arithmetic contradiction for all 7 ≤ d0 < N ≤ 22!
  by_cases hd9 : d0 ≥ 9
  · have hQ1 : r / (d0 - 2) ≤ 1 := by
      apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hmul : d0 * (d0 - 4) ≥ 45 := by
      calc d0 * (d0 - 4) ≥ 9 * 5 := Nat.mul_le_mul hd9 (by omega)
        _ = 45 := rfl
    have hmx : max (d0 - 1) ((d0 / 2) * (r / (d0 - 2))) ≤ d0 - 1 := by
      have hpart : (d0 / 2) * (r / (d0 - 2)) ≤ d0 - 1 := by
        calc (d0 / 2) * (r / (d0 - 2)) ≤ (d0 / 2) * 1 := Nat.mul_le_mul_left _ hQ1
          _ = d0 / 2 := Nat.mul_one _
          _ ≤ d0 - 1 := by omega
      exact Nat.max_le.mpr ⟨Nat.le_refl _, hpart⟩
    omega
  · have hd78 : d0 = 7 ∨ d0 = 8 := by omega
    rcases hd78 with rfl | rfl <;> omega

/-! ## 9. Shared `golden_summary` for `d0 = 5` and `d0 = 6` -/

theorem sumNat_filter_add_not {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ xs : List α, sumNat f xs = sumNat f (xs.filter p) + sumNat f (xs.filter (fun x => !p x))
  | [] => by simp [sumNat]
  | x :: xs => by
    simp only [sumNat, List.filter_cons]
    cases p x <;> simp [sumNat, sumNat_filter_add_not f p xs] <;> omega

theorem nodup_filter_singleton_sum {α : Type} [DecidableEq α] (f : α → Nat) {x : α} :
    ∀ {xs : List α}, xs.Nodup →
      (x ∈ xs → sumNat (fun y => if y == x then f y else 0) xs = f x) ∧
      (x ∉ xs → sumNat (fun y => if y == x then f y else 0) xs = 0)
  | [], _ => ⟨(fun h => by cases h), fun _ => rfl⟩
  | y :: ys, hnd => by
    have ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2⟩ := nodup_filter_singleton_sum f hys
    constructor
    · intro hx; simp at hx
      rcases hx with rfl | hx
      · simp only [sumNat, beq_self_eq_true, ↓reduceIte]; rw [ih2 hy]; omega
      · have hyx : y ≠ x := fun h => hy (h ▸ hx)
        simp only [sumNat, beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte]; rw [ih1 hx]; omega
    · intro hnot; simp at hnot
      simp only [sumNat, beq_false_of_ne (Ne.symm hnot.1), Bool.false_eq_true, ↓reduceIte]; rw [ih2 hnot.2]

/-- Summary of the `Big` mask partition and forced singletons from `golden_disjoint_r` + `big_partition_lemma`. -/
theorem golden_summary {N d0 : Nat} (hN : 0 < N) (hdlt : d0 < N)
    {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ d0))
    (hmin : ∀ v : Fin N, deg G v ≥ d0)
    (hno6 : ¬ HasC6 G) :
    ∃ (masks : List Nat) (cntM : Nat → Nat) (singU : List (Fin N)),
      masks.Nodup ∧
      singU.Nodup ∧
      (∀ u ∈ singU, u ∈ listU N d0) ∧
      (∀ m ∈ masks, popcountMask d0 m ≥ 2 ∧ cntM m ≥ 1 ∧ (popcountMask d0 m ≥ 3 → cntM m = 1)) ∧
      (∀ m1 ∈ masks, ∀ m2 ∈ masks, m1 ≠ m2 → ∀ i : Fin d0,
        ¬ (m1.testBit i.val = true ∧ m2.testBit i.val = true)) ∧
      (let pM := masks.filter (fun m => popcountMask d0 m == 2)
       let qM := masks.filter (fun m => popcountMask d0 m ≥ 3)
       let p := pM.length
       let C := sumNat cntM pM
       let q := qM.length
       let A := sumNat (popcountMask d0) qM
       let got : Fin N → Nat := fun u =>
         sumNat (fun m => if m.testBit (u.val - 1) then cntM m else 0) masks
       C ≥ p ∧ A ≥ 3 * q ∧ 2 * p + A ≤ d0 ∧
       (∀ u ∈ listU N d0, got u < d0 - 1 - degIn G (listU N d0) u ↔ u ∈ singU) ∧
       (∀ u ∈ listU N d0,
         (¬ ∃ m ∈ masks, m.testBit (u.val - 1) = true) → got u = 0) ∧
       (∀ u ∈ listU N d0,
         (∃ m ∈ qM, m.testBit (u.val - 1) = true) → got u = 1) ∧
       (∀ u ∈ listU N d0, ∀ m ∈ pM, m.testBit (u.val - 1) = true → got u = cntM m) ∧
       (d0 - 1) * singU.length + (d0 - 2) * C + (d0 * q - A) + ((C + q + singU.length) % 2) ≤
         N - 1 - d0) := by
  let U := listU N d0
  let R := listR N d0
  let r := R.length
  have hRlen : r = N - 1 - d0 := listR_length hN hdlt
  let Big := R.filter (fun w => decide (degIn G U w ≥ 2))
  let masks := dedupNat (Big.map (maskOf (d0 := d0) G))
  let cntM : Nat → Nat := fun m => (Big.filter (fun w => maskOf (d0 := d0) G w == m)).length
  have hmasks_nd : masks.Nodup := dedupNat_nodup _
  have hBig_nd : Big.Nodup := (listR_nodup N d0).filter _
  have hm_prop : ∀ m ∈ masks, popcountMask d0 m ≥ 2 ∧ cntM m ≥ 1 ∧ (popcountMask d0 m ≥ 3 → cntM m = 1) := by
    intro m hm
    obtain ⟨w0, hw0B, rfl⟩ := List.mem_map.mp (mem_dedupNat.mp hm)
    have ⟨hw0R, hw0big⟩ := List.mem_filter.mp hw0B
    have hpc : popcountMask d0 (maskOf (d0 := d0) G w0) ≥ 2 := by
      rw [← degU_eq_popcount hdlt hw0R]; simpa using hw0big
    have hcnt_pos : cntM (maskOf (d0 := d0) G w0) ≥ 1 := by
      have hw0_in : w0 ∈ Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0) :=
        List.mem_filter.mpr ⟨hw0B, by simp⟩
      exact List.length_pos_of_mem hw0_in
    refine ⟨hpc, hcnt_pos, ?_⟩
    intro hge3
    by_contra hne1
    have hge2 : cntM (maskOf (d0 := d0) G w0) ≥ 2 := by omega
    cases hf : Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0) with
    | nil => unfold cntM at hge2; rw [hf] at hge2; simp at hge2
    | cons a rest =>
      cases rest with
      | nil => unfold cntM at hge2; rw [hf] at hge2; simp at hge2
      | cons b rest2 =>
        have hndF : (Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0)).Nodup := hBig_nd.filter _
        rw [hf] at hndF
        have hab : a ≠ b := by intro heq; subst heq; simp [List.nodup_cons] at hndF
        have ha_m : a ∈ Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0) := by rw [hf]; simp
        have hb_m : b ∈ Big.filter (fun w => maskOf (d0 := d0) G w == maskOf (d0 := d0) G w0) := by rw [hf]; simp
        have haB := (List.mem_filter.mp ha_m).1; have hbB := (List.mem_filter.mp hb_m).1
        have ha_eq : maskOf (d0 := d0) G a = maskOf (d0 := d0) G w0 := by simpa using (List.mem_filter.mp ha_m).2
        have hb_eq : maskOf (d0 := d0) G b = maskOf (d0 := d0) G w0 := by simpa using (List.mem_filter.mp hb_m).2
        have haR := (List.mem_filter.mp haB).1; have hbR := (List.mem_filter.mp hbB).1
        have hadg : degIn G U a ≥ 2 := by simpa using (List.mem_filter.mp haB).2
        have hbdg : degIn G U b ≥ 2 := by simpa using (List.mem_filter.mp hbB).2
        have hshare_eq := maskOf_eq_iff.mp (ha_eq.trans hb_eq.symm)
        rcases big_partition_lemma hN hsym h0 hno6 haR hbR hab hadg hbdg with hdisj | ⟨_, ha2⟩
        · cases hna : nbhdIn G U a with
          | nil =>
            have : (nbhdIn G U a).length = 0 := by rw [hna]; rfl
            have : (nbhdIn G U a).length ≥ 2 := hadg
            omega
          | cons u _ =>
            have ⟨huU, _, hau⟩ := mem_nbhdIn.mp (show u ∈ nbhdIn G U a by rw [hna]; simp)
            exact hdisj u huU ⟨hau, by rw [← hshare_eq u huU]; exact hau⟩
        · rw [degU_eq_popcount hdlt haR, ha_eq] at ha2; omega
  have hmasks_disj : ∀ m1 ∈ masks, ∀ m2 ∈ masks, m1 ≠ m2 → ∀ i : Fin d0,
      ¬ (m1.testBit i.val = true ∧ m2.testBit i.val = true) := by
    intro m1 hm1 m2 hm2 hne i ⟨hb1, hb2⟩
    obtain ⟨w1, hw1B, rfl⟩ := List.mem_map.mp (mem_dedupNat.mp hm1)
    obtain ⟨w2, hw2B, rfl⟩ := List.mem_map.mp (mem_dedupNat.mp hm2)
    have hw12 : w1 ≠ w2 := fun heq => hne (by rw [heq])
    have hw1R := (List.mem_filter.mp hw1B).1; have hw2R := (List.mem_filter.mp hw2B).1
    have h1g : degIn G U w1 ≥ 2 := by simpa using (List.mem_filter.mp hw1B).2
    have h2g : degIn G U w2 ≥ 2 := by simpa using (List.mem_filter.mp hw2B).2
    rcases big_partition_lemma hN hsym h0 hno6 hw1R hw2R hw12 h1g h2g with hdisj | ⟨hsame, _⟩
    · let u : Fin N := ⟨i.val + 1, by omega⟩
      have huU : u ∈ U := mem_listU.mpr ⟨by simp [u], by simp [u]; omega⟩
      have h1u : G w1 u = true := by
        have := maskOf_testBit (G := G) (w := w1) huU
        simp only [u, Nat.add_sub_cancel] at this; rw [← this]; exact hb1
      have h2u : G w2 u = true := by
        have := maskOf_testBit (G := G) (w := w2) huU
        simp only [u, Nat.add_sub_cancel] at this; rw [← this]; exact hb2
      exact hdisj u huU ⟨h1u, h2u⟩
    · exact hne (maskOf_eq_iff.mpr hsame)
  let pM := masks.filter (fun m => popcountMask d0 m == 2)
  let qM := masks.filter (fun m => decide (popcountMask d0 m ≥ 3))
  let p := pM.length
  let C := sumNat cntM pM
  let q := qM.length
  let A := sumNat (popcountMask d0) qM
  let got : Fin N → Nat := fun u => sumNat (fun m => if m.testBit (u.val - 1) then cntM m else 0) masks
  let singU := U.filter (fun u => decide (got u < d0 - 1 - degIn G U u))
  -- Split `masks` into `pM` and `qM`
  have hqM_eq : qM = masks.filter (fun m => !(popcountMask d0 m == 2)) := by
    apply List.filter_congr
    intro m hm
    have hge2 := (hm_prop m hm).1
    by_cases h2 : popcountMask d0 m = 2
    · simp [h2]
    · have hge3 : popcountMask d0 m ≥ 3 := by omega
      simp [h2, hge3]
  have hC_ge_p : C ≥ p := by
    calc C = sumNat cntM pM := rfl
      _ ≥ sumNat (fun _ => 1) pM := sumNat_le_sumNat (fun m hm => (hm_prop m (List.mem_filter.mp hm).1).2.1)
      _ = p := by rw [sumNat_const]; omega
  have hA_ge_3q : A ≥ 3 * q := by
    calc A = sumNat (popcountMask d0) qM := rfl
      _ ≥ sumNat (fun _ => 3) qM := sumNat_le_sumNat (fun m hm => by
        simpa using (List.mem_filter.mp hm).2)
      _ = 3 * q := sumNat_const 3 qM
  have hsum_pop_le : sumNat (popcountMask d0) masks ≤ d0 := by
    have h := sum_pair_disjoint_le
      (fun (m : Nat) => (List.finRange d0).filter (fun i => m.testBit i.val))
      (List.finRange d0) (List.nodup_finRange d0) hmasks_nd
      (fun _ _ => (List.nodup_finRange d0).filter _)
      (fun _ _ _ _ => by simp)
      (fun m1 hm1 m2 hm2 hne i hi1 hi2 =>
        hmasks_disj m1 hm1 m2 hm2 hne i ⟨(List.mem_filter.mp hi1).2, (List.mem_filter.mp hi2).2⟩)
    rw [List.length_finRange] at h
    exact h
  have h2pA_le : 2 * p + A ≤ d0 := by
    have hsp := sumNat_filter_add_not (popcountMask d0) (fun m => popcountMask d0 m == 2) masks
    have hp_sum : sumNat (popcountMask d0) pM = 2 * p := by
      rw [sumNat_congr (fun m hm => by simpa using (List.mem_filter.mp hm).2)]
      exact sumNat_const 2 pM
    rw [← hqM_eq, hp_sum] at hsp
    omega
  -- `got u` equals number of neighbors of `u` in `Big`!
  have hgot_eq_degBig : ∀ u ∈ U, got u = degIn G Big u := by
    intro u hu
    have h1 : degIn G Big u = sumNat (fun w => if G w u then 1 else 0) Big := by
      rw [degIn_eq_sum]
      apply sumNat_congr; intro w hw
      have hwR := (List.mem_filter.mp hw).1
      have hw' := mem_listR.mp hwR; have hu' := mem_listU.mp hu
      have hne : w ≠ u := fun h => by have := congrArg Fin.val h; omega
      simp [hne, hsym u w]
    have h2 : sumNat (fun w => if G w u then 1 else 0) Big =
              sumNat (fun w => sumNat (fun m => if maskOf (d0 := d0) G w == m && m.testBit (u.val - 1) then 1 else 0) masks) Big := by
      apply sumNat_congr; intro w hw
      have hmem : maskOf (d0 := d0) G w ∈ masks := mem_dedupNat.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have hpick := (nodup_filter_singleton_sum (fun m => if m.testBit (u.val - 1) then 1 else 0) hmasks_nd).1 hmem
      have hconv : sumNat (fun m => if maskOf (d0 := d0) G w == m && m.testBit (u.val - 1) then 1 else 0) masks =
                   sumNat (fun m => if m == maskOf (d0 := d0) G w then (if m.testBit (u.val - 1) then 1 else 0) else 0) masks := by
        apply sumNat_congr; intro m _
        rw [beq_comm_eq (maskOf (d0 := d0) G w) m]
        cases m == maskOf (d0 := d0) G w <;> cases m.testBit (u.val - 1) <;> rfl
      rw [hconv, hpick, maskOf_testBit hu]
    rw [h1, h2, sumNat_swap]
    apply sumNat_congr; intro m _
    cases hm : m.testBit (u.val - 1)
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [sumNat_const]; simp
    · simp only [Bool.and_true, ↓reduceIte]
      have : ∀ L : List (Fin N),
          sumNat (fun w => if maskOf (d0 := d0) G w == m then 1 else 0) L =
          (L.filter (fun w => maskOf (d0 := d0) G w == m)).length :=
        fun L => sumNat_indicator_eq_filter_length (fun w => maskOf (d0 := d0) G w == m) L
      exact (this Big).symm
  -- For each `u ∈ singU`, pick a singleton neighbor `w_u ∈ R` with `degU w_u = 1` and `G w_u u = true`!
  have hex_sing : ∀ u ∈ singU, ∃ w ∈ R, degIn G U w = 1 ∧ G w u = true := by
    intro u hu
    have ⟨huU, hlt_s⟩ := List.mem_filter.mp hu
    have hlt' : got u < d0 - 1 - degIn G U u := by simpa using hlt_s
    rw [hgot_eq_degBig u huU] at hlt'
    have hsplit := (deg_split_U_R hN hsym hirr h0).1 u huU
    have hdu := hmin u
    have hpart : degIn G R u = degIn G Big u + degIn G (R.filter (fun w => !decide (degIn G U w ≥ 2))) u :=
      degIn_filter_split G R (fun w => decide (degIn G U w ≥ 2)) u
    have hpos : degIn G (R.filter (fun w => !decide (degIn G U w ≥ 2))) u > 0 := by
      change deg G u = 1 + degIn G U u + degIn G R u at hsplit
      omega
    cases hf : nbhdIn G (R.filter (fun w => !decide (degIn G U w ≥ 2))) u with
    | nil =>
      have : (nbhdIn G (R.filter (fun w => !decide (degIn G U w ≥ 2))) u).length = 0 := by rw [hf]; rfl
      change (nbhdIn G (R.filter (fun w => !decide (degIn G U w ≥ 2))) u).length > 0 at hpos
      omega
    | cons w _ =>
      have hw_mem : w ∈ nbhdIn G (R.filter (fun w => !decide (degIn G U w ≥ 2))) u := by rw [hf]; simp
      have ⟨hwS, _, huw⟩ := mem_nbhdIn.mp hw_mem
      have ⟨hwR, hnotbig⟩ := List.mem_filter.mp hwS
      have hle1 : degIn G U w ≤ 1 := by simp at hnotbig; omega
      have hge1 : degIn G U w ≥ 1 := by
        have hu' := mem_listU.mp huU; have hw' := mem_listR.mp hwR
        have hne : u ≠ w := fun h => by have := congrArg Fin.val h; omega
        exact List.length_pos_of_mem (mem_nbhdIn.mpr ⟨huU, hne, by rw [hsym]; exact huw⟩)
      exact ⟨w, hwR, by omega, by rw [hsym]; exact huw⟩
  -- Build a Nodup list `singW` with one singleton vertex per `u ∈ singU`
  have hex_singW : ∀ (L : List (Fin N)), L.Nodup → (∀ u ∈ L, u ∈ singU) →
      ∃ W : List (Fin N), W.Nodup ∧ W.length = L.length ∧
        (∀ w ∈ W, w ∈ R ∧ degIn G U w = 1 ∧ ∃ u ∈ L, G w u = true) ∧
        (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ G w1 u1 = true ∧ G w2 u2 = true) := by
    intro L; induction L with
    | nil => intro _ _; exact ⟨[], List.nodup_nil, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | cons u us ih =>
      intro hndL hsubL
      have ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hndL
      obtain ⟨W, hWnd, hWlen, hWprop, hWpair⟩ := ih hus_nd (fun x hx => hsubL x (by simp [hx]))
      obtain ⟨wu, hwuR, hwu1, hwuu⟩ := hex_sing u (hsubL u (by simp))
      have huU : u ∈ U := (List.mem_filter.mp (hsubL u (by simp))).1
      -- Helper: any singleton w with G w a = true and G w b = true must have a = b!
      have sing_uniq : ∀ w ∈ R, degIn G U w = 1 → ∀ a ∈ U, ∀ b ∈ U, G w a = true → G w b = true → a = b := by
        intro w hwR hw1 a ha b hb hwa hwb
        by_contra hab
        have hw' := mem_listR.mp hwR; have ha' := mem_listU.mp ha; have hb' := mem_listU.mp hb
        have h1 : a ∈ nbhdIn G U w := mem_nbhdIn.mpr ⟨ha, fun h => by have := congrArg Fin.val h; omega, hwa⟩
        have h2 : b ∈ nbhdIn G U w := mem_nbhdIn.mpr ⟨hb, fun h => by have := congrArg Fin.val h; omega, hwb⟩
        have := nodup_len_le_of_subset (xs := [a, b]) (ys := nbhdIn G U w) (by simp [hab])
          (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
        have hlen1 : (nbhdIn G U w).length = 1 := hw1
        simp at this; omega
      have hwu_not : wu ∉ W := by
        intro hmem
        obtain ⟨_, _, v, hvus, hwuv⟩ := hWprop wu hmem
        have hvU : v ∈ U := (List.mem_filter.mp (hsubL v (by simp [hvus]))).1
        have heq := sing_uniq wu hwuR hwu1 u huU v hvU hwuu hwuv
        exact hu_not (heq ▸ hvus)
      refine ⟨wu :: W, List.nodup_cons.mpr ⟨hwu_not, hWnd⟩, by simp [hWlen], ?_, ?_⟩
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · exact ⟨hwuR, hwu1, u, by simp, hwuu⟩
        · obtain ⟨h1, h2, v, hv, h3⟩ := hWprop w hw
          exact ⟨h1, h2, v, by simp [hv], h3⟩
      · intro w1 hw1 w2 hw2 hne
        simp at hw1 hw2
        rcases hw1 with rfl | hw1 <;> rcases hw2 with rfl | hw2
        · exact absurd rfl hne
        · obtain ⟨_, _, v, hvus, hw2v⟩ := hWprop w2 hw2
          have hvU : v ∈ U := (List.mem_filter.mp (hsubL v (by simp [hvus]))).1
          exact ⟨u, huU, v, hvU, fun h => hu_not (h ▸ hvus), hwuu, hw2v⟩
        · obtain ⟨_, _, v, hvus, hw1v⟩ := hWprop w1 hw1
          have hvU : v ∈ U := (List.mem_filter.mp (hsubL v (by simp [hvus]))).1
          exact ⟨v, hvU, u, huU, fun h => hu_not (h.symm ▸ hvus), hw1v, hwuu⟩
        · exact hWpair w1 hw1 w2 hw2 hne
  obtain ⟨singW, hSW_nd, hSW_len, hSW_prop, hSW_pair⟩ := hex_singW singU ((listU_nodup N d0).filter _) (fun _ h => h)
  -- Form S = Big ++ singW and apply golden_disjoint_r!
  let S := Big ++ singW
  have hS_nd : S.Nodup := by
    rw [List.nodup_append]
    refine ⟨hBig_nd, hSW_nd, ?_⟩
    intro x hx y hy
    intro heq; rw [heq] at hx
    have hge2 : degIn G U y ≥ 2 := by simpa using (List.mem_filter.mp hx).2
    have heq1 := (hSW_prop y hy).2.1
    omega
  have hS_sub : ∀ w ∈ S, w ∈ R := fun w hw => by
    simp [S] at hw; rcases hw with hw | hw
    · exact (List.mem_filter.mp hw).1
    · exact (hSW_prop w hw).1
  have hbig_pair : ∀ x ∈ Big, ∀ y ∈ S, x ≠ y →
      ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ G x u1 = true ∧ G y u2 = true := by
    intro x hx y _ _
    have hxR := (List.mem_filter.mp hx).1
    have hxg : degIn G U x ≥ 2 := by simpa using (List.mem_filter.mp hx).2
    have hyg : degIn G U y ≥ 1 := by
      simp [S] at *
      rcases ‹y ∈ Big ∨ y ∈ singW› with hyB | hyW
      · have := (List.mem_filter.mp hyB).2; simp at this; omega
      · have := (hSW_prop y hyW).2.1; omega
    cases hny : nbhdIn G U y with
    | nil =>
      have : (nbhdIn G U y).length = 0 := by rw [hny]; rfl
      have : (nbhdIn G U y).length ≥ 1 := hyg
      omega
    | cons u2 _ =>
      have ⟨hu2U, _, hyu2⟩ := mem_nbhdIn.mp (show u2 ∈ nbhdIn G U y by rw [hny]; simp)
      cases hnx : nbhdIn G U x with
      | nil =>
        have : (nbhdIn G U x).length = 0 := by rw [hnx]; rfl
        have : (nbhdIn G U x).length ≥ 2 := hxg
        omega
      | cons a rest =>
        cases rest with
        | nil =>
          have : (nbhdIn G U x).length = 1 := by rw [hnx]; rfl
          have : (nbhdIn G U x).length ≥ 2 := hxg
          omega
        | cons b _ =>
          have hndN : (nbhdIn G U x).Nodup := (listU_nodup N d0).filter _
          rw [hnx] at hndN
          have hab : a ≠ b := by intro h; subst h; simp [List.nodup_cons] at hndN
          have ⟨haU, _, hxa⟩ := mem_nbhdIn.mp (show a ∈ nbhdIn G U x by rw [hnx]; simp)
          have ⟨hbU, _, hxb⟩ := mem_nbhdIn.mp (show b ∈ nbhdIn G U x by rw [hnx]; simp)
          by_cases ha2 : a ≠ u2
          · exact ⟨a, haU, u2, hu2U, ha2, hxa, hyu2⟩
          · push_neg at ha2; exact ⟨b, hbU, u2, hu2U, fun h => hab (ha2.trans h.symm), hxb, hyu2⟩
  have hS_pair : ∀ w1 ∈ S, ∀ w2 ∈ S, w1 ≠ w2 →
      ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ G w1 u1 = true ∧ G w2 u2 = true := by
    intro w1 hw1 w2 hw2 hne
    simp [S] at hw1 hw2
    rcases hw1 with h1B | h1W
    · exact hbig_pair w1 h1B w2 (by simp [S, hw2]) hne
    · rcases hw2 with h2B | h2W
      · obtain ⟨u1, hu1, u2, hu2, h12, e1, e2⟩ := hbig_pair w2 h2B w1 (by simp [S, h1W]) hne.symm
        exact ⟨u2, hu2, u1, hu1, h12.symm, e2, e1⟩
      · exact hSW_pair w1 h1W w2 h2W hne
  have hgold := golden_disjoint_r hN hsym hirr h0 hmin hno6 S hS_nd hS_sub hS_pair
  -- Compute Big.length = C + q and sum_Big (d0 - degU w) = (d0 - 2) * C + (d0 * q - A)
  have hsum_Big_eq : ∀ f : Nat → Nat,
      sumNat (fun w => f (maskOf (d0 := d0) G w)) Big = sumNat (fun m => cntM m * f m) masks := by
    intro f
    have h1 : sumNat (fun w => f (maskOf (d0 := d0) G w)) Big =
              sumNat (fun w => sumNat (fun m => if maskOf (d0 := d0) G w == m then f m else 0) masks) Big := by
      apply sumNat_congr; intro w hw
      have hmem : maskOf (d0 := d0) G w ∈ masks := mem_dedupNat.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have hpick := (nodup_filter_singleton_sum f hmasks_nd).1 hmem
      have hconv : sumNat (fun m => if maskOf (d0 := d0) G w == m then f m else 0) masks =
                   sumNat (fun m => if m == maskOf (d0 := d0) G w then f m else 0) masks := by
        apply sumNat_congr; intro m _
        rw [beq_comm_eq (maskOf (d0 := d0) G w) m]
      rw [hconv, hpick]
    rw [h1, sumNat_swap]
    apply sumNat_congr; intro m _
    have hcnt_sum : ∀ L : List (Fin N),
        sumNat (fun w => if maskOf (d0 := d0) G w == m then f m else 0) L =
        (L.filter (fun w => maskOf (d0 := d0) G w == m)).length * f m := by
      intro L; induction L with
      | nil => simp [sumNat]
      | cons w ws ih =>
        simp only [sumNat, List.filter_cons]
        cases hm : (maskOf (d0 := d0) G w == m)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
        · simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]; rw [ih]; omega
    exact hcnt_sum Big
  have hBig_len : Big.length = C + q := by
    have h1 := hsum_Big_eq (fun _ => 1)
    rw [sumNat_const, Nat.one_mul] at h1
    have h2 : sumNat (fun m => cntM m * 1) masks = sumNat cntM masks := sumNat_congr (fun m _ => Nat.mul_one _)
    have h3 := sumNat_filter_add_not cntM (fun m => popcountMask d0 m == 2) masks
    rw [← hqM_eq] at h3
    have h4 : sumNat cntM qM = q := by
      rw [sumNat_congr (fun m hm => (hm_prop m (List.mem_filter.mp hm).1).2.2 (by simpa using (List.mem_filter.mp hm).2))]
      rw [sumNat_const, Nat.one_mul]
    change Big.length = sumNat cntM pM + q
    change sumNat cntM masks = sumNat cntM pM + sumNat cntM qM at h3
    omega
  have hcost_Big : sumNat (fun w => d0 - degIn G U w) Big = (d0 - 2) * C + (d0 * q - A) := by
    have h1 : sumNat (fun w => d0 - degIn G U w) Big =
              sumNat (fun w => d0 - popcountMask d0 (maskOf (d0 := d0) G w)) Big :=
      sumNat_congr (fun w hw => by rw [degU_eq_popcount hdlt (List.mem_filter.mp hw).1])
    rw [h1, hsum_Big_eq (fun m => d0 - popcountMask d0 m)]
    have hsp := sumNat_filter_add_not (fun m => cntM m * (d0 - popcountMask d0 m)) (fun m => popcountMask d0 m == 2) masks
    rw [← hqM_eq] at hsp
    have hp_part : sumNat (fun m => cntM m * (d0 - popcountMask d0 m)) pM = (d0 - 2) * C := by
      have : sumNat (fun m => cntM m * (d0 - popcountMask d0 m)) pM =
             sumNat (fun m => cntM m * (d0 - 2)) pM :=
        sumNat_congr (fun m hm => by
          have hpc2 : popcountMask d0 m = 2 := by simpa using (List.mem_filter.mp hm).2
          simp only [hpc2])
      rw [this]
      have hpull : ∀ xs : List Nat, sumNat (fun m => cntM m * (d0 - 2)) xs = (d0 - 2) * sumNat cntM xs := by
        intro xs; induction xs with
        | nil => simp [sumNat]
        | cons x xs ih => simp only [sumNat, ih, Nat.mul_add]; rw [Nat.mul_comm (cntM x)]
      exact hpull pM
    have hq_part : sumNat (fun m => cntM m * (d0 - popcountMask d0 m)) qM = d0 * q - A := by
      have : sumNat (fun m => cntM m * (d0 - popcountMask d0 m)) qM =
             sumNat (fun m => d0 - popcountMask d0 m) qM :=
        sumNat_congr (fun m hm => by
          rw [(hm_prop m (List.mem_filter.mp hm).1).2.2 (by simpa using (List.mem_filter.mp hm).2), Nat.one_mul])
      rw [this]
      have hpc_le : ∀ m ∈ qM, popcountMask d0 m ≤ d0 := fun m _ => by
        have := List.length_filter_le (fun i : Fin d0 => m.testBit i.val) (List.finRange d0)
        simpa [popcountMask] using this
      have hadd : ∀ xs : List Nat, (∀ m ∈ xs, popcountMask d0 m ≤ d0) →
          sumNat (fun m => d0 - popcountMask d0 m) xs + sumNat (popcountMask d0) xs = d0 * xs.length := by
        intro xs; induction xs with
        | nil => intro _; simp [sumNat]
        | cons x xs ih =>
          intro hall; simp only [sumNat, List.length_cons]
          have hx := hall x (by simp)
          have hih := ih (fun m hm => hall m (by simp [hm]))
          rw [Nat.mul_succ]; omega
      have := hadd qM hpc_le
      change sumNat (fun m => d0 - popcountMask d0 m) qM = d0 * qM.length - sumNat (popcountMask d0) qM
      omega
    have hsp := sumNat_filter_add_not (fun m => cntM m * (d0 - popcountMask d0 m)) (fun m => popcountMask d0 m == 2) masks
    rw [← hqM_eq] at hsp
    rw [hsp, hp_part, hq_part]
  have hcost_SW : sumNat (fun w => d0 - degIn G U w) singW = (d0 - 1) * singU.length := by
    rw [sumNat_congr (fun w hw => by rw [(hSW_prop w hw).2.1]), sumNat_const, hSW_len]
  have hS_len : S.length = C + q + singU.length := by
    simp [S, List.length_append, hBig_len, hSW_len]
  have hS_cost : sumNat (fun w => d0 - degIn G U w) S = (d0 - 1) * singU.length + (d0 - 2) * C + (d0 * q - A) := by
    rw [sumNat_append, hcost_Big, hcost_SW]; omega
  refine ⟨masks, cntM, singU, hmasks_nd, (listU_nodup N d0).filter _,
          fun u hu => (List.mem_filter.mp hu).1, hm_prop, hmasks_disj,
          hC_ge_p, hA_ge_3q, h2pA_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; simp only [singU, List.mem_filter, decide_eq_true_eq, hu, true_and]
    exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · intro u _ hnone
    dsimp only
    have : ∀ ms : List Nat, (∀ m ∈ ms, m.testBit (u.val - 1) = false) →
        sumNat (fun m => if m.testBit (u.val - 1) then cntM m else 0) ms = 0 := by
      intro ms; induction ms with
      | nil => intro _; rfl
      | cons m ms ih => intro h; simp [sumNat, h m (by simp), ih (fun x hx => h x (by simp [hx]))]
    apply this masks; intro m hm
    cases hb : m.testBit (u.val - 1)
    · rfl
    · exact False.elim (hnone ⟨m, hm, hb⟩)
  · intro u hu ⟨m0, hm0q, hb0⟩
    have hm0 := (List.mem_filter.mp hm0q).1
    have hc1 := (hm_prop m0 hm0).2.2 (by simpa using (List.mem_filter.mp hm0q).2)
    have hfin : (⟨u.val - 1, by have := mem_listU.mp hu; omega⟩ : Fin d0).val = u.val - 1 := rfl
    have heq : got u = sumNat (fun m => if m == m0 then cntM m else 0) masks := by
      apply sumNat_congr; intro m hm
      by_cases hmm : m = m0
      · subst hmm; simp [hb0]
      · have hbf : m.testBit (u.val - 1) = false := by
          cases hb : m.testBit (u.val - 1)
          · rfl
          · exact False.elim (hmasks_disj m hm m0 hm0 hmm ⟨u.val - 1, by have := mem_listU.mp hu; omega⟩ ⟨hb, hb0⟩)
        simp [hmm, hbf]
    change got u = 1
    rw [heq, (nodup_filter_singleton_sum cntM hmasks_nd).1 hm0, hc1]
  · intro u hu m0 hm0p hb0
    have hm0 := (List.mem_filter.mp hm0p).1
    have heq : got u = sumNat (fun m => if m == m0 then cntM m else 0) masks := by
      apply sumNat_congr; intro m hm
      by_cases hmm : m = m0
      · subst hmm; simp [hb0]
      · have hbf : m.testBit (u.val - 1) = false := by
          cases hb : m.testBit (u.val - 1)
          · rfl
          · exact False.elim (hmasks_disj m hm m0 hm0 hmm ⟨u.val - 1, by have := mem_listU.mp hu; omega⟩ ⟨hb, hb0⟩)
        simp [hmm, hbf]
    change got u = cntM m0
    rw [heq, (nodup_filter_singleton_sum cntM hmasks_nd).1 hm0]
  · rw [hS_cost, hS_len] at hgold
    change R.length = N - 1 - d0 at hRlen
    rw [show (listR N d0).length = R.length from rfl, hRlen] at hgold
    exact hgold

/-! ## 10. Case `d0 = 6` (`N ≤ 22`, in fact `N ≤ 23`!) -/

theorem upper_d0_eq_6 {N : Nat} (hN : 0 < N) (hNle : N ≤ 22)
    {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ 6))
    (hmin : ∀ v : Fin N, deg G v ≥ 6)
    (hno6 : ¬ HasC6 G) : False := by
  have hdlt : 6 < N := by
    have h1 := degIn_le_length_sub_one G (List.nodup_finRange N) (v := ⟨0, hN⟩) (by simp [allFin])
    have h2 := hmin ⟨0, hN⟩
    rw [List.length_finRange] at h1
    change degIn G (List.finRange N) ⟨0, hN⟩ ≥ 6 at h2
    omega
  let U := listU N 6
  have hUlen : U.length = 6 := listU_length hdlt
  have hno5 := no_p5_in_U hN hsym h0 hno6
  -- Step 1: At most 1 vertex in U has deg_U ≥ 4 (else pigeonhole yields P_5!)
  have at_most_one_deg4 : (U.filter (fun u => decide (degIn G U u ≥ 4))).length ≤ 1 := by
    by_contra hgt
    let F4 := U.filter (fun u => decide (degIn G U u ≥ 4))
    have hge2 : F4.length ≥ 2 := by
      change ¬ F4.length ≤ 1 at hgt
      omega
    cases hf : F4 with
    | nil => rw [hf] at hge2; simp at hge2
    | cons u rest =>
      cases rest with
      | nil => rw [hf] at hge2; simp at hge2
      | cons v _ =>
        have hndF : F4.Nodup := (listU_nodup N 6).filter _
        rw [hf] at hndF
        have huv : u ≠ v := by intro h; subst h; simp [List.nodup_cons] at hndF
        have ⟨huU, hu4⟩ := List.mem_filter.mp (show u ∈ F4 by rw [hf]; simp)
        have ⟨hvU, hv4⟩ := List.mem_filter.mp (show v ∈ F4 by rw [hf]; simp)
        have hdu : degIn G U u ≥ 4 := by simpa using hu4
        have hdv : degIn G U v ≥ 4 := by simpa using hv4
        let W := U.filter (fun x => decide (x ≠ u ∧ x ≠ v))
        have hWlen : W.length = 4 := by
          have h1 := filter_length_add_not (fun x => decide (x = u ∨ x = v)) U
          have h2 : (U.filter (fun x => decide (x = u ∨ x = v))).length = 2 := by
            have ha : (U.filter (fun x => decide (x = u ∨ x = v))).length ≤ 2 :=
              nodup_len_le_of_subset (xs := U.filter (fun x => decide (x = u ∨ x = v))) ((listU_nodup N 6).filter _) (ys := [u, v])
                (fun x hx => by
                  have h2 := (List.mem_filter.mp hx).2
                  simp only [decide_eq_true_eq] at h2
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  exact h2)
            have hb : 2 ≤ (U.filter (fun x => decide (x = u ∨ x = v))).length :=
              nodup_len_le_of_subset (xs := [u, v]) (by simp [huv])
                (fun x hx => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · exact List.mem_filter.mpr ⟨huU, by simp⟩
                  · exact List.mem_filter.mpr ⟨hvU, by simp⟩)
            omega
          have h3 : (U.filter (fun x => !decide (x = u ∨ x = v))).length = W.length :=
            filter_length_eq_of_iff (fun x _ => by by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2])
          omega
        let Nu := nbhdIn G W u
        let Nv := nbhdIn G W v
        have hNu_ge : Nu.length ≥ 3 := by
          have hle : degIn G U u ≤ Nu.length + 1 := by
            have := nodup_len_le_of_subset (xs := nbhdIn G U u) ((listU_nodup N 6).filter _) (ys := v :: Nu) (fun x hx => by
              have ⟨hxU, hxu, hux⟩ := mem_nbhdIn.mp hx
              by_cases hxv : x = v
              · simp [hxv]
              · exact List.mem_cons_of_mem _ (mem_nbhdIn.mpr ⟨by simp [W, List.mem_filter, hxU, hxu, hxv], hxu, hux⟩))
            exact this
          omega
        have hNv_ge : Nv.length ≥ 3 := by
          have hle : degIn G U v ≤ Nv.length + 1 := by
            have := nodup_len_le_of_subset (xs := nbhdIn G U v) ((listU_nodup N 6).filter _) (ys := u :: Nv) (fun x hx => by
              have ⟨hxU, hxv, hvx⟩ := mem_nbhdIn.mp hx
              by_cases hxu : x = u
              · simp [hxu]
              · exact List.mem_cons_of_mem _ (mem_nbhdIn.mpr ⟨by simp [W, List.mem_filter, hxU, hxu, hxv], hxv, hvx⟩))
            exact this
          omega
        let Nuv := Nu.filter (fun x => decide (x ∈ Nv))
        have hNuv_ge : Nuv.length ≥ 2 := by
          have h1 := filter_length_add_not (fun x => decide (x ∈ Nv)) Nu
          have h2 : (Nu.filter (fun x => !decide (x ∈ Nv))).length + Nv.length ≤ W.length := by
            have hdisj := sum_pair_disjoint_le (fun i : Bool => if i then Nu.filter (fun x => !decide (x ∈ Nv)) else Nv)
              W ((listU_nodup N 6).filter _) (by decide : ([true, false] : List Bool).Nodup)
              (fun i _ => by
                cases i
                · exact ((listU_nodup N 6).filter _).filter _
                · exact (((listU_nodup N 6).filter _).filter _).filter _)
              (fun i _ z hz => by
                cases i
                · exact (mem_nbhdIn.mp hz).1
                · exact (mem_nbhdIn.mp (List.mem_filter.mp hz).1).1)
              (fun i _ j _ hij z hzi hzj => by
                cases i <;> cases j
                · exact absurd rfl hij
                · simp only [↓reduceIte, Bool.false_eq_true, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hzi hzj
                  exact hzj.2 hzi
                · simp only [↓reduceIte, Bool.false_eq_true, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hzi hzj
                  exact hzi.2 hzj
                · exact absurd rfl hij)
            simp only [sumNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdisj
            change (Nu.filter (fun x => !decide (x ∈ Nv))).length + Nv.length ≤ W.length at hdisj
            omega
          change Nuv.length + (Nu.filter (fun x => !decide (x ∈ Nv))).length = Nu.length at h1
          omega
        cases hni : Nuv with
        | nil => rw [hni] at hNuv_ge; simp at hNuv_ge
        | cons x rest1 =>
          cases rest1 with
          | nil => rw [hni] at hNuv_ge; simp at hNuv_ge
          | cons y _ =>
            have hndI : Nuv.Nodup := (((listU_nodup N 6).filter _).filter _).filter _
            rw [hni] at hndI
            have hxy : x ≠ y := by intro h; subst h; simp [List.nodup_cons] at hndI
            have hx_m : x ∈ Nuv := by rw [hni]; simp
            have hy_m : y ∈ Nuv := by rw [hni]; simp
            have ⟨hxNu, hxNv⟩ : x ∈ Nu ∧ x ∈ Nv := by simpa [Nuv, List.mem_filter] using hx_m
            have ⟨hyNu, hyNv⟩ : y ∈ Nu ∧ y ∈ Nv := by simpa [Nuv, List.mem_filter] using hy_m
            have hxW := (mem_nbhdIn.mp hxNu).1; have hyW := (mem_nbhdIn.mp hyNu).1
            have hxu := (mem_nbhdIn.mp hxNu).2.1; have hxv := (mem_nbhdIn.mp hxNv).2.1
            have hyu := (mem_nbhdIn.mp hyNu).2.1; have hyv := (mem_nbhdIn.mp hyNv).2.1
            have hux := (mem_nbhdIn.mp hxNu).2.2; have hvx := (mem_nbhdIn.mp hxNv).2.2
            have huy := (mem_nbhdIn.mp hyNu).2.2; have hvy := (mem_nbhdIn.mp hyNv).2.2
            -- Pick z ∈ Nu \ {x, y}
            have hz_ex : ∃ z ∈ Nu, z ≠ x ∧ z ≠ y := by
              by_contra hall; push_neg at hall
              have := nodup_len_le_of_subset (xs := Nu) (((listU_nodup N 6).filter _).filter _) (ys := [x, y])
                (fun z hz => by simp; by_cases h1 : z = x; exact Or.inl h1; exact Or.inr (hall z hz h1))
              simp at this; omega
            obtain ⟨z, hzNu, hzx, hzy⟩ := hz_ex
            have hzW := (mem_nbhdIn.mp hzNu).1
            have hzU := (List.mem_filter.mp hzW).1
            have hzv : z ≠ v := by
              have h := (List.mem_filter.mp hzW).2
              simp only [decide_eq_true_eq] at h
              exact h.2
            have hzu := (mem_nbhdIn.mp hzNu).2.1
            have huz := (mem_nbhdIn.mp hzNu).2.2
            -- P_5: z - u - x - v - y!
            exact hno5 ⟨z, u, x, v, y, hzU, huU, (List.mem_filter.mp hxW).1, hvU, (List.mem_filter.mp hyW).1,
              hzu, hzx, hzv, hzy, Ne.symm hxu, huv, Ne.symm hyu, hxv, hxy, Ne.symm hyv,
              by rw [hsym]; exact huz, hux, by rw [hsym]; exact hvx, hvy⟩
  -- Step 2: Therefore at least 5 vertices in U have deg_U ≤ 3 (i.e. need ≥ 2)!
  let need2 := U.filter (fun u => decide (degIn G U u ≤ 3))
  have hneed2_ge : need2.length ≥ 5 := by
    have h1 := filter_length_add_not (fun u => decide (degIn G U u ≥ 4)) U
    have h2 : (U.filter (fun u => !decide (degIn G U u ≥ 4))).length = need2.length :=
      filter_length_eq_of_iff (fun u _ => by by_cases h : degIn G U u ≥ 4 <;> simp [h] <;> omega)
    omega
  -- Step 3: Apply golden_summary and kill by 4 lines of pure omega!
  obtain ⟨masks, cntM, singU, hmasks_nd, hsing_nd, hsing_sub, hm_prop, hmasks_disj,
          hC_ge_p, hA_ge_3q, h2pA_le, hsing_iff, hgot0, hgot1, hgotp, hgold⟩ :=
    golden_summary hN hdlt hsym hirr h0 hmin hno6
  dsimp only at hsing_iff hgot0 hgot1 hgotp
  let pM := masks.filter (fun m => popcountMask 6 m == 2)
  let qM := masks.filter (fun m => decide (popcountMask 6 m ≥ 3))
  let p := pM.length
  let C := sumNat cntM pM
  let q := qM.length
  let A := sumNat (popcountMask 6) qM
  have hC_ge_p' : C ≥ p := hC_ge_p
  have hA_ge_3q' : A ≥ 3 * q := hA_ge_3q
  have h2pA_le' : 2 * p + A ≤ 6 := h2pA_le
  have hr_le : N - 1 - 6 ≤ 15 := by omega
  have hgold' : 5 * singU.length + 4 * C + (6 * q - A) ≤ 15 := by
    have h_sum_le : 5 * singU.length + 4 * C + (6 * q - A) + (C + q + singU.length) % 2 ≤ N - 1 - 6 := hgold
    omega
  -- Helper: any vertex in need2 whose `got u ≤ 1` lies in `singU`!
  have need2_sub_sing : ∀ u ∈ need2,
      (sumNat (fun m => if m.testBit (u.val - 1) then cntM m else 0) masks) ≤ 1 → u ∈ singU := by
    intro u hu hle1
    have ⟨huU, hud3⟩ := List.mem_filter.mp hu
    have hud3' : degIn G U u ≤ 3 := by simpa using hud3
    have hlt_need : sumNat (fun m => if m.testBit (u.val - 1) then cntM m else 0) masks < 6 - 1 - degIn G U u := by omega
    exact (hsing_iff u huU).mp hlt_need
  -- Helper: vertices in `need2` not in any pair mask all lie in `singU`, so `singU.length ≥ 5 - 2 * p`!
  have hsing_ge_pairs : singU.length + 2 * p ≥ 5 := by
    let inP := need2.filter (fun u => pM.any (fun m => m.testBit (u.val - 1)))
    let outP := need2.filter (fun u => !pM.any (fun m => m.testBit (u.val - 1)))
    have hsp := filter_length_add_not (fun u => pM.any (fun m => m.testBit (u.val - 1))) need2
    have hinP_le : inP.length ≤ 2 * p := by
      have hdisj_sum : sumNat (fun m => (inP.filter (fun u => m.testBit (u.val - 1))).length) pM ≤ 2 * p := by
        calc sumNat (fun m => (inP.filter (fun u => m.testBit (u.val - 1))).length) pM
            ≤ sumNat (fun _ => 2) pM := sumNat_le_sumNat (fun m hm => by
              have hpc2 : popcountMask 6 m = 2 := by simpa using (List.mem_filter.mp hm).2
              let f : Fin N → Fin 6 := fun u => if h : 1 ≤ u.val ∧ u.val ≤ 6 then ⟨u.val - 1, by omega⟩ else ⟨0, by omega⟩
              have hnd : ((inP.filter (fun u => m.testBit (u.val - 1))).map f).Nodup :=
                nodup_map_on ((((listU_nodup N 6).filter _).filter _).filter _) (fun x hx y hy hxy => by
                  have hx' := mem_listU.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).1
                  have hy' := mem_listU.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hy).1).1).1
                  simp [f, hx', hy', Fin.ext_iff] at hxy; exact Fin.ext (by omega))
              have hle := nodup_len_le_of_subset hnd (ys := (List.finRange 6).filter (fun i => m.testBit i.val))
                (fun i hi => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
                  have ⟨huI, htb⟩ := List.mem_filter.mp hu
                  have hu' := mem_listU.mp (List.mem_filter.mp (List.mem_filter.mp huI).1).1
                  simp [f, hu', htb])
              have hlen_m : ((inP.filter (fun u => m.testBit (u.val - 1))).map f).length = (inP.filter (fun u => m.testBit (u.val - 1))).length := List.length_map _
              change ((inP.filter (fun u => m.testBit (u.val - 1))).map f).length ≤ popcountMask 6 m at hle
              omega)
          _ = 2 * p := sumNat_const 2 pM
      have hcov : inP.length ≤ sumNat (fun m => (inP.filter (fun u => m.testBit (u.val - 1))).length) pM := by
        have h1 : sumNat (fun m => (inP.filter (fun u => m.testBit (u.val - 1))).length) pM =
                  sumNat (fun u => sumNat (fun m => if m.testBit (u.val - 1) then 1 else 0) pM) inP := by
          conv => lhs; arg 1; ext m; rw [← sumNat_indicator_eq_filter_length]
          exact sumNat_swap _ _ _
        rw [h1]
        calc inP.length = sumNat (fun _ => 1) inP := by rw [sumNat_const]; omega
          _ ≤ _ := sumNat_le_sumNat (fun u hu => by
            have hany := (List.mem_filter.mp hu).2
            rw [List.any_eq_true] at hany
            obtain ⟨m, hm, htb⟩ := hany
            have := sumNat_ge_single (fun m => if m.testBit (u.val - 1) then 1 else 0) hm
            simp [htb] at this; exact this)
      omega
    have houtP_le : outP.length ≤ singU.length := by
      apply nodup_len_le_of_subset (((listU_nodup N 6).filter _).filter _)
      intro u hu
      have ⟨huN2, hnotp⟩ := List.mem_filter.mp hu
      have huU := (List.mem_filter.mp huN2).1
      have hnotp' : ∀ m ∈ pM, m.testBit (u.val - 1) = false := by
        intro m hm; simp only [Bool.not_eq_true', List.any_eq_false] at hnotp
        cases h : m.testBit (u.val - 1)
        · rfl
        · exact absurd h (by simp [hnotp m hm])
      apply need2_sub_sing u huN2
      by_cases hqex : ∃ m ∈ qM, m.testBit (u.val - 1) = true
      · rw [hgot1 u huU hqex]; exact Nat.le_refl 1
      · rw [hgot0 u huU (fun ⟨m, hm, hb⟩ => by
          by_cases h2 : popcountMask 6 m = 2
          · rw [hnotp' m (by simp [pM, List.mem_filter, hm, h2])] at hb; cases hb
          · exact hqex ⟨m, by simp [qM, List.mem_filter, hm]; have := (hm_prop m hm).1; omega, hb⟩)]; omega
    change inP.length + outP.length = need2.length at hsp
    omega
  -- Pure omega case split on p ∈ {0, 1, 2, 3}!
  have hp_le : p ≤ 3 := by omega
  have hall_c1_contra : C = p → False := by
    intro hCp
    -- Every m ∈ pM has cntM m = 1!
    have hall1 : ∀ m ∈ pM, cntM m = 1 := by
      have hsum : sumNat (fun m => cntM m - 1) pM = 0 := by
        have h1 : sumNat (fun m => cntM m - 1) pM + sumNat (fun _ => 1) pM = C := by
          have : ∀ ms : List Nat, (∀ m ∈ ms, cntM m ≥ 1) → sumNat (fun m => cntM m - 1) ms + sumNat (fun _ => 1) ms = sumNat cntM ms := by
            intro ms; induction ms with
            | nil => intro _; rfl
            | cons m ms ih => intro h; simp [sumNat]; have := h m (by simp); have := ih (fun x hx => h x (by simp [hx])); omega
          exact this pM (fun m hm => (hm_prop m (List.mem_filter.mp hm).1).2.1)
        rw [sumNat_const, Nat.one_mul] at h1; omega
      intro m hm
      have hle := sumNat_ge_single (fun m => cntM m - 1) hm
      have hge := (hm_prop m (List.mem_filter.mp hm).1).2.1
      omega
    have hneed_all : need2.length ≤ singU.length := by
      apply nodup_len_le_of_subset ((listU_nodup N 6).filter _)
      intro u hu
      have huU := (List.mem_filter.mp hu).1
      apply need2_sub_sing u hu
      by_cases hpe : ∃ m ∈ pM, m.testBit (u.val - 1) = true
      · obtain ⟨m, hm, hb⟩ := hpe; rw [hgotp u huU m hm hb, hall1 m hm]; exact Nat.le_refl 1
      · by_cases hqe : ∃ m ∈ qM, m.testBit (u.val - 1) = true
        · rw [hgot1 u huU hqe]; exact Nat.le_refl 1
        · rw [hgot0 u huU (fun ⟨m, hm, hb⟩ => by
            by_cases h2 : popcountMask 6 m = 2
            · exact hpe ⟨m, by simp [pM, List.mem_filter, hm, h2], hb⟩
            · exact hqe ⟨m, by simp [qM, List.mem_filter, hm]; have := (hm_prop m hm).1; omega, hb⟩)]; omega
    omega
  have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp_cases with hp0 | hp1 | hp2 | hp3
  · omega
  · omega
  · have : C = p := by omega
    exact hall_c1_contra this
  · have : C = p := by omega
    exact hall_c1_contra this

/-! ## 11. Case `d0 = 5` (`N ≤ 22`) -/

/-- Exact 3-way structural classification of P_5-free simple graphs on 5 vertices `U`:
    (1) `∑ deg_U ≤ 8`, `∀ u, deg_U ≤ 3`, `#{u : deg_U ≥ 3} ≤ 1`;
    (2) `H` contains `K_{1,4}` (hub adjacent to all 4 other vertices, each having `deg_U ≤ 2`);
    (3) `H` contains `diamond + K_1` (two adjacent deg-3 vertices sharing two neighbors, `∀ u, deg_U ≤ 3`). -/
theorem classify_H5 {N d0 : Nat} (hN : 0 < N) (hd5 : d0 = 5) (hdlt : d0 < N)
    {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ d0))
    (hno6 : ¬ HasC6 G) :
    let U := listU N d0
    (sumNat (degIn G U) U ≤ 8 ∧ (∀ u ∈ U, degIn G U u ≤ 3) ∧
      (U.filter (fun u => decide (degIn G U u ≥ 3))).length ≤ 1) ∨
    (∃ hub ∈ U, (∀ u ∈ U, u ≠ hub → G hub u = true) ∧
      (∀ u ∈ U, u ≠ hub → degIn G U u ≤ 2)) ∨
    (∃ a b c d e : Fin N, a ∈ U ∧ b ∈ U ∧ c ∈ U ∧ d ∈ U ∧ e ∈ U ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      G a b = true ∧ G a c = true ∧ G a d = true ∧ G b c = true ∧ G b d = true ∧
      (∀ u ∈ U, degIn G U u ≤ 3)) := by
  subst hd5
  let U := listU N 5
  have hUlen : U.length = 5 := listU_length hdlt
  have hno5 := no_p5_in_U hN hsym h0 hno6
  have hdeg_le4 : ∀ u ∈ U, degIn G U u ≤ 4 := fun u hu => by
    have h1 := degIn_le_length_sub_one G (listU_nodup N 5) hu
    rw [show (listU N 5).length = 5 from hUlen] at h1
    change degIn G U u + 1 ≤ 5 at h1
    omega
  -- Case 2: some hub has degree 4
  by_cases hhub : ∃ hub ∈ U, degIn G U hub = 4
  · right; left
    obtain ⟨hub, hhubU, hhub4⟩ := hhub
    have hall : ∀ u ∈ U, u ≠ hub → G hub u = true := by
      intro u hu hne
      cases hg : G hub u
      · have hle : degIn G U hub ≤ 3 := by
          have hsub := nodup_len_le_of_subset (xs := nbhdIn G U hub) ((listU_nodup N 5).filter _) (ys := (U.erase hub).erase u)
            (fun x hx => by
              have ⟨hxU, hxh, hhx⟩ := mem_nbhdIn.mp hx
              have hxu : x ≠ u := fun h => by subst h; rw [hg] at hhx; cases hhx
              exact (List.mem_erase_of_ne hxu).mpr ((List.mem_erase_of_ne hxh).mpr hxU))
          have h1 := List.length_erase_of_mem hhubU
          have h2 := List.length_erase_of_mem ((List.mem_erase_of_ne hne).mpr hu)
          have hU5 : U.length = 5 := hUlen
          change (nbhdIn G U hub).length ≤ ((U.erase hub).erase u).length at hsub
          change (nbhdIn G U hub).length ≤ 3
          omega
        omega
      · rfl
    -- Every leaf has degree ≤ 2 (else degree ≥ 3 => two edges among leaves => P_5!)
    have hleaf2 : ∀ u ∈ U, u ≠ hub → degIn G U u ≤ 2 := by
      intro u hu huh
      by_contra hgt
      have hge3 : degIn G U u ≥ 3 := by omega
      let L := U.filter (fun x => decide (x ≠ hub ∧ x ≠ u))
      have hLlen : L.length = 3 := by
        have h1 := filter_length_add_not (fun x => decide (x = hub ∨ x = u)) U
        have h2 : (U.filter (fun x => decide (x = hub ∨ x = u))).length = 2 := by
          have ha : (U.filter (fun x => decide (x = hub ∨ x = u))).length ≤ 2 :=
            nodup_len_le_of_subset (xs := U.filter (fun x => decide (x = hub ∨ x = u))) ((listU_nodup N 5).filter _) (ys := [hub, u])
              (fun x hx => by
                have h2 := (List.mem_filter.mp hx).2
                simp only [decide_eq_true_eq] at h2
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                exact h2)
          have hb : 2 ≤ (U.filter (fun x => decide (x = hub ∨ x = u))).length :=
            nodup_len_le_of_subset (xs := [hub, u]) (by simp [huh.symm])
              (fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact List.mem_filter.mpr ⟨hhubU, by simp⟩
                · exact List.mem_filter.mpr ⟨hu, by simp⟩)
          omega
        have h3 : (U.filter (fun x => !decide (x = hub ∨ x = u))).length = L.length :=
          filter_length_eq_of_iff (fun x _ => by by_cases h1 : x = hub <;> by_cases h2 : x = u <;> simp [h1, h2])
        omega
      have huL_ge2 : (nbhdIn G L u).length ≥ 2 := by
        have hsub := nodup_len_le_of_subset (xs := nbhdIn G U u) ((listU_nodup N 5).filter _) (ys := hub :: nbhdIn G L u) (fun x hx => by
          have ⟨hxU, hxu, hux⟩ := mem_nbhdIn.mp hx
          by_cases hxh : x = hub
          · simp [hxh]
          · exact List.mem_cons_of_mem _ (mem_nbhdIn.mpr ⟨by simp [L, List.mem_filter, hxU, hxh, hxu], hxu, hux⟩))
        simp only [List.length_cons] at hsub
        change (nbhdIn G U u).length ≥ 3 at hge3
        omega
      cases hnu : nbhdIn G L u with
      | nil => rw [hnu] at huL_ge2; simp at huL_ge2
      | cons x rest =>
        cases rest with
        | nil => rw [hnu] at huL_ge2; simp at huL_ge2
        | cons y _ =>
          have hndN : (nbhdIn G L u).Nodup := ((listU_nodup N 5).filter _).filter _
          rw [hnu] at hndN
          have hxy : x ≠ y := by intro h; subst h; simp [List.nodup_cons] at hndN
          have ⟨hxL, hxu, hux⟩ := mem_nbhdIn.mp (show x ∈ nbhdIn G L u by rw [hnu]; simp)
          have ⟨hyL, hyu, huy⟩ := mem_nbhdIn.mp (show y ∈ nbhdIn G L u by rw [hnu]; simp)
          have hxU := (List.mem_filter.mp hxL).1; have hyU := (List.mem_filter.mp hyL).1
          have hxh : x ≠ hub := (by simpa [L, List.mem_filter] using (List.mem_filter.mp hxL).2 : x ≠ hub ∧ x ≠ u).1
          have hyh : y ≠ hub := (by simpa [L, List.mem_filter] using (List.mem_filter.mp hyL).2 : y ≠ hub ∧ y ≠ u).1
          -- Pick z ∈ L \ {x, y}
          have hz_ex : ∃ z ∈ L, z ≠ x ∧ z ≠ y := by
            by_contra hall; push_neg at hall
            have := nodup_len_le_of_subset (xs := L) ((listU_nodup N 5).filter _) (ys := [x, y])
              (fun z hz => by simp; by_cases h1 : z = x; exact Or.inl h1; exact Or.inr (hall z hz h1))
            change L.length ≤ 2 at this; omega
          obtain ⟨z, hzL, hzx, hzy⟩ := hz_ex
          have hzU := (List.mem_filter.mp hzL).1
          have ⟨hzh, hzu⟩ : z ≠ hub ∧ z ≠ u := by simpa [L, List.mem_filter] using (List.mem_filter.mp hzL).2
          -- P_5: x - u - y - hub - z!
          exact hno5 ⟨x, u, y, hub, z, hxU, hu, hyU, hhubU, hzU,
            hxu, hxy, hxh, hzx.symm, hyu.symm, huh, hzu.symm, hyh, hzy.symm, hzh.symm,
            by rw [hsym]; exact hux, huy, by rw [hsym]; exact hall y hyU hyh, hall z hzU hzh⟩
    exact ⟨hub, hhubU, hall, hleaf2⟩
  · -- All vertices have deg_U ≤ 3!
    have hall3 : ∀ u ∈ U, degIn G U u ≤ 3 := fun u hu => by
      have := hdeg_le4 u hu
      have : degIn G U u ≠ 4 := fun h => hhub ⟨u, hu, h⟩
      omega
    -- Check whether ≥ 2 vertices have deg_U = 3
    by_cases htwo3 : (U.filter (fun u => decide (degIn G U u ≥ 3))).length ≥ 2
    · right; right
      cases hf : U.filter (fun u => decide (degIn G U u ≥ 3)) with
      | nil => rw [hf] at htwo3; simp at htwo3
      | cons a rest =>
        cases rest with
        | nil => rw [hf] at htwo3; simp at htwo3
        | cons b _ =>
          have hndF := (listU_nodup N 5).filter (fun u => decide (degIn G U u ≥ 3))
          rw [hf] at hndF
          have hab_ne : a ≠ b := by intro h; subst h; simp [List.nodup_cons] at hndF
          have ⟨haU, ha3s⟩ := List.mem_filter.mp (show a ∈ U.filter (fun u => decide (degIn G U u ≥ 3)) by rw [hf]; simp)
          have ⟨hbU, hb3s⟩ := List.mem_filter.mp (show b ∈ U.filter (fun u => decide (degIn G U u ≥ 3)) by rw [hf]; simp)
          have hda : degIn G U a = 3 := by have := hall3 a haU; simp at ha3s; omega
          have hdb : degIn G U b = 3 := by have := hall3 b hbU; simp at hb3s; omega
          let W := U.filter (fun x => decide (x ≠ a ∧ x ≠ b))
          have hWlen : W.length = 3 := by
            have h1 := filter_length_add_not (fun x => decide (x = a ∨ x = b)) U
            have h2 : (U.filter (fun x => decide (x = a ∨ x = b))).length = 2 := by
              have ha' : (U.filter (fun x => decide (x = a ∨ x = b))).length ≤ 2 :=
                nodup_len_le_of_subset (xs := U.filter (fun x => decide (x = a ∨ x = b))) ((listU_nodup N 5).filter _) (ys := [a, b])
                  (fun x hx => by
                    have h2 := (List.mem_filter.mp hx).2
                    simp only [decide_eq_true_eq] at h2
                    simp only [List.mem_cons, List.not_mem_nil, or_false]
                    exact h2)
              have hb' : 2 ≤ (U.filter (fun x => decide (x = a ∨ x = b))).length :=
                nodup_len_le_of_subset (xs := [a, b]) (by simp [hab_ne])
                  (fun x hx => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl
                    · exact List.mem_filter.mpr ⟨haU, by simp⟩
                    · exact List.mem_filter.mpr ⟨hbU, by simp⟩)
              omega
            have h3 : (U.filter (fun x => !decide (x = a ∨ x = b))).length = W.length :=
              filter_length_eq_of_iff (fun x _ => by by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2])
            omega
          -- Enumerate W = [c, d, e]
          cases hW : W with
          | nil => rw [hW] at hWlen; simp at hWlen
          | cons c r1 =>
            cases r1 with
            | nil => rw [hW] at hWlen; simp at hWlen
            | cons d r2 =>
              cases r2 with
              | nil => rw [hW] at hWlen; simp at hWlen
              | cons e r3 =>
                cases r3 with
                | cons _ _ => rw [hW] at hWlen; simp at hWlen
                | nil =>
                  have hWnd : W.Nodup := (listU_nodup N 5).filter _
                  rw [hW] at hWnd
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hWnd
                  have hcd := hWnd.1.1; have hce := hWnd.1.2; have hde := hWnd.2
                  have info : ∀ x ∈ W, x ∈ U ∧ x ≠ a ∧ x ≠ b := fun x hx => by
                    have := List.mem_filter.mp hx; exact ⟨this.1, by simpa using this.2⟩
                  obtain ⟨hcU, hca, hcb⟩ := info c (by rw [hW]; simp)
                  obtain ⟨hdU, hda', hdb'⟩ := info d (by rw [hW]; simp)
                  obtain ⟨heU, hea, heb⟩ := info e (by rw [hW]; simp)
                  -- Helper: deg of a and b in {b, c, d, e} / {a, c, d, e}
                  have hU_perm_a : degIn G U a = (if G a b then 1 else 0) + (if G a c then 1 else 0) +
                      (if G a d then 1 else 0) + (if G a e then 1 else 0) := by
                    have hsub : ∀ x ∈ U, x ∈ [a, b, c, d, e] := fun x hx => by
                      by_cases h1 : x = a; simp [h1]
                      by_cases h2 : x = b; simp [h2]
                      have : x ∈ W := by simp [W, List.mem_filter, hx, h1, h2]
                      rw [hW] at this; simp at this; rcases this with rfl | rfl | rfl <;> simp
                    have hnd5 : ([a, b, c, d, e] : List (Fin N)).Nodup := by
                      simp [hab_ne, hca.symm, hda'.symm, hea.symm, hcb.symm, hdb'.symm, heb.symm, hcd, hce, hde]
                    have heq : (U.filter (fun x => x != a && G a x)).length =
                               (([a, b, c, d, e] : List (Fin N)).filter (fun x => x != a && G a x)).length := by
                      have h1 := nodup_len_le_of_subset (xs := U.filter (fun x => x != a && G a x)) ((listU_nodup N 5).filter _)
                        (ys := ([a, b, c, d, e] : List (Fin N)).filter (fun x => x != a && G a x))
                        (fun x hx => List.mem_filter.mpr ⟨hsub x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩)
                      have h2 := nodup_len_le_of_subset (xs := ([a, b, c, d, e] : List (Fin N)).filter (fun x => x != a && G a x))
                        (hnd5.filter _) (ys := U.filter (fun x => x != a && G a x))
                        (fun x hx => by
                          have ⟨hx1, hx2⟩ := List.mem_filter.mp hx
                          refine List.mem_filter.mpr ⟨?_, hx2⟩
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
                          rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      omega
                    unfold degIn; rw [heq]
                    simp [List.filter_cons, hab_ne.symm, hca, hda', hea]
                    cases G a b <;> cases G a c <;> cases G a d <;> cases G a e <;> simp
                  have hU_perm_b : degIn G U b = (if G b a then 1 else 0) + (if G b c then 1 else 0) +
                      (if G b d then 1 else 0) + (if G b e then 1 else 0) := by
                    have hsub : ∀ x ∈ U, x ∈ [a, b, c, d, e] := fun x hx => by
                      by_cases h1 : x = a; simp [h1]
                      by_cases h2 : x = b; simp [h2]
                      have : x ∈ W := by simp [W, List.mem_filter, hx, h1, h2]
                      rw [hW] at this; simp at this; rcases this with rfl | rfl | rfl <;> simp
                    have hnd5 : ([a, b, c, d, e] : List (Fin N)).Nodup := by
                      simp [hab_ne, hca.symm, hda'.symm, hea.symm, hcb.symm, hdb'.symm, heb.symm, hcd, hce, hde]
                    have heq : (U.filter (fun x => x != b && G b x)).length =
                               (([a, b, c, d, e] : List (Fin N)).filter (fun x => x != b && G b x)).length := by
                      have h1 := nodup_len_le_of_subset (xs := U.filter (fun x => x != b && G b x)) ((listU_nodup N 5).filter _)
                        (ys := ([a, b, c, d, e] : List (Fin N)).filter (fun x => x != b && G b x))
                        (fun x hx => List.mem_filter.mpr ⟨hsub x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩)
                      have h2 := nodup_len_le_of_subset (xs := ([a, b, c, d, e] : List (Fin N)).filter (fun x => x != b && G b x))
                        (hnd5.filter _) (ys := U.filter (fun x => x != b && G b x))
                        (fun x hx => by
                          have ⟨hx1, hx2⟩ := List.mem_filter.mp hx
                          refine List.mem_filter.mpr ⟨?_, hx2⟩
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
                          rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      omega
                    unfold degIn; rw [heq]
                    simp [List.filter_cons, hab_ne, hcb, hdb', heb]
                    cases G b a <;> cases G b c <;> cases G b d <;> cases G b e <;> simp
                  rw [hsym b a] at hU_perm_b
                  -- Helper: kill any P_5 of shape x - a - y - b - z with x, y, z distinct in W
                  have kill_p5 : ∀ x y z : Fin N, x ∈ U → y ∈ U → z ∈ U →
                      x ≠ y → x ≠ z → y ≠ z →
                      x ≠ a → x ≠ b → y ≠ a → y ≠ b → z ≠ a → z ≠ b →
                      G a x = true → G a y = true → G b y = true → G b z = true → False := by
                    intro x y z hx hy hz hxy hxz hyz hxa hxb hya hyb hza hzb hax hay hby hbz
                    exact hno5 ⟨x, a, y, b, z, hx, haU, hy, hbU, hz,
                      hxa, hxy, hxb, hxz, Ne.symm hya, hab_ne, Ne.symm hza, hyb, hyz, Ne.symm hzb,
                      by rw [hsym]; exact hax, hay, by rw [hsym]; exact hby, hbz⟩
                  cases hab_e : G a b
                  · -- G a b = false => a and b both adjacent to all of {c, d, e} => K_{2,3} has P_5 c-a-d-b-e!
                    simp only [hab_e, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hU_perm_a hU_perm_b
                    have ha3 : (if G a c = true then 1 else 0) + (if G a d = true then 1 else 0) + (if G a e = true then 1 else 0) = 3 := by omega
                    have hb3 : (if G b c = true then 1 else 0) + (if G b d = true then 1 else 0) + (if G b e = true then 1 else 0) = 3 := by omega
                    have hac_t : G a c = true := by cases h1 : G a c <;> cases h2 : G a d <;> cases h3 : G a e <;> simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at ha3 <;> first | rfl | omega
                    have had_t : G a d = true := by cases h1 : G a d <;> cases h2 : G a e <;> simp only [hac_t, h1, h2, Bool.false_eq_true, ↓reduceIte] at ha3 <;> first | rfl | omega
                    have hbc_t : G b c = true := by cases h1 : G b c <;> cases h2 : G b d <;> cases h3 : G b e <;> simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hb3 <;> first | rfl | omega
                    have hbe_t : G b e = true := by cases h1 : G b d <;> cases h2 : G b e <;> simp only [hbc_t, h1, h2, Bool.false_eq_true, ↓reduceIte] at hb3 <;> first | rfl | omega
                    exact False.elim (kill_p5 d c e hdU hcU heU (Ne.symm hcd) hde hce
                      hda' hdb' hca hcb hea heb had_t hac_t hbc_t hbe_t)
                  · -- G a b = true => |N_W(a)| = |N_W(b)| = 2 inside {c, d, e}!
                    simp only [hab_e, ↓reduceIte] at hU_perm_a hU_perm_b
                    have na_2 : (if G a c = true then 1 else 0) + (if G a d = true then 1 else 0) + (if G a e = true then 1 else 0) = 2 := by omega
                    have nb_2 : (if G b c = true then 1 else 0) + (if G b d = true then 1 else 0) + (if G b e = true then 1 else 0) = 2 := by omega
                    have pair_sym : ∀ x y z : Fin N, x ∈ U → y ∈ U → z ∈ U →
                        x ≠ y → x ≠ z → y ≠ z →
                        x ≠ a → x ≠ b → y ≠ a → y ≠ b → z ≠ a → z ≠ b →
                        G a x = true → G a y = true →
                        (if G b x = true then 1 else 0) + (if G b y = true then 1 else 0) + (if G b z = true then 1 else 0) = 2 →
                        ∃ a' b' c' d' e' : Fin N, a' ∈ U ∧ b' ∈ U ∧ c' ∈ U ∧ d' ∈ U ∧ e' ∈ U ∧
                          a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ a' ≠ e' ∧ b' ≠ c' ∧ b' ≠ d' ∧ b' ≠ e' ∧ c' ≠ d' ∧ c' ≠ e' ∧ d' ≠ e' ∧
                          G a' b' = true ∧ G a' c' = true ∧ G a' d' = true ∧ G b' c' = true ∧ G b' d' = true ∧
                          (∀ u ∈ U, degIn G U u ≤ 3) := by
                      intro x y z hx hy hz hxy hxz hyz hxa hxb hya hyb hza hzb hax hay hb2
                      cases hbx : G b x
                      · have hby : G b y = true := by cases h1 : G b y <;> cases h2 : G b z <;> simp only [hbx, h1, h2, Bool.false_eq_true, ↓reduceIte] at hb2 <;> first | rfl | omega
                        have hbz : G b z = true := by cases h1 : G b z <;> simp only [hbx, hby, h1, Bool.false_eq_true, ↓reduceIte] at hb2 <;> first | rfl | omega
                        exact False.elim (kill_p5 x y z hx hy hz hxy hxz hyz hxa hxb hya hyb hza hzb hax hay hby hbz)
                      · cases hby : G b y
                        · have hbz : G b z = true := by cases h1 : G b z <;> simp only [hbx, hby, h1, Bool.false_eq_true, ↓reduceIte] at hb2 <;> first | rfl | omega
                          exact False.elim (kill_p5 y x z hy hx hz (Ne.symm hxy) hyz hxz hya hyb hxa hxb hza hzb hay hax hbx hbz)
                        · exact ⟨a, b, x, y, z, haU, hbU, hx, hy, hz,
                            hab_ne, Ne.symm hxa, Ne.symm hya, Ne.symm hza, Ne.symm hxb, Ne.symm hyb, Ne.symm hzb, hxy, hxz, hyz,
                            hab_e, hax, hay, hbx, hby, hall3⟩
                    cases h1 : G a c <;> cases h2 : G a d <;> cases h3 : G a e
                    · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at na_2; omega
                    · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at na_2; omega
                    · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at na_2; omega
                    · exact pair_sym d e c hdU heU hcU hde (Ne.symm hcd) (Ne.symm hce) hda' hdb' hea heb hca hcb h2 h3 (by omega)
                    · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at na_2; omega
                    · exact pair_sym c e d hcU heU hdU hce hcd (Ne.symm hde) hca hcb hea heb hda' hdb' h1 h3 (by omega)
                    · exact pair_sym c d e hcU hdU heU hcd hce hde hca hcb hda' hdb' hea heb h1 h2 (by omega)
                    · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at na_2; omega
    · -- Case 1: max deg ≤ 3 and #{deg ≥ 3} ≤ 1 => prove ∑ deg ≤ 8!
      left
      have hcnt1 : (U.filter (fun u => decide (degIn G U u ≥ 3))).length ≤ 1 := by omega
      refine ⟨?_, hall3, hcnt1⟩
      -- If ∑ deg ≥ 10 (even!), either all deg = 2 (C_5 => P_5!) or one deg = 3, three deg = 2, one deg = 1 (P_5!)
      by_contra hgt
      have hsum_even := sum_deg_even hsym U
      have hgt' : sumNat (degIn G U) U > 8 := Nat.lt_of_not_ge hgt
      have hsum_ge10 : sumNat (degIn G U) U ≥ 10 := by
        have hev : sumNat (degIn G U) U % 2 = 0 := hsum_even
        omega
      have hsum_le10 : sumNat (degIn G U) U ≤ 10 := by
        -- ≤ 3 + 2 + 2 + 2 + 2 = 11, and even => ≤ 10
        have hsp := sumNat_filter_add_not (degIn G U) (fun u => decide (degIn G U u ≥ 3)) U
        have h1 : sumNat (degIn G U) (U.filter (fun u => decide (degIn G U u ≥ 3))) ≤
                  3 * (U.filter (fun u => decide (degIn G U u ≥ 3))).length := by
          calc _ ≤ sumNat (fun _ => 3) _ := sumNat_le_sumNat (fun u hu => hall3 u (List.mem_filter.mp hu).1)
            _ = _ := sumNat_const 3 _
        have h2 : sumNat (degIn G U) (U.filter (fun u => !decide (degIn G U u ≥ 3))) ≤
                  2 * (U.filter (fun u => !decide (degIn G U u ≥ 3))).length := by
          calc _ ≤ sumNat (fun _ => 2) _ := sumNat_le_sumNat (fun u hu => by
                have := (List.mem_filter.mp hu).2; simp at this; omega)
            _ = _ := sumNat_const 2 _
        have hlen := filter_length_add_not (fun u => decide (degIn G U u ≥ 3)) U
        have hU5 : U.length = 5 := hUlen
        change (U.filter (fun u => decide (degIn G U u ≥ 3))).length ≤ 1 at hcnt1
        have hev : (sumNat (degIn G U) (U.filter (fun u => decide (degIn G U u ≥ 3))) +
                    sumNat (degIn G U) (U.filter (fun u => !decide (degIn G U u ≥ 3)))) % 2 = 0 := by
          rw [← hsp]; exact hsum_even
        rw [hsp]
        omega
      -- Helper to extract all 5 distinct vertices of U
      have hU_5 : ∃ v0 v1 v2 v3 v4 : Fin N,
          v0 ∈ U ∧ v1 ∈ U ∧ v2 ∈ U ∧ v3 ∈ U ∧ v4 ∈ U ∧
          v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧
          v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
          (∀ x ∈ U, x ∈ [v0, v1, v2, v3, v4]) := by
        cases hU : U with
        | nil => rw [hU] at hUlen; simp at hUlen
        | cons v0 r1 => cases r1 with
        | nil => rw [hU] at hUlen; simp at hUlen
        | cons v1 r2 => cases r2 with
        | nil => rw [hU] at hUlen; simp at hUlen
        | cons v2 r3 => cases r3 with
        | nil => rw [hU] at hUlen; simp at hUlen
        | cons v3 r4 => cases r4 with
        | nil => rw [hU] at hUlen; simp at hUlen
        | cons v4 r5 => cases r5 with
        | cons _ _ => rw [hU] at hUlen; simp at hUlen
        | nil =>
          have hnd := listU_nodup N 5
          change U.Nodup at hnd
          rw [hU] at hnd
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
          exact ⟨v0, v1, v2, v3, v4,
            by simp, by simp, by simp, by simp, by simp,
            hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2,
            hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2, hnd.2.2.1.1, hnd.2.2.1.2, hnd.2.2.2,
            fun x hx => hx⟩
      -- Every 5-vertex graph with sum_deg = 10 and max_deg ≤ 3 and #{deg≥3} ≤ 1 has a P_5!
      by_cases hex3 : ∃ u ∈ U, degIn G U u = 3
      · obtain ⟨u, huU, hu3⟩ := hex3
        -- Let a, b, c be u's 3 neighbors in U, z its unique non-neighbor
        have hNu_len : (nbhdIn G U u).length = 3 := hu3
        let Z := U.filter (fun x => decide (x ≠ u ∧ G u x = false))
        have hZ_len : Z.length = 1 := by
          have h1 := filter_length_add_not (fun x => decide (x = u)) U
          have h2 : (U.filter (fun x => decide (x = u))).length = 1 := by
            have ha : (U.filter (fun x => decide (x = u))).length ≤ 1 := by
              apply nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [u])
              intro x hx; simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.2
            have hb : 1 ≤ (U.filter (fun x => decide (x = u))).length := by
              have hu_m : u ∈ U.filter (fun x => decide (x = u)) := List.mem_filter.mpr ⟨huU, by simp⟩
              exact List.length_pos_of_mem hu_m
            omega
          have h3 := filter_length_add_not (fun x => G u x) (U.filter (fun x => !decide (x = u)))
          have h4 : ((U.filter (fun x => !decide (x = u))).filter (fun x => G u x)).length = 3 := by
            rw [List.filter_filter]
            have heq := filter_length_eq_of_iff (xs := U) (p := fun x => G u x && !decide (x = u))
              (q := fun x => x != u && G u x) (fun x _ => by by_cases h : x = u <;> simp [h])
            rw [heq]; exact hu3
          have h5 : ((U.filter (fun x => !decide (x = u))).filter (fun x => !G u x)).length = Z.length := by
            rw [List.filter_filter]
            exact filter_length_eq_of_iff (fun x _ => by by_cases h : x = u <;> cases G u x <;> simp [h])
          omega
        cases hNul : nbhdIn G U u with
        | nil => rw [hNul] at hNu_len; simp at hNu_len
        | cons a r1 => cases r1 with
        | nil => rw [hNul] at hNu_len; simp at hNu_len
        | cons b r2 => cases r2 with
        | nil => rw [hNul] at hNu_len; simp at hNu_len
        | cons c r3 => cases r3 with
        | cons _ _ => rw [hNul] at hNu_len; simp at hNu_len
        | nil =>
          cases hZl : Z with
          | nil => rw [hZl] at hZ_len; simp at hZ_len
          | cons z r4 => cases r4 with
          | cons _ _ => rw [hZl] at hZ_len; simp at hZ_len
          | nil =>
            have hndN : (nbhdIn G U u).Nodup := (listU_nodup N 5).filter _
            rw [hNul] at hndN
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hndN
            have hab := hndN.1.1; have hac := hndN.1.2; have hbc := hndN.2
            have ⟨haU, hau, hua⟩ := mem_nbhdIn.mp (show a ∈ nbhdIn G U u by rw [hNul]; simp)
            have ⟨hbU, hbu, hub⟩ := mem_nbhdIn.mp (show b ∈ nbhdIn G U u by rw [hNul]; simp)
            have ⟨hcU, hcu, huc⟩ := mem_nbhdIn.mp (show c ∈ nbhdIn G U u by rw [hNul]; simp)
            have hz_info : z ∈ U ∧ z ≠ u ∧ G u z = false := by
              have := List.mem_filter.mp (show z ∈ Z by rw [hZl]; simp)
              exact ⟨this.1, by simpa using this.2⟩
            have hza : z ≠ a := fun h => by subst h; rw [hua] at hz_info; cases hz_info.2.2
            have hzb : z ≠ b := fun h => by subst h; rw [hub] at hz_info; cases hz_info.2.2
            have hzc : z ≠ c := fun h => by subst h; rw [huc] at hz_info; cases hz_info.2.2
            -- Any edge between z and x ∈ {a,b,c} forces the other two vertices in {a,b,c} to have NO edge to anything except u!
            have hdeg_from_z : ∀ x y w : Fin N, x ∈ U → y ∈ U → w ∈ U →
                x ≠ u → y ≠ u → w ≠ u → x ≠ y → x ≠ w → y ≠ w →
                z ≠ x → z ≠ y → z ≠ w →
                G u x = true → G u y = true → G u w = true →
                G z x = true → G y w = false ∧ G y x = false ∧ G y z = false ∧ G w x = false ∧ G w z = false := by
              intro x y w hx hy hw hxu hyu hwu hxy hxw hyw hzx hzy hzw hux huy huw hzx_e
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · cases h : G y w
                · rfl
                · exact False.elim (hno5 ⟨z, x, u, y, w, hz_info.1, hx, huU, hy, hw,
                  hzx, hz_info.2.1, hzy, hzw, hxu, hxy, hxw, hyu.symm, hwu.symm, hyw,
                  hzx_e, by rw [hsym]; exact hux, huy, h⟩)
              · cases h : G y x
                · rfl
                · exact False.elim (hno5 ⟨z, x, y, u, w, hz_info.1, hx, hy, huU, hw,
                  hzx, hzy, hz_info.2.1, hzw, hxy, hxu, hxw, hyu, hyw, hwu.symm,
                  hzx_e, by rw [hsym]; exact h, by rw [hsym]; exact huy, huw⟩)
              · cases h : G y z
                · rfl
                · exact False.elim (hno5 ⟨w, u, x, z, y, hw, huU, hx, hz_info.1, hy,
                  hwu, hxw.symm, hzw.symm, hyw.symm, hxu.symm, hz_info.2.1.symm, hyu.symm, hzx.symm, hxy, hzy,
                  by rw [hsym]; exact huw, hux, by rw [hsym]; exact hzx_e, by rw [hsym]; exact h⟩)
              · cases h : G w x
                · rfl
                · exact False.elim (hno5 ⟨z, x, w, u, y, hz_info.1, hx, hw, huU, hy,
                  hzx, hzw, hz_info.2.1, hzy, hxw, hxu, hxy, hwu, hyw.symm, hyu.symm,
                  hzx_e, by rw [hsym]; exact h, by rw [hsym]; exact huw, huy⟩)
              · cases h : G w z
                · rfl
                · exact False.elim (hno5 ⟨y, u, x, z, w, hy, huU, hx, hz_info.1, hw,
                  hyu, hxy.symm, hzy.symm, hyw, hxu.symm, hz_info.2.1.symm, hwu.symm, hzx.symm, hxw, hzw,
                  by rw [hsym]; exact huy, hux, by rw [hsym]; exact hzx_e, by rw [hsym]; exact h⟩)
            -- Compute sumNat (degIn G U) U directly over [u, a, b, c, z]
            have hperm_sum : sumNat (degIn G U) U =
                2 * ((if G a b then 1 else 0) + (if G a c then 1 else 0) + (if G b c then 1 else 0) +
                     (if G z a then 1 else 0) + (if G z b then 1 else 0) + (if G z c then 1 else 0) + 3) := by
              have hsub : ∀ x ∈ U, x ∈ [u, a, b, c, z] := fun x hx => by
                by_cases h1 : x = u; simp [h1]
                cases hgx : G u x
                · have : x ∈ Z := by simp [Z, List.mem_filter, hx, h1, hgx]
                  rw [hZl] at this; simp at this; simp [this]
                · have : x ∈ nbhdIn G U u := mem_nbhdIn.mpr ⟨hx, h1, hgx⟩
                  rw [hNul] at this; simp at this; rcases this with rfl | rfl | rfl <;> simp
              have hnd5 : ([u, a, b, c, z] : List (Fin N)).Nodup := by
                simp [hau.symm, hbu.symm, hcu.symm, hz_info.2.1.symm, hab, hac, hza.symm, hbc, hzb.symm, hzc.symm]
              have hsum_eq : ∀ f : Fin N → Nat, sumNat f U = sumNat f [u, a, b, c, z] := by
                intro f
                have perm_sum : ∀ (X Y : List (Fin N)), X.Nodup → Y.Nodup → (∀ x, x ∈ X ↔ x ∈ Y) → sumNat f X = sumNat f Y := by
                  intro X; induction X with
                  | nil => intro Y _ _ h; cases Y with | nil => rfl | cons y _ => exact absurd ((h y).mpr (by simp)) (by simp)
                  | cons x xs ih =>
                    intro Y hndX hndY hiff
                    have hxY := (hiff x).mp (by simp); have hndX' := List.nodup_cons.mp hndX
                    have her : ∀ Z : List (Fin N), x ∈ Z → Z.Nodup → sumNat f Z = f x + sumNat f (Z.erase x) := by
                      intro Z; induction Z with
                      | nil => intro h; cases h
                      | cons t ts iht =>
                        intro hxZ hndZ; by_cases htx : t = x
                        · subst htx; simp [List.erase_cons_head, sumNat]
                        · have hxts : x ∈ ts := (List.mem_cons.mp hxZ).resolve_left (Ne.symm htx)
                          have hert : (t :: ts).erase x = t :: ts.erase x := by simp [List.erase_cons, beq_false_of_ne htx]
                          rw [hert, sumNat, sumNat, iht hxts (List.nodup_cons.mp hndZ).2]; omega
                    rw [sumNat, her Y hxY hndY, ih (Y.erase x) hndX'.2 (hndY.erase x) (fun q => by
                      constructor
                      · intro hq; exact (List.mem_erase_of_ne (fun h => hndX'.1 (by subst h; exact hq))).mpr ((hiff q).mp (by simp [hq]))
                      · intro hq; have hqx : q ≠ x := fun h => hndY.not_mem_erase (by subst h; exact hq)
                        have := (hiff q).mpr (List.mem_of_mem_erase hq); simp [hqx] at this; exact this)]
                exact perm_sum U [u, a, b, c, z] (listU_nodup N 5) hnd5 (fun x => ⟨hsub x, fun hx => by
                  simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
                  · exact huU
                  · exact haU
                  · exact hbU
                  · exact hcU
                  · exact hz_info.1⟩)
              have hdeg_5 : ∀ v, degIn G U v = degIn G [u, a, b, c, z] v := fun v => by
                rw [degIn_eq_sum, degIn_eq_sum, hsum_eq]
              rw [hsum_eq (degIn G U)]
              simp only [sumNat, hdeg_5, degIn_eq_sum, bne_self_eq_false, Bool.false_and, ↓reduceIte, hirr, Bool.and_false,
                hau, hbu, hcu, Ne.symm hau, Ne.symm hbu, Ne.symm hcu, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc,
                hz_info.2.1, Ne.symm hz_info.2.1, hza, hzb, hzc, Ne.symm hza, Ne.symm hzb, Ne.symm hzc,
                bne_iff_ne, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
                hua, hub, huc, hz_info.2.2,
                show G a u = true by rw [hsym]; exact hua,
                show G b u = true by rw [hsym]; exact hub,
                show G c u = true by rw [hsym]; exact huc,
                show G z u = false by rw [hsym]; exact hz_info.2.2,
                show G b a = G a b by rw [hsym],
                show G c a = G a c by rw [hsym],
                show G c b = G b c by rw [hsym],
                show G a z = G z a by rw [hsym],
                show G b z = G z b by rw [hsym],
                show G c z = G z c by rw [hsym]]
              cases G a b <;> cases G a c <;> cases G b c <;> cases G z a <;> cases G z b <;> cases G z c <;>
                simp [hau, hbu, hcu, Ne.symm hau, Ne.symm hbu, Ne.symm hcu,
                      hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc,
                      hz_info.2.1, Ne.symm hz_info.2.1, hza, hzb, hzc, Ne.symm hza, Ne.symm hzb, Ne.symm hzc]
            rw [hperm_sum] at hsum_ge10
            cases hza_e : G z a
            · cases hzb_e : G z b
              · cases hzc_e : G z c
                · -- z isolated: sum ≥ 10 means at least 2 of {ab, ac, bc} are true, so some x ∈ {a,b,c} has deg(x) ≥ 3 = deg(u), contradicting hcnt1!
                  simp only [hza_e, hzb_e, hzc_e, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsum_ge10
                  have hex_deg3 : ∃ x ∈ [a, b, c], x ≠ u ∧ degIn G U x ≥ 3 := by
                    cases hab_e : G a b <;> cases hac_e : G a c <;> cases hbc_e : G b c
                    · simp only [hab_e, hac_e, hbc_e, Bool.false_eq_true, ↓reduceIte] at hsum_ge10; omega
                    · simp only [hab_e, hac_e, hbc_e, Bool.false_eq_true, ↓reduceIte] at hsum_ge10; omega
                    · simp only [hab_e, hac_e, hbc_e, Bool.false_eq_true, ↓reduceIte] at hsum_ge10; omega
                    · refine ⟨c, by simp, hcu, ?_⟩
                      exact nodup_len_le_of_subset (xs := [u, a, b]) (ys := nbhdIn G U c)
                        (by simp [Ne.symm hau, Ne.symm hbu, hab])
                        (fun x hx => by
                          simp at hx; rcases hx with rfl | rfl | rfl
                          · exact mem_nbhdIn.mpr ⟨huU, Ne.symm hcu, by rw [hsym]; exact huc⟩
                          · exact mem_nbhdIn.mpr ⟨haU, hac, by rw [hsym]; exact hac_e⟩
                          · exact mem_nbhdIn.mpr ⟨hbU, hbc, by rw [hsym]; exact hbc_e⟩)
                    · simp only [hab_e, hac_e, hbc_e, Bool.false_eq_true, ↓reduceIte] at hsum_ge10; omega
                    · refine ⟨b, by simp, hbu, ?_⟩
                      exact nodup_len_le_of_subset (xs := [u, a, c]) (ys := nbhdIn G U b)
                        (by simp [Ne.symm hau, Ne.symm hcu, hac])
                        (fun x hx => by
                          simp at hx; rcases hx with rfl | rfl | rfl
                          · exact mem_nbhdIn.mpr ⟨huU, Ne.symm hbu, by rw [hsym]; exact hub⟩
                          · exact mem_nbhdIn.mpr ⟨haU, hab, by rw [hsym]; exact hab_e⟩
                          · exact mem_nbhdIn.mpr ⟨hcU, Ne.symm hbc, hbc_e⟩)
                    · refine ⟨a, by simp, hau, ?_⟩
                      exact nodup_len_le_of_subset (xs := [u, b, c]) (ys := nbhdIn G U a)
                        (by simp [Ne.symm hbu, Ne.symm hcu, hbc])
                        (fun x hx => by
                          simp at hx; rcases hx with rfl | rfl | rfl
                          · exact mem_nbhdIn.mpr ⟨huU, Ne.symm hau, by rw [hsym]; exact hua⟩
                          · exact mem_nbhdIn.mpr ⟨hbU, Ne.symm hab, hab_e⟩
                          · exact mem_nbhdIn.mpr ⟨hcU, Ne.symm hac, hac_e⟩)
                    · refine ⟨a, by simp, hau, ?_⟩
                      exact nodup_len_le_of_subset (xs := [u, b, c]) (ys := nbhdIn G U a)
                        (by simp [Ne.symm hbu, Ne.symm hcu, hbc])
                        (fun x hx => by
                          simp at hx; rcases hx with rfl | rfl | rfl
                          · exact mem_nbhdIn.mpr ⟨huU, Ne.symm hau, by rw [hsym]; exact hua⟩
                          · exact mem_nbhdIn.mpr ⟨hbU, Ne.symm hab, hab_e⟩
                          · exact mem_nbhdIn.mpr ⟨hcU, Ne.symm hac, hac_e⟩)
                  obtain ⟨xd, hxd_in, hxd_ne, hxd3⟩ := hex_deg3
                  have hxdU : xd ∈ U := by simp at hxd_in; rcases hxd_in with rfl | rfl | rfl <;> assumption
                  have hge2 : 2 ≤ (U.filter (fun x => decide (degIn G U x ≥ 3))).length :=
                    nodup_len_le_of_subset (xs := [u, xd]) (ys := U.filter (fun x => decide (degIn G U x ≥ 3)))
                      (by simp [Ne.symm hxd_ne]) (fun x hx => by
                        simp at hx; rcases hx with rfl | rfl
                        · exact List.mem_filter.mpr ⟨huU, by simp [hu3]⟩
                        · exact List.mem_filter.mpr ⟨hxdU, by simp [hxd3]⟩)
                  omega
                · obtain ⟨h1, h2, h3, h4, h5⟩ := hdeg_from_z c a b hcU haU hbU hcu hau hbu (Ne.symm hac) (Ne.symm hbc) hab
                    hzc hza hzb huc hua hub hzc_e
                  rw [h1, h2, h4, hza_e, hzb_e, hzc_e] at hsum_ge10; simp at hsum_ge10
              · obtain ⟨h1, h2, h3, h4, h5⟩ := hdeg_from_z b a c hbU haU hcU hbu hau hcu (Ne.symm hab) hbc hac
                  hzb hza hzc hub hua huc hzb_e
                have hcb_f : G a c = false := h1
                have hba_f : G a b = false := h2
                have hbc_f : G b c = false := by rw [hsym]; exact h4
                have hzc_f : G z c = false := by rw [hsym]; exact h5
                rw [hba_f, hcb_f, hbc_f, hza_e, hzb_e, hzc_f] at hsum_ge10; simp at hsum_ge10
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hdeg_from_z a b c haU hbU hcU hau hbu hcu hab hac hbc
                hza hzb hzc hua hub huc hza_e
              have hzb_f : G z b = false := by rw [hsym]; exact h3
              have hzc_f : G z c = false := by rw [hsym]; exact h5
              have hab_f : G a b = false := by rw [hsym]; exact h2
              have hac_f : G a c = false := by rw [hsym]; exact h4
              rw [hab_f, hac_f, h1, hza_e, hzb_f, hzc_f] at hsum_ge10; simp at hsum_ge10
      · -- Every vertex in U has deg_U = 2 (since max ≤ 2 and sum = 10 on 5 vertices) => C_5 => P_5!
        have hall2 : ∀ v ∈ U, degIn G U v = 2 := by
          intro v hv
          have hv2 : degIn G U v ≤ 2 := by
            have := hall3 v hv
            have : degIn G U v ≠ 3 := fun h => hex3 ⟨v, hv, h⟩
            omega
          by_contra hne2
          have hv1 : degIn G U v ≤ 1 := by omega
          have hrem := sumNat_le_sumNat (xs := U.erase v) (f := degIn G U) (g := fun _ => 2)
            (fun x hx => by
              have hxU := List.mem_of_mem_erase hx
              have := hall3 x hxU
              have : degIn G U x ≠ 3 := fun h => hex3 ⟨x, hxU, h⟩
              omega)
          rw [sumNat_const] at hrem
          have hlen_er := List.length_erase_of_mem hv
          have her_sum : ∀ L : List (Fin N), v ∈ L → L.Nodup → sumNat (degIn G U) L = degIn G U v + sumNat (degIn G U) (L.erase v) := by
            intro L; induction L with
            | nil => intro h; nomatch h
            | cons t ts ih =>
              intro hmem hndL; by_cases htv : t = v
              · subst htv; simp [List.erase_cons_head, sumNat]
              · have hvts : v ∈ ts := (List.mem_cons.mp hmem).resolve_left (Ne.symm htv)
                have her : (t :: ts).erase v = t :: ts.erase v := by simp [List.erase_cons, beq_false_of_ne htv]
                rw [her, sumNat, sumNat, ih hvts (List.nodup_cons.mp hndL).2]; omega
          have := her_sum U hv (listU_nodup N 5)
          omega
        -- Take any v0 ∈ U, walk v0 - v1 - v2 - v3 - v4 (all distinct, because degree = 2 everywhere!)
        obtain ⟨v0, v1, v2, v3, v4, hv0, hv1, hv2, hv3, hv4, _, _, _, _, _, _, _, _, _, _, hcov⟩ := hU_5
        have pick_nbr : ∀ x ∈ U, ∀ forb : Fin N, ∃ y ∈ U, y ≠ x ∧ y ≠ forb ∧ G x y = true := by
          intro x hx forb
          by_contra hall; push_neg at hall
          have hle : degIn G U x ≤ 1 := by
            apply nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [forb])
            intro y hy; have ⟨hyU, hyx, hxy⟩ := mem_nbhdIn.mp hy
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_contra hyf; rw [hall y hyU hyx hyf] at hxy; cases hxy
          have := hall2 x hx; omega
        obtain ⟨a, haU, hav, _, hva⟩ := pick_nbr v0 hv0 v0
        obtain ⟨b, hbU, hba, hbv, hab⟩ := pick_nbr a haU v0
        obtain ⟨c, hcU, hcb, hca, hbc⟩ := pick_nbr b hbU a
        by_cases hcv : c = v0
        · -- Triangle v0 - a - b - v0: remaining two vertices x, y must have degree 2, impossible (only 1 edge between them)!
          have hbc_v0 : G b v0 = true := hcv ▸ hbc
          let R2 := U.filter (fun x => decide (x ≠ v0 ∧ x ≠ a ∧ x ≠ b))
          have hR2_len : R2.length = 2 := by
            have h1 := filter_length_add_not (fun x => decide (x = v0 ∨ x = a ∨ x = b)) U
            have h2 : (U.filter (fun x => decide (x = v0 ∨ x = a ∨ x = b))).length = 3 := by
              have ha' : (U.filter (fun x => decide (x = v0 ∨ x = a ∨ x = b))).length ≤ 3 :=
                nodup_len_le_of_subset (xs := U.filter (fun x => decide (x = v0 ∨ x = a ∨ x = b))) ((listU_nodup N 5).filter _) (ys := [v0, a, b])
                  (fun x hx => by
                    have h2 := (List.mem_filter.mp hx).2
                    simp only [decide_eq_true_eq] at h2
                    simp only [List.mem_cons, List.not_mem_nil, or_false]
                    exact h2)
              have hb' : 3 ≤ (U.filter (fun x => decide (x = v0 ∨ x = a ∨ x = b))).length :=
                nodup_len_le_of_subset (xs := [v0, a, b]) (by simp [hav.symm, hbv.symm, hba.symm])
                  (fun x hx => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl
                    · exact List.mem_filter.mpr ⟨hv0, by simp⟩
                    · exact List.mem_filter.mpr ⟨haU, by simp⟩
                    · exact List.mem_filter.mpr ⟨hbU, by simp⟩)
              omega
            have h3 : (U.filter (fun x => !decide (x = v0 ∨ x = a ∨ x = b))).length = R2.length :=
              filter_length_eq_of_iff (fun x _ => by by_cases h1 : x = v0 <;> by_cases h2 : x = a <;> by_cases h3 : x = b <;> simp [h1, h2, h3])
            omega
          cases hR2 : R2 with
          | nil => rw [hR2] at hR2_len; simp at hR2_len
          | cons x rest =>
            have hx_info : x ∈ U ∧ x ≠ v0 ∧ x ≠ a ∧ x ≠ b := by
              have := List.mem_filter.mp (show x ∈ R2 by rw [hR2]; simp)
              exact ⟨this.1, by simpa using this.2⟩
            -- x has degree 2, so x attaches to some t ∈ {v0, a, b}, giving t deg ≥ 3!
            have hxn : ∃ t ∈ [v0, a, b], G x t = true := by
              by_contra hall; push_neg at hall
              have hle : degIn G U x ≤ 1 := by
                have hsub := nodup_len_le_of_subset (xs := nbhdIn G U x) ((listU_nodup N 5).filter _) (ys := R2.erase x) (fun y hy => by
                  have ⟨hyU, hyx, hxy⟩ := mem_nbhdIn.mp hy
                  refine (List.mem_erase_of_ne hyx).mpr ?_
                  simp only [R2, List.mem_filter, decide_eq_true_eq]
                  refine ⟨hyU, ?_, ?_, ?_⟩
                  · intro h; rw [h] at hxy; rw [hall v0 (by simp)] at hxy; cases hxy
                  · intro h; rw [h] at hxy; rw [hall a (by simp)] at hxy; cases hxy
                  · intro h; rw [h] at hxy; rw [hall b (by simp)] at hxy; cases hxy)
                have hlen_er := List.length_erase_of_mem (show x ∈ R2 by rw [hR2]; simp)
                change (nbhdIn G U x).length ≤ (R2.erase x).length at hsub
                change (nbhdIn G U x).length ≤ 1
                omega
              have := hall2 x hx_info.1; omega
            obtain ⟨t, ht, hxt⟩ := hxn
            have ht3 : degIn G U t ≥ 3 := by
              simp at ht
              rcases ht with ht' | ht' | ht'
              · rw [ht']
                have := nodup_len_le_of_subset (xs := [a, b, x]) (ys := nbhdIn G U v0)
                  (by simp [Ne.symm hba, Ne.symm hx_info.2.2.1, Ne.symm hx_info.2.2.2])
                  (fun q hq => by
                    simp at hq
                    rcases hq with rfl | rfl | rfl
                    · exact mem_nbhdIn.mpr ⟨haU, hav, hva⟩
                    · exact mem_nbhdIn.mpr ⟨hbU, hbv, by rw [hsym]; exact hbc_v0⟩
                    · exact mem_nbhdIn.mpr ⟨hx_info.1, hx_info.2.1, by rw [hsym, ← ht']; exact hxt⟩)
                exact this
              · rw [ht']
                have := nodup_len_le_of_subset (xs := [v0, b, x]) (ys := nbhdIn G U a)
                  (by simp [Ne.symm hbv, Ne.symm hx_info.2.1, Ne.symm hx_info.2.2.2])
                  (fun q hq => by
                    simp at hq
                    rcases hq with rfl | rfl | rfl
                    · exact mem_nbhdIn.mpr ⟨hv0, Ne.symm hav, by rw [hsym]; exact hva⟩
                    · exact mem_nbhdIn.mpr ⟨hbU, hba, hab⟩
                    · exact mem_nbhdIn.mpr ⟨hx_info.1, hx_info.2.2.1, by rw [hsym, ← ht']; exact hxt⟩)
                exact this
              · rw [ht']
                have := nodup_len_le_of_subset (xs := [v0, a, x]) (ys := nbhdIn G U b)
                  (by simp [Ne.symm hav, Ne.symm hx_info.2.1, Ne.symm hx_info.2.2.1])
                  (fun q hq => by
                    simp at hq
                    rcases hq with rfl | rfl | rfl
                    · exact mem_nbhdIn.mpr ⟨hv0, Ne.symm hbv, hbc_v0⟩
                    · exact mem_nbhdIn.mpr ⟨haU, Ne.symm hba, by rw [hsym]; exact hab⟩
                    · exact mem_nbhdIn.mpr ⟨hx_info.1, hx_info.2.2.2, by rw [hsym, ← ht']; exact hxt⟩)
                exact this
            have := hall2 t (by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption); omega
        · -- Unique remaining vertex d ∈ U \ {v0, a, b, c}; c has a neighbor ≠ b, either d (giving P_5 v0-a-b-c-d!) or v0 (giving C_4 v0-a-b-c-v0, forcing d to attach to C_4 => deg 3!)
          let R1 := U.filter (fun x => decide (x ≠ v0 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c))
          have hR1_len : R1.length = 1 := by
            have h1 := filter_length_add_not (fun x => decide (x = v0 ∨ x = a ∨ x = b ∨ x = c)) U
            have h2 : (U.filter (fun x => decide (x = v0 ∨ x = a ∨ x = b ∨ x = c))).length = 4 := by
              have ha' : (U.filter (fun x => decide (x = v0 ∨ x = a ∨ x = b ∨ x = c))).length ≤ 4 := by
                apply nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [v0, a, b, c])
                intro x hx; simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.2
              have hb' : 4 ≤ (U.filter (fun x => decide (x = v0 ∨ x = a ∨ x = b ∨ x = c))).length :=
                nodup_len_le_of_subset (xs := [v0, a, b, c])
                  (by simp [Ne.symm hav, Ne.symm hbv, Ne.symm hcv, Ne.symm hba, Ne.symm hca, Ne.symm hcb])
                  (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [List.mem_filter, hv0, haU, hbU, hcU])
              omega
            have h3 : (U.filter (fun x => !decide (x = v0 ∨ x = a ∨ x = b ∨ x = c))).length = R1.length :=
              filter_length_eq_of_iff (fun x _ => by
                by_cases h1 : x = v0 <;> by_cases h2 : x = a <;> by_cases h3 : x = b <;> by_cases h4 : x = c <;> simp [h1, h2, h3, h4])
            omega
          cases hR1 : R1 with
          | nil => rw [hR1] at hR1_len; simp at hR1_len
          | cons d _ =>
            have hd_info : d ∈ U ∧ d ≠ v0 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
              have := List.mem_filter.mp (show d ∈ R1 by rw [hR1]; simp)
              exact ⟨this.1, by simpa using this.2⟩
            -- Pick neighbor e of c ≠ b
            obtain ⟨e, heU, hec, heb, hce⟩ := pick_nbr c hcU b
            by_cases hed : e = d
            · rw [hed] at hce
              exact hno5 ⟨v0, a, b, c, d, hv0, haU, hbU, hcU, hd_info.1,
                Ne.symm hav, Ne.symm hbv, Ne.symm hcv, Ne.symm hd_info.2.1,
                Ne.symm hba, Ne.symm hca, Ne.symm hd_info.2.2.1,
                Ne.symm hcb, Ne.symm hd_info.2.2.2.1, Ne.symm hd_info.2.2.2.2,
                hva, hab, hbc, hce⟩
            · -- e ∈ {v0, a}! Since d has deg = 2, d connects to some t ∈ {v0, a, b, c}
              have hdt : ∃ t ∈ [v0, a, b, c], G d t = true := by
                have hdg := hall2 d hd_info.1
                cases hnd : nbhdIn G U d with
                | nil =>
                  have : (nbhdIn G U d).length = 0 := by rw [hnd]; rfl
                  have : (nbhdIn G U d).length = 2 := hdg
                  omega
                | cons t _ =>
                  have ⟨htU, htd, hdt_e⟩ := mem_nbhdIn.mp (show t ∈ nbhdIn G U d by rw [hnd]; simp)
                  refine ⟨t, ?_, hdt_e⟩
                  by_cases h1 : t = v0; simp [h1]
                  by_cases h2 : t = a; simp [h2]
                  by_cases h3 : t = b; simp [h3]
                  by_cases h4 : t = c; simp [h4]
                  have htR1 : t ∈ R1 := by simp [R1, List.mem_filter, htU, h1, h2, h3, h4]
                  have hle := nodup_len_le_of_subset (xs := [d, t]) (ys := R1) (by simp [Ne.symm htd])
                    (fun q hq => by simp at hq; rcases hq with rfl | rfl; rw [hR1]; simp; exact htR1)
                  simp at hle; omega
              obtain ⟨t, ht, hdt_e⟩ := hdt
              have ht_mem : t = v0 ∨ t = a ∨ t = b ∨ t = c := by simpa using ht
              -- Note: every vertex of [v0, a, b, c] ALREADY has 2 neighbors in [v0, a, b, c] (since e ∈ {v0, a})!
              have hea_or_v : e = v0 ∨ e = a := by
                by_cases h1 : e = v0; exact Or.inl h1
                by_cases h2 : e = a; exact Or.inr h2
                have : e ∈ R1 := by simp [R1, List.mem_filter, heU, h1, h2, heb, hec]
                have := nodup_len_le_of_subset (xs := [d, e]) (ys := R1) (by simp [Ne.symm hed])
                  (fun q hq => by simp at hq; rcases hq with rfl | rfl; rw [hR1]; simp; exact this)
                simp at this; omega
              rcases hea_or_v with hev | hea
              · rw [hev] at hce
                -- C_4 = v0-a-b-c-v0, attaching d to any t yields P_5!
                rcases ht_mem with ht' | ht' | ht' | ht'
                · rw [ht'] at hdt_e
                  exact hno5 ⟨d, v0, a, b, c, hd_info.1, hv0, haU, hbU, hcU,
                    hd_info.2.1, hd_info.2.2.1, hd_info.2.2.2.1, hd_info.2.2.2.2,
                    Ne.symm hav, Ne.symm hbv, Ne.symm hcv, Ne.symm hba, Ne.symm hca, Ne.symm hcb, hdt_e, hva, hab, hbc⟩
                · rw [ht'] at hdt_e
                  exact hno5 ⟨d, a, v0, c, b, hd_info.1, haU, hv0, hcU, hbU,
                    hd_info.2.2.1, hd_info.2.1, hd_info.2.2.2.2, hd_info.2.2.2.1,
                    hav, Ne.symm hca, Ne.symm hba, Ne.symm hcv, Ne.symm hbv, hcb, hdt_e, by rw [hsym]; exact hva, by rw [hsym]; exact hce, by rw [hsym]; exact hbc⟩
                · rw [ht'] at hdt_e
                  exact hno5 ⟨d, b, a, v0, c, hd_info.1, hbU, haU, hv0, hcU,
                    hd_info.2.2.2.1, hd_info.2.2.1, hd_info.2.1, hd_info.2.2.2.2,
                    hba, hbv, Ne.symm hcb, hav, Ne.symm hca, Ne.symm hcv, hdt_e, by rw [hsym]; exact hab, by rw [hsym]; exact hva, by rw [hsym]; exact hce⟩
                · rw [ht'] at hdt_e
                  exact hno5 ⟨d, c, b, a, v0, hd_info.1, hcU, hbU, haU, hv0,
                    hd_info.2.2.2.2, hd_info.2.2.2.1, hd_info.2.2.1, hd_info.2.1,
                    hcb, hca, hcv, hba, hbv, hav, hdt_e, by rw [hsym]; exact hbc, by rw [hsym]; exact hab, by rw [hsym]; exact hva⟩
              · rw [hea] at hce
                -- e = a: a has neighbors v0, b, c => deg(a) ≥ 3!
                have ha3 : degIn G U a ≥ 3 := nodup_len_le_of_subset (xs := [v0, b, c]) (ys := nbhdIn G U a)
                  (by simp [Ne.symm hbv, Ne.symm hcv, Ne.symm hcb])
                  (fun q hq => by
                    simp at hq
                    rcases hq with rfl | rfl | rfl
                    · exact mem_nbhdIn.mpr ⟨hv0, Ne.symm hav, by rw [hsym]; exact hva⟩
                    · exact mem_nbhdIn.mpr ⟨hbU, hba, hab⟩
                    · exact mem_nbhdIn.mpr ⟨hcU, hca, by rw [hsym]; exact hce⟩)
                have ha2 := hall2 a haU; omega

theorem upper_d0_eq_5 {N : Nat} (hN : 0 < N) (hNle : N ≤ 22)
    {G : Fin N → Fin N → Bool}
    (hsym : ∀ u v, G u v = G v u) (hirr : ∀ u, G u u = false)
    (h0 : ∀ u : Fin N, G ⟨0, hN⟩ u = decide (1 ≤ u.val ∧ u.val ≤ 5))
    (hmin : ∀ v : Fin N, deg G v ≥ 5)
    (hno6 : ¬ HasC6 G) : False := by
  have hdlt : 5 < N := by
    have h1 := degIn_le_length_sub_one G (List.nodup_finRange N) (v := ⟨0, hN⟩) (by simp [allFin])
    have h2 := hmin ⟨0, hN⟩
    have h3 : (List.finRange N).length = N := List.length_finRange
    change degIn G (List.finRange N) ⟨0, hN⟩ ≥ 5 at h2
    omega
  let U := listU N 5
  let R := listR N 5
  have hUlen : U.length = 5 := listU_length hdlt
  have hRlen : R.length = N - 1 - 5 := listR_length hN hdlt
  have hr_le : N - 1 - 5 ≤ 16 := by omega
  rcases classify_H5 hN rfl hdlt hsym hirr h0 hno6 with hcase1 | hcase2 | hcase3
  · -- Case 1: ∑ deg_U ≤ 8, ∀ u, deg_U ≤ 3, #{deg_U ≥ 3} ≤ 1
    obtain ⟨hsum8, hmax3, hcnt1⟩ := hcase1
    obtain ⟨masks, cntM, singU, hmasks_nd, _, _, hm_prop, hmasks_disj,
            hC_ge_p, hA_ge_3q, h2pA_le, hsing_iff, hgot0, hgot1, hgotp, hgold⟩ :=
      golden_summary hN hdlt hsym hirr h0 hmin hno6
    dsimp only at hsing_iff hgot0 hgot1 hgotp
    let pM := masks.filter (fun m => popcountMask 5 m == 2)
    let qM := masks.filter (fun m => decide (popcountMask 5 m ≥ 3))
    let p := pM.length
    let C := sumNat cntM pM
    let q := qM.length
    let A := sumNat (popcountMask 5) qM
    have hC_ge_p' : C ≥ p := hC_ge_p
    have hA_ge_3q' : A ≥ 3 * q := hA_ge_3q
    have h2pA_le' : 2 * p + A ≤ 5 := h2pA_le
    have hC_zero_of_p0 : p = 0 → C = 0 := fun hp => by
      dsimp only [C]; rw [List.eq_nil_of_length_eq_zero hp]; rfl
    have hA_zero_of_q0 : q = 0 → A = 0 := fun hq => by
      dsimp only [A]; rw [List.eq_nil_of_length_eq_zero hq]; rfl
    have hgold' : 4 * singU.length + 3 * C + (5 * q - A) + ((C + q + singU.length) % 2) ≤ 16 := by
      have h_le : 4 * singU.length + 3 * C + (5 * q - A) + ((C + q + singU.length) % 2) ≤ N - 1 - 5 := hgold
      omega
    -- Every u ∈ U has need ≥ 1!
    let need2 := U.filter (fun u => decide (degIn G U u ≤ 2))
    have hneed2_ge : need2.length ≥ 4 := by
      have h1 := filter_length_add_not (fun u => decide (degIn G U u ≥ 3)) U
      have h2 : (U.filter (fun u => !decide (degIn G U u ≥ 3))).length = need2.length :=
        filter_length_eq_of_iff (fun u _ => by by_cases h : degIn G U u ≥ 3 <;> simp [h] <;> omega)
      change (U.filter (fun u => decide (degIn G U u ≥ 3))).length + (U.filter (fun u => !decide (degIn G U u ≥ 3))).length = U.length at h1
      have hcnt1' : (U.filter (fun u => decide (degIn G U u ≥ 3))).length ≤ 1 := hcnt1
      rw [h2, hUlen] at h1
      omega
    have need_sub : ∀ u ∈ U,
        (sumNat (fun m => if m.testBit (u.val - 1) then cntM m else 0) masks) < 4 - degIn G U u → u ∈ singU :=
      fun u hu hlt => (hsing_iff u hu).mp hlt
    -- Any u ∈ U NOT covered by any mask in masks lies in singU (since need ≥ 1)!
    -- Any u ∈ need2 NOT covered by any pair mask in pM lies in singU (since got ≤ 1 < 2 ≤ need)!
    let inP := U.filter (fun u => pM.any (fun m => m.testBit (u.val - 1)))
    have hinP_le : inP.length ≤ 2 * p := by
      have h1 : inP.length ≤ sumNat (fun m => (inP.filter (fun u => m.testBit (u.val - 1))).length) pM := by
        have hs : sumNat (fun m => (inP.filter (fun u => m.testBit (u.val - 1))).length) pM =
                  sumNat (fun u => sumNat (fun m => if m.testBit (u.val - 1) then 1 else 0) pM) inP := by
          conv => lhs; arg 1; ext m; rw [← sumNat_indicator_eq_filter_length]
          exact sumNat_swap _ _ _
        rw [hs]
        calc inP.length = sumNat (fun _ => 1) inP := by rw [sumNat_const]; omega
          _ ≤ _ := sumNat_le_sumNat (fun u hu => by
            have hany := (List.mem_filter.mp hu).2; rw [List.any_eq_true] at hany
            obtain ⟨m, hm, hb⟩ := hany
            have := sumNat_ge_single (fun m => if m.testBit (u.val - 1) then 1 else 0) hm
            simp [hb] at this; exact this)
      have h2 : sumNat (fun m => (inP.filter (fun u => m.testBit (u.val - 1))).length) pM ≤ 2 * p := by
        calc _ ≤ sumNat (fun _ => 2) pM := sumNat_le_sumNat (fun m hm => by
              have hpc2 : popcountMask 5 m = 2 := by simpa using (List.mem_filter.mp hm).2
              let f : Fin N → Fin 5 := fun u => if h : 1 ≤ u.val ∧ u.val ≤ 5 then ⟨u.val - 1, by omega⟩ else ⟨0, by omega⟩
              have hnd : ((inP.filter (fun u => m.testBit (u.val - 1))).map f).Nodup :=
                nodup_map_on (((listU_nodup N 5).filter _).filter _) (fun x hx y hy hxy => by
                  have hx' := mem_listU.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1
                  have hy' := mem_listU.mp (List.mem_filter.mp (List.mem_filter.mp hy).1).1
                  simp [f, hx', hy', Fin.ext_iff] at hxy; exact Fin.ext (by omega))
              have hle := nodup_len_le_of_subset hnd (ys := (List.finRange 5).filter (fun i => m.testBit i.val))
                (fun i hi => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
                  have ⟨huI, htb⟩ := List.mem_filter.mp hu
                  have hu' := mem_listU.mp (List.mem_filter.mp huI).1
                  simp [f, hu', htb])
              have hlen_m : ((inP.filter (fun u => m.testBit (u.val - 1))).map f).length = (inP.filter (fun u => m.testBit (u.val - 1))).length := List.length_map _
              change ((inP.filter (fun u => m.testBit (u.val - 1))).map f).length ≤ popcountMask 5 m at hle
              omega)
          _ = 2 * p := sumNat_const 2 pM
      omega
    -- Any u ∈ U outside both pM and qM is in singU; any u ∈ need2 outside pM is in singU
    have hsing_ge_out_all : singU.length + 2 * p + A ≥ 5 := by
      let outAll := U.filter (fun u => !masks.any (fun m => m.testBit (u.val - 1)))
      have hout_le : outAll.length ≤ singU.length := by
        apply nodup_len_le_of_subset ((listU_nodup N 5).filter _)
        intro u hu
        have ⟨huU, hnot⟩ := List.mem_filter.mp hu
        apply need_sub u huU
        rw [hgot0 u huU (fun ⟨m, hm, hb⟩ => by
          simp only [Bool.not_eq_true', List.any_eq_false] at hnot
          have := hnot m hm; simp [hb] at this)]
        have h3 : degIn G U u ≤ 3 := hmax3 u huU; omega
      have hsp := filter_length_add_not (fun u => masks.any (fun m => m.testBit (u.val - 1))) U
      have hinAll_le : (U.filter (fun u => masks.any (fun m => m.testBit (u.val - 1)))).length ≤ 2 * p + A := by
        have hsum_pop : sumNat (popcountMask 5) masks = 2 * p + A := by
          have := sumNat_filter_add_not (popcountMask 5) (fun m => popcountMask 5 m == 2) masks
          have hqeq : masks.filter (fun m => !(popcountMask 5 m == 2)) = qM := by
            apply List.filter_congr; intro m hm; have hge2 := (hm_prop m hm).1
            by_cases h2 : popcountMask 5 m = 2
            · simp [h2]
            · have hge3 : popcountMask 5 m ≥ 3 := by omega
              simp [h2, hge3]
          have hpeq : sumNat (popcountMask 5) pM = 2 * p := by
            rw [sumNat_congr (fun m hm => by simpa using (List.mem_filter.mp hm).2), sumNat_const]
          rw [hqeq, hpeq] at this; exact this
        rw [← hsum_pop]
        let inAll := U.filter (fun u => masks.any (fun m => m.testBit (u.val - 1)))
        have h1 : inAll.length ≤ sumNat (fun m => (inAll.filter (fun u => m.testBit (u.val - 1))).length) masks := by
          have hs : sumNat (fun m => (inAll.filter (fun u => m.testBit (u.val - 1))).length) masks =
                    sumNat (fun u => sumNat (fun m => if m.testBit (u.val - 1) then 1 else 0) masks) inAll := by
            conv => lhs; arg 1; ext m; rw [← sumNat_indicator_eq_filter_length]
            exact sumNat_swap _ _ _
          rw [hs]
          calc inAll.length = sumNat (fun _ => 1) inAll := by rw [sumNat_const]; omega
            _ ≤ _ := sumNat_le_sumNat (fun u hu => by
              have hany := (List.mem_filter.mp hu).2; rw [List.any_eq_true] at hany
              obtain ⟨m, hm, hb⟩ := hany
              have := sumNat_ge_single (fun m => if m.testBit (u.val - 1) then 1 else 0) hm
              simp [hb] at this; exact this)
        have h2 : sumNat (fun m => (inAll.filter (fun u => m.testBit (u.val - 1))).length) masks ≤
                  sumNat (popcountMask 5) masks :=
          sumNat_le_sumNat (fun m _ => by
            let f : Fin N → Fin 5 := fun u => if h : 1 ≤ u.val ∧ u.val ≤ 5 then ⟨u.val - 1, by omega⟩ else ⟨0, by omega⟩
            have hnd : ((inAll.filter (fun u => m.testBit (u.val - 1))).map f).Nodup :=
              nodup_map_on (((listU_nodup N 5).filter _).filter _) (fun x hx y hy hxy => by
                have hx' := mem_listU.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1
                have hy' := mem_listU.mp (List.mem_filter.mp (List.mem_filter.mp hy).1).1
                simp [f, hx', hy', Fin.ext_iff] at hxy; exact Fin.ext (by omega))
            have hle := nodup_len_le_of_subset hnd (ys := (List.finRange 5).filter (fun i => m.testBit i.val))
              (fun i hi => by
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
                have ⟨huI, htb⟩ := List.mem_filter.mp hu
                have hu' := mem_listU.mp (List.mem_filter.mp huI).1
                simp [f, hu', htb])
            have hlen_m : ((inAll.filter (fun u => m.testBit (u.val - 1))).map f).length = (inAll.filter (fun u => m.testBit (u.val - 1))).length := List.length_map _
            change ((inAll.filter (fun u => m.testBit (u.val - 1))).map f).length ≤ popcountMask 5 m at hle
            omega)
        exact Nat.le_trans h1 h2
      change (U.filter (fun u => masks.any (fun m => m.testBit (u.val - 1)))).length + outAll.length = U.length at hsp
      rw [hUlen] at hsp
      omega
    have hsing_ge_n2 : singU.length + 2 * p ≥ 4 := by
      let outP := need2.filter (fun u => !pM.any (fun m => m.testBit (u.val - 1)))
      have hsp := filter_length_add_not (fun u => pM.any (fun m => m.testBit (u.val - 1))) need2
      have hin_le : (need2.filter (fun u => pM.any (fun m => m.testBit (u.val - 1)))).length ≤ inP.length :=
        nodup_len_le_of_subset (((listU_nodup N 5).filter _).filter _)
          (fun u hu => by
            have ⟨huN2, hany⟩ := List.mem_filter.mp hu
            exact List.mem_filter.mpr ⟨(List.mem_filter.mp huN2).1, hany⟩)
      have hout_le : outP.length ≤ singU.length := by
        apply nodup_len_le_of_subset (xs := outP) ((listU_nodup N 5).filter _ |>.filter _) (ys := singU)
        intro u hu
        have ⟨huN2, hnotp⟩ := List.mem_filter.mp hu
        have ⟨huU, hud2⟩ := List.mem_filter.mp huN2
        have hud2' : degIn G U u ≤ 2 := by simpa using hud2
        apply need_sub u huU
        by_cases hqe : ∃ m ∈ qM, m.testBit (u.val - 1) = true
        · rw [hgot1 u huU hqe]; omega
        · rw [hgot0 u huU (fun ⟨m, hm, hb⟩ => by
            by_cases h2 : popcountMask 5 m = 2
            · simp only [Bool.not_eq_true', List.any_eq_false] at hnotp
              have := hnotp m (by simp [pM, List.mem_filter, hm, h2]); simp [hb] at this
            · exact hqe ⟨m, by simp [qM, List.mem_filter, hm]; have := (hm_prop m hm).1; omega, hb⟩)]; omega
      change (need2.filter (fun u => pM.any (fun m => m.testBit (u.val - 1)))).length + outP.length = need2.length at hsp
      omega
    -- If every m ∈ pM has cntM m = 1, then all ≥ 4 vertices in need2 are in singU!
    have hall_c1_sing : (∀ m ∈ pM, cntM m = 1) → singU.length ≥ 4 := fun hc1 => by
      have : need2.length ≤ singU.length := by
        apply nodup_len_le_of_subset ((listU_nodup N 5).filter _)
        intro u hu
        have ⟨huU, hud2⟩ := List.mem_filter.mp hu
        have hud2' : degIn G U u ≤ 2 := by simpa using hud2
        apply need_sub u huU
        by_cases hpe : ∃ m ∈ pM, m.testBit (u.val - 1) = true
        · obtain ⟨m, hm, hb⟩ := hpe; rw [hgotp u huU m hm hb, hc1 m hm]; omega
        · by_cases hqe : ∃ m ∈ qM, m.testBit (u.val - 1) = true
          · rw [hgot1 u huU hqe]; omega
          · rw [hgot0 u huU (fun ⟨m, hm, hb⟩ => by
              by_cases h2 : popcountMask 5 m = 2
              · exact hpe ⟨m, by simp [pM, List.mem_filter, hm, h2], hb⟩
              · exact hqe ⟨m, by simp [qM, List.mem_filter, hm]; have := (hm_prop m hm).1; omega, hb⟩)]; omega
      omega
    -- Helper: count of vertices of U covered by a single mask m with popcount 2 is 2
    have mask2_card : ∀ m ∈ pM, (U.filter (fun u => m.testBit (u.val - 1))).length = 2 := by
      intro m hm
      have hpc2 : popcountMask 5 m = 2 := by simpa using (List.mem_filter.mp hm).2
      let f : Fin N → Fin 5 := fun u => if h : 1 ≤ u.val ∧ u.val ≤ 5 then ⟨u.val - 1, by omega⟩ else ⟨0, by omega⟩
      have ha : (U.filter (fun u => m.testBit (u.val - 1))).length ≤ 2 := by
        have hnd : ((U.filter (fun u => m.testBit (u.val - 1))).map f).Nodup :=
          nodup_map_on ((listU_nodup N 5).filter _) (fun x hx y hy hxy => by
            have hx' := mem_listU.mp (List.mem_filter.mp hx).1
            have hy' := mem_listU.mp (List.mem_filter.mp hy).1
            simp [f, hx', hy', Fin.ext_iff] at hxy; exact Fin.ext (by omega))
        have hle := nodup_len_le_of_subset hnd (ys := (List.finRange 5).filter (fun i => m.testBit i.val))
          (fun i hi => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
            have ⟨huU, hb⟩ := List.mem_filter.mp hu
            have hu' := mem_listU.mp huU; simp [f, hu', hb])
        have hlen_m : ((U.filter (fun u => m.testBit (u.val - 1))).map f).length = (U.filter (fun u => m.testBit (u.val - 1))).length := List.length_map _
        change ((U.filter (fun u => m.testBit (u.val - 1))).map f).length ≤ popcountMask 5 m at hle
        omega
      have hb : 2 ≤ (U.filter (fun u => m.testBit (u.val - 1))).length := by
        let g : Fin 5 → Fin N := fun i => ⟨i.val + 1, by omega⟩
        have hnd : (((List.finRange 5).filter (fun i => m.testBit i.val)).map g).Nodup :=
          nodup_map_on ((List.nodup_finRange 5).filter _) (fun x _ y _ hxy => by
            have hv := congrArg Fin.val hxy; dsimp [g] at hv; exact Fin.ext (by omega))
        have hle := nodup_len_le_of_subset hnd (ys := U.filter (fun u => m.testBit (u.val - 1)))
          (fun u hu => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
            have htb := (List.mem_filter.mp hi).2
            exact List.mem_filter.mpr ⟨mem_listU.mpr ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩, by simpa [g] using htb⟩)
        have hlen_m : (((List.finRange 5).filter (fun i => m.testBit i.val)).map g).length = ((List.finRange 5).filter (fun i => m.testBit i.val)).length := List.length_map _
        change ((List.finRange 5).filter (fun i => m.testBit i.val)).length = 2 at hpc2
        omega
      omega
    -- Case split on (p, q) with 2*p + 3*q ≤ 5!
    have hpq_cases : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
    rcases hpq_cases with ⟨hp0, hq0⟩ | ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩ | ⟨hp1, hq1⟩ | ⟨hp2, hq0⟩
    · -- p=0, q=0: singU ≥ 5 => 20 ≤ 16
      have hC0 := hC_zero_of_p0 hp0
      have hA0 := hA_zero_of_q0 hq0
      omega
    · -- p=0, q=1: A ∈ {3,4,5}, singU ≥ 4; if A=5 and singU=4 then k_s=5 odd => 17 ≤ 16!
      have hC0 := hC_zero_of_p0 hp0
      omega
    · -- p=1, q=0: singU ≥ 3 => C=1 => all c=1 => singU ≥ 4 => 19 ≤ 16!
      have hA0 := hA_zero_of_q0 hq0
      have hC1 : C = 1 := by omega
      have hsing4 := hall_c1_sing (fun m hm => by
        cases hpm : pM with
        | nil => dsimp only [p] at hp1; rw [hpm] at hp1; simp at hp1
        | cons m0 r => cases r with
          | cons _ _ => dsimp only [p] at hp1; rw [hpm] at hp1; simp at hp1
          | nil =>
            change m ∈ pM at hm; rw [hpm] at hm; simp at hm; subst hm
            dsimp only [C] at hC1; rw [hpm] at hC1; simp [sumNat] at hC1; exact hC1)
      omega
    · -- p=1, q=1: A=3, singU ≥ 2. If C=1 => singU≥4. If C=2 and singU=2 => k_s = 2+1+2 = 5 (odd!) => 17 ≤ 16!
      have hA3 : A = 3 := by omega
      by_cases hC1 : C = 1
      · have hsing4 := hall_c1_sing (fun m hm => by
          cases hpm : pM with
          | nil => dsimp only [p] at hp1; rw [hpm] at hp1; simp at hp1
          | cons m0 r => cases r with
            | cons _ _ => dsimp only [p] at hp1; rw [hpm] at hp1; simp at hp1
            | nil =>
              change m ∈ pM at hm; rw [hpm] at hm; simp at hm; subst hm
              dsimp only [C] at hC1; rw [hpm] at hC1; simp [sumNat] at hC1; exact hC1)
        omega
      · omega
    · -- p=2, q=0: singU ≥ 1, C ∈ {2, 3, 4}
      cases hpm : pM with
      | nil => dsimp only [p] at hp2; rw [hpm] at hp2; simp at hp2
      | cons m1 r1 => cases r1 with
      | nil => dsimp only [p] at hp2; rw [hpm] at hp2; simp at hp2
      | cons m2 r2 => cases r2 with
      | cons _ _ => dsimp only [p] at hp2; rw [hpm] at hp2; simp at hp2
      | nil =>
        have hC_eq : C = cntM m1 + cntM m2 := by dsimp only [C]; rw [hpm]; simp [sumNat]
        have hm1p : m1 ∈ pM := by rw [hpm]; simp
        have hm2p : m2 ∈ pM := by rw [hpm]; simp
        have hc1_pos := (hm_prop m1 (List.mem_filter.mp hm1p).1).2.1
        have hc2_pos := (hm_prop m2 (List.mem_filter.mp hm2p).1).2.1
        have hm12_ne : m1 ≠ m2 := by
          have hnd : pM.Nodup := hmasks_nd.filter _; rw [hpm] at hnd; exact fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
        -- Helper: for a pair mask m with cntM m = 1, both its vertices lie in singU if deg ≤ 2!
        have pair_deg_lb : ∀ m ∈ pM, ∀ u ∈ U, m.testBit (u.val - 1) = true → u ∉ singU → degIn G U u ≥ 4 - cntM m := by
          intro m hm u hu hb hnot
          have := hsing_iff u hu
          have hge : sumNat (fun x => if x.testBit (u.val - 1) then cntM x else 0) masks ≥ 4 - degIn G U u := by
            by_contra hlt
            exact hnot (this.mp (Nat.lt_of_not_ge hlt))
          rw [hgotp u hu m hm hb] at hge
          omega
        by_cases hC2 : C = 2
        · have hc11 : cntM m1 = 1 := by omega
          have hc21 : cntM m2 = 1 := by omega
          have hsing4 := hall_c1_sing (fun m hm => by
            change m ∈ pM at hm; rw [hpm] at hm; simp at hm
            rcases hm with rfl | rfl <;> assumption)
          omega
        · by_cases hC3 : C = 3
          · -- One of m1, m2 has cntM = 1 => at least 2 vertices have got = 1, so at least 2 of U outside the cntM=2 pair lie in singU!
            -- Even sharper: the cntM=1 pair has 2 vertices; if both have deg≤2 both ∈ singU; if one has deg=3, still the 1 uncovered vertex ∈ singU,
            -- wait: #{deg=3} ≤ 1, so AT LEAST 1 of the cntM=1 pair is in singU, AND the 1 uncovered vertex is in singU => singU.length ≥ 2!
            have hsing2 : singU.length ≥ 2 := by
              have hsmall_m : (cntM m1 = 1) ∨ (cntM m2 = 1) := by omega
              let m_s := if cntM m1 = 1 then m1 else m2
              have hms_p : m_s ∈ pM := by by_cases h : cntM m1 = 1 <;> simp [m_s, h, hm1p, hm2p]
              have hms_c : cntM m_s = 1 := by by_cases h : cntM m1 = 1 <;> simp [m_s, h] <;> omega
              let ms_U := U.filter (fun u => m_s.testBit (u.val - 1))
              have hms_U2 := mask2_card m_s hms_p
              let out_U := U.filter (fun u => !m1.testBit (u.val - 1) && !m2.testBit (u.val - 1))
              have hout_ge1 : out_U.length ≥ 1 := by
                have hsp := filter_length_add_not (fun u => m1.testBit (u.val - 1) || m2.testBit (u.val - 1)) U
                have hcov_le : (U.filter (fun u => m1.testBit (u.val - 1) || m2.testBit (u.val - 1))).length ≤ 4 := by
                  have hsub : (U.filter (fun u => m1.testBit (u.val - 1) || m2.testBit (u.val - 1))).length ≤
                              (U.filter (fun u => m1.testBit (u.val - 1))).length + (U.filter (fun u => m2.testBit (u.val - 1))).length := by
                    have hle := nodup_len_le_of_subset (xs := U.filter (fun u => m1.testBit (u.val - 1) || m2.testBit (u.val - 1))) ((listU_nodup N 5).filter _)
                      (ys := U.filter (fun u => m1.testBit (u.val - 1)) ++ U.filter (fun u => m2.testBit (u.val - 1)))
                      (fun u hu => by
                        have ⟨huU, hor⟩ := List.mem_filter.mp hu
                        rw [Bool.or_eq_true] at hor
                        simp [List.mem_append, List.mem_filter, huU, hor])
                    simpa [List.length_append] using hle
                  have hm1_len := mask2_card m1 hm1p; have hm2_len := mask2_card m2 hm2p
                  omega
                have heq : (U.filter (fun u => !(m1.testBit (u.val - 1) || m2.testBit (u.val - 1)))).length = out_U.length :=
                  filter_length_eq_of_iff (fun u _ => by cases m1.testBit (u.val - 1) <;> cases m2.testBit (u.val - 1) <;> rfl)
                omega
              -- At least 1 vertex of ms_U has deg ≤ 2 (hence ∈ singU), and every vertex of out_U ∈ singU!
              have hms_s : ∃ x ∈ ms_U, x ∈ singU := by
                by_contra hall; push_neg at hall
                have hle2 : ms_U.length ≤ (U.filter (fun u => decide (degIn G U u ≥ 3))).length := by
                  apply nodup_len_le_of_subset ((listU_nodup N 5).filter _)
                  intro u hu
                  have ⟨huU, hb⟩ := List.mem_filter.mp hu
                  have hge := pair_deg_lb m_s hms_p u huU hb (hall u hu)
                  exact List.mem_filter.mpr ⟨huU, by simp; omega⟩
                have hcnt1' : (U.filter (fun u => decide (degIn G U u ≥ 3))).length ≤ 1 := hcnt1
                change ms_U.length = 2 at hms_U2
                omega
              obtain ⟨xs, hxs_m, hxs_s⟩ := hms_s
              cases ho : out_U with
              | nil => rw [ho] at hout_ge1; simp at hout_ge1
              | cons xo _ =>
                have ⟨hxoU, hxo_f⟩ := List.mem_filter.mp (show xo ∈ out_U by rw [ho]; simp)
                have ⟨hxo1, hxo2⟩ : m1.testBit (xo.val - 1) = false ∧ m2.testBit (xo.val - 1) = false := by
                  simpa [Bool.and_eq_true] using hxo_f
                have hxo_s : xo ∈ singU := need_sub xo hxoU (by
                  rw [hgot0 xo hxoU (fun ⟨m, hm, hb⟩ => by
                    have hge2 := (hm_prop m hm).1
                    have hmp' : m ∈ pM := by
                      by_cases h2 : popcountMask 5 m = 2
                      · exact List.mem_filter.mpr ⟨hm, by simp [h2]⟩
                      · have hmemq : m ∈ qM := List.mem_filter.mpr ⟨hm, by simp; omega⟩
                        have hpos : qM.length > 0 := List.length_pos_of_mem hmemq
                        change q > 0 at hpos; omega
                    rw [hpm] at hmp'; simp at hmp'
                    rcases hmp' with rfl | rfl
                    · rw [hxo1] at hb; cases hb
                    · rw [hxo2] at hb; cases hb)]
                  have h3 : degIn G U xo ≤ 3 := hmax3 xo hxoU; omega)
                have hne_xo : xs ≠ xo := by
                  intro heq; subst heq
                  have htb := (List.mem_filter.mp hxs_m).2
                  by_cases h : cntM m1 = 1 <;> simp [m_s, h, hxo1, hxo2] at htb
                have := nodup_len_le_of_subset (xs := [xs, xo]) (ys := singU) (by simp [hne_xo])
                  (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption)
                simp at this; exact this
            omega
          · -- C = 4! Must have singU.length = 1.
            have hA0 := hA_zero_of_q0 hq0
            have hC4 : C = 4 := by omega
            have hsing1 : singU.length = 1 := by omega
            -- {cntM m1, cntM m2} = {3, 1} impossible (else the cntM=1 pair has ≥ 1 vertex in singU plus uncovered vertex => singU ≥ 2)!
            -- {cntM m1, cntM m2} = {2, 2} forces all 4 vertices in pairs to have deg ≥ 2 => sum = 8 => k_s = 5 odd => 17 ≤ 16!
            have h22 : cntM m1 = 2 ∧ cntM m2 = 2 := by
              by_contra hne22
              have h31 : (cntM m1 = 1 ∧ cntM m2 = 3) ∨ (cntM m1 = 3 ∧ cntM m2 = 1) := by omega
              let m_s := if cntM m1 = 1 then m1 else m2
              have hms_p : m_s ∈ pM := by
                rcases h31 with ⟨h1, _⟩ | ⟨h1, _⟩
                · simp [m_s, h1, hm1p]
                · simp [m_s, h1, hm2p]
              have hms_c : cntM m_s = 1 := by
                rcases h31 with ⟨h1, _⟩ | ⟨h1, h2⟩
                · simp [m_s, h1]
                · simp [m_s, h1, h2]
              let ms_U := U.filter (fun u => m_s.testBit (u.val - 1))
              have hms_U2 := mask2_card m_s hms_p
              let out_U := U.filter (fun u => !m1.testBit (u.val - 1) && !m2.testBit (u.val - 1))
              have hout_ge1 : out_U.length ≥ 1 := by
                have hsp := filter_length_add_not (fun u => m1.testBit (u.val - 1) || m2.testBit (u.val - 1)) U
                have hsub : (U.filter (fun u => m1.testBit (u.val - 1) || m2.testBit (u.val - 1))).length ≤ 4 := by
                  have hle := nodup_len_le_of_subset (xs := U.filter (fun u => m1.testBit (u.val - 1) || m2.testBit (u.val - 1))) ((listU_nodup N 5).filter _)
                    (ys := U.filter (fun u => m1.testBit (u.val - 1)) ++ U.filter (fun u => m2.testBit (u.val - 1)))
                    (fun u hu => by
                      have ⟨huU, hor⟩ := List.mem_filter.mp hu; rw [Bool.or_eq_true] at hor
                      simp [List.mem_append, List.mem_filter, huU, hor])
                  have hm1_len := mask2_card m1 hm1p
                  have hm2_len := mask2_card m2 hm2p
                  simp only [List.length_append] at hle
                  omega
                have heq : (U.filter (fun u => !(m1.testBit (u.val - 1) || m2.testBit (u.val - 1)))).length = out_U.length :=
                  filter_length_eq_of_iff (fun u _ => by cases m1.testBit (u.val - 1) <;> cases m2.testBit (u.val - 1) <;> rfl)
                omega
              have hms_s : ∃ x ∈ ms_U, x ∈ singU := by
                by_contra hall; push_neg at hall
                have hle2 : ms_U.length ≤ (U.filter (fun u => decide (degIn G U u ≥ 3))).length := by
                  apply nodup_len_le_of_subset ((listU_nodup N 5).filter _)
                  intro u hu; have ⟨huU, hb⟩ := List.mem_filter.mp hu
                  have hge := pair_deg_lb m_s hms_p u huU hb (hall u hu)
                  simp [List.mem_filter, huU]; omega
                omega
              obtain ⟨xs, hxs_m, hxs_s⟩ := hms_s
              cases ho : out_U with
              | nil => rw [ho] at hout_ge1; simp at hout_ge1
              | cons xo _ =>
                have ⟨hxoU, hxo_f⟩ := List.mem_filter.mp (show xo ∈ out_U by rw [ho]; simp)
                have ⟨hxo1, hxo2⟩ : m1.testBit (xo.val - 1) = false ∧ m2.testBit (xo.val - 1) = false := by
                  simpa [Bool.and_eq_true] using hxo_f
                have hxo_s : xo ∈ singU := need_sub xo hxoU (by
                  rw [hgot0 xo hxoU (fun ⟨m, hm, hb⟩ => by
                    have hmp' : m ∈ pM := by simp [pM, List.mem_filter, hm]; have := (hm_prop m hm).1; omega
                    rw [hpm] at hmp'; simp at hmp'
                    rcases hmp' with rfl | rfl
                    · rw [hxo1] at hb; cases hb
                    · rw [hxo2] at hb; cases hb)]
                  have := hmax3 xo hxoU; omega)
                have hne_xo : xs ≠ xo := by
                  intro heq; subst heq; have htb := (List.mem_filter.mp hxs_m).2
                  rcases h31 with ⟨h1, _⟩ | ⟨h1, _⟩
                  · simp [m_s, h1, hxo1] at htb
                  · simp [m_s, h1, hxo2] at htb
                have := nodup_len_le_of_subset (xs := [xs, xo]) (ys := singU) (by simp [hne_xo])
                  (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption)
                simp at this; omega
            -- With {2, 2}, k_s = 4 + 0 + 1 = 5 (odd!), so 4*1 + 3*4 + 1 = 17 ≤ 16! Contradiction directly from hgold'!
            omega
  · -- Case 2: H contains K_{1,4} (hub adjacent to all 4 leaves, each leaf has deg_U ≤ 2, so need ≥ 2)!
    obtain ⟨hub, hhubU, hhub_all, hleaf2⟩ := hcase2
    let L := U.filter (fun u => decide (u ≠ hub))
    have hL_nd : L.Nodup := (listU_nodup N 5).filter _
    have hL_len : L.length = 4 := by
      have h1 := filter_length_add_not (fun u => decide (u = hub)) U
      have h2 : (U.filter (fun u => decide (u = hub))).length = 1 := by
        have ha : (U.filter (fun u => decide (u = hub))).length ≤ 1 := by
          apply nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [hub])
          intro x hx; simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.2
        have hb : 1 ≤ (U.filter (fun u => decide (u = hub))).length := by
          have hm : hub ∈ U.filter (fun u => decide (u = hub)) := List.mem_filter.mpr ⟨hhubU, by simp⟩
          exact List.length_pos_of_mem hm
        omega
      have h3 : (U.filter (fun u => !decide (u = hub))).length = L.length :=
        filter_length_eq_of_iff (fun x _ => by by_cases h : x = hub <;> simp [h])
      omega
    -- Sub-lemma 2a: NO w ∈ R can touch two distinct leaves a, b ∈ L!
    have no_two_leaves : ∀ w ∈ R, ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ (G w a = true ∧ G w b = true) := by
      intro w hw a ha b hb hab ⟨hwa, hwb⟩
      have haU := (List.mem_filter.mp ha).1; have hbU := (List.mem_filter.mp hb).1
      have hah : a ≠ hub := by simpa using (List.mem_filter.mp ha).2
      have hbh : b ≠ hub := by simpa using (List.mem_filter.mp hb).2
      have hc_ex : ∃ c ∈ L, c ≠ a ∧ c ≠ b := by
        by_contra hall; push_neg at hall
        have := nodup_len_le_of_subset hL_nd (ys := [a, b]) (fun x hx => by
          simp; by_cases h1 : x = a; exact Or.inl h1; exact Or.inr (hall x hx h1))
        simp at this; omega
      obtain ⟨c, hcL, hca, hcb⟩ := hc_ex
      have hcU := (List.mem_filter.mp hcL).1
      have hch : c ≠ hub := by simpa using (List.mem_filter.mp hcL).2
      have h0' : ∀ {x : Fin N}, x ∈ U → 1 ≤ x.val ∧ x.val ≤ 5 := mem_listU.mp
      have hw' := mem_listR.mp hw
      have := h0' hhubU; have := h0' haU; have := h0' hbU; have := h0' hcU
      -- C_6: 0 - c - hub - a - w - b - 0
      apply hno6
      refine ⟨⟨0, hN⟩, c, hub, a, w, b, ?_, ?_, ?_, hhub_all a haU hah, ?_, hwb, ?_⟩
      · unfold AllDistinct6
        refine ⟨?_, ?_, ?_, ?_, ?_, hch, hca, ?_, hcb, hah.symm, ?_, hbh.symm, ?_, hab, ?_⟩ <;>
          intro h <;> (have hv := congrArg Fin.val h; (try simp only [Fin.val_mk] at hv); omega)
      · rw [h0 c]; simp [‹1 ≤ c.val ∧ c.val ≤ 5›]
      · rw [hsym]; exact hhub_all c hcU hch
      · rw [hsym]; exact hwa
      · rw [hsym, h0 b]; simp [‹1 ≤ b.val ∧ b.val ≤ 5›]
    -- Every leaf a ∈ L has deg_R(a) ≥ 2!
    have hleaf_degR : ∀ a ∈ L, degIn G R a ≥ 2 := by
      intro a ha
      have haU := (List.mem_filter.mp ha).1
      have hah : a ≠ hub := by simpa using (List.mem_filter.mp ha).2
      have hsp := (deg_split_U_R hN hsym hirr h0).1 a haU
      have hm : deg G a ≥ 5 := hmin a
      have hl : degIn G U a ≤ 2 := hleaf2 a haU hah
      change deg G a = 1 + degIn G U a + degIn G R a at hsp; omega
    -- Sub-lemma 2b: NO w ∈ R can touch both hub and a leaf a ∈ L!
    have no_hub_leaf : ∀ w ∈ R, ∀ a ∈ L, ¬ (G w hub = true ∧ G w a = true) := by
      intro w hw a ha ⟨hwh, hwa⟩
      have haU := (List.mem_filter.mp ha).1
      have hah : a ≠ hub := by simpa using (List.mem_filter.mp ha).2
      -- No other w' ∈ R can touch hub and any b ≠ a in L (else 0-a-w-hub-w'-b-0 = C_6!)
      have no_other_hub_leaf : ∀ w' ∈ R, w' ≠ w → ∀ b ∈ L, b ≠ a → ¬ (G w' hub = true ∧ G w' b = true) := by
        intro w' hw' hww' b hb hba ⟨hw'h, hw'b⟩
        have hbU := (List.mem_filter.mp hb).1
        have hbh : b ≠ hub := by simpa using (List.mem_filter.mp hb).2
        have := mem_listU.mp hhubU; have := mem_listU.mp haU; have := mem_listU.mp hbU
        have := mem_listR.mp hw; have := mem_listR.mp hw'
        apply hno6
        refine ⟨⟨0, hN⟩, a, w, hub, w', b, ?_, ?_, ?_, hwh, ?_, hw'b, ?_⟩
        · unfold AllDistinct6
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hah, ?_, hba.symm, ?_, hww'.symm, ?_, ?_, hbh.symm, ?_⟩ <;>
            intro h <;> first | exact hba h | exact hba h.symm | exact hww' h | exact hww' h.symm |
                                (have hv := congrArg Fin.val h; (try simp only [Fin.val_mk] at hv); omega)
        · rw [h0 a]; simp [‹1 ≤ a.val ∧ a.val ≤ 5›]
        · rw [hsym]; exact hwa
        · rw [hsym]; exact hw'h
        · rw [hsym, h0 b]; simp [‹1 ≤ b.val ∧ b.val ≤ 5›]
      -- Pick second neighbor wa' ≠ w of a in R, and one neighbor wb ∈ R for each b ∈ L \ {a}
      have hex_a' : ∃ w' ∈ R, w' ≠ w ∧ G w' a = true := by
        have hdg := hleaf_degR a ha
        by_contra hall; push_neg at hall
        have hle : degIn G R a ≤ 1 := by
          apply nodup_len_le_of_subset ((listR_nodup N 5).filter _) (ys := [w]) (fun x hx => by
            have ⟨hxR, _, hax⟩ := mem_nbhdIn.mp hx
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_contra hxw; have := hall x hxR hxw; rw [hsym] at hax; rw [this] at hax; cases hax)
        omega
      obtain ⟨w', hw'R, hww', hw'a⟩ := hex_a'
      cases hLa : L.erase a with
      | nil => have := List.length_erase_of_mem ha; rw [hLa] at this; simp at this; omega
      | cons b1 r1 => cases r1 with
      | nil => have := List.length_erase_of_mem ha; rw [hLa] at this; simp at this; omega
      | cons b2 r2 => cases r2 with
      | nil => have := List.length_erase_of_mem ha; rw [hLa] at this; simp at this; omega
      | cons b3 r3 => cases r3 with
      | cons _ _ => have := List.length_erase_of_mem ha; rw [hLa] at this; simp at this; omega
      | nil =>
        have hndLa := hL_nd.erase a; rw [hLa] at hndLa
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hndLa
        have h12 := hndLa.1.1; have h13 := hndLa.1.2; have h23 := hndLa.2
        have hinfo : ∀ b, b ∈ [b1, b2, b3] → b ∈ L ∧ b ≠ a := fun b hb => by
          have hbE : b ∈ L.erase a := by rw [hLa]; simp at hb ⊢; exact hb
          exact ⟨List.mem_of_mem_erase hbE, fun h => hL_nd.not_mem_erase (h ▸ hbE)⟩
        have pick_b : ∀ b, b ∈ L → b ≠ a → ∃ wb ∈ R, G wb b = true ∧ (∀ u ∈ U, G wb u = true → u = b) := by
          intro b hbL hba
          have hdg := hleaf_degR b hbL
          have hbU := (List.mem_filter.mp hbL).1
          cases hnb : nbhdIn G R b with
          | nil =>
            have : (nbhdIn G R b).length = 0 := by rw [hnb]; rfl
            have : (nbhdIn G R b).length ≥ 2 := hdg
            omega
          | cons wb rest =>
            -- pick wb ≠ w (if wb = w, contradiction since w touches a ≠ b!)
            have ⟨hwbR, _, hbw⟩ := mem_nbhdIn.mp (show wb ∈ nbhdIn G R b by rw [hnb]; simp)
            have hwb_b : G wb b = true := by rw [hsym]; exact hbw
            have hwbw : wb ≠ w := fun heq => by
              rw [heq] at hwb_b; exact no_two_leaves w hw b hbL a ha hba ⟨hwb_b, hwa⟩
            refine ⟨wb, hwbR, hwb_b, fun u huU hwbu => ?_⟩
            by_cases huh : u = hub
            · subst huh; exact False.elim (no_other_hub_leaf wb hwbR hwbw b hbL hba ⟨hwbu, hwb_b⟩)
            · by_contra hub'
              exact no_two_leaves wb hwbR b hbL u (by simp [L, List.mem_filter, huU, huh]) (Ne.symm hub') ⟨hwb_b, hwbu⟩
        obtain ⟨hb1L, h1a⟩ := hinfo b1 (by simp)
        obtain ⟨hb2L, h2a⟩ := hinfo b2 (by simp)
        obtain ⟨hb3L, h3a⟩ := hinfo b3 (by simp)
        obtain ⟨w1, hw1R, hw1b, hw1o⟩ := pick_b b1 hb1L h1a
        obtain ⟨w2, hw2R, hw2b, hw2o⟩ := pick_b b2 hb2L h2a
        obtain ⟨w3, hw3R, hw3b, hw3o⟩ := pick_b b3 hb3L h3a
        -- All 5 vertices [w, w', w1, w2, w3] are distinct and satisfy golden_disjoint_r with cost ≥ 3+3+4+4+4 = 18 > 16!
        have hw_only : ∀ u ∈ U, G w u = true → u = hub ∨ u = a := fun u hu hwu => by
          by_cases huh : u = hub; exact Or.inl huh
          by_cases hua : u = a; exact Or.inr hua
          exact False.elim (no_two_leaves w hw a ha u (by simp [L, List.mem_filter, hu, huh]) (Ne.symm hua) ⟨hwa, hwu⟩)
        have hw'_only : ∀ u ∈ U, G w' u = true → u = hub ∨ u = a := fun u hu hwu => by
          by_cases huh : u = hub; exact Or.inl huh
          by_cases hua : u = a; exact Or.inr hua
          exact False.elim (no_two_leaves w' hw'R a ha u (by simp [L, List.mem_filter, hu, huh]) (Ne.symm hua) ⟨hw'a, hwu⟩)
        have hS5_nd : ([w, w', w1, w2, w3] : List (Fin N)).Nodup := by
          have ne_ww' : w ≠ w' := hww'.symm
          have ne_wb : ∀ wb b, G wb b = true → b ∈ L → b ≠ a → wb ≠ w ∧ wb ≠ w' := by
            intro wb b hwb hbL hba
            exact ⟨fun h => by rw [h] at hwb; exact no_two_leaves w hw a ha b hbL (Ne.symm hba) ⟨hwa, hwb⟩,
                   fun h => by rw [h] at hwb; exact no_two_leaves w' hw'R a ha b hbL (Ne.symm hba) ⟨hw'a, hwb⟩⟩
          have ⟨h1w, h1w'⟩ := ne_wb w1 b1 hw1b hb1L h1a
          have ⟨h2w, h2w'⟩ := ne_wb w2 b2 hw2b hb2L h2a
          have ⟨h3w, h3w'⟩ := ne_wb w3 b3 hw3b hb3L h3a
          have hne12 : w1 ≠ w2 := fun h => by subst h; exact h12 (hw1o b2 (List.mem_filter.mp hb2L).1 hw2b).symm
          have hne13 : w1 ≠ w3 := fun h => by subst h; exact h13 (hw1o b3 (List.mem_filter.mp hb3L).1 hw3b).symm
          have hne23 : w2 ≠ w3 := fun h => by subst h; exact h23 (hw2o b3 (List.mem_filter.mp hb3L).1 hw3b).symm
          simp [ne_ww', Ne.symm h1w, Ne.symm h2w, Ne.symm h3w, Ne.symm h1w', Ne.symm h2w', Ne.symm h3w', hne12, hne13, hne23]
        have hS5_pair : ∀ x ∈ ([w, w', w1, w2, w3] : List (Fin N)), ∀ y ∈ ([w, w', w1, w2, w3] : List (Fin N)), x ≠ y →
            ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ G x u1 = true ∧ G y u2 = true := by
          have haU' := (List.mem_filter.mp ha).1
          have hb1U := (List.mem_filter.mp hb1L).1; have hb2U := (List.mem_filter.mp hb2L).1; have hb3U := (List.mem_filter.mp hb3L).1
          have hb1h : b1 ≠ hub := by simpa using (List.mem_filter.mp hb1L).2
          have hb2h : b2 ≠ hub := by simpa using (List.mem_filter.mp hb2L).2
          have hb3h : b3 ≠ hub := by simpa using (List.mem_filter.mp hb3L).2
          intro x hx y hy hxy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          all_goals first | exact absurd rfl hxy |
            exact ⟨hub, hhubU, a, haU', Ne.symm hah, hwh, hw'a⟩ |
            exact ⟨a, haU', hub, hhubU, hah, hw'a, hwh⟩ |
            exact ⟨a, haU', b1, hb1U, Ne.symm h1a, hwa, hw1b⟩ |
            exact ⟨a, haU', b2, hb2U, Ne.symm h2a, hwa, hw2b⟩ |
            exact ⟨a, haU', b3, hb3U, Ne.symm h3a, hwa, hw3b⟩ |
            exact ⟨b1, hb1U, a, haU', h1a, hw1b, hwa⟩ |
            exact ⟨b2, hb2U, a, haU', h2a, hw2b, hwa⟩ |
            exact ⟨b3, hb3U, a, haU', h3a, hw3b, hwa⟩ |
            exact ⟨a, haU', b1, hb1U, Ne.symm h1a, hw'a, hw1b⟩ |
            exact ⟨a, haU', b2, hb2U, Ne.symm h2a, hw'a, hw2b⟩ |
            exact ⟨a, haU', b3, hb3U, Ne.symm h3a, hw'a, hw3b⟩ |
            exact ⟨b1, hb1U, a, haU', h1a, hw1b, hw'a⟩ |
            exact ⟨b2, hb2U, a, haU', h2a, hw2b, hw'a⟩ |
            exact ⟨b3, hb3U, a, haU', h3a, hw3b, hw'a⟩ |
            exact ⟨b1, hb1U, b2, hb2U, h12, hw1b, hw2b⟩ |
            exact ⟨b1, hb1U, b3, hb3U, h13, hw1b, hw3b⟩ |
            exact ⟨b2, hb2U, b1, hb1U, Ne.symm h12, hw2b, hw1b⟩ |
            exact ⟨b2, hb2U, b3, hb3U, h23, hw2b, hw3b⟩ |
            exact ⟨b3, hb3U, b1, hb1U, Ne.symm h13, hw3b, hw1b⟩ |
            exact ⟨b3, hb3U, b2, hb2U, Ne.symm h23, hw3b, hw2b⟩
        have hgold := golden_disjoint_r hN hsym hirr h0 hmin hno6 [w, w', w1, w2, w3] hS5_nd
          (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) hS5_pair
        have hd_le2 : ∀ x, (∀ u ∈ U, G x u = true → u = hub ∨ u = a) → degIn G U x ≤ 2 := fun x hx =>
          nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [hub, a])
            (fun u hu => by simp; exact hx u (mem_nbhdIn.mp hu).1 (mem_nbhdIn.mp hu).2.2)
        have hd_le1 : ∀ x b, (∀ u ∈ U, G x u = true → u = b) → degIn G U x ≤ 1 := fun x b hx =>
          nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [b])
            (fun u hu => by simp; exact hx u (mem_nbhdIn.mp hu).1 (mem_nbhdIn.mp hu).2.2)
        have hw_le : degIn G U w ≤ 2 := hd_le2 w hw_only
        have hw'_le : degIn G U w' ≤ 2 := hd_le2 w' hw'_only
        have hw1_le : degIn G U w1 ≤ 1 := hd_le1 w1 b1 hw1o
        have hw2_le : degIn G U w2 ≤ 1 := hd_le1 w2 b2 hw2o
        have hw3_le : degIn G U w3 ≤ 1 := hd_le1 w3 b3 hw3o
        have hgold_n : (5 - degIn G U w) + ((5 - degIn G U w') + ((5 - degIn G U w1) + ((5 - degIn G U w2) + ((5 - degIn G U w3) + 0)))) + 1 ≤ R.length := by
          simpa only [sumNat, List.length_cons, List.length_nil] using hgold
        omega
    -- Now EVERY neighbor in R of any leaf a ∈ L has N_U(w) = {a} exactly!
    have leaf_nbr_only : ∀ a ∈ L, ∀ w ∈ R, G w a = true → ∀ u ∈ U, G w u = true → u = a := by
      intro a ha w hw hwa u hu hwu
      by_cases huh : u = hub
      · subst huh; exact False.elim (no_hub_leaf w hw a ha ⟨hwu, hwa⟩)
      · by_contra hua
        exact no_two_leaves w hw a ha u (by simp [L, List.mem_filter, hu, huh]) (Ne.symm hua) ⟨hwa, hwu⟩
    -- Enumerate L = [a1, a2, a3, a4] and pick one w_i ∈ N_R(a_i) for each i!
    cases hLl : L with
    | nil => rw [hLl] at hL_len; simp at hL_len
    | cons a1 r1 => cases r1 with
    | nil => rw [hLl] at hL_len; simp at hL_len
    | cons a2 r2 => cases r2 with
    | nil => rw [hLl] at hL_len; simp at hL_len
    | cons a3 r3 => cases r3 with
    | nil => rw [hLl] at hL_len; simp at hL_len
    | cons a4 r4 => cases r4 with
    | cons _ _ => rw [hLl] at hL_len; simp at hL_len
    | nil =>
      rw [hLl] at hL_nd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hL_nd
      have ha12 := hL_nd.1.1; have ha13 := hL_nd.1.2.1; have ha14 := hL_nd.1.2.2
      have ha23 := hL_nd.2.1.1; have ha24 := hL_nd.2.1.2; have ha34 := hL_nd.2.2
      have pick_wi : ∀ a ∈ L, ∃ w ∈ R, G w a = true ∧ degIn G U w = 1 := by
        intro a ha
        have hdg := hleaf_degR a ha
        cases hn : nbhdIn G R a with
        | nil =>
          have : (nbhdIn G R a).length = 0 := by rw [hn]; rfl
          have : (nbhdIn G R a).length ≥ 2 := hdg
          omega
        | cons w _ =>
          have ⟨hwR, _, haw⟩ := mem_nbhdIn.mp (show w ∈ nbhdIn G R a by rw [hn]; simp)
          have hwa : G w a = true := by rw [hsym]; exact haw
          have h1 : degIn G U w ≤ 1 := nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [a])
            (fun u hu => by simp; exact leaf_nbr_only a ha w hwR hwa u (mem_nbhdIn.mp hu).1 (mem_nbhdIn.mp hu).2.2)
          have hge1 : degIn G U w ≥ 1 := by
            have := mem_listU.mp (List.mem_filter.mp ha).1; have := mem_listR.mp hwR
            have hmem : a ∈ nbhdIn G U w := mem_nbhdIn.mpr ⟨(List.mem_filter.mp ha).1,
              fun h => by have := congrArg Fin.val h; omega, hwa⟩
            exact List.length_pos_of_mem hmem
          exact ⟨w, hwR, hwa, by omega⟩
      have ha1L : a1 ∈ L := by rw [hLl]; simp
      have ha2L : a2 ∈ L := by rw [hLl]; simp
      have ha3L : a3 ∈ L := by rw [hLl]; simp
      have ha4L : a4 ∈ L := by rw [hLl]; simp
      obtain ⟨w1, hw1R, hw1a, hw1d⟩ := pick_wi a1 ha1L
      obtain ⟨w2, hw2R, hw2a, hw2d⟩ := pick_wi a2 ha2L
      obtain ⟨w3, hw3R, hw3a, hw3d⟩ := pick_wi a3 ha3L
      obtain ⟨w4, hw4R, hw4a, hw4d⟩ := pick_wi a4 ha4L
      have hne_w : ∀ a b wa wb, a ∈ L → b ∈ L → a ≠ b → wa ∈ R → wb ∈ R → G wa a = true → G wb b = true → wa ≠ wb :=
        fun a b wa wb ha hb hab _ hwb ea eb heq => by
          rw [heq] at ea; exact hab (leaf_nbr_only a ha wb hwb ea b (List.mem_filter.mp hb).1 eb).symm
      have hw12 := hne_w a1 a2 w1 w2 ha1L ha2L ha12 hw1R hw2R hw1a hw2a
      have hw13 := hne_w a1 a3 w1 w3 ha1L ha3L ha13 hw1R hw3R hw1a hw3a
      have hw14 := hne_w a1 a4 w1 w4 ha1L ha4L ha14 hw1R hw4R hw1a hw4a
      have hw23 := hne_w a2 a3 w2 w3 ha2L ha3L ha23 hw2R hw3R hw2a hw3a
      have hw24 := hne_w a2 a4 w2 w4 ha2L ha4L ha24 hw2R hw4R hw2a hw4a
      have hw34 := hne_w a3 a4 w3 w4 ha3L ha4L ha34 hw3R hw4R hw3a hw4a
      let S4 : List (Fin N) := [w1, w2, w3, w4]
      have hS4_nd : S4.Nodup := by simp [S4, hw12, hw13, hw14, hw23, hw24, hw34]
      have hS4_sub : ∀ w ∈ S4, w ∈ R := fun w hw => by
        simp [S4] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
      have hS4_pair : ∀ x ∈ S4, ∀ y ∈ S4, x ≠ y →
          ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ G x u1 = true ∧ G y u2 = true := by
        have h1U := (List.mem_filter.mp ha1L).1; have h2U := (List.mem_filter.mp ha2L).1
        have h3U := (List.mem_filter.mp ha3L).1; have h4U := (List.mem_filter.mp ha4L).1
        intro x hx y hy hxy
        simp only [S4, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy |
          exact ⟨a1, h1U, a2, h2U, ha12, hw1a, hw2a⟩ | exact ⟨a1, h1U, a3, h3U, ha13, hw1a, hw3a⟩ |
          exact ⟨a1, h1U, a4, h4U, ha14, hw1a, hw4a⟩ | exact ⟨a2, h2U, a1, h1U, Ne.symm ha12, hw2a, hw1a⟩ |
          exact ⟨a2, h2U, a3, h3U, ha23, hw2a, hw3a⟩ | exact ⟨a2, h2U, a4, h4U, ha24, hw2a, hw4a⟩ |
          exact ⟨a3, h3U, a1, h1U, Ne.symm ha13, hw3a, hw1a⟩ | exact ⟨a3, h3U, a2, h2U, Ne.symm ha23, hw3a, hw2a⟩ |
          exact ⟨a3, h3U, a4, h4U, ha34, hw3a, hw4a⟩ | exact ⟨a4, h4U, a1, h1U, Ne.symm ha14, hw4a, hw1a⟩ |
          exact ⟨a4, h4U, a2, h2U, Ne.symm ha24, hw4a, hw2a⟩ | exact ⟨a4, h4U, a3, h3U, Ne.symm ha34, hw4a, hw3a⟩
      have hgold := golden_disjoint_r hN hsym hirr h0 hmin hno6 S4 hS4_nd hS4_sub hS4_pair
      simp [S4, sumNat, hw1d, hw2d, hw3d, hw4d] at hgold
      -- Instantly kills N ≤ 21 (r ≤ 15)! Only r = 16 (N = 22) remains!
      have hr16 : R.length = 16 := by
        have hlenR : R.length = N - 1 - 5 := hRlen
        have hgoldR : (listR N 5).length = R.length := rfl
        have hd1 : degIn G (listU N 5) w1 = 1 := hw1d
        have hd2 : degIn G (listU N 5) w2 = 1 := hw2d
        have hd3 : degIn G (listU N 5) w3 = 1 := hw3d
        have hd4 : degIn G (listU N 5) w4 = 1 := hw4d
        omega
      -- For r = 16: equality forces |N_{R\S4}(w_i)| = 3 for all i, and R\S4 = ⨆ N_{R\S4}(w_i)!
      let RmS := R.filter (fun z => decide (z ∉ S4))
      have hRmS_len : RmS.length = 12 := by
        have h1 := filter_length_add_not (fun z => decide (z ∈ S4)) R
        have h2 : (R.filter (fun z => decide (z ∈ S4))).length = 4 := by
          have ha : (R.filter (fun z => decide (z ∈ S4))).length ≤ 4 := by
            apply nodup_len_le_of_subset ((listR_nodup N 5).filter _) (ys := S4)
            intro z hz; simp only [List.mem_filter, decide_eq_true_eq] at hz; exact hz.2
          have hb : 4 ≤ _ := nodup_len_le_of_subset hS4_nd (ys := R.filter (fun z => decide (z ∈ S4)))
            (fun z hz => by simp [List.mem_filter, hS4_sub z hz, hz])
          omega
        have h3 : (R.filter (fun z => !decide (z ∈ S4))).length = RmS.length :=
          filter_length_eq_of_iff (fun z _ => by by_cases h : z ∈ S4 <;> simp [h])
        change (R.filter (fun z => decide (z ∈ S4))).length + (R.filter (fun z => !decide (z ∈ S4))).length = R.length at h1
        omega
      -- Helper: no common neighbor in RmS between distinct w_i, w_j ∈ S4
      have no_common : ∀ x ∈ S4, ∀ y ∈ S4, x ≠ y → ∀ z ∈ RmS, G x z = true → G y z = true → False := by
        intro x hx y hy hxy z hz hxz hyz
        obtain ⟨u1, hu1, u2, hu2, h12, e1, e2⟩ := hS4_pair x hx y hy hxy
        have := mem_listU.mp hu1; have := mem_listU.mp hu2
        have := mem_listR.mp (hS4_sub x hx); have := mem_listR.mp (hS4_sub y hy)
        have hzR := (List.mem_filter.mp hz).1; have hzS : z ∉ S4 := by simpa using (List.mem_filter.mp hz).2
        have := mem_listR.mp hzR
        have hzx : z ≠ x := fun h => hzS (h ▸ hx); have hzy : z ≠ y := fun h => hzS (h ▸ hy)
        apply hno6
        refine ⟨⟨0, hN⟩, u1, x, z, y, u2, ?_, ?_, ?_, hxz, ?_, e2, ?_⟩
        · unfold AllDistinct6
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first | exact h12 | exact hxy | exact hzx | exact Ne.symm hzx | exact hzy | exact Ne.symm hzy |
                    (intro h; have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; omega) |
                    (intro h; have hv := congrArg Fin.val h; omega)
        · rw [h0 u1]; simp [‹1 ≤ u1.val ∧ u1.val ≤ 5›]
        · rw [hsym]; exact e1
        · rw [hsym]; exact hyz
        · rw [hsym, h0 u2]; simp [‹1 ≤ u2.val ∧ u2.val ≤ 5›]
      -- Each w_i has deg_S4(w_i) ≤ 1, so deg_RmS(w_i) ≥ 3; since ∑ deg_RmS ≤ 12, deg_RmS(w_i) = 3!
      have degRmS_ge3 : ∀ x ∈ S4, degIn G RmS x ≥ 3 := by
        intro x hx
        have hdegS_le1 : degIn G S4 x ≤ 1 := by
          by_contra hgt
          have hge2 : (nbhdIn G S4 x).length ≥ 2 := by unfold degIn nbhdIn at *; omega
          cases hn : nbhdIn G S4 x with
          | nil => rw [hn] at hge2; simp at hge2
          | cons y1 rest => cases rest with
          | nil => rw [hn] at hge2; simp at hge2
          | cons y2 _ =>
            have hndN : (nbhdIn G S4 x).Nodup := hS4_nd.filter (fun z => z != x && G x z)
            rw [hn] at hndN
            have hy12 : y1 ≠ y2 := by intro h; subst h; simp [List.nodup_cons] at hndN
            have ⟨hy1S, hy1x, hxy1⟩ := mem_nbhdIn.mp (show y1 ∈ nbhdIn G S4 x by rw [hn]; simp)
            have ⟨hy2S, hy2x, hxy2⟩ := mem_nbhdIn.mp (show y2 ∈ nbhdIn G S4 x by rw [hn]; simp)
            obtain ⟨u1, hu1, u2, hu2, h12, e1, e2⟩ := hS4_pair y1 hy1S y2 hy2S hy12
            have := mem_listU.mp hu1; have := mem_listU.mp hu2
            have := mem_listR.mp (hS4_sub y1 hy1S); have := mem_listR.mp (hS4_sub y2 hy2S)
            have := mem_listR.mp (hS4_sub x hx)
            apply hno6
            refine ⟨⟨0, hN⟩, u1, y1, x, y2, u2, ?_, ?_, ?_, ?_, hxy2, e2, ?_⟩
            · unfold AllDistinct6
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                intro h <;> first | exact h12 h | exact hy12 h | exact hy1x h | exact hy1x h.symm |
                                    exact hy2x h | exact hy2x h.symm |
                                    (have hv := congrArg Fin.val h; (try simp only [Fin.val_mk] at hv); omega)
            · rw [h0 u1]; simp [‹1 ≤ u1.val ∧ u1.val ≤ 5›]
            · rw [hsym]; exact e1
            · rw [hsym]; exact hxy1
            · rw [hsym, h0 u2]; simp [‹1 ≤ u2.val ∧ u2.val ≤ 5›]
        have hpart := degIn_partition G R S4 (fun z => decide (z ∈ S4)) x
          (fun z _ => ⟨fun h => by simpa using h, fun h => by simpa using h⟩)
          hS4_sub (listR_nodup N 5) hS4_nd
        have hRmS_eq : degIn G (R.filter (fun z => !decide (z ∈ S4))) x = degIn G RmS x := by
          unfold degIn; congr 1
        have hsp := (deg_split_U_R hN hsym hirr h0).2 x (hS4_sub x hx)
        have hdu : degIn G U x = 1 := by
          simp [S4] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hmx := hmin x
        change deg G x = degIn G U x + degIn G R x at hsp
        change degIn G R x = degIn G S4 x + degIn G (R.filter (fun z => !decide (z ∈ S4))) x at hpart
        omega
      have hw1_RmS_eq3 : degIn G RmS w1 = 3 := by
        have hsum_le := sum_pair_disjoint_le (fun x => nbhdIn G RmS x) RmS ((listR_nodup N 5).filter _)
          hS4_nd (fun _ _ => ((listR_nodup N 5).filter _).filter _)
          (fun _ _ z hz => (mem_nbhdIn.mp hz).1)
          (fun x hx y hy hxy z hz1 hz2 => no_common x hx y hy hxy z (mem_nbhdIn.mp hz1).1 (mem_nbhdIn.mp hz1).2.2 (mem_nbhdIn.mp hz2).2.2)
        have h1 := degRmS_ge3 w1 (by simp [S4])
        have h2 := degRmS_ge3 w2 (by simp [S4])
        have h3 := degRmS_ge3 w3 (by simp [S4])
        have h4 := degRmS_ge3 w4 (by simp [S4])
        simp only [S4, sumNat] at hsum_le
        change (nbhdIn G RmS w1).length + ((nbhdIn G RmS w2).length + ((nbhdIn G RmS w3).length + ((nbhdIn G RmS w4).length + 0))) ≤ RmS.length at hsum_le
        change (nbhdIn G RmS w1).length = 3
        change (nbhdIn G RmS w1).length ≥ 3 at h1
        change (nbhdIn G RmS w2).length ≥ 3 at h2
        change (nbhdIn G RmS w3).length ≥ 3 at h3
        change (nbhdIn G RmS w4).length ≥ 3 at h4
        omega
      -- Now pick a second neighbor z ≠ w1 of a1 in R!
      have hex_z : ∃ z ∈ R, z ≠ w1 ∧ G z a1 = true := by
        have hdg := hleaf_degR a1 ha1L
        by_contra hall; push_neg at hall
        have hle : degIn G R a1 ≤ 1 := by
          apply nodup_len_le_of_subset ((listR_nodup N 5).filter _) (ys := [w1]) (fun x hx => by
            have ⟨hxR, _, hax⟩ := mem_nbhdIn.mp hx
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_contra hxw; have := hall x hxR hxw; rw [hsym] at hax; rw [this] at hax; cases hax)
        omega
      obtain ⟨z, hzR, hzw1, hza1⟩ := hex_z
      have ha1U := (List.mem_filter.mp ha1L).1
      have ha1h : a1 ≠ hub := by simpa using (List.mem_filter.mp ha1L).2
      have hzu_1 : degIn G U z = 1 := by
        have hle : degIn G U z ≤ 1 := nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [a1])
          (fun u hu => by simp; exact leaf_nbr_only a1 ha1L z hzR hza1 u (mem_nbhdIn.mp hu).1 (mem_nbhdIn.mp hu).2.2)
        have hge : degIn G U z ≥ 1 := by
          have := mem_listU.mp ha1U; have := mem_listR.mp hzR
          have hmem : a1 ∈ nbhdIn G U z := mem_nbhdIn.mpr ⟨ha1U, fun h => by have := congrArg Fin.val h; omega, hza1⟩
          exact List.length_pos_of_mem hmem
        omega
      have hz_degR : degIn G R z ≥ 4 := by
        have hsp := (deg_split_U_R hN hsym hirr h0).2 z hzR
        have hmz := hmin z
        change deg G z = degIn G U z + degIn G R z at hsp
        omega
      -- z cannot be adjacent to w_k (k = 2, 3, 4) because 0 - hub - a_k - w_k - z - a1 - 0 is a C_6!
      have no_z_wk : ∀ ak wk, ak ∈ L → ak ≠ a1 → wk ∈ R → G wk ak = true → G z wk = false := by
        intro ak wk hakL haka hwkR hwkak
        cases hzwk : G z wk
        · rfl
        · have hakU := (List.mem_filter.mp hakL).1
          have hakh : ak ≠ hub := by simpa using (List.mem_filter.mp hakL).2
          have := mem_listU.mp hhubU; have := mem_listU.mp hakU; have := mem_listU.mp ha1U
          have := mem_listR.mp hwkR; have := mem_listR.mp hzR
          have hzwk_ne : z ≠ wk := fun h => by subst h; rw [hirr] at hzwk; cases hzwk
          exact False.elim (hno6 (by
            refine ⟨⟨0, hN⟩, hub, ak, wk, z, a1, ?_, ?_, hhub_all ak hakU hakh, ?_, ?_, hza1, ?_⟩
            · unfold AllDistinct6
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                first | exact hakh | exact Ne.symm hakh | exact haka | exact Ne.symm haka |
                        exact ha1h | exact Ne.symm ha1h | exact hzwk_ne | exact Ne.symm hzwk_ne |
                        (intro h; have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; omega) |
                        (intro h; have hv := congrArg Fin.val h; omega)
            · rw [h0 hub]; simp [‹1 ≤ hub.val ∧ hub.val ≤ 5›]
            · rw [hsym]; exact hwkak
            · rw [hsym]; exact hzwk
            · rw [hsym, h0 a1]; simp [‹1 ≤ a1.val ∧ a1.val ≤ 5›]))
      have hz_no_w2 := no_z_wk a2 w2 ha2L (Ne.symm ha12) hw2R hw2a
      have hz_no_w3 := no_z_wk a3 w3 ha3L (Ne.symm ha13) hw3R hw3a
      have hz_no_w4 := no_z_wk a4 w4 ha4L (Ne.symm ha14) hw4R hw4a
      -- z cannot be adjacent to any y ∈ N_RmS(w_k) (k = 2, 3, 4) because 0 - a1 - z - y - w_k - a_k - 0 is a C_6!
      have no_z_Nwk : ∀ ak wk, ak ∈ L → ak ≠ a1 → wk ∈ R → G wk ak = true →
          ∀ y ∈ RmS, G wk y = true → G z y = false := by
        intro ak wk hakL haka hwkR hwkak y hyRmS hwky
        cases hzy : G z y
        · rfl
        · have hakU := (List.mem_filter.mp hakL).1
          have hyR := (List.mem_filter.mp hyRmS).1
          have hyS : y ∉ S4 := by simpa using (List.mem_filter.mp hyRmS).2
          have := mem_listU.mp ha1U; have := mem_listU.mp hakU
          have := mem_listR.mp hzR; have := mem_listR.mp hyR; have := mem_listR.mp hwkR
          have hzy_ne : z ≠ y := fun h => by subst h; rw [hirr] at hzy; cases hzy
          -- Prove z ≠ wk directly via leaf_nbr_only
          have hzwk_ne' : z ≠ wk := fun h => by
            subst h; exact haka (leaf_nbr_only a1 ha1L z hzR hza1 ak hakU hwkak)
          have hywk_ne : y ≠ wk := fun h => by subst h; rw [hirr] at hwky; cases hwky
          exact False.elim (hno6 (by
            refine ⟨⟨0, hN⟩, a1, z, y, wk, ak, ?_, ?_, ?_, hzy, ?_, hwkak, ?_⟩
            · unfold AllDistinct6
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                first | exact haka | exact Ne.symm haka | exact hzy_ne | exact Ne.symm hzy_ne |
                        exact hzwk_ne' | exact Ne.symm hzwk_ne' | exact hywk_ne | exact Ne.symm hywk_ne |
                        (intro h; have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; omega) |
                        (intro h; have hv := congrArg Fin.val h; omega)
            · rw [h0 a1]; simp [‹1 ≤ a1.val ∧ a1.val ≤ 5›]
            · rw [hsym]; exact hza1
            · rw [hsym]; exact hwky
            · rw [hsym, h0 ak]; simp [‹1 ≤ ak.val ∧ ak.val ≤ 5›]))
      -- Since RmS = ⨆ N_RmS(w_i) (size 12 = 3+3+3+3), every y ∈ N_R(z) lies in {w1} ∪ N_RmS(w1)!
      -- Wait: if z ∈ N_RmS(w1), then N_R(z) ⊆ ({w1} ∪ N_RmS(w1)).erase z has size ≤ 3 < 4!
      -- If z ∉ N_RmS(w1): since z ∉ {w1, w2, w3, w4} (as z ≠ w1 and N_U(z)={a1}≠{a_k}), z ∈ RmS = ⨆ N_RmS(w_i),
      -- so z ∈ N_RmS(w_k) for some k ∈ {2,3,4}, contradicting no_z_wk!
      have hunion_eq : ∀ y ∈ RmS, G w1 y = true ∨ G w2 y = true ∨ G w3 y = true ∨ G w4 y = true := by
        intro y hy
        by_contra hnone; push_neg at hnone
        have hsub : sumNat (fun x => (nbhdIn G RmS x).length) S4 ≤ (RmS.erase y).length := by
          apply sum_pair_disjoint_le (fun x => nbhdIn G RmS x) (RmS.erase y) (((listR_nodup N 5).filter _).erase y)
            hS4_nd (fun _ _ => ((listR_nodup N 5).filter _).filter _)
            (fun x hx t ht => by
              have ⟨htR, _, hxt⟩ := mem_nbhdIn.mp ht
              refine (List.mem_erase_of_ne (fun h => by
                subst h; simp [S4] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · rw [hnone.1] at hxt; cases hxt
                · rw [hnone.2.1] at hxt; cases hxt
                · rw [hnone.2.2.1] at hxt; cases hxt
                · rw [hnone.2.2.2] at hxt; cases hxt)).mpr htR)
            (fun x hx y' hy' hxy t ht1 ht2 =>
              no_common x hx y' hy' hxy t (mem_nbhdIn.mp ht1).1 (mem_nbhdIn.mp ht1).2.2 (mem_nbhdIn.mp ht2).2.2)
        have h1 := degRmS_ge3 w1 (by simp [S4]); have h2 := degRmS_ge3 w2 (by simp [S4])
        have h3 := degRmS_ge3 w3 (by simp [S4]); have h4 := degRmS_ge3 w4 (by simp [S4])
        have hlen_er := List.length_erase_of_mem hy
        simp only [S4, sumNat, Nat.add_zero] at hsub
        change (nbhdIn G RmS w1).length ≥ 3 at h1
        change (nbhdIn G RmS w2).length ≥ 3 at h2
        change (nbhdIn G RmS w3).length ≥ 3 at h3
        change (nbhdIn G RmS w4).length ≥ 3 at h4
        omega
      have hz_RmS : z ∈ RmS := by
        have hz_notS : z ∉ S4 := by
          simp [S4]; refine ⟨hzw1, ?_, ?_, ?_⟩ <;> intro h <;> subst h
          · exact (Ne.symm ha12) (leaf_nbr_only a1 ha1L z hzR hza1 a2 (List.mem_filter.mp ha2L).1 hw2a)
          · exact (Ne.symm ha13) (leaf_nbr_only a1 ha1L z hzR hza1 a3 (List.mem_filter.mp ha3L).1 hw3a)
          · exact (Ne.symm ha14) (leaf_nbr_only a1 ha1L z hzR hza1 a4 (List.mem_filter.mp ha4L).1 hw4a)
        simp [RmS, List.mem_filter, hzR, hz_notS]
      have hzw1_e : G w1 z = true := by
        rcases hunion_eq z hz_RmS with h | h | h | h
        · exact h
        · rw [hsym, hz_no_w2] at h; cases h
        · rw [hsym, hz_no_w3] at h; cases h
        · rw [hsym, hz_no_w4] at h; cases h
      have hNrz_le3 : degIn G R z ≤ 3 := by
        have hsub : degIn G R z ≤ ((w1 :: nbhdIn G RmS w1).erase z).length := by
          apply nodup_len_le_of_subset ((listR_nodup N 5).filter _)
          intro y hy
          have ⟨hyR, hyz, hzy⟩ := mem_nbhdIn.mp hy
          refine (List.mem_erase_of_ne hyz).mpr ?_
          by_cases hyS : y ∈ S4
          · simp [S4] at hyS
            rcases hyS with rfl | rfl | rfl | rfl
            · simp
            · rw [hz_no_w2] at hzy; cases hzy
            · rw [hz_no_w3] at hzy; cases hzy
            · rw [hz_no_w4] at hzy; cases hzy
          · have hyRmS : y ∈ RmS := List.mem_filter.mpr ⟨hyR, by simpa using hyS⟩
            rcases hunion_eq y hyRmS with h1 | h2 | h3 | h4
            · exact List.mem_cons_of_mem _ (mem_nbhdIn.mpr ⟨hyRmS, (by
                intro h; subst h; rw [hirr] at h1; cases h1), h1⟩)
            · rw [no_z_Nwk a2 w2 ha2L (Ne.symm ha12) hw2R hw2a y hyRmS h2] at hzy; cases hzy
            · rw [no_z_Nwk a3 w3 ha3L (Ne.symm ha13) hw3R hw3a y hyRmS h3] at hzy; cases hzy
            · rw [no_z_Nwk a4 w4 ha4L (Ne.symm ha14) hw4R hw4a y hyRmS h4] at hzy; cases hzy
        have hz_in : z ∈ w1 :: nbhdIn G RmS w1 :=
          List.mem_cons_of_mem _ (mem_nbhdIn.mpr ⟨hz_RmS, hzw1, hzw1_e⟩)
        have hlen := List.length_erase_of_mem hz_in
        have hlen_w : (w1 :: nbhdIn G RmS w1).length = 4 := by
          simp only [List.length_cons]; exact congrArg (· + 1) hw1_RmS_eq3
        omega
      omega
  · -- Case 3: H contains diamond + K_1 (a,b,c,d,e with ab,ac,ad,bc,bd), ∀ u ∈ U, deg_U u ≤ 3!
    obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, h_ab, h_ac, h_ad, h_ae, h_bc, h_bd, h_be, h_cd, h_ce, h_de,
            hab, hac, had, hbc, hbd, hmax3⟩ := hcase3
    -- No w ∈ R can touch ANY two distinct vertices of U!
    have no_pair_diam : ∀ w ∈ R, ∀ u v, u ∈ U → v ∈ U → u ≠ v → ¬ (G w u = true ∧ G w v = true) := by
      intro w hw u v hu hv huv ⟨hwu, hwv⟩
      have h0' : ∀ {x : Fin N}, x ∈ U → 1 ≤ x.val ∧ x.val ≤ 5 := mem_listU.mp
      have hw' := mem_listR.mp hw
      have := h0' ha; have := h0' hb; have := h0' hc; have := h0' hd; have := h0' he
      -- Helper to close 6-cycle 0 - x1 - x2 - x3 - w - x4 - 0 or 0 - x1 - x2 - w - x3 - x4 - 0
      have mk31 : ∀ x1 x2 x3 x4 : Fin N, x1 ∈ U → x2 ∈ U → x3 ∈ U → x4 ∈ U →
          x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
          G x1 x2 = true → G x2 x3 = true → G w x3 = true → G w x4 = true → False := by
        intro x1 x2 x3 x4 h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 e12 e23 ew3 ew4
        have := h0' h1; have := h0' h2; have := h0' h3; have := h0' h4
        apply hno6
        refine ⟨⟨0, hN⟩, x1, x2, x3, w, x4, ?_, ?_, e12, e23, by rw [hsym]; exact ew3, ew4, ?_⟩
        · unfold AllDistinct6
          refine ⟨?_, ?_, ?_, ?_, ?_, n12, n13, ?_, n14, n23, ?_, n24, ?_, n34, ?_⟩ <;>
            intro h <;> (have hv := congrArg Fin.val h; (try simp only [Fin.val_mk] at hv); omega)
        · rw [h0 x1]; simp [‹1 ≤ x1.val ∧ x1.val ≤ 5›]
        · rw [hsym, h0 x4]; simp [‹1 ≤ x4.val ∧ x4.val ≤ 5›]
      have mk22 : ∀ x1 x2 x3 x4 : Fin N, x1 ∈ U → x2 ∈ U → x3 ∈ U → x4 ∈ U →
          x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
          G x1 x2 = true → G x3 x4 = true → G w x2 = true → G w x3 = true → False := by
        intro x1 x2 x3 x4 h1 h2 h3 h4 n12 n13 n14 n23 n24 n34 e12 e34 ew2 ew3
        have := h0' h1; have := h0' h2; have := h0' h3; have := h0' h4
        apply hno6
        refine ⟨⟨0, hN⟩, x1, x2, w, x3, x4, ?_, ?_, e12, by rw [hsym]; exact ew2, ew3, e34, ?_⟩
        · unfold AllDistinct6
          refine ⟨?_, ?_, ?_, ?_, ?_, n12, ?_, n13, n14, ?_, n23, n24, ?_, ?_, n34⟩ <;>
            intro h <;> (have hv := congrArg Fin.val h; (try simp only [Fin.val_mk] at hv); omega)
        · rw [h0 x1]; simp [‹1 ≤ x1.val ∧ x1.val ≤ 5›]
        · rw [hsym, h0 x4]; simp [‹1 ≤ x4.val ∧ x4.val ≤ 5›]
      have mem5 : ∀ x ∈ U, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := fun x hx => by
        by_contra hnone; push_neg at hnone
        have := nodup_len_le_of_subset (xs := [a, b, c, d, e, x]) (ys := U)
          (by simp [h_ab, h_ac, h_ad, h_ae, h_bc, h_bd, h_be, h_cd, h_ce, h_de,
                Ne.symm hnone.1, Ne.symm hnone.2.1, Ne.symm hnone.2.2.1, Ne.symm hnone.2.2.2.1, Ne.symm hnone.2.2.2.2])
          (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        simp [hUlen] at this
      have hab' : G b a = true := by rw [hsym]; exact hab
      have hac' : G c a = true := by rw [hsym]; exact hac
      have had' : G d a = true := by rw [hsym]; exact had
      have hbc' : G c b = true := by rw [hsym]; exact hbc
      have hbd' : G d b = true := by rw [hsym]; exact hbd
      rcases mem5 u hu with hu' | hu' | hu' | hu' | hu' <;> rcases mem5 v hv with hv' | hv' | hv' | hv' | hv'
      all_goals rw [hu'] at hwu huv; rw [hv'] at hwv huv
      all_goals first | exact absurd rfl huv |
        exact mk22 c a b d hc ha hb hd (Ne.symm h_ac) (Ne.symm h_bc) h_cd h_ab h_ad h_bd hac' hbd hwu hwv |
        exact mk22 c a b d hc ha hb hd (Ne.symm h_ac) (Ne.symm h_bc) h_cd h_ab h_ad h_bd hac' hbd hwv hwu |
        exact mk31 d b a c hd hb ha hc (Ne.symm h_bd) (Ne.symm h_ad) (Ne.symm h_cd) (Ne.symm h_ab) h_bc h_ac hbd' hab' hwu hwv |
        exact mk31 d b a c hd hb ha hc (Ne.symm h_bd) (Ne.symm h_ad) (Ne.symm h_cd) (Ne.symm h_ab) h_bc h_ac hbd' hab' hwv hwu |
        exact mk31 c b a d hc hb ha hd (Ne.symm h_bc) (Ne.symm h_ac) h_cd (Ne.symm h_ab) h_bd h_ad hbc' hab' hwu hwv |
        exact mk31 c b a d hc hb ha hd (Ne.symm h_bc) (Ne.symm h_ac) h_cd (Ne.symm h_ab) h_bd h_ad hbc' hab' hwv hwu |
        exact mk31 b c a e hb hc ha he h_bc (Ne.symm h_ab) h_be (Ne.symm h_ac) h_ce h_ae hbc hac' hwu hwv |
        exact mk31 b c a e hb hc ha he h_bc (Ne.symm h_ab) h_be (Ne.symm h_ac) h_ce h_ae hbc hac' hwv hwu |
        exact mk31 d a b c hd ha hb hc (Ne.symm h_ad) (Ne.symm h_bd) (Ne.symm h_cd) h_ab h_ac h_bc had' hab hwu hwv |
        exact mk31 d a b c hd ha hb hc (Ne.symm h_ad) (Ne.symm h_bd) (Ne.symm h_cd) h_ab h_ac h_bc had' hab hwv hwu |
        exact mk31 c a b d hc ha hb hd (Ne.symm h_ac) (Ne.symm h_bc) h_cd h_ab h_ad h_bd hac' hab hwu hwv |
        exact mk31 c a b d hc ha hb hd (Ne.symm h_ac) (Ne.symm h_bc) h_cd h_ab h_ad h_bd hac' hab hwv hwu |
        exact mk31 a c b e ha hc hb he h_ac h_ab h_ae (Ne.symm h_bc) h_ce h_be hac hbc' hwu hwv |
        exact mk31 a c b e ha hc hb he h_ac h_ab h_ae (Ne.symm h_bc) h_ce h_be hac hbc' hwv hwu |
        exact mk22 a c d b ha hc hd hb h_ac h_ad h_ab h_cd (Ne.symm h_bc) (Ne.symm h_bd) hac hbd' hwu hwv |
        exact mk22 a c d b ha hc hd hb h_ac h_ad h_ab h_cd (Ne.symm h_bc) (Ne.symm h_bd) hac hbd' hwv hwu |
        exact mk31 a b c e ha hb hc he h_ab h_ac h_ae h_bc h_be h_ce hab hbc hwu hwv |
        exact mk31 a b c e ha hb hc he h_ab h_ac h_ae h_bc h_be h_ce hab hbc hwv hwu |
        exact mk31 a b d e ha hb hd he h_ab h_ad h_ae h_bd h_be h_de hab hbd hwu hwv |
        exact mk31 a b d e ha hb hd he h_ab h_ad h_ae h_bd h_be h_de hab hbd hwv hwu
    -- All 5 vertices have deg_R ≥ 1 and pairwise disjoint neighbors -> Golden Lemma gives r ≥ 21 > 16!
    have pick_u : ∀ u ∈ U, ∃ w ∈ R, G w u = true ∧ degIn G U w = 1 := by
      intro u hu
      have hsp := (deg_split_U_R hN hsym hirr h0).1 u hu
      have hm : deg G u ≥ 5 := hmin u
      have hx : degIn G U u ≤ 3 := hmax3 u hu
      change deg G u = 1 + degIn G U u + degIn G R u at hsp
      have hdg : degIn G R u ≥ 1 := by omega
      cases hn : nbhdIn G R u with
      | nil =>
        have : (nbhdIn G R u).length = 0 := by rw [hn]; rfl
        have : (nbhdIn G R u).length ≥ 1 := hdg
        omega
      | cons w _ =>
        have ⟨hwR, _, huw⟩ := mem_nbhdIn.mp (show w ∈ nbhdIn G R u by rw [hn]; simp)
        have hwu : G w u = true := by rw [hsym]; exact huw
        have h1 : degIn G U w ≤ 1 := nodup_len_le_of_subset ((listU_nodup N 5).filter _) (ys := [u])
          (fun v hv => by
            simp; by_contra hvu
            exact no_pair_diam w hwR u v hu (mem_nbhdIn.mp hv).1 (Ne.symm hvu) ⟨hwu, (mem_nbhdIn.mp hv).2.2⟩)
        have hge : degIn G U w ≥ 1 := by
          have := mem_listU.mp hu; have := mem_listR.mp hwR
          have hmem : u ∈ nbhdIn G U w := mem_nbhdIn.mpr ⟨hu, fun h => by have := congrArg Fin.val h; omega, hwu⟩
          exact List.length_pos_of_mem hmem
        exact ⟨w, hwR, hwu, by omega⟩
    obtain ⟨wa, hwaR, hwa, dw_a⟩ := pick_u a ha
    obtain ⟨wb, hwbR, hwb, dw_b⟩ := pick_u b hb
    obtain ⟨wc, hwcR, hwc, dw_c⟩ := pick_u c hc
    obtain ⟨wd, hwdR, hwd, dw_d⟩ := pick_u d hd
    obtain ⟨we, hweR, hwe, dw_e⟩ := pick_u e he
    have hne_pair : ∀ x y wx wy, x ∈ U → y ∈ U → x ≠ y → wx ∈ R → wy ∈ R → G wx x = true → G wy y = true → wx ≠ wy :=
      fun x y wx wy hx hy hxy _ hwy ex ey heq => by
        rw [heq] at ex; exact no_pair_diam wy hwy x y hx hy hxy ⟨ex, ey⟩
    let S5 : List (Fin N) := [wa, wb, wc, wd, we]
    have hS5_nd : S5.Nodup := by
      simp [S5,
        hne_pair a b wa wb ha hb h_ab hwaR hwbR hwa hwb,
        hne_pair a c wa wc ha hc h_ac hwaR hwcR hwa hwc,
        hne_pair a d wa wd ha hd h_ad hwaR hwdR hwa hwd,
        hne_pair a e wa we ha he h_ae hwaR hweR hwa hwe,
        hne_pair b c wb wc hb hc h_bc hwbR hwcR hwb hwc,
        hne_pair b d wb wd hb hd h_bd hwbR hwdR hwb hwd,
        hne_pair b e wb we hb he h_be hwbR hweR hwb hwe,
        hne_pair c d wc wd hc hd h_cd hwcR hwdR hwc hwd,
        hne_pair c e wc we hc he h_ce hwcR hweR hwc hwe,
        hne_pair d e wd we hd he h_de hwdR hweR hwd hwe]
    have hS5_pair : ∀ x ∈ S5, ∀ y ∈ S5, x ≠ y → ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ G x u1 = true ∧ G y u2 = true := by
      intro x hx y hy hxy
      simp only [S5, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy |
        exact ⟨a, ha, b, hb, h_ab, hwa, hwb⟩ | exact ⟨a, ha, c, hc, h_ac, hwa, hwc⟩ |
        exact ⟨a, ha, d, hd, h_ad, hwa, hwd⟩ | exact ⟨a, ha, e, he, h_ae, hwa, hwe⟩ |
        exact ⟨b, hb, a, ha, h_ab.symm, hwb, hwa⟩ | exact ⟨b, hb, c, hc, h_bc, hwb, hwc⟩ |
        exact ⟨b, hb, d, hd, h_bd, hwb, hwd⟩ | exact ⟨b, hb, e, he, h_be, hwb, hwe⟩ |
        exact ⟨c, hc, a, ha, h_ac.symm, hwc, hwa⟩ | exact ⟨c, hc, b, hb, h_bc.symm, hwc, hwb⟩ |
        exact ⟨c, hc, d, hd, h_cd, hwc, hwd⟩ | exact ⟨c, hc, e, he, h_ce, hwc, hwe⟩ |
        exact ⟨d, hd, a, ha, h_ad.symm, hwd, hwa⟩ | exact ⟨d, hd, b, hb, h_bd.symm, hwd, hwb⟩ |
        exact ⟨d, hd, c, hc, h_cd.symm, hwd, hwc⟩ | exact ⟨d, hd, e, he, h_de, hwd, hwe⟩ |
        exact ⟨e, he, a, ha, h_ae.symm, hwe, hwa⟩ | exact ⟨e, he, b, hb, h_be.symm, hwe, hwb⟩ |
        exact ⟨e, he, c, hc, h_ce.symm, hwe, hwc⟩ | exact ⟨e, he, d, hd, h_de.symm, hwe, hwd⟩
    have hgold := golden_disjoint_r hN hsym hirr h0 hmin hno6 S5 hS5_nd
      (fun x hx => by simp [S5] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) hS5_pair
    simp only [S5, sumNat, List.length_cons, List.length_nil] at hgold
    rw [dw_a, dw_b, dw_c, dw_d, dw_e] at hgold
    change (listR N 5).length ≥ _ at hgold
    rw [show (listR N 5).length = R.length from rfl, hRlen] at hgold
    omega

/-! ## 12. Unified Upper Bound & Five Main Theorems -/

theorem upper_bound_le_22 {n N : Nat} (hN : 0 < N) (hNle : N ≤ 22) (hd5 : N - n = 5) :
    ∀ color : Fin N → Fin N → Bool,
      (∀ u v, color u v = color v u) → HasC6 color ∨ HasBlueStar color n := by
  intro color hsym
  by_contra hneither
  push_neg at hneither
  obtain ⟨hno6, hnoS⟩ := hneither
  have hmin := min_deg_of_not_blue_star hnoS
  rw [hd5] at hmin
  obtain ⟨G', d0, hd0_ge5, hd0_lt, hsym', hirr', hmin', h0', hlift⟩ := relabel_min_deg hN hsym hmin
  have hno6' : ¬ HasC6 G' := fun h => hno6 (hlift h)
  by_cases h5 : d0 = 5
  · subst h5; exact upper_d0_eq_5 hN hNle hsym' hirr' h0' hmin' hno6'
  · by_cases h6 : d0 = 6
    · subst h6; exact upper_d0_eq_6 hN hNle hsym' hirr' h0' hmin' hno6'
    · exact upper_d0_ge_7 hN hNle (by omega) hd0_lt hsym' hirr' h0' hmin' hno6'

/-- R(C_6, K_{1,13}) = 18 (smallest open case after Sun & Shao 2018, R(C_6, K_{1,12}) = 17). -/
theorem R_C6_K1_13_eq_18 : IsRamseyC6Star 13 18 :=
  ⟨lb_13, upper_bound_le_22 (by omega) (by omega) (by omega)⟩

/-- R(C_6, K_{1,14}) = 19. -/
theorem R_C6_K1_14_eq_19 : IsRamseyC6Star 14 19 :=
  ⟨lb_14, upper_bound_le_22 (by omega) (by omega) (by omega)⟩

/-- R(C_6, K_{1,15}) = 20. -/
theorem R_C6_K1_15_eq_20 : IsRamseyC6Star 15 20 :=
  ⟨lb_15, upper_bound_le_22 (by omega) (by omega) (by omega)⟩

/-- R(C_6, K_{1,16}) = 21. -/
theorem R_C6_K1_16_eq_21 : IsRamseyC6Star 16 21 :=
  ⟨lb_16, upper_bound_le_22 (by omega) (by omega) (by omega)⟩

/-- R(C_6, K_{1,17}) = 22. -/
theorem R_C6_K1_17_eq_22 : IsRamseyC6Star 17 22 :=
  ⟨lb_17, upper_bound_le_22 (by omega) (by omega) (by omega)⟩

end RC6Star

#print axioms RC6Star.R_C6_K1_13_eq_18
#print axioms RC6Star.R_C6_K1_14_eq_19
#print axioms RC6Star.R_C6_K1_15_eq_20
#print axioms RC6Star.R_C6_K1_16_eq_21
#print axioms RC6Star.R_C6_K1_17_eq_22



