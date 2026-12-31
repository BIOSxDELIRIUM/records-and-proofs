/-
  PbdEssential323334.lean
  Zero-import Lean 4.36.0 formal proof that 32, 33, and 34 are essential in
  the PBD-closed set N_5^infty = {1} U {v >= 5}:
    (0) Non-vacuity positive control: NontrivialPBD5 31 is inhabited (PG(2, 5)).
    (1) No nontrivial PBD(32, K_{>=5}) exists.
    (2) No nontrivial PBD(33, K_{>=5}) exists.
    (3) No nontrivial PBD(34, K_{>=5}) exists.

  Open Problem ID: 637305.
  Zero external imports (Init only), zero sorry, zero admit, zero axiom, zero native_decide.
-/

namespace PbdEssential323334

theorem iteT {p : Prop} [Decidable p] {α : Sort u} {a b : α} (h : p) :
    (if p then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

theorem iteF {p : Prop} [Decidable p] {α : Sort u} {a b : α} (h : ¬ p) :
    (if p then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

theorem diteT {p : Prop} [Decidable p] {α : Sort u} {t : p → α} {e : ¬ p → α} (h : p) :
    (if h' : p then t h' else e h') = t h := by
  split
  · rfl
  · contradiction

-- ============================================================================
-- Section 1: Exact Textbook Definition of Nontrivial PBD(v, K_{>=5})
-- ============================================================================

/-- A nontrivial pairwise balanced design PBD(v, K_{>=5}) on `Fin v`:
    a finite family of blocks (each a duplicate-free list of points of size `5 <= |B| < v`)
    such that every pair of distinct points `x != y : Fin v` lies in a UNIQUE block. -/
structure NontrivialPBD5 (v : Nat) where
  blocks : List (List (Fin v))
  block_nodup : ∀ B ∈ blocks, B.Nodup
  block_size_ge : ∀ B ∈ blocks, 5 ≤ B.length
  block_size_lt : ∀ B ∈ blocks, B.length < v
  unique_block : ∀ x y : Fin v, x ≠ y →
    ∃ i : Fin blocks.length, (x ∈ blocks[i] ∧ y ∈ blocks[i]) ∧
      ∀ j : Fin blocks.length, x ∈ blocks[j] ∧ y ∈ blocks[j] → j = i

-- ============================================================================
-- Section 2: Non-Vacuity Positive Control at v = 31 (PG(2, 5))
-- ============================================================================

def pg25DiffSet : List Nat := [0, 1, 3, 8, 12, 18]

def pg25Shift (s : Fin 31) : List (Fin 31) :=
  pg25DiffSet.map (fun d => ⟨(s.val + d) % 31, Nat.mod_lt _ (by decide)⟩)

def pg25Blocks : List (List (Fin 31)) :=
  (List.finRange 31).map pg25Shift

private def diffPairsFor (d : Nat) : List (Nat × Nat) :=
  pg25DiffSet.flatMap fun a =>
    pg25DiffSet.filterMap fun b =>
      if (b + 31 - a) % 31 == d then some (a, b) else none

private theorem pg25_diff_unique :
    (List.range 30).all (fun k => (diffPairsFor (k + 1)).length == 1) = true := by
  decide

private theorem pg25_diffset_lt :
    pg25DiffSet.all (fun a => decide (a < 31)) = true := by decide

private theorem pg25_shift_nodup_all :
    (List.finRange 31).all (fun s => decide (pg25Shift s).Nodup) = true := by decide

private theorem mod31_diff_shift (s a b : Nat) (ha : a < 31) (hb : b < 31) :
    ((s + b) % 31 + 31 - (s + a) % 31) % 31 = (b + 31 - a) % 31 := by
  omega

theorem pbd_31_exists : Nonempty (NontrivialPBD5 31) := by
  refine ⟨{
    blocks := pg25Blocks
    block_nodup := ?_
    block_size_ge := ?_
    block_size_lt := ?_
    unique_block := ?_
  }⟩
  · intro B hB
    simp only [pg25Blocks, List.mem_map] at hB
    rcases hB with ⟨s, hs, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp pg25_shift_nodup_all s hs)
  · intro B hB
    simp only [pg25Blocks, List.mem_map] at hB
    rcases hB with ⟨s, _, rfl⟩
    simp [pg25Shift, pg25DiffSet]
  · intro B hB
    simp only [pg25Blocks, List.mem_map] at hB
    rcases hB with ⟨s, _, rfl⟩
    simp [pg25Shift, pg25DiffSet]
  · intro x y hxy
    have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    let d : Nat := (y.val + 31 - x.val) % 31
    have hd_pos : 1 ≤ d ∧ d ≤ 30 := by omega
    have hk_mem : d - 1 ∈ List.range 30 := List.mem_range.mpr (by omega)
    have hlen1 := List.all_eq_true.mp pg25_diff_unique (d - 1) hk_mem
    have hd_eq : (d - 1) + 1 = d := by omega
    rw [hd_eq, beq_iff_eq] at hlen1
    match hmatch : diffPairsFor d with
    | [] => rw [hmatch] at hlen1; cases hlen1
    | (a0, b0) :: rest =>
      have hrest : rest = [] := by
        rw [hmatch] at hlen1
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hlen1
      subst hrest
      have hab_mem : (a0, b0) ∈ diffPairsFor d := by rw [hmatch]; exact List.mem_cons_self
      unfold diffPairsFor at hab_mem
      rw [List.mem_flatMap] at hab_mem
      rcases hab_mem with ⟨a1, ha1, hfilt⟩
      rw [List.mem_filterMap] at hfilt
      rcases hfilt with ⟨b1, hb1, hsome⟩
      split at hsome
      · rename_i hcond
        injection hsome with hpair
        have ha_eq : a1 = a0 := congrArg Prod.fst hpair
        have hb_eq : b1 = b0 := congrArg Prod.snd hpair
        rw [ha_eq] at ha1 hcond
        rw [hb_eq] at hb1 hcond
        have hdiff_ab : (b0 + 31 - a0) % 31 = d := beq_iff_eq.mp hcond
        have ha0_lt : a0 < 31 := of_decide_eq_true (List.all_eq_true.mp pg25_diffset_lt a0 ha1)
        have hb0_lt : b0 < 31 := of_decide_eq_true (List.all_eq_true.mp pg25_diffset_lt b0 hb1)
        let s0 : Fin 31 := ⟨(x.val + 31 - a0) % 31, Nat.mod_lt _ (by decide)⟩
        have hlen31 : pg25Blocks.length = 31 := by simp [pg25Blocks]
        refine ⟨⟨s0.val, by omega⟩, ?_, ?_⟩
        · have hx_in : x ∈ pg25Shift s0 := by
            unfold pg25Shift
            rw [List.mem_map]
            refine ⟨a0, ha1, ?_⟩
            apply Fin.ext; dsimp [s0]; omega
          have hy_in : y ∈ pg25Shift s0 := by
            unfold pg25Shift
            rw [List.mem_map]
            refine ⟨b0, hb1, ?_⟩
            apply Fin.ext; dsimp [s0]; omega
          simp [pg25Blocks, hx_in, hy_in]
        · intro j ⟨hjx, hjy⟩
          have hj_lt : j.val < 31 := by omega
          let sj : Fin 31 := ⟨j.val, hj_lt⟩
          have hblk_j : pg25Blocks[j.val]'(j.isLt) = pg25Shift sj := by
            simp [pg25Blocks, sj]
          have hjx' : x ∈ pg25Shift sj := hblk_j ▸ hjx
          have hjy' : y ∈ pg25Shift sj := hblk_j ▸ hjy
          unfold pg25Shift at hjx' hjy'
          rw [List.mem_map] at hjx' hjy'
          rcases hjx' with ⟨ax, hax, heqx⟩
          rcases hjy' with ⟨by_, hby, heqy⟩
          have hax_lt : ax < 31 := of_decide_eq_true (List.all_eq_true.mp pg25_diffset_lt ax hax)
          have hby_lt : by_ < 31 := of_decide_eq_true (List.all_eq_true.mp pg25_diffset_lt by_ hby)
          have hx_val : (sj.val + ax) % 31 = x.val := congrArg Fin.val heqx
          have hy_val : (sj.val + by_) % 31 = y.val := congrArg Fin.val heqy
          have hdiff_xy : (by_ + 31 - ax) % 31 = d := by
            have := mod31_diff_shift sj.val ax by_ hax_lt hby_lt
            rw [hx_val, hy_val] at this
            exact this.symm
          have hmem_pair : (ax, by_) ∈ diffPairsFor d := by
            unfold diffPairsFor
            rw [List.mem_flatMap]
            refine ⟨ax, hax, ?_⟩
            rw [List.mem_filterMap]
            refine ⟨by_, hby, ?_⟩
            simp [hdiff_xy]
          rw [hmatch] at hmem_pair
          have hpeq := List.mem_singleton.mp hmem_pair
          have hax_eq : ax = a0 := congrArg Prod.fst hpeq
          subst hax_eq
          apply Fin.ext
          dsimp [s0]
          have hsj_lt : sj.val < 31 := sj.isLt
          have : sj.val = j.val := rfl
          omega
      · cases hsome

-- ============================================================================
-- Section 3: Self-Contained Double-Counting Engine (`finSum`, `finCount`)
-- ============================================================================

def lSum : List Nat → Nat
  | [] => 0
  | a :: as => a + lSum as

theorem lSum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    lSum (l.map (fun x => f x + g x)) = lSum (l.map f) + lSum (l.map g) := by
  induction l with
  | nil => simp [lSum]
  | cons a as ih => simp [lSum, ih]; omega

theorem lSum_map_const {α : Type} (l : List α) (c : Nat) :
    lSum (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [lSum]
  | cons a as ih => simp [lSum, ih, Nat.succ_mul, Nat.add_comm]

theorem lSum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    lSum (l.map (fun x => c * f x)) = c * lSum (l.map f) := by
  induction l with
  | nil => simp [lSum]
  | cons a as ih => simp [lSum, ih, Nat.mul_add]

theorem lSum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    lSum (l.map (fun x => f x * c)) = lSum (l.map f) * c := by
  induction l with
  | nil => simp [lSum]
  | cons a as ih => simp [lSum, ih, Nat.add_mul]

theorem lSum_map_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    lSum (l.map f) = lSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map, lSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem lSum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    lSum (l.map f) ≤ lSum (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map, lSum]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem lSum_map_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    lSum (l1.map (fun a => lSum (l2.map (fun b => f a b)))) =
    lSum (l2.map (fun b => lSum (l1.map (fun a => f a b)))) := by
  induction l1 with
  | nil =>
    simp only [List.map, lSum]
    have h0 : lSum (l2.map (fun _ => 0)) = 0 := by rw [lSum_map_const]; simp
    exact h0.symm
  | cons a as ih =>
    simp only [List.map, lSum]
    rw [ih, ← lSum_map_add]

theorem lSum_map_eq_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    lSum (l.map f) = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp [lSum]
  | cons a as ih =>
    simp only [List.map, lSum, Nat.add_eq_zero_iff, ih]
    constructor
    · intro ⟨h1, h2⟩ x hx
      cases hx with
      | head => exact h1
      | tail _ hmem => exact h2 x hmem
    · intro h
      exact ⟨h a List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem a hx)⟩

theorem lSum_map_eq_of_le {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) (heq : lSum (l.map f) = lSum (l.map g)) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [List.map, lSum] at heq
    have ha := hle a List.mem_cons_self
    have htail : lSum (as.map f) ≤ lSum (as.map g) :=
      lSum_map_le as f g (fun x hx => hle x (List.mem_cons_of_mem a hx))
    have ha_eq : f a = g a := by omega
    have htail_eq : lSum (as.map f) = lSum (as.map g) := by omega
    intro x hx
    cases hx with
    | head => exact ha_eq
    | tail _ hmem => exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) htail_eq x hmem

theorem lSum_map_ite_eq {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (a : α) (c : Nat) :
    lSum (l.map (fun x => if x = a then c else 0)) = if a ∈ l then c else 0 := by
  induction l with
  | nil => simp [lSum]
  | cons b bs ih =>
    have hnb : b ∉ bs := (List.nodup_cons.mp hl).1
    have hnd : bs.Nodup := (List.nodup_cons.mp hl).2
    simp only [List.map, lSum]
    rw [ih hnd]
    by_cases hba : b = a
    · subst hba
      simp [hnb]
    · have hab : a ≠ b := fun h => hba h.symm
      simp [hba, hab]

theorem lSum_filter_len {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.filter (fun x => decide (p x))).length = lSum (l.map (fun x => if p x then 1 else 0)) := by
  induction l with
  | nil => simp [lSum]
  | cons a as ih =>
    by_cases h : p a
    · simp [List.filter, h, lSum, ih, Nat.add_comm]
    · simp [List.filter, h, lSum, ih]

theorem nodup_getElem_inj {α : Type} (l : List α) (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    have hna : a ∉ as := (List.nodup_cons.mp hnd).1
    have hnd' : as.Nodup := (List.nodup_cons.mp hnd).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hna
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hna
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
        omega

def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  lSum ((List.finRange n).map f)

def finCount {n : Nat} (p : Fin n → Prop) [DecidablePred p] : Nat :=
  finSum (fun i => if p i then 1 else 0)

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  lSum_map_add _ f g

theorem finSum_const {n : Nat} (c : Nat) :
    finSum (fun _ : Fin n => c) = n * c := by
  unfold finSum; rw [lSum_map_const, List.length_finRange]

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f :=
  lSum_map_mul_left _ c f

theorem finSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum (fun i => f i * c) = finSum f * c :=
  lSum_map_mul_right _ f c

theorem finSum_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  lSum_map_congr _ f g (fun i _ => h i)

theorem finSum_le {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g :=
  lSum_map_le _ f g (fun i _ => h i)

theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → Nat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) :=
  lSum_map_comm _ _ f

theorem finSum_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  unfold finSum
  rw [lSum_map_eq_zero_iff]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

theorem finSum_eq_of_le {n : Nat} (f g : Fin n → Nat)
    (hle : ∀ i, f i ≤ g i) (heq : finSum f = finSum g) :
    ∀ i, f i = g i := by
  intro i
  exact lSum_map_eq_of_le _ f g (fun j _ => hle j) heq i (List.mem_finRange i)

theorem finSum_ite_eq {n : Nat} (a : Fin n) (c : Nat) :
    finSum (fun i : Fin n => if i = a then c else 0) = c := by
  unfold finSum
  rw [lSum_map_ite_eq _ (List.nodup_finRange n) a c]
  simp [List.mem_finRange]

theorem finSum_ite_eq_symm {n : Nat} (a : Fin n) (c : Nat) :
    finSum (fun i : Fin n => if a = i then c else 0) = c := by
  rw [finSum_congr _ (fun i => if i = a then c else 0) (fun i => by
    by_cases h : a = i <;> simp [h, eq_comm])]
  exact finSum_ite_eq a c

theorem finCount_congr {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i, p i ↔ q i) : finCount p = finCount q :=
  finSum_congr _ _ (fun i => by
    by_cases hp : p i
    · have hq : q i := (h i).mp hp; simp [hp, hq]
    · have hq : ¬ q i := fun hqi => hp ((h i).mpr hqi); simp [hp, hq])

theorem finCount_le {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i, p i → q i) : finCount p ≤ finCount q :=
  finSum_le _ _ (fun i => by
    by_cases hp : p i
    · have hq : q i := h i hp; simp [hp, hq]
    · simp [hp])

theorem finCount_eq_zero_iff {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    finCount p = 0 ↔ ∀ i, ¬ p i := by
  unfold finCount
  rw [finSum_eq_zero_iff]
  constructor
  · intro h i hi; have := h i; simp [hi] at this
  · intro h i; simp [h i]

theorem finCount_pos_iff {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    0 < finCount p ↔ ∃ i, p i := by
  constructor
  · intro hpos
    exact Classical.byContradiction fun hnone => by
      have hall : ∀ i, ¬ p i := fun i hi => hnone ⟨i, hi⟩
      have h0 := (finCount_eq_zero_iff p).mpr hall
      omega
  · rintro ⟨i, hi⟩
    exact Classical.byContradiction fun hle => by
      have h0 : finCount p = 0 := by omega
      exact (finCount_eq_zero_iff p).mp h0 i hi

theorem finCount_le_one_of_unique {n : Nat} (p : Fin n → Prop) [DecidablePred p]
    (hu : ∀ i j, p i → p j → i = j) : finCount p ≤ 1 := by
  by_cases hex : ∃ a, p a
  · rcases hex with ⟨a, ha⟩
    have heq : finCount p = finSum (fun i => if i = a then 1 else 0) :=
      finSum_congr _ _ (fun i => by
        by_cases hp : p i
        · have hia : i = a := hu i a hp ha
          rw [iteT hp, iteT hia]
        · have hia : i ≠ a := fun h => hp (h ▸ ha)
          rw [iteF hp, iteF hia])
    rw [heq, finSum_ite_eq]
    exact Nat.le_refl 1
  · have h0 : finCount p = 0 := (finCount_eq_zero_iff p).mpr (fun i hi => hex ⟨i, hi⟩)
    omega

theorem finCount_eq_one_of_exists_unique {n : Nat} (p : Fin n → Prop) [DecidablePred p]
    (h : ∃ a, p a ∧ ∀ j, p j → j = a) : finCount p = 1 := by
  rcases h with ⟨a, ha, hu⟩
  have heq : finCount p = finSum (fun i => if i = a then 1 else 0) :=
    finSum_congr _ _ (fun i => by
      by_cases hp : p i
      · have hia : i = a := hu i hp
        rw [iteT hp, iteT hia]
      · have hia : i ≠ a := fun h' => hp (h' ▸ ha)
        rw [iteF hp, iteF hia])
  rw [heq, finSum_ite_eq]

theorem finCount_not {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    finCount p + finCount (fun i => ¬ p i) = n := by
  unfold finCount
  rw [← finSum_add]
  have h1 : finSum (fun i : Fin n => (if p i then 1 else 0) + (if ¬ p i then 1 else 0)) =
      finSum (fun _ : Fin n => 1) :=
    finSum_congr _ _ (fun i => by by_cases hp : p i <;> simp [hp])
  rw [h1, finSum_const, Nat.mul_one]

theorem finCount_mem_of_nodup {v : Nat} (L : List (Fin v)) (hnd : L.Nodup) :
    finCount (fun x : Fin v => x ∈ L) = L.length := by
  unfold finCount
  have h1 : finSum (fun x : Fin v => if x ∈ L then 1 else 0) =
      finSum (fun x : Fin v => lSum (L.map (fun y => if y = x then 1 else 0))) :=
    finSum_congr _ _ (fun x => (lSum_map_ite_eq L hnd x 1).symm)
  rw [h1]
  unfold finSum
  rw [lSum_map_comm]
  have h2 : lSum (L.map (fun y => lSum ((List.finRange v).map (fun x => if y = x then 1 else 0)))) =
      lSum (L.map (fun _ => 1)) :=
    lSum_map_congr L _ _ (fun y _ => finSum_ite_eq_symm y 1)
  rw [h2, lSum_map_const, Nat.mul_one]

theorem finCount_mem_erase {v : Nat} (L : List (Fin v)) (hnd : L.Nodup) (x : Fin v) (hx : x ∈ L) :
    finCount (fun y : Fin v => y ≠ x ∧ y ∈ L) = L.length - 1 := by
  have hadd : finCount (fun y : Fin v => y ≠ x ∧ y ∈ L) +
      finSum (fun y : Fin v => if y = x then 1 else 0) = finCount (fun y : Fin v => y ∈ L) := by
    unfold finCount
    rw [← finSum_add]
    exact finSum_congr _ _ (fun y => by
      by_cases hyx : y = x
      · subst hyx; simp [hx]
      · by_cases hyL : y ∈ L <;> simp [hyx, hyL])
  rw [finSum_ite_eq, finCount_mem_of_nodup L hnd] at hadd
  omega

theorem finSum_ne_self_mul {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    finSum (fun i => finSum (fun j => if i ≠ j ∧ p i ∧ p j then 1 else 0)) =
      finCount p * (finCount p - 1) := by
  have h1 : finSum (fun i => finSum (fun j => if i ≠ j ∧ p i ∧ p j then 1 else 0)) +
      finCount p = finCount p * finCount p := by
    unfold finCount
    rw [← finSum_add]
    have hlhs : finSum (fun i => finSum (fun j => if i ≠ j ∧ p i ∧ p j then 1 else 0) +
          (if p i then 1 else 0)) =
        finSum (fun i => (if p i then 1 else 0) * finSum (fun j => if p j then 1 else 0)) := by
      refine finSum_congr _ _ (fun i => ?_)
      by_cases hp : p i
      · simp only [hp, true_and, ↓reduceIte, Nat.one_mul]
        have hadd : finSum (fun j => if i ≠ j ∧ p j then 1 else 0) +
            finSum (fun j => if i = j then 1 else 0) =
            finSum (fun j => if p j then 1 else 0) := by
          rw [← finSum_add]
          exact finSum_congr _ _ (fun j => by
            by_cases hij : i = j
            · subst hij; simp [hp]
            · by_cases hpj : p j <;> simp [hij, hpj])
        rw [finSum_ite_eq_symm] at hadd
        exact hadd
      · simp only [hp, false_and, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        exact (finSum_eq_zero_iff _).mpr (fun _ => by simp)
    rw [hlhs, finSum_mul_right]
  cases h : finCount p with
  | zero => rw [h] at h1; simp at h1; exact h1
  | succ k =>
    rw [h] at h1
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ] at h1
    omega

theorem enum_of_finCount {n k : Nat} (p : Fin n → Prop) [DecidablePred p]
    (hk : finCount p = k) :
    ∃ e : Fin k → Fin n,
      (∀ t, p (e t)) ∧
      (∀ t1 t2, e t1 = e t2 → t1 = t2) ∧
      (∀ i, p i → ∃ t, e t = i) := by
  let filt := (List.finRange n).filter (fun i => decide (p i))
  have hlen : filt.length = k := by
    rw [← hk]; exact lSum_filter_len (List.finRange n) p
  have hnd : filt.Nodup := (List.nodup_finRange n).filter _
  refine ⟨fun t => filt[t.val]'(by omega), ?_, ?_, ?_⟩
  · intro t
    have hmem : filt[t.val]'(by omega) ∈ filt := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · intro t1 t2 heq
    exact Fin.ext (nodup_getElem_inj filt hnd (by omega) (by omega) heq)
  · intro i hi
    have hmem : i ∈ filt := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
    exact ⟨⟨idx, by omega⟩, hget⟩

-- ============================================================================
-- Section 4: Universal Double-Counting Lemmas for NontrivialPBD5
-- ============================================================================

abbrev BIdx {v : Nat} (P : NontrivialPBD5 v) := Fin P.blocks.length

def blk {v : Nat} (P : NontrivialPBD5 v) (i : BIdx P) : List (Fin v) := P.blocks[i]

def Bcount {v : Nat} (P : NontrivialPBD5 v) (k : Nat) : Nat :=
  finCount (fun i : BIdx P => (blk P i).length = k)

def degK {v : Nat} (P : NontrivialPBD5 v) (x : Fin v) (k : Nat) : Nat :=
  finCount (fun i : BIdx P => (blk P i).length = k ∧ x ∈ blk P i)

def deg {v : Nat} (P : NontrivialPBD5 v) (x : Fin v) : Nat :=
  finCount (fun i : BIdx P => x ∈ blk P i)

theorem blk_nodup {v : Nat} (P : NontrivialPBD5 v) (i : BIdx P) :
    (blk P i).Nodup :=
  P.block_nodup (blk P i) (List.getElem_mem _)

theorem blk_size_ge {v : Nat} (P : NontrivialPBD5 v) (i : BIdx P) :
    5 ≤ (blk P i).length :=
  P.block_size_ge (blk P i) (List.getElem_mem _)

theorem blk_size_lt {v : Nat} (P : NontrivialPBD5 v) (i : BIdx P) :
    (blk P i).length < v :=
  P.block_size_lt (blk P i) (List.getElem_mem _)

theorem unique_blk {v : Nat} (P : NontrivialPBD5 v) {x y : Fin v} (hxy : x ≠ y) :
    ∃ i : BIdx P, (x ∈ blk P i ∧ y ∈ blk P i) ∧
      ∀ j : BIdx P, x ∈ blk P j ∧ y ∈ blk P j → j = i :=
  P.unique_block x y hxy

theorem inter_le_one {v : Nat} (P : NontrivialPBD5 v) {i j : BIdx P} (hij : i ≠ j)
    {x y : Fin v} (hxi : x ∈ blk P i) (hyi : y ∈ blk P i)
    (hxj : x ∈ blk P j) (hyj : y ∈ blk P j) : x = y :=
  Classical.byContradiction fun hxy => by
    rcases unique_blk P hxy with ⟨b, _, hub⟩
    have hi : i = b := hub i ⟨hxi, hyi⟩
    have hj : j = b := hub j ⟨hxj, hyj⟩
    exact hij (hi.trans hj.symm)

theorem inter_card_le_one {v : Nat} (P : NontrivialPBD5 v) {i j : BIdx P} (hij : i ≠ j) :
    finCount (fun x : Fin v => x ∈ blk P i ∧ x ∈ blk P j) ≤ 1 :=
  finCount_le_one_of_unique _ (fun _ _ ⟨h1i, h1j⟩ ⟨h2i, h2j⟩ =>
    inter_le_one P hij h1i h2i h1j h2j)

theorem point_degree_sum {v : Nat} (P : NontrivialPBD5 v) (x : Fin v) :
    finSum (fun i : BIdx P => if x ∈ blk P i then (blk P i).length - 1 else 0) = v - 1 := by
  have h1 : finCount (fun y : Fin v => y ≠ x) = v - 1 := by
    have hnot := finCount_not (fun y : Fin v => y = x)
    have heq1 : finCount (fun y : Fin v => y = x) = 1 := finSum_ite_eq x 1
    have hcongr : finCount (fun y : Fin v => y ≠ x) = finCount (fun y : Fin v => ¬ y = x) := rfl
    omega
  rw [← h1]
  have h2 : finCount (fun y : Fin v => y ≠ x) =
      finSum (fun y : Fin v =>
        finSum (fun i : BIdx P => if y ≠ x ∧ x ∈ blk P i ∧ y ∈ blk P i then 1 else 0)) := by
    unfold finCount
    refine finSum_congr _ _ (fun y => ?_)
    by_cases hyx : y = x
    · have hny : ¬ (y ≠ x) := fun h => h hyx
      rw [iteF hny]
      exact ((finSum_eq_zero_iff _).mpr (fun _ => by simp [hyx])).symm
    · have hne : y ≠ x := hyx
      have hne' : x ≠ y := fun h => hyx h.symm
      have hone : finCount (fun i : BIdx P => x ∈ blk P i ∧ y ∈ blk P i) = 1 :=
        finCount_eq_one_of_exists_unique _ (unique_blk P hne')
      rw [iteT hne]
      exact hone.symm.trans (finSum_congr _ _ (fun i => by simp [hne]))
  rw [h2, finSum_comm]
  refine finSum_congr _ _ (fun i => ?_)
  by_cases hxi : x ∈ blk P i
  · have heq := finCount_mem_erase (blk P i) (blk_nodup P i) x hxi
    rw [iteT hxi, ← heq]
    unfold finCount
    exact finSum_congr _ _ (fun y => by simp [hxi])
  · rw [iteF hxi]
    exact ((finSum_eq_zero_iff _).mpr (fun _ => by simp [hxi])).symm

def meetsBlock {v : Nat} (P : NontrivialPBD5 v) (i0 j : BIdx P) : Prop :=
  ∃ y : Fin v, y ∈ blk P i0 ∧ y ∈ blk P j

instance {v : Nat} (P : NontrivialPBD5 v) (i0 j : BIdx P) :
    Decidable (meetsBlock P i0 j) :=
  decidable_of_iff (∃ y ∈ blk P i0, y ∈ blk P j)
    ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, h2⟩⟩

theorem off_block_meets_count {v : Nat} (P : NontrivialPBD5 v) (i0 : BIdx P) (x : Fin v)
    (hx : x ∉ blk P i0) :
    finCount (fun j : BIdx P => x ∈ blk P j ∧ meetsBlock P i0 j) = (blk P i0).length := by
  have h1 : finCount (fun y : Fin v => y ∈ blk P i0) = (blk P i0).length :=
    finCount_mem_of_nodup (blk P i0) (blk_nodup P i0)
  rw [← h1]
  have h2 : finCount (fun y : Fin v => y ∈ blk P i0) =
      finSum (fun y : Fin v =>
        finSum (fun j : BIdx P => if y ∈ blk P i0 ∧ x ∈ blk P j ∧ y ∈ blk P j then 1 else 0)) := by
    unfold finCount
    refine finSum_congr _ _ (fun y => ?_)
    by_cases hy : y ∈ blk P i0
    · have hxy : x ≠ y := fun h => hx (h ▸ hy)
      have hone := finCount_eq_one_of_exists_unique _ (unique_blk P hxy)
      rw [iteT hy]
      exact hone.symm.trans (finSum_congr _ _ (fun j => by simp [hy]))
    · rw [iteF hy]
      exact ((finSum_eq_zero_iff _).mpr (fun _ => by simp [hy])).symm
  rw [h2, finSum_comm]
  unfold finCount
  refine finSum_congr _ _ (fun j => ?_)
  by_cases hcond : x ∈ blk P j ∧ meetsBlock P i0 j
  · rcases hcond with ⟨hxj, ⟨y0, hy0i, hy0j⟩⟩
    have hij : j ≠ i0 := fun h => hx (h ▸ hxj)
    have hboth : x ∈ blk P j ∧ meetsBlock P i0 j := ⟨hxj, ⟨y0, hy0i, hy0j⟩⟩
    rw [iteT hboth]
    exact (finCount_eq_one_of_exists_unique
      (fun y : Fin v => y ∈ blk P i0 ∧ x ∈ blk P j ∧ y ∈ blk P j)
      ⟨y0, ⟨hy0i, hxj, hy0j⟩,
        fun y ⟨hyi, _, hyj⟩ => inter_le_one P hij hyj hy0j hyi hy0i⟩).symm
  · rw [iteF hcond]
    exact ((finSum_eq_zero_iff _).mpr (fun y => by
      by_cases h : y ∈ blk P i0 ∧ x ∈ blk P j ∧ y ∈ blk P j
      · exact absurd ⟨h.2.1, ⟨y, h.1, h.2.2⟩⟩ hcond
      · rw [iteF h])).symm

theorem off_block_deg_ge {v : Nat} (P : NontrivialPBD5 v) (i0 : BIdx P) (x : Fin v)
    (hx : x ∉ blk P i0) : (blk P i0).length ≤ deg P x := by
  rw [← off_block_meets_count P i0 x hx]
  exact finCount_le _ _ (fun _ h => h.1)

theorem off_block_deg_sum_ge {v : Nat} (P : NontrivialPBD5 v) (x : Fin v) :
    4 * deg P x ≤ v - 1 := by
  have h1 := point_degree_sum P x
  have h2 : finSum (fun i : BIdx P => if x ∈ blk P i then 4 else 0) ≤
      finSum (fun i : BIdx P => if x ∈ blk P i then (blk P i).length - 1 else 0) :=
    finSum_le _ _ (fun i => by
      by_cases h : x ∈ blk P i
      · have h5 := blk_size_ge P i; simp [h]; omega
      · simp [h])
  have h3 : finSum (fun i : BIdx P => if x ∈ blk P i then 4 else 0) = 4 * deg P x := by
    unfold deg finCount
    rw [← finSum_mul_left]
    exact finSum_congr _ _ (fun i => by by_cases h : x ∈ blk P i <;> simp [h])
  omega

theorem block_size_bound {v : Nat} (P : NontrivialPBD5 v) (i0 : BIdx P) :
    4 * (blk P i0).length ≤ v - 1 := by
  have hlt := blk_size_lt P i0
  have hcnt : finCount (fun x : Fin v => x ∈ blk P i0) = (blk P i0).length :=
    finCount_mem_of_nodup (blk P i0) (blk_nodup P i0)
  have hnot : 0 < finCount (fun x : Fin v => x ∉ blk P i0) := by
    have := finCount_not (fun x : Fin v => x ∈ blk P i0)
    omega
  rcases (finCount_pos_iff _).mp hnot with ⟨x, hx⟩
  have hdeg := off_block_deg_ge P i0 x hx
  have h4 := off_block_deg_sum_ge P x
  omega

-- Step 0: Exclude block size >= 8 for v = 32, 33, 34!
theorem no_block_size_8_of_33 (P : NontrivialPBD5 33) (i0 : BIdx P) :
    (blk P i0).length ≠ 8 := by
  intro h8
  have h_off_5 : ∀ x : Fin 33, x ∉ blk P i0 → ∀ j : BIdx P, x ∈ blk P j →
      (blk P j).length = 5 := by
    intro x hx j hxj
    have hdeg_ge : 8 ≤ deg P x := by rw [← h8]; exact off_block_deg_ge P i0 x hx
    have hsum : finSum (fun k : BIdx P => if x ∈ blk P k then (blk P k).length - 1 else 0) = 32 :=
      point_degree_sum P x
    have hge : ∀ k : BIdx P, (if x ∈ blk P k then 4 else 0) ≤
        (if x ∈ blk P k then (blk P k).length - 1 else 0) := by
      intro k; by_cases hk : x ∈ blk P k
      · have := blk_size_ge P k; simp [hk]; omega
      · simp [hk]
    have h4deg : finSum (fun k : BIdx P => if x ∈ blk P k then 4 else 0) = 4 * deg P x := by
      unfold deg finCount; rw [← finSum_mul_left]
      exact finSum_congr _ _ (fun k => by by_cases hk : x ∈ blk P k <;> simp [hk])
    have h4le : finSum (fun k : BIdx P => if x ∈ blk P k then 4 else 0) ≤
        finSum (fun k : BIdx P => if x ∈ blk P k then (blk P k).length - 1 else 0) := finSum_le _ _ hge
    have heq_sum : finSum (fun k : BIdx P => if x ∈ blk P k then 4 else 0) =
        finSum (fun k : BIdx P => if x ∈ blk P k then (blk P k).length - 1 else 0) := by
      rw [h4deg, hsum] at h4le
      rw [h4deg, hsum]
      omega
    have hj_eq := finSum_eq_of_le _ _ hge heq_sum j
    simp only [hxj, ↓reduceIte] at hj_eq
    have := blk_size_ge P j
    omega
  have hpos : 0 < finCount (fun y : Fin 33 => y ∈ blk P i0) := by
    rw [finCount_mem_of_nodup (blk P i0) (blk_nodup P i0)]; omega
  rcases (finCount_pos_iff _).mp hpos with ⟨y, hy⟩
  have h_other_5 : ∀ j : BIdx P, j ≠ i0 → y ∈ blk P j → (blk P j).length = 5 := by
    intro j hji hyj
    have hcap := inter_card_le_one P hji
    have hbj : finCount (fun x : Fin 33 => x ∈ blk P j) = (blk P j).length :=
      finCount_mem_of_nodup (blk P j) (blk_nodup P j)
    have hge5 := blk_size_ge P j
    have hsplit : finCount (fun x : Fin 33 => x ∈ blk P j ∧ x ∈ blk P i0) +
        finCount (fun x : Fin 33 => x ∈ blk P j ∧ x ∉ blk P i0) =
        finCount (fun x : Fin 33 => x ∈ blk P j) := by
      unfold finCount; rw [← finSum_add]
      exact finSum_congr _ _ (fun x => by
        by_cases h1 : x ∈ blk P j <;> by_cases h2 : x ∈ blk P i0 <;> simp [h1, h2])
    have hout_pos : 0 < finCount (fun x : Fin 33 => x ∈ blk P j ∧ x ∉ blk P i0) := by omega
    rcases (finCount_pos_iff _).mp hout_pos with ⟨x, hxj, hxnot⟩
    exact h_off_5 x hxnot j hxj
  have hsum_y := point_degree_sum P y
  have hdecomp : finSum (fun j : BIdx P => if y ∈ blk P j then (blk P j).length - 1 else 0) =
      finSum (fun j : BIdx P => if j = i0 then 7 else if y ∈ blk P j then 4 else 0) :=
    finSum_congr _ _ (fun j => by
      by_cases hji : j = i0
      · subst hji; simp [hy, h8]
      · by_cases hyj : y ∈ blk P j
        · have h5 := h_other_5 j hji hyj; simp [hji, hyj, h5]
        · simp [hji, hyj])
  rw [hdecomp] at hsum_y
  have hsplit_y : finSum (fun j : BIdx P => if j = i0 then 7 else if y ∈ blk P j then 4 else 0) =
      finSum (fun j : BIdx P => if j = i0 then 7 else 0) +
      finSum (fun j : BIdx P => if j ≠ i0 ∧ y ∈ blk P j then 4 else 0) := by
    rw [← finSum_add]
    exact finSum_congr _ _ (fun j => by
      by_cases hji : j = i0 <;> by_cases hyj : y ∈ blk P j <;> simp [hji, hyj])
  rw [hsplit_y, finSum_ite_eq] at hsum_y
  have h4mul : finSum (fun j : BIdx P => if j ≠ i0 ∧ y ∈ blk P j then 4 else 0) =
      4 * finCount (fun j : BIdx P => j ≠ i0 ∧ y ∈ blk P j) := by
    unfold finCount; rw [← finSum_mul_left]
    exact finSum_congr _ _ (fun j => by by_cases h : j ≠ i0 ∧ y ∈ blk P j <;> simp [h])
  rw [h4mul] at hsum_y
  omega

theorem no_block_size_8_of_34 (P : NontrivialPBD5 34) (i0 : BIdx P) :
    (blk P i0).length ≠ 8 := by
  intro h8
  have h_off_deg : ∀ x : Fin 34, x ∉ blk P i0 → deg P x = 8 := by
    intro x hx
    have hge : 8 ≤ deg P x := by rw [← h8]; exact off_block_deg_ge P i0 x hx
    have h4 := off_block_deg_sum_ge P x
    omega
  have h_off_one6 : ∀ x : Fin 34, x ∉ blk P i0 →
      finCount (fun j : BIdx P => x ∈ blk P j ∧ (blk P j).length = 6) = 1 := by
    intro x hx
    have hd8 := h_off_deg x hx
    have hsum : finSum (fun j : BIdx P => if x ∈ blk P j then (blk P j).length - 1 else 0) = 33 :=
      point_degree_sum P x
    have hexcess : finSum (fun j : BIdx P => if x ∈ blk P j then (blk P j).length - 5 else 0) +
        4 * deg P x = 33 := by
      have h4deg : 4 * deg P x = finSum (fun j : BIdx P => if x ∈ blk P j then 4 else 0) := by
        unfold deg finCount; rw [← finSum_mul_left]
        exact (finSum_congr _ _ (fun j => by by_cases h : x ∈ blk P j <;> simp [h])).symm
      rw [h4deg, ← finSum_add, ← hsum]
      exact finSum_congr _ _ (fun j => by
        by_cases h : x ∈ blk P j
        · have h5 := blk_size_ge P j; simp [h]; omega
        · simp [h])
    have hex1 : finSum (fun j : BIdx P => if x ∈ blk P j then (blk P j).length - 5 else 0) = 1 := by
      omega
    have hno7 : ∀ j : BIdx P, x ∈ blk P j → (blk P j).length ≤ 6 := by
      intro j hxj
      exact Classical.byContradiction fun hgt => by
        have hterm : (if x ∈ blk P j then (blk P j).length - 5 else 0) ≥ 2 := by
          simp [hxj]; omega
        have hle_sum : (if x ∈ blk P j then (blk P j).length - 5 else 0) ≤
            finSum (fun k : BIdx P => if x ∈ blk P k then (blk P k).length - 5 else 0) := by
          rw [← finSum_ite_eq j (if x ∈ blk P j then (blk P j).length - 5 else 0)]
          exact finSum_le _ _ (fun k => by by_cases hk : k = j <;> simp [hk])
        omega
    rw [← hex1]
    unfold finCount
    exact finSum_congr _ _ (fun j => by
      by_cases hxj : x ∈ blk P j
      · have h5 := blk_size_ge P j
        have h6 := hno7 j hxj
        by_cases heq6 : (blk P j).length = 6 <;> simp [hxj, heq6] <;> omega
      · simp [hxj])
  have h6_meets_i0 : ∀ j : BIdx P, (blk P j).length = 6 →
      (∃ x : Fin 34, x ∉ blk P i0 ∧ x ∈ blk P j) →
      finCount (fun x : Fin 34 => x ∉ blk P i0 ∧ x ∈ blk P j) = 5 := by
    intro j hj6 ⟨x0, hx0not, hx0j⟩
    have hd8 := h_off_deg x0 hx0not
    have hm8 : finCount (fun k : BIdx P => x0 ∈ blk P k ∧ meetsBlock P i0 k) = 8 := by
      rw [off_block_meets_count P i0 x0 hx0not, h8]
    have hall_meet : ∀ k : BIdx P, (if x0 ∈ blk P k ∧ meetsBlock P i0 k then 1 else 0) =
        (if x0 ∈ blk P k then 1 else 0) :=
      finSum_eq_of_le _ _
        (fun k => by by_cases h1 : x0 ∈ blk P k <;> by_cases h2 : meetsBlock P i0 k <;> simp [h1, h2])
        (hm8.trans hd8.symm)
    have hjm : meetsBlock P i0 j := Classical.byContradiction fun hnm => by
      have hj_eq := hall_meet j
      simp [hx0j, hnm] at hj_eq
    rcases hjm with ⟨y0, hy0i, hy0j⟩
    have hji : j ≠ i0 := fun h => hx0not (h ▸ hx0j)
    have hcap1 : finCount (fun x : Fin 34 => x ∈ blk P i0 ∧ x ∈ blk P j) = 1 :=
      finCount_eq_one_of_exists_unique _ ⟨y0, ⟨hy0i, hy0j⟩,
        fun y ⟨hyi, hyj⟩ => inter_le_one P hji hyj hy0j hyi hy0i⟩
    have hsplit : finCount (fun x : Fin 34 => x ∈ blk P i0 ∧ x ∈ blk P j) +
        finCount (fun x : Fin 34 => x ∉ blk P i0 ∧ x ∈ blk P j) =
        finCount (fun x : Fin 34 => x ∈ blk P j) := by
      unfold finCount; rw [← finSum_add]
      exact finSum_congr _ _ (fun x => by
        by_cases h1 : x ∈ blk P i0 <;> by_cases h2 : x ∈ blk P j <;> simp [h1, h2])
    rw [hcap1, finCount_mem_of_nodup (blk P j) (blk_nodup P j), hj6] at hsplit
    omega
  have h26 : finCount (fun x : Fin 34 => x ∉ blk P i0) = 26 := by
    have := finCount_not (fun x : Fin 34 => x ∈ blk P i0)
    rw [finCount_mem_of_nodup (blk P i0) (blk_nodup P i0), h8] at this
    omega
  have hlhs : finSum (fun x : Fin 34 =>
      finSum (fun j : BIdx P => if x ∉ blk P i0 ∧ x ∈ blk P j ∧ (blk P j).length = 6 then 1 else 0)) = 26 := by
    rw [← h26]
    unfold finCount
    refine finSum_congr _ _ (fun x => ?_)
    by_cases hx : x ∉ blk P i0
    · rw [iteT hx]
      exact (finSum_congr _ _ (fun j => by simp [hx])).trans (h_off_one6 x hx)
    · rw [iteF hx]
      exact (finSum_eq_zero_iff _).mpr (fun _ => by simp [hx])
  rw [finSum_comm] at hlhs
  have hrhs : finSum (fun j : BIdx P =>
      finSum (fun x : Fin 34 => if x ∉ blk P i0 ∧ x ∈ blk P j ∧ (blk P j).length = 6 then 1 else 0)) =
      5 * finCount (fun j : BIdx P => (blk P j).length = 6 ∧ ∃ x : Fin 34, x ∉ blk P i0 ∧ x ∈ blk P j) := by
    unfold finCount
    rw [← finSum_mul_left]
    refine finSum_congr _ _ (fun j => ?_)
    by_cases hj6 : (blk P j).length = 6
    · by_cases hex : ∃ x : Fin 34, x ∉ blk P i0 ∧ x ∈ blk P j
      · have hboth : (blk P j).length = 6 ∧ ∃ x : Fin 34, x ∉ blk P i0 ∧ x ∈ blk P j := ⟨hj6, hex⟩
        rw [iteT hboth, Nat.mul_one, ← h6_meets_i0 j hj6 hex]
        unfold finCount
        exact finSum_congr _ _ (fun x => by simp [hj6])
      · have hnb : ¬ ((blk P j).length = 6 ∧ ∃ x : Fin 34, x ∉ blk P i0 ∧ x ∈ blk P j) :=
          fun h => hex h.2
        rw [iteF hnb, Nat.mul_zero]
        exact (finSum_eq_zero_iff _).mpr (fun x => by
          by_cases h : x ∉ blk P i0 ∧ x ∈ blk P j
          · exact absurd ⟨x, h⟩ hex
          · simp [hj6, h])
    · have hnb : ¬ ((blk P j).length = 6 ∧ ∃ x : Fin 34, x ∉ blk P i0 ∧ x ∈ blk P j) :=
        fun h => hj6 h.1
      rw [iteF hnb, Nat.mul_zero]
      exact (finSum_eq_zero_iff _).mpr (fun _ => by simp [hj6])
  rw [hrhs] at hlhs
  omega

theorem sizes_567_32 (P : NontrivialPBD5 32) (i : BIdx P) :
    (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7 := by
  have h5 := blk_size_ge P i
  have h4 := block_size_bound P i
  omega

theorem sizes_567_33 (P : NontrivialPBD5 33) (i : BIdx P) :
    (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7 := by
  have h5 := blk_size_ge P i
  have h4 := block_size_bound P i
  have h8 := no_block_size_8_of_33 P i
  omega

theorem sizes_567_34 (P : NontrivialPBD5 34) (i : BIdx P) :
    (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7 := by
  have h5 := blk_size_ge P i
  have h4 := block_size_bound P i
  have h8 := no_block_size_8_of_34 P i
  omega

theorem deg_eq_abc {v : Nat} (P : NontrivialPBD5 v)
    (h567 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7)
    (x : Fin v) :
    deg P x = degK P x 5 + degK P x 6 + degK P x 7 := by
  unfold deg degK finCount
  rw [← finSum_add, ← finSum_add]
  exact finSum_congr _ _ (fun i => by
    rcases h567 i with h | h | h <;> by_cases hx : x ∈ blk P i <;> simp [h, hx])

theorem point_eq_abc {v : Nat} (P : NontrivialPBD5 v)
    (h567 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7)
    (x : Fin v) :
    4 * degK P x 5 + 5 * degK P x 6 + 6 * degK P x 7 = v - 1 := by
  rw [← point_degree_sum P x]
  unfold degK finCount
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_add]
  exact finSum_congr _ _ (fun i => by
    rcases h567 i with h | h | h <;> by_cases hx : x ∈ blk P i <;> simp [h, hx])

theorem sum_degK {v : Nat} (P : NontrivialPBD5 v) (k : Nat) :
    finSum (fun x : Fin v => degK P x k) = k * Bcount P k := by
  unfold degK Bcount finCount
  rw [finSum_comm, ← finSum_mul_left]
  refine finSum_congr _ _ (fun i => ?_)
  by_cases hk : (blk P i).length = k
  · rw [iteT hk, Nat.mul_one]
    have h1 := finCount_mem_of_nodup (blk P i) (blk_nodup P i)
    rw [hk] at h1
    exact (finSum_congr _ _ (fun x => by simp [hk])).trans h1
  · rw [iteF hk, Nat.mul_zero]
    exact (finSum_eq_zero_iff _).mpr (fun _ => by simp [hk])

theorem global_pair_eq {v : Nat} (P : NontrivialPBD5 v)
    (h567 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7) :
    20 * Bcount P 5 + 30 * Bcount P 6 + 42 * Bcount P 7 = v * (v - 1) := by
  have h1 : finSum (fun x : Fin v => 4 * degK P x 5 + 5 * degK P x 6 + 6 * degK P x 7) =
      finSum (fun _ : Fin v => v - 1) :=
    finSum_congr _ _ (fun x => point_eq_abc P h567 x)
  rw [finSum_add, finSum_add, finSum_mul_left, finSum_mul_left, finSum_mul_left,
      sum_degK, sum_degK, sum_degK, finSum_const] at h1
  omega

theorem degK_le_Bcount {v : Nat} (P : NontrivialPBD5 v) (x : Fin v) (k : Nat) :
    degK P x k ≤ Bcount P k :=
  finCount_le _ _ (fun _ h => h.1)

theorem deg_lt_7_imp_c_eq_B7 {v : Nat} (P : NontrivialPBD5 v) (x : Fin v)
    (hdeg : deg P x < 7) : degK P x 7 = Bcount P 7 := by
  unfold degK Bcount
  refine finCount_congr _ _ (fun i => ?_)
  constructor
  · exact fun h => h.1
  · intro hi7
    refine ⟨hi7, Classical.byContradiction fun hxnot => ?_⟩
    have hge := off_block_deg_ge P i x hxnot
    omega

theorem sum_mul_le {v : Nat} (P : NontrivialPBD5 v) {k1 k2 : Nat} (hne : k1 ≠ k2) :
    finSum (fun x : Fin v => degK P x k1 * degK P x k2) ≤ Bcount P k1 * Bcount P k2 := by
  have h1 : finSum (fun x : Fin v => degK P x k1 * degK P x k2) =
      finSum (fun x : Fin v =>
        finSum (fun i : BIdx P =>
          finSum (fun j : BIdx P =>
            if (blk P i).length = k1 ∧ (blk P j).length = k2 ∧
               x ∈ blk P i ∧ x ∈ blk P j then 1 else 0))) := by
    refine finSum_congr _ _ (fun x => ?_)
    unfold degK finCount
    rw [← finSum_mul_right]
    refine finSum_congr _ _ (fun i => ?_)
    rw [← finSum_mul_left]
    refine finSum_congr _ _ (fun j => ?_)
    by_cases h1 : (blk P i).length = k1 <;> by_cases h2 : (blk P j).length = k2 <;>
      by_cases h3 : x ∈ blk P i <;> by_cases h4 : x ∈ blk P j <;> simp [h1, h2, h3, h4]
  rw [h1, finSum_comm]
  have h2 : finSum (fun i : BIdx P =>
      finSum (fun x : Fin v =>
        finSum (fun j : BIdx P =>
          if (blk P i).length = k1 ∧ (blk P j).length = k2 ∧
             x ∈ blk P i ∧ x ∈ blk P j then 1 else 0))) =
      finSum (fun i : BIdx P =>
        finSum (fun j : BIdx P =>
          finSum (fun x : Fin v =>
            if (blk P i).length = k1 ∧ (blk P j).length = k2 ∧
               x ∈ blk P i ∧ x ∈ blk P j then 1 else 0))) :=
    finSum_congr _ _ (fun _ => finSum_comm _)
  rw [h2]
  have h3 : Bcount P k1 * Bcount P k2 =
      finSum (fun i : BIdx P =>
        finSum (fun j : BIdx P =>
          if (blk P i).length = k1 ∧ (blk P j).length = k2 then 1 else 0)) := by
    unfold Bcount finCount
    rw [← finSum_mul_right]
    refine finSum_congr _ _ (fun i => ?_)
    rw [← finSum_mul_left]
    refine finSum_congr _ _ (fun j => ?_)
    by_cases h1 : (blk P i).length = k1 <;> by_cases h2 : (blk P j).length = k2 <;> simp [h1, h2]
  rw [h3]
  refine finSum_le _ _ (fun i => finSum_le _ _ (fun j => ?_))
  by_cases h12 : (blk P i).length = k1 ∧ (blk P j).length = k2
  · have hij : i ≠ j := fun h => hne (h12.1.symm.trans ((congrArg (fun idx => (blk P idx).length) h).trans h12.2))
    rw [iteT h12]
    have heq : finSum (fun x : Fin v =>
        if (blk P i).length = k1 ∧ (blk P j).length = k2 ∧ x ∈ blk P i ∧ x ∈ blk P j then 1 else 0) =
        finCount (fun x : Fin v => x ∈ blk P i ∧ x ∈ blk P j) :=
      finSum_congr _ _ (fun x => by simp [h12.1, h12.2])
    rw [heq]
    exact inter_card_le_one P hij
  · rw [iteF h12]
    have h0 : finSum (fun x : Fin v =>
        if (blk P i).length = k1 ∧ (blk P j).length = k2 ∧
           x ∈ blk P i ∧ x ∈ blk P j then 1 else 0) = 0 :=
      (finSum_eq_zero_iff _).mpr (fun x => by
        by_cases h : (blk P i).length = k1 ∧ (blk P j).length = k2 ∧
            x ∈ blk P i ∧ x ∈ blk P j
        · exact absurd ⟨h.1, h.2.1⟩ h12
        · simp [h])
    omega

theorem sum_pair_same_le {v : Nat} (P : NontrivialPBD5 v) (k : Nat) :
    finSum (fun x : Fin v => degK P x k * (degK P x k - 1)) ≤ Bcount P k * (Bcount P k - 1) := by
  have h1 : finSum (fun x : Fin v => degK P x k * (degK P x k - 1)) =
      finSum (fun x : Fin v =>
        finSum (fun i : BIdx P =>
          finSum (fun j : BIdx P =>
            if i ≠ j ∧ ((blk P i).length = k ∧ x ∈ blk P i) ∧
               ((blk P j).length = k ∧ x ∈ blk P j) then 1 else 0))) :=
    finSum_congr _ _ (fun x => (finSum_ne_self_mul _).symm)
  rw [h1, finSum_comm]
  have h2 : finSum (fun i : BIdx P =>
      finSum (fun x : Fin v =>
        finSum (fun j : BIdx P =>
          if i ≠ j ∧ ((blk P i).length = k ∧ x ∈ blk P i) ∧
             ((blk P j).length = k ∧ x ∈ blk P j) then 1 else 0))) =
      finSum (fun i : BIdx P =>
        finSum (fun j : BIdx P =>
          finSum (fun x : Fin v =>
            if i ≠ j ∧ ((blk P i).length = k ∧ x ∈ blk P i) ∧
               ((blk P j).length = k ∧ x ∈ blk P j) then 1 else 0))) :=
    finSum_congr _ _ (fun _ => finSum_comm _)
  rw [h2]
  unfold Bcount
  rw [← finSum_ne_self_mul (fun i : BIdx P => (blk P i).length = k)]
  refine finSum_le _ _ (fun i => finSum_le _ _ (fun j => ?_))
  by_cases hcond : i ≠ j ∧ (blk P i).length = k ∧ (blk P j).length = k
  · rw [iteT hcond]
    have heq : finSum (fun x : Fin v =>
        if i ≠ j ∧ ((blk P i).length = k ∧ x ∈ blk P i) ∧
           ((blk P j).length = k ∧ x ∈ blk P j) then 1 else 0) =
        finCount (fun x : Fin v => x ∈ blk P i ∧ x ∈ blk P j) :=
      finSum_congr _ _ (fun x => by simp [hcond.1, hcond.2.1, hcond.2.2])
    rw [heq]
    exact inter_card_le_one P hcond.1
  · rw [iteF hcond]
    have h0 : finSum (fun x : Fin v =>
        if i ≠ j ∧ ((blk P i).length = k ∧ x ∈ blk P i) ∧
           ((blk P j).length = k ∧ x ∈ blk P j) then 1 else 0) = 0 :=
      (finSum_eq_zero_iff _).mpr (fun x => by
        by_cases h : i ≠ j ∧ ((blk P i).length = k ∧ x ∈ blk P i) ∧
            ((blk P j).length = k ∧ x ∈ blk P j)
        · exact absurd ⟨h.1, h.2.1.1, h.2.2.1⟩ hcond
        · simp [h])
    omega

theorem block_meet_sum_le {v : Nat} (P : NontrivialPBD5 v) (i0 : BIdx P) {k : Nat}
    (hne : (blk P i0).length ≠ k) :
    finSum (fun x : Fin v => if x ∈ blk P i0 then degK P x k else 0) ≤ Bcount P k := by
  have h1 : finSum (fun x : Fin v => if x ∈ blk P i0 then degK P x k else 0) =
      finSum (fun x : Fin v =>
        finSum (fun j : BIdx P =>
          if (blk P j).length = k ∧ x ∈ blk P i0 ∧ x ∈ blk P j then 1 else 0)) := by
    refine finSum_congr _ _ (fun x => ?_)
    by_cases hx : x ∈ blk P i0
    · rw [iteT hx]
      unfold degK finCount
      exact finSum_congr _ _ (fun j => by
        by_cases h1 : (blk P j).length = k <;> by_cases h2 : x ∈ blk P j <;> simp [hx, h1, h2])
    · rw [iteF hx]
      exact ((finSum_eq_zero_iff _).mpr (fun _ => by simp [hx])).symm
  rw [h1, finSum_comm]
  unfold Bcount finCount
  refine finSum_le _ _ (fun j => ?_)
  by_cases hj : (blk P j).length = k
  · have hij : i0 ≠ j := fun h => hne (h ▸ hj)
    rw [iteT hj]
    have heq : finSum (fun x : Fin v =>
        if (blk P j).length = k ∧ x ∈ blk P i0 ∧ x ∈ blk P j then 1 else 0) =
        finCount (fun x : Fin v => x ∈ blk P i0 ∧ x ∈ blk P j) :=
      finSum_congr _ _ (fun x => by simp [hj])
    rw [heq]
    exact inter_card_le_one P hij
  · rw [iteF hj]
    have h0 : finSum (fun x : Fin v =>
        if (blk P j).length = k ∧ x ∈ blk P i0 ∧ x ∈ blk P j then 1 else 0) = 0 :=
      (finSum_eq_zero_iff _).mpr (fun _ => by simp [hj])
    omega

-- ============================================================================
-- Section 5: Complete Proof of `no_pbd_34` (Pure Double-Counting Arithmetic!)
-- ============================================================================

private theorem pt_types_34 (a b c : Nat) (h : 4 * a + 5 * b + 6 * c = 33) :
    (a = 7 ∧ b = 1 ∧ c = 0) ∨
    (a = 2 ∧ b = 5 ∧ c = 0) ∨
    (a = 3 ∧ b = 3 ∧ c = 1) ∨
    (a = 4 ∧ b = 1 ∧ c = 2) ∨
    (a = 0 ∧ b = 3 ∧ c = 3) ∨
    (a = 1 ∧ b = 1 ∧ c = 4) := by
  match c with
  | 0 =>
    by_cases hb : b = 1
    · left; omega
    · right; left; omega
  | 1 => right; right; left; omega
  | 2 => right; right; right; left; omega
  | 3 => right; right; right; right; left; omega
  | 4 => right; right; right; right; right; omega
  | _ + 5 => omega

theorem no_pbd_34 (P : NontrivialPBD5 34) : False := by
  have h567 := sizes_567_34 P
  let B5 := Bcount P 5
  let B6 := Bcount P 6
  let B7 := Bcount P 7
  have hpair : 20 * B5 + 30 * B6 + 42 * B7 = 1122 := global_pair_eq P h567
  let a := fun x : Fin 34 => degK P x 5
  let b := fun x : Fin 34 => degK P x 6
  let c := fun x : Fin 34 => degK P x 7
  have hpt : ∀ x : Fin 34,
      (a x = 7 ∧ b x = 1 ∧ c x = 0) ∨
      (a x = 2 ∧ b x = 5 ∧ c x = 0) ∨
      (a x = 3 ∧ b x = 3 ∧ c x = 1) ∨
      (a x = 4 ∧ b x = 1 ∧ c x = 2) ∨
      (a x = 0 ∧ b x = 3 ∧ c x = 3) ∨
      (a x = 1 ∧ b x = 1 ∧ c x = 4) := fun x => pt_types_34 (a x) (b x) (c x) (point_eq_abc P h567 x)
  let n7 := finCount (fun x : Fin 34 => a x = 7 ∧ b x = 1 ∧ c x = 0)
  let n2 := finCount (fun x : Fin 34 => a x = 2 ∧ b x = 5 ∧ c x = 0)
  let n3 := finCount (fun x : Fin 34 => a x = 3 ∧ b x = 3 ∧ c x = 1)
  let n4 := finCount (fun x : Fin 34 => a x = 4 ∧ b x = 1 ∧ c x = 2)
  let n0 := finCount (fun x : Fin 34 => a x = 0 ∧ b x = 3 ∧ c x = 3)
  let n1 := finCount (fun x : Fin 34 => a x = 1 ∧ b x = 1 ∧ c x = 4)
  have hsum_eval : ∀ (F : Nat → Nat → Nat → Nat),
      finSum (fun x : Fin 34 => F (a x) (b x) (c x)) =
      F 7 1 0 * n7 + F 2 5 0 * n2 + F 3 3 1 * n3 + F 4 1 2 * n4 + F 0 3 3 * n0 + F 1 1 4 * n1 := by
    intro F
    dsimp only [n7, n2, n3, n4, n0, n1]
    unfold finCount
    repeat rw [← finSum_mul_left]
    repeat rw [← finSum_add]
    exact finSum_congr _ _ (fun x => by
      rcases hpt x with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
        simp [ha, hb, hc])
  have htot : n7 + n2 + n3 + n4 + n0 + n1 = 34 := by
    have h := hsum_eval (fun _ _ _ => 1)
    rw [finSum_const] at h; omega
  have hsumA : 7 * n7 + 2 * n2 + 3 * n3 + 4 * n4 + n1 = 5 * B5 := by
    have h := hsum_eval (fun av _ _ => av)
    rw [sum_degK P 5] at h; omega
  have hsumB : n7 + 5 * n2 + 3 * n3 + n4 + 3 * n0 + n1 = 6 * B6 := by
    have h := hsum_eval (fun _ bv _ => bv)
    rw [sum_degK P 6] at h; omega
  have hsumC : n3 + 2 * n4 + 3 * n0 + 4 * n1 = 7 * B7 := by
    have h := hsum_eval (fun _ _ cv => cv)
    rw [sum_degK P 7] at h; omega
  have hcc : 2 * n4 + 6 * n0 + 12 * n1 ≤ B7 * (B7 - 1) := by
    have h := hsum_eval (fun _ _ cv => cv * (cv - 1))
    have hle : finSum (fun x : Fin 34 => c x * (c x - 1)) ≤ B7 * (B7 - 1) := sum_pair_same_le P 7
    omega
  have hbb : 20 * n2 + 6 * n3 + 6 * n0 ≤ B6 * (B6 - 1) := by
    have h := hsum_eval (fun _ bv _ => bv * (bv - 1))
    have hle : finSum (fun x : Fin 34 => b x * (b x - 1)) ≤ B6 * (B6 - 1) := sum_pair_same_le P 6
    omega
  have hac : 3 * n3 + 8 * n4 + 4 * n1 ≤ B5 * B7 := by
    have h := hsum_eval (fun av _ cv => av * cv)
    have hle : finSum (fun x : Fin 34 => a x * c x) ≤ B5 * B7 := sum_mul_le P (by decide : (5 : Nat) ≠ 7)
    omega
  have hbc : 3 * n3 + 2 * n4 + 9 * n0 + 4 * n1 ≤ B6 * B7 := by
    have h := hsum_eval (fun _ bv cv => bv * cv)
    have hle : finSum (fun x : Fin 34 => b x * c x) ≤ B6 * B7 := sum_mul_le P (by decide : (6 : Nat) ≠ 7)
    omega
  have hn0_imp : n0 > 0 → B7 = 3 := by
    intro hpos
    rcases (finCount_pos_iff _).mp hpos with ⟨x, ha, hb, hc⟩
    have hd : deg P x < 7 := by
      have hdeq : deg P x = a x + b x + c x := deg_eq_abc P h567 x
      omega
    have heq7 : c x = B7 := deg_lt_7_imp_c_eq_B7 P x hd
    omega
  have hn1_imp : n1 > 0 → B7 = 4 := by
    intro hpos
    rcases (finCount_pos_iff _).mp hpos with ⟨x, ha, hb, hc⟩
    have hd : deg P x < 7 := by
      have hdeq : deg P x = a x + b x + c x := deg_eq_abc P h567 x
      omega
    have heq7 : c x = B7 := deg_lt_7_imp_c_eq_B7 P x hd
    omega
  have hn0 : n0 = 0 := Classical.byContradiction fun h => by
    have := hn0_imp (by omega); omega
  have hn1 : n1 = 0 := Classical.byContradiction fun h => by
    have := hn1_imp (by omega); omega
  have hB7_cases : B7 = 1 ∨ B7 = 6 := by omega
  rcases hB7_cases with hB7_1 | hB7_6
  · have hn4 : n4 = 0 := by rw [hB7_1] at hcc; omega
    have h_params : B5 = 21 ∧ B6 = 22 ∧ n7 = 6 ∧ n2 = 21 ∧ n3 = 7 := by
      rw [hB7_1] at hpair hsumC hac hbc
      omega
    rcases h_params with ⟨hB5, hB6, hn7, hn2, hn3⟩
    have hL_pos : 0 < Bcount P 7 := by omega
    rcases (finCount_pos_iff _).mp hL_pos with ⟨L, hL7⟩
    have hM_exists : ∃ M : BIdx P, (blk P M).length = 6 ∧ ¬ meetsBlock P L M :=
      Classical.byContradiction fun hall => by
        have hsub : Bcount P 6 ≤ finSum (fun x : Fin 34 => if x ∈ blk P L then b x else 0) := by
          have h1 : Bcount P 6 = finCount (fun j : BIdx P => (blk P j).length = 6 ∧ meetsBlock P L j) :=
            finCount_congr _ _ (fun j => ⟨fun hj6 => ⟨hj6, Classical.byContradiction fun hnm =>
              hall ⟨j, hj6, hnm⟩⟩, fun h => h.1⟩)
          rw [h1]
          have h2 : finSum (fun x : Fin 34 => if x ∈ blk P L then b x else 0) =
              finSum (fun j : BIdx P =>
                finSum (fun x : Fin 34 => if (blk P j).length = 6 ∧ x ∈ blk P L ∧ x ∈ blk P j then 1 else 0)) := by
            rw [finSum_comm]
            refine finSum_congr _ _ (fun x => ?_)
            by_cases hx : x ∈ blk P L
            · rw [iteT hx]
              dsimp only [b]; unfold degK finCount
              exact finSum_congr _ _ (fun j => by
                by_cases h1 : (blk P j).length = 6 <;> by_cases h2 : x ∈ blk P j <;> simp [hx, h1, h2])
            · rw [iteF hx]
              exact ((finSum_eq_zero_iff _).mpr (fun _ => by simp [hx])).symm
          rw [h2]
          unfold finCount
          refine finSum_le _ _ (fun j => ?_)
          by_cases hj : (blk P j).length = 6 ∧ meetsBlock P L j
          · rw [iteT hj]
            rcases hj with ⟨hj6, ⟨y, hyL, hyj⟩⟩
            exact (finCount_pos_iff (fun x : Fin 34 => (blk P j).length = 6 ∧ x ∈ blk P L ∧ x ∈ blk P j)).mpr
              ⟨y, hj6, hyL, hyj⟩
          · rw [iteF hj]
            exact Nat.zero_le _
        have hsumL_b : finSum (fun x : Fin 34 => if x ∈ blk P L then b x else 0) = 21 := by
          have h3 : finSum (fun x : Fin 34 => if x ∈ blk P L then b x else 0) =
              3 * finCount (fun x : Fin 34 => x ∈ blk P L) := by
            unfold finCount; rw [← finSum_mul_left]
            refine finSum_congr _ _ (fun x => ?_)
            by_cases hx : x ∈ blk P L
            · have hcx_pos : 0 < c x := (finCount_pos_iff _).mpr ⟨L, hL7, hx⟩
              have hbx : b x = 3 := by
                rcases hpt x with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
                · omega
                · omega
                · exact hb
                · exfalso
                  have : 0 < n4 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩
                  omega
                · exfalso
                  have : 0 < n0 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩
                  omega
                · exfalso
                  have : 0 < n1 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩
                  omega
              simp [hx, hbx]
            · simp [hx]
          rw [h3, finCount_mem_of_nodup (blk P L) (blk_nodup P L), hL7]
        omega
    rcases hM_exists with ⟨M, hM6, hMdisj⟩
    have hM_a7 : ∀ w : Fin 34, w ∈ blk P M → a w = 7 := by
      intro w hwM
      have hwNotL : w ∉ blk P L := fun hwL => hMdisj ⟨w, hwL, hwM⟩
      have hm7 : finCount (fun j : BIdx P => w ∈ blk P j ∧ meetsBlock P L j) = 7 := by
        rw [off_block_meets_count P L w hwNotL, hL7]
      have hdeg8 : 8 ≤ deg P w := by
        have hsplit : finCount (fun j : BIdx P => w ∈ blk P j ∧ meetsBlock P L j) +
            finCount (fun j : BIdx P => w ∈ blk P j ∧ ¬ meetsBlock P L j) = deg P w := by
          unfold deg finCount; rw [← finSum_add]
          exact finSum_congr _ _ (fun j => by
            by_cases h1 : w ∈ blk P j <;> by_cases h2 : meetsBlock P L j <;> simp [h1, h2])
        have hpos_nm : 0 < finCount (fun j : BIdx P => w ∈ blk P j ∧ ¬ meetsBlock P L j) :=
          (finCount_pos_iff _).mpr ⟨M, hwM, hMdisj⟩
        omega
      have hdeg_eq : deg P w = a w + b w + c w := deg_eq_abc P h567 w
      rcases hpt w with ⟨ha, _, _⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · exact ha
      · omega
      · omega
      · omega
      · omega
      · omega
    have hsumM_a : finSum (fun w : Fin 34 => if w ∈ blk P M then a w else 0) = 42 := by
      have h1 : finSum (fun w : Fin 34 => if w ∈ blk P M then a w else 0) =
          7 * finCount (fun w : Fin 34 => w ∈ blk P M) := by
        unfold finCount; rw [← finSum_mul_left]
        exact finSum_congr _ _ (fun w => by
          by_cases hw : w ∈ blk P M
          · simp [hw, hM_a7 w hw]
          · simp [hw])
      rw [h1, finCount_mem_of_nodup (blk P M) (blk_nodup P M), hM6]
    have hle : finSum (fun w : Fin 34 => if w ∈ blk P M then a w else 0) ≤ B5 :=
      block_meet_sum_le P M (by omega : (blk P M).length ≠ 5)
    omega
  · rw [hB7_6] at hpair hsumC hcc hac hbc
    have hB6_11 : B6 = 11 := by omega
    rw [hB6_11] at hpair hsumB hbb hbc
    omega

-- ============================================================================
-- Section 6: Complete Proof of `no_pbd_33` (Arithmetic + K_8 -> K_5 Petersen!)
-- ============================================================================

private theorem inter_eq_one_of_pair_same_eq {v : Nat} (P : NontrivialPBD5 v) (k : Nat)
    (heq_total : finSum (fun x : Fin v => degK P x k * (degK P x k - 1)) =
      Bcount P k * (Bcount P k - 1))
    {i j : BIdx P} (hij : i ≠ j) (hi : (blk P i).length = k) (hj : (blk P j).length = k) :
    finCount (fun x : Fin v => x ∈ blk P i ∧ x ∈ blk P j) = 1 := by
  have h1 : finSum (fun x : Fin v => degK P x k * (degK P x k - 1)) =
      finSum (fun i' : BIdx P =>
        finSum (fun j' : BIdx P =>
          finSum (fun x : Fin v =>
            if i' ≠ j' ∧ ((blk P i').length = k ∧ x ∈ blk P i') ∧
               ((blk P j').length = k ∧ x ∈ blk P j') then 1 else 0))) := by
    have ha : finSum (fun x : Fin v => degK P x k * (degK P x k - 1)) =
        finSum (fun x : Fin v =>
          finSum (fun i' : BIdx P =>
            finSum (fun j' : BIdx P =>
              if i' ≠ j' ∧ ((blk P i').length = k ∧ x ∈ blk P i') ∧
                 ((blk P j').length = k ∧ x ∈ blk P j') then 1 else 0))) :=
      finSum_congr _ _ (fun x => (finSum_ne_self_mul _).symm)
    rw [ha, finSum_comm]
    exact finSum_congr _ _ (fun _ => finSum_comm _)
  have h2 : Bcount P k * (Bcount P k - 1) =
      finSum (fun i' : BIdx P =>
        finSum (fun j' : BIdx P =>
          if i' ≠ j' ∧ (blk P i').length = k ∧ (blk P j').length = k then 1 else 0)) := by
    unfold Bcount; exact (finSum_ne_self_mul _).symm
  have hle_inner : ∀ i' j' : BIdx P,
      finSum (fun x : Fin v =>
        if i' ≠ j' ∧ ((blk P i').length = k ∧ x ∈ blk P i') ∧
           ((blk P j').length = k ∧ x ∈ blk P j') then 1 else 0) ≤
      (if i' ≠ j' ∧ (blk P i').length = k ∧ (blk P j').length = k then 1 else 0) := by
    intro i' j'
    by_cases hcond : i' ≠ j' ∧ (blk P i').length = k ∧ (blk P j').length = k
    · rw [iteT hcond]
      have hsub : finSum (fun x : Fin v =>
          if i' ≠ j' ∧ ((blk P i').length = k ∧ x ∈ blk P i') ∧
             ((blk P j').length = k ∧ x ∈ blk P j') then 1 else 0) =
          finCount (fun x : Fin v => x ∈ blk P i' ∧ x ∈ blk P j') :=
        finSum_congr _ _ (fun x => by simp [hcond.1, hcond.2.1, hcond.2.2])
      rw [hsub]; exact inter_card_le_one P hcond.1
    · rw [iteF hcond]
      have h0 : finSum (fun x : Fin v =>
          if i' ≠ j' ∧ ((blk P i').length = k ∧ x ∈ blk P i') ∧
             ((blk P j').length = k ∧ x ∈ blk P j') then 1 else 0) = 0 :=
        (finSum_eq_zero_iff _).mpr (fun x => by
          by_cases h : i' ≠ j' ∧ ((blk P i').length = k ∧ x ∈ blk P i') ∧
              ((blk P j').length = k ∧ x ∈ blk P j')
          · exact absurd ⟨h.1, h.2.1.1, h.2.2.1⟩ hcond
          · rw [iteF h])
      omega
  have hle_outer : ∀ i' : BIdx P,
      finSum (fun j' : BIdx P =>
        finSum (fun x : Fin v =>
          if i' ≠ j' ∧ ((blk P i').length = k ∧ x ∈ blk P i') ∧
             ((blk P j').length = k ∧ x ∈ blk P j') then 1 else 0)) ≤
      finSum (fun j' : BIdx P =>
        if i' ≠ j' ∧ (blk P i').length = k ∧ (blk P j').length = k then 1 else 0) :=
    fun i' => finSum_le _ _ (fun j' => hle_inner i' j')
  have heq_outer := finSum_eq_of_le _ _ hle_outer (h1.symm.trans (heq_total.trans h2)) i
  have heq_ij := finSum_eq_of_le _ _ (hle_inner i) heq_outer j
  have hcond : i ≠ j ∧ (blk P i).length = k ∧ (blk P j).length = k := ⟨hij, hi, hj⟩
  rw [iteT hcond] at heq_ij
  have hsub : finSum (fun x : Fin v =>
      if i ≠ j ∧ ((blk P i).length = k ∧ x ∈ blk P i) ∧
         ((blk P j).length = k ∧ x ∈ blk P j) then 1 else 0) =
      finCount (fun x : Fin v => x ∈ blk P i ∧ x ∈ blk P j) :=
    finSum_congr _ _ (fun x => by simp [hij, hi, hj])
  exact hsub.symm.trans heq_ij

-- K_5 Petersen finite kernel:
def k4VertsN (u : Nat) : List Nat :=
  match u with
  | 0 => [1, 2, 3, 4]
  | 1 => [0, 2, 3, 4]
  | 2 => [0, 1, 3, 4]
  | 3 => [0, 1, 2, 4]
  | _ => [0, 1, 2, 3]

def k5PairOfN (u t : Nat) : ((Nat × Nat) × (Nat × Nat)) :=
  match k4VertsN u with
  | [v0, v1, v2, v3] =>
    match t with
    | 0 => ((v0, v1), (v2, v3))
    | 1 => ((v0, v2), (v1, v3))
    | _ => ((v0, v3), (v1, v2))
  | _ => ((0, 0), (0, 0))

def eqEdgeN (e1 e2 : Nat × Nat) : Bool :=
  (e1.1 == e2.1 && e1.2 == e2.2) || (e1.1 == e2.2 && e1.2 == e2.1)

abbrev G5 := Nat × Nat × Nat × Nat × Nat

def gAt (g : G5) (u : Nat) : Nat :=
  match u with
  | 0 => g.1
  | 1 => g.2.1
  | 2 => g.2.2.1
  | 3 => g.2.2.2.1
  | _ => g.2.2.2.2

def allEdgesK5 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def isValidK5N (g : G5) : Bool :=
  let ps := [k5PairOfN 0 g.1, k5PairOfN 1 g.2.1, k5PairOfN 2 g.2.2.1,
             k5PairOfN 3 g.2.2.2.1, k5PairOfN 4 g.2.2.2.2]
  allEdgesK5.all fun e => ps.any fun p => eqEdgeN p.1 e || eqEdgeN p.2 e

def allValidK5 : List G5 :=
  [0, 1, 2].flatMap fun a =>
  [0, 1, 2].flatMap fun b =>
  [0, 1, 2].flatMap fun c =>
  [0, 1, 2].flatMap fun d =>
  [0, 1, 2].filterMap fun e =>
    let g : G5 := (a, b, c, d, e)
    if isValidK5N g then some g else none

def shareCoordG5 (g1 g2 : G5) : Bool :=
  g1.1 == g2.1 || g1.2.1 == g2.2.1 || g1.2.2.1 == g2.2.2.1 ||
  g1.2.2.2.1 == g2.2.2.2.1 || g1.2.2.2.2 == g2.2.2.2.2

private theorem all_valid_k5_collide :
    allValidK5.all (fun g1 => allValidK5.all (fun g2 => shareCoordG5 g1 g2)) = true := by
  decide

private theorem mem_list3 {x : Nat} (hx : x < 3) : x ∈ ([0, 1, 2] : List Nat) := by
  match x with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | _ + 3 => omega

private theorem mem_allValidK5 (g : G5)
    (h0 : g.1 < 3) (h1 : g.2.1 < 3) (h2 : g.2.2.1 < 3) (h3 : g.2.2.2.1 < 3) (h4 : g.2.2.2.2 < 3)
    (hv : isValidK5N g = true) : g ∈ allValidK5 := by
  rcases g with ⟨a, b, c, d, e⟩
  unfold allValidK5
  rw [List.mem_flatMap]; refine ⟨a, mem_list3 h0, ?_⟩
  rw [List.mem_flatMap]; refine ⟨b, mem_list3 h1, ?_⟩
  rw [List.mem_flatMap]; refine ⟨c, mem_list3 h2, ?_⟩
  rw [List.mem_flatMap]; refine ⟨d, mem_list3 h3, ?_⟩
  rw [List.mem_filterMap]; refine ⟨e, mem_list3 h4, ?_⟩
  simp [hv]

private theorem pt_types_33 (a b c : Nat) (h : 4 * a + 5 * b + 6 * c = 32) :
    (a = 8 ∧ b = 0 ∧ c = 0) ∨
    (a = 3 ∧ b = 4 ∧ c = 0) ∨
    (a = 4 ∧ b = 2 ∧ c = 1) ∨
    (a = 5 ∧ b = 0 ∧ c = 2) ∨
    (a = 0 ∧ b = 4 ∧ c = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 3) ∨
    (a = 2 ∧ b = 0 ∧ c = 4) := by
  match c with
  | 0 =>
    by_cases hb : b = 0
    · left; omega
    · right; left; omega
  | 1 => right; right; left; omega
  | 2 =>
    by_cases hb : b = 0
    · right; right; right; left; omega
    · right; right; right; right; left; omega
  | 3 => right; right; right; right; right; left; omega
  | 4 => right; right; right; right; right; right; omega
  | _ + 5 => omega

private structure K8Ctx (P : NontrivialPBD5 33) where
  L : Fin 8 → BIdx P
  hL7 : ∀ r, (blk P (L r)).length = 7
  hLinj : ∀ r1 r2, L r1 = L r2 → r1 = r2
  hLsurj : ∀ i, (blk P i).length = 7 → ∃ r, L r = i
  hno6 : ∀ i, (blk P i).length = 5 ∨ (blk P i).length = 7
  pt : Nat → Nat → Fin 33
  pt_mem_l : ∀ {r s : Nat} (hr : r < 8) (_hs : s < 8), r ≠ s → pt r s ∈ blk P (L ⟨r, hr⟩)
  pt_mem_r : ∀ {r s : Nat} (_hr : r < 8) (hs : s < 8), r ≠ s → pt r s ∈ blk P (L ⟨s, hs⟩)
  pt_symm : ∀ {r s : Nat}, r < 8 → s < 8 → r ≠ s → pt r s = pt s r
  pt_c2 : ∀ {r s : Nat}, r < 8 → s < 8 → r ≠ s → degK P (pt r s) 7 = 2
  pt_only_two : ∀ {r s t : Nat} (_hr : r < 8) (_hs : s < 8) (ht : t < 8), r ≠ s →
    pt r s ∈ blk P (L ⟨t, ht⟩) → t = r ∨ t = s
  mate_ex : ∀ (B : BIdx P), (blk P B).length = 5 →
    (∃ x : Fin 33, x ∈ blk P B ∧ degK P x 7 = 2) →
    ∀ r : Nat, r < 8 → ∃ s : Nat, s < 8 ∧ s ≠ r ∧ pt r s ∈ blk P B
  mate_uniq : ∀ (B : BIdx P), (blk P B).length = 5 →
    ∀ {r s1 s2 : Nat}, r < 8 → s1 < 8 → s2 < 8 → r ≠ s1 → r ≠ s2 →
    pt r s1 ∈ blk P B → pt r s2 ∈ blk P B → s1 = s2

private theorem k8_pt_eq_iff {P : NontrivialPBD5 33} (K : K8Ctx P)
    {r1 s1 r2 s2 : Nat} (hr1 : r1 < 8) (hs1 : s1 < 8) (hr2 : r2 < 8) (hs2 : s2 < 8)
    (h1 : r1 ≠ s1) (h2 : r2 ≠ s2) (heq : K.pt r1 s1 = K.pt r2 s2) :
    (r1 = r2 ∧ s1 = s2) ∨ (r1 = s2 ∧ s1 = r2) := by
  have hr : r2 = r1 ∨ r2 = s1 := K.pt_only_two hr1 hs1 hr2 h1 (heq ▸ K.pt_mem_l hr2 hs2 h2)
  have hs : s2 = r1 ∨ s2 = s1 := K.pt_only_two hr1 hs1 hs2 h1 (heq ▸ K.pt_mem_r hr2 hs2 h2)
  omega

private theorem k8_disj_blk5 {P : NontrivialPBD5 33} (K : K8Ctx P)
    {p q a b : Nat} (hp : p < 8) (hq : q < 8) (ha : a < 8) (hb : b < 8)
    (hpq : p ≠ q) (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b) :
    ∃ B : BIdx P, (blk P B).length = 5 ∧ K.pt p q ∈ blk P B ∧ K.pt a b ∈ blk P B := by
  have hne : K.pt p q ≠ K.pt a b := fun h => by
    have := k8_pt_eq_iff K hp hq ha hb hpq hab h; omega
  rcases unique_blk P hne with ⟨B, ⟨h1, h2⟩, _⟩
  have hB5 : (blk P B).length = 5 := by
    rcases K.hno6 B with h5 | h7
    · exact h5
    · exfalso
      rcases K.hLsurj B h7 with ⟨t, ht⟩
      have ht1 := K.pt_only_two hp hq t.isLt hpq (ht ▸ h1)
      have ht2 := K.pt_only_two ha hb t.isLt hab (ht ▸ h2)
      omega
  exact ⟨B, hB5, h1, h2⟩

private theorem k8_three_blks_le_degK {P : NontrivialPBD5 33} {x : Fin 33}
    {i1 i2 i3 : BIdx P} (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (hL1 : (blk P i1).length = 7) (hL2 : (blk P i2).length = 7) (hL3 : (blk P i3).length = 7)
    (hm1 : x ∈ blk P i1) (hm2 : x ∈ blk P i2) (hm3 : x ∈ blk P i3) :
    3 ≤ degK P x 7 := by
  have hle : finSum (fun i : BIdx P => if i = i1 ∨ i = i2 ∨ i = i3 then 1 else 0) ≤ degK P x 7 := by
    unfold degK finCount
    refine finSum_le _ _ (fun i => ?_)
    by_cases h : i = i1 ∨ i = i2 ∨ i = i3
    · rw [iteT h]
      rcases h with rfl | rfl | rfl
      · rw [iteT ⟨hL1, hm1⟩]; exact Nat.le_refl 1
      · rw [iteT ⟨hL2, hm2⟩]; exact Nat.le_refl 1
      · rw [iteT ⟨hL3, hm3⟩]; exact Nat.le_refl 1
    · rw [iteF h]; exact Nat.zero_le _
  have heq3 : finSum (fun i : BIdx P => if i = i1 ∨ i = i2 ∨ i = i3 then 1 else 0) = 3 := by
    have hsplit : finSum (fun i : BIdx P => if i = i1 ∨ i = i2 ∨ i = i3 then 1 else 0) =
        finSum (fun i : BIdx P => if i = i1 then 1 else 0) +
        finSum (fun i : BIdx P => if i = i2 then 1 else 0) +
        finSum (fun i : BIdx P => if i = i3 then 1 else 0) := by
      rw [← finSum_add, ← finSum_add]
      refine finSum_congr _ _ (fun i => ?_)
      by_cases h1 : i = i1
      · have h2 : i ≠ i2 := fun h => h12 (h1.symm.trans h)
        have h3 : i ≠ i3 := fun h => h13 (h1.symm.trans h)
        rw [iteT (Or.inl h1), iteT h1, iteF h2, iteF h3]
      · by_cases h2 : i = i2
        · have h3 : i ≠ i3 := fun h => h23 (h2.symm.trans h)
          rw [iteT (Or.inr (Or.inl h2)), iteF h1, iteT h2, iteF h3]
        · by_cases h3 : i = i3
          · rw [iteT (Or.inr (Or.inr h3)), iteF h1, iteF h2, iteT h3]
          · have hnot : ¬ (i = i1 ∨ i = i2 ∨ i = i3) := fun h => by rcases h with h | h | h <;> contradiction
            rw [iteF hnot, iteF h1, iteF h2, iteF h3]
    rw [hsplit, finSum_ite_eq, finSum_ite_eq, finSum_ite_eq]
  omega

private theorem k8_s5_zero_or_four (P : NontrivialPBD5 33)
    (hB7_8 : Bcount P 7 = 8)
    (hno6 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 7)
    (hpt2 : ∀ x : Fin 33,
      (degK P x 5 = 5 ∧ degK P x 6 = 0 ∧ degK P x 7 = 2) ∨
      (degK P x 5 = 8 ∧ degK P x 6 = 0 ∧ degK P x 7 = 0))
    (hc2_28 : finCount (fun x : Fin 33 => degK P x 7 = 2) = 28) :
    ∀ i : BIdx P, (blk P i).length = 5 →
      finCount (fun x : Fin 33 => x ∈ blk P i ∧ degK P x 7 = 2) = 0 ∨
      finCount (fun x : Fin 33 => x ∈ blk P i ∧ degK P x 7 = 2) = 4 := by
  let s5 : BIdx P → Nat := fun i => finCount (fun x : Fin 33 => x ∈ blk P i ∧ degK P x 7 = 2)
  have hs5_le4 : ∀ i : BIdx P, (blk P i).length = 5 → s5 i ≤ 4 := by
    intro i hi5
    have hle := block_meet_sum_le P i (by omega : (blk P i).length ≠ 7)
    have h2s : finSum (fun x : Fin 33 => if x ∈ blk P i then degK P x 7 else 0) = 2 * s5 i := by
      dsimp only [s5]; unfold finCount; rw [← finSum_mul_left]
      refine finSum_congr _ _ (fun x => ?_)
      by_cases hx : x ∈ blk P i
      · rcases hpt2 x with ⟨_, _, hc2⟩ | ⟨_, _, hc0⟩
        · simp [hx, hc2]
        · simp [hx, hc0]
      · simp [hx]
    omega
  have hsum_s5 : finSum (fun i : BIdx P => if (blk P i).length = 5 then s5 i else 0) = 140 := by
    have h1 : finSum (fun i : BIdx P => if (blk P i).length = 5 then s5 i else 0) =
        finSum (fun i : BIdx P =>
          finSum (fun x : Fin 33 => if (blk P i).length = 5 ∧ x ∈ blk P i ∧ degK P x 7 = 2 then 1 else 0)) := by
      refine finSum_congr _ _ (fun i => ?_)
      by_cases hi5 : (blk P i).length = 5
      · rw [iteT hi5]; dsimp only [s5]; unfold finCount
        exact finSum_congr _ _ (fun x => by simp [hi5])
      · rw [iteF hi5]
        exact ((finSum_eq_zero_iff _).mpr (fun _ => by simp [hi5])).symm
    rw [h1, finSum_comm]
    have h2 : finSum (fun x : Fin 33 =>
        finSum (fun i : BIdx P => if (blk P i).length = 5 ∧ x ∈ blk P i ∧ degK P x 7 = 2 then 1 else 0)) =
        5 * finCount (fun x : Fin 33 => degK P x 7 = 2) := by
      unfold finCount; rw [← finSum_mul_left]
      refine finSum_congr _ _ (fun x => ?_)
      by_cases hcx : degK P x 7 = 2
      · rw [iteT hcx, Nat.mul_one]
        have hax5 : degK P x 5 = 5 := by rcases hpt2 x with ⟨ha, _, _⟩ | ⟨_, _, hc0⟩ <;> omega
        exact (finSum_congr _ _ (fun i => by simp [hcx])).trans hax5
      · rw [iteF hcx, Nat.mul_zero]
        exact (finSum_eq_zero_iff _).mpr (fun _ => by simp [hcx])
    rw [h2, hc2_28]
  have hsum_s5_pairs : finSum (fun i : BIdx P => if (blk P i).length = 5 then s5 i * (s5 i - 1) else 0) = 420 := by
    have htot_pairs : finSum (fun x : Fin 33 =>
        finSum (fun y : Fin 33 => if x ≠ y ∧ degK P x 7 = 2 ∧ degK P y 7 = 2 then 1 else 0)) = 756 := by
      rw [finSum_ne_self_mul, hc2_28]
    have hby_blk : finSum (fun x : Fin 33 =>
        finSum (fun y : Fin 33 => if x ≠ y ∧ degK P x 7 = 2 ∧ degK P y 7 = 2 then 1 else 0)) =
        finSum (fun i : BIdx P => s5 i * (s5 i - 1)) := by
      have hs1 : finSum (fun x : Fin 33 =>
          finSum (fun y : Fin 33 => if x ≠ y ∧ degK P x 7 = 2 ∧ degK P y 7 = 2 then 1 else 0)) =
          finSum (fun x : Fin 33 =>
            finSum (fun y : Fin 33 =>
              finSum (fun i : BIdx P =>
                if x ≠ y ∧ (x ∈ blk P i ∧ degK P x 7 = 2) ∧ (y ∈ blk P i ∧ degK P y 7 = 2) then 1 else 0))) := by
        refine finSum_congr _ _ (fun x => finSum_congr _ _ (fun y => ?_))
        by_cases h : x ≠ y ∧ degK P x 7 = 2 ∧ degK P y 7 = 2
        · rw [iteT h]
          have hone := finCount_eq_one_of_exists_unique _ (unique_blk P h.1)
          exact hone.symm.trans (finSum_congr _ _ (fun i => by simp [h.1, h.2.1, h.2.2]))
        · rw [iteF h]
          exact ((finSum_eq_zero_iff _).mpr (fun i => by
            by_cases h' : x ≠ y ∧ (x ∈ blk P i ∧ degK P x 7 = 2) ∧ (y ∈ blk P i ∧ degK P y 7 = 2)
            · exact absurd ⟨h'.1, h'.2.1.2, h'.2.2.2⟩ h
            · rw [iteF h'])).symm
      rw [hs1]
      have hs2 : finSum (fun x : Fin 33 =>
          finSum (fun y : Fin 33 =>
            finSum (fun i : BIdx P =>
              if x ≠ y ∧ (x ∈ blk P i ∧ degK P x 7 = 2) ∧ (y ∈ blk P i ∧ degK P y 7 = 2) then 1 else 0))) =
          finSum (fun x : Fin 33 =>
            finSum (fun i : BIdx P =>
              finSum (fun y : Fin 33 =>
                if x ≠ y ∧ (x ∈ blk P i ∧ degK P x 7 = 2) ∧ (y ∈ blk P i ∧ degK P y 7 = 2) then 1 else 0))) :=
        finSum_congr _ _ (fun _ => finSum_comm _)
      rw [hs2, finSum_comm]
      exact finSum_congr _ _ (fun i => finSum_ne_self_mul _)
    have hsplit57 : finSum (fun i : BIdx P => s5 i * (s5 i - 1)) =
        finSum (fun i : BIdx P => if (blk P i).length = 5 then s5 i * (s5 i - 1) else 0) +
        finSum (fun i : BIdx P => if (blk P i).length = 7 then s5 i * (s5 i - 1) else 0) := by
      rw [← finSum_add]
      refine finSum_congr _ _ (fun i => ?_)
      rcases hno6 i with h5 | h7
      · simp [h5]
      · simp [h7]
    have h7_contrib : finSum (fun i : BIdx P => if (blk P i).length = 7 then s5 i * (s5 i - 1) else 0) = 336 := by
      have hs7 : ∀ i : BIdx P, (blk P i).length = 7 → s5 i = 7 := by
        intro i hi7
        have h1 : s5 i = finCount (fun x : Fin 33 => x ∈ blk P i) :=
          finCount_congr _ _ (fun x => ⟨fun h => h.1, fun hx => ⟨hx, by
            have hpos : 0 < degK P x 7 := (finCount_pos_iff _).mpr ⟨i, hi7, hx⟩
            rcases hpt2 x with ⟨_, _, hc2⟩ | ⟨_, _, hc0⟩ <;> omega⟩⟩)
        rw [h1, finCount_mem_of_nodup (blk P i) (blk_nodup P i), hi7]
      have h42 : finSum (fun i : BIdx P => if (blk P i).length = 7 then s5 i * (s5 i - 1) else 0) =
          42 * Bcount P 7 := by
        unfold Bcount finCount; rw [← finSum_mul_left]
        refine finSum_congr _ _ (fun i => ?_)
        by_cases hi7 : (blk P i).length = 7
        · rw [iteT hi7, iteT hi7, hs7 i hi7]
        · rw [iteF hi7, iteF hi7]
      rw [h42, hB7_8]
    omega
  have hsum0 : finSum (fun i : BIdx P => if (blk P i).length = 5 then s5 i * (4 - s5 i) else 0) = 0 := by
    have hnat : ∀ n : Nat, n ≤ 4 → n * (n - 1) + n * (4 - n) = 3 * n := by
      intro n hn
      match n with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
    have hadd : finSum (fun i : BIdx P => if (blk P i).length = 5 then s5 i * (s5 i - 1) else 0) +
        finSum (fun i : BIdx P => if (blk P i).length = 5 then s5 i * (4 - s5 i) else 0) =
        3 * finSum (fun i : BIdx P => if (blk P i).length = 5 then s5 i else 0) := by
      rw [← finSum_add, ← finSum_mul_left]
      refine finSum_congr _ _ (fun i => ?_)
      by_cases hi5 : (blk P i).length = 5
      · rw [iteT hi5, iteT hi5, iteT hi5]
        exact hnat (s5 i) (hs5_le4 i hi5)
      · rw [iteF hi5, iteF hi5, iteF hi5]
    omega
  have h04 : ∀ n : Nat, n ≤ 4 → n * (4 - n) = 0 → n = 0 ∨ n = 4 := by
    intro n hn hz
    match n with
    | 0 => exact Or.inl rfl
    | 1 | 2 | 3 => cases hz
    | 4 => exact Or.inr rfl
    | _ + 5 => omega
  intro i hi5
  have h0 := (finSum_eq_zero_iff _).mp hsum0 i
  rw [iteT hi5] at h0
  exact h04 (s5 i) (hs5_le4 i hi5) h0

private theorem k8_five_hits_all_L (P : NontrivialPBD5 33)
    (L : Fin 8 → BIdx P)
    (hL7 : ∀ r, (blk P (L r)).length = 7)
    (hLinj : ∀ r1 r2, L r1 = L r2 → r1 = r2)
    (hLsurj : ∀ i, (blk P i).length = 7 → ∃ r, L r = i)
    (hpt2 : ∀ x : Fin 33,
      (degK P x 5 = 5 ∧ degK P x 6 = 0 ∧ degK P x 7 = 2) ∨
      (degK P x 5 = 8 ∧ degK P x 6 = 0 ∧ degK P x 7 = 0))
    (hs5_04 : ∀ i : BIdx P, (blk P i).length = 5 →
      finCount (fun x : Fin 33 => x ∈ blk P i ∧ degK P x 7 = 2) = 0 ∨
      finCount (fun x : Fin 33 => x ∈ blk P i ∧ degK P x 7 = 2) = 4)
    (B : BIdx P) (hB5 : (blk P B).length = 5)
    (hhit : ∃ x : Fin 33, x ∈ blk P B ∧ degK P x 7 = 2) :
    ∀ r : Fin 8, ∃ x : Fin 33, x ∈ blk P B ∧ x ∈ blk P (L r) := by
  rcases hhit with ⟨x0, hx0B, hx0c⟩
  have hs_pos : 0 < finCount (fun x : Fin 33 => x ∈ blk P B ∧ degK P x 7 = 2) :=
    (finCount_pos_iff _).mpr ⟨x0, hx0B, hx0c⟩
  have hs4 : finCount (fun x : Fin 33 => x ∈ blk P B ∧ degK P x 7 = 2) = 4 := by
    rcases hs5_04 B hB5 with h0 | h4 <;> omega
  have hsum_L : finSum (fun r : Fin 8 =>
      finCount (fun x : Fin 33 => x ∈ blk P B ∧ x ∈ blk P (L r))) = 8 := by
    have h1 : finSum (fun r : Fin 8 =>
        finCount (fun x : Fin 33 => x ∈ blk P B ∧ x ∈ blk P (L r))) =
        finSum (fun x : Fin 33 => if x ∈ blk P B then degK P x 7 else 0) := by
      unfold finCount; rw [finSum_comm]
      refine finSum_congr _ _ (fun x => ?_)
      by_cases hxB : x ∈ blk P B
      · rw [iteT hxB]
        have hceq : degK P x 7 = finCount (fun r : Fin 8 => x ∈ blk P (L r)) := by
          have ha : finCount (fun r : Fin 8 => x ∈ blk P (L r)) =
              finSum (fun r : Fin 8 =>
                finSum (fun j : BIdx P => if j = L r ∧ x ∈ blk P j then 1 else 0)) := by
            unfold finCount; refine finSum_congr _ _ (fun r => ?_)
            by_cases hxr : x ∈ blk P (L r)
            · rw [iteT hxr]
              exact (finSum_ite_eq (L r) 1).symm.trans (finSum_congr _ _ (fun j => by
                by_cases hj : j = L r
                · subst hj; simp [hxr]
                · simp [hj]))
            · rw [iteF hxr]
              exact ((finSum_eq_zero_iff _).mpr (fun j => by
                by_cases hj : j = L r
                · subst hj; simp [hxr]
                · simp [hj])).symm
          rw [ha, finSum_comm]
          unfold degK finCount
          refine finSum_congr _ _ (fun j => ?_)
          by_cases hj : (blk P j).length = 7 ∧ x ∈ blk P j
          · rw [iteT hj]
            rcases hLsurj j hj.1 with ⟨r0, hr0⟩
            exact (finCount_eq_one_of_exists_unique
              (fun r : Fin 8 => j = L r ∧ x ∈ blk P j)
              ⟨r0, ⟨hr0.symm, hj.2⟩, fun r ⟨hr, _⟩ => hLinj r r0 (hr.symm.trans hr0.symm)⟩).symm
          · rw [iteF hj]
            exact ((finSum_eq_zero_iff _).mpr (fun r => by
              by_cases h : j = L r ∧ x ∈ blk P j
              · exact absurd ⟨h.1 ▸ hL7 r, h.2⟩ hj
              · rw [iteF h])).symm
        rw [hceq]; unfold finCount
        exact finSum_congr _ _ (fun r => by simp [hxB])
      · rw [iteF hxB]
        exact (finSum_eq_zero_iff _).mpr (fun _ => by simp [hxB])
    rw [h1]
    have h2s : finSum (fun x : Fin 33 => if x ∈ blk P B then degK P x 7 else 0) =
        2 * finCount (fun x : Fin 33 => x ∈ blk P B ∧ degK P x 7 = 2) := by
      unfold finCount; rw [← finSum_mul_left]
      refine finSum_congr _ _ (fun x => ?_)
      by_cases hxB : x ∈ blk P B
      · rcases hpt2 x with ⟨_, _, hc2⟩ | ⟨_, _, hc0⟩
        · simp [hxB, hc2]
        · simp [hxB, hc0]
      · simp [hxB]
    omega
  have hle1 : ∀ r : Fin 8, finCount (fun x : Fin 33 => x ∈ blk P B ∧ x ∈ blk P (L r)) ≤ 1 :=
    fun r => inter_card_le_one P (fun h => by have := hL7 r; rw [← h] at this; omega)
  have heq1 := finSum_eq_of_le _ (fun _ : Fin 8 => 1) hle1 (by rw [hsum_L, finSum_const])
  intro r
  exact (finCount_pos_iff _).mp (by rw [heq1 r]; omega)

private theorem build_k8_ctx (P : NontrivialPBD5 33)
    (hB7_8 : Bcount P 7 = 8)
    (hno6 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 7)
    (hpt2 : ∀ x : Fin 33,
      (degK P x 5 = 5 ∧ degK P x 6 = 0 ∧ degK P x 7 = 2) ∨
      (degK P x 5 = 8 ∧ degK P x 6 = 0 ∧ degK P x 7 = 0))
    (hc2_28 : finCount (fun x : Fin 33 => degK P x 7 = 2) = 28)
    (hcc_eq : finSum (fun x : Fin 33 => degK P x 7 * (degK P x 7 - 1)) =
      Bcount P 7 * (Bcount P 7 - 1)) : Nonempty (K8Ctx P) := by
  rcases enum_of_finCount (fun i : BIdx P => (blk P i).length = 7) hB7_8 with
    ⟨L, hL7, hLinj, hLsurj⟩
  have hs5_04 := k8_s5_zero_or_four P hB7_8 hno6 hpt2 hc2_28
  have hinter_one : ∀ r s : Fin 8, r ≠ s →
      finCount (fun x : Fin 33 => x ∈ blk P (L r) ∧ x ∈ blk P (L s)) = 1 :=
    fun r s hrs => inter_eq_one_of_pair_same_eq P 7 hcc_eq
      (fun h => hrs (hLinj r s h)) (hL7 r) (hL7 s)
  have hinter_ex : ∀ r s : Fin 8, r ≠ s →
      ∃ x : Fin 33, x ∈ blk P (L r) ∧ x ∈ blk P (L s) :=
    fun r s hrs => (finCount_pos_iff _).mp (by rw [hinter_one r s hrs]; omega)
  let pt : Nat → Nat → Fin 33 := fun r s =>
    if h : r < 8 ∧ s < 8 ∧ r ≠ s then
      Classical.choose (hinter_ex ⟨r, h.1⟩ ⟨s, h.2.1⟩ (fun heq => h.2.2 (congrArg Fin.val heq)))
    else ⟨0, by decide⟩
  have pt_mem_l : ∀ {r s : Nat} (hr : r < 8) (hs : s < 8), r ≠ s → pt r s ∈ blk P (L ⟨r, hr⟩) := by
    intro r s hr hs hrs
    have hc : r < 8 ∧ s < 8 ∧ r ≠ s := ⟨hr, hs, hrs⟩
    have hpt_eq : pt r s = Classical.choose (hinter_ex ⟨r, hr⟩ ⟨s, hs⟩ (fun heq => hrs (congrArg Fin.val heq))) :=
      diteT hc
    rw [hpt_eq]
    exact (Classical.choose_spec (hinter_ex ⟨r, hr⟩ ⟨s, hs⟩ (fun heq => hrs (congrArg Fin.val heq)))).1
  have pt_mem_r : ∀ {r s : Nat} (hr : r < 8) (hs : s < 8), r ≠ s → pt r s ∈ blk P (L ⟨s, hs⟩) := by
    intro r s hr hs hrs
    have hc : r < 8 ∧ s < 8 ∧ r ≠ s := ⟨hr, hs, hrs⟩
    have hpt_eq : pt r s = Classical.choose (hinter_ex ⟨r, hr⟩ ⟨s, hs⟩ (fun heq => hrs (congrArg Fin.val heq))) :=
      diteT hc
    rw [hpt_eq]
    exact (Classical.choose_spec (hinter_ex ⟨r, hr⟩ ⟨s, hs⟩ (fun heq => hrs (congrArg Fin.val heq)))).2
  have pt_eq_of_mem : ∀ {r s : Nat} (hr : r < 8) (hs : s < 8), r ≠ s → ∀ x : Fin 33,
      x ∈ blk P (L ⟨r, hr⟩) → x ∈ blk P (L ⟨s, hs⟩) → x = pt r s := by
    intro r s hr hs hrs x hxr hxs
    have hneL : L ⟨r, hr⟩ ≠ L ⟨s, hs⟩ := fun h => hrs (congrArg Fin.val (hLinj _ _ h))
    exact inter_le_one P hneL hxr (pt_mem_l hr hs hrs) hxs (pt_mem_r hr hs hrs)
  have pt_symm : ∀ {r s : Nat}, r < 8 → s < 8 → r ≠ s → pt r s = pt s r := by
    intro r s hr hs hrs
    exact pt_eq_of_mem hs hr (fun h => hrs h.symm) (pt r s) (pt_mem_r hr hs hrs) (pt_mem_l hr hs hrs)
  have pt_c2 : ∀ {r s : Nat}, r < 8 → s < 8 → r ≠ s → degK P (pt r s) 7 = 2 := by
    intro r s hr hs hrs
    have hpos : 0 < degK P (pt r s) 7 := (finCount_pos_iff _).mpr ⟨L ⟨r, hr⟩, hL7 _, pt_mem_l hr hs hrs⟩
    rcases hpt2 (pt r s) with ⟨_, _, hc2⟩ | ⟨_, _, hc0⟩ <;> omega
  have pt_only_two : ∀ {r s t : Nat} (hr : r < 8) (hs : s < 8) (ht : t < 8), r ≠ s →
      pt r s ∈ blk P (L ⟨t, ht⟩) → t = r ∨ t = s := by
    intro r s t hr hs ht hrs hmem
    exact Classical.byContradiction fun hne => by
      have htr : t ≠ r := fun h => hne (Or.inl h)
      have hts : t ≠ s := fun h => hne (Or.inr h)
      have hne_rs : L ⟨r, hr⟩ ≠ L ⟨s, hs⟩ := fun h => hrs (congrArg Fin.val (hLinj _ _ h))
      have hne_rt : L ⟨r, hr⟩ ≠ L ⟨t, ht⟩ := fun h => htr (congrArg Fin.val (hLinj _ _ h)).symm
      have hne_st : L ⟨s, hs⟩ ≠ L ⟨t, ht⟩ := fun h => hts (congrArg Fin.val (hLinj _ _ h)).symm
      have h3 := k8_three_blks_le_degK hne_rs hne_rt hne_st
        (hL7 _) (hL7 _) (hL7 _) (pt_mem_l hr hs hrs) (pt_mem_r hr hs hrs) hmem
      have hc2 := pt_c2 hr hs hrs
      omega
  refine ⟨{
    L := L, hL7 := hL7, hLinj := hLinj, hLsurj := hLsurj, hno6 := hno6,
    pt := pt, pt_mem_l := pt_mem_l, pt_mem_r := pt_mem_r,
    pt_symm := pt_symm, pt_c2 := pt_c2, pt_only_two := pt_only_two,
    mate_ex := ?_, mate_uniq := ?_
  }⟩
  · intro B hB5 hhit r hr
    rcases k8_five_hits_all_L P L hL7 hLinj hLsurj hpt2 hs5_04 B hB5 hhit ⟨r, hr⟩ with ⟨x, hxB, hxLr⟩
    have hcx : degK P x 7 = 2 := by
      have hpos : 0 < degK P x 7 := (finCount_pos_iff _).mpr ⟨L ⟨r, hr⟩, hL7 _, hxLr⟩
      rcases hpt2 x with ⟨_, _, hc2⟩ | ⟨_, _, hc0⟩ <;> omega
    have hother_pos : 0 < finCount (fun j : BIdx P => (blk P j).length = 7 ∧ x ∈ blk P j ∧ j ≠ L ⟨r, hr⟩) := by
      have hsplit : finCount (fun j : BIdx P => (blk P j).length = 7 ∧ x ∈ blk P j ∧ j ≠ L ⟨r, hr⟩) +
          finSum (fun j : BIdx P => if j = L ⟨r, hr⟩ then 1 else 0) = degK P x 7 := by
        unfold degK finCount; rw [← finSum_add]
        refine finSum_congr _ _ (fun j => ?_)
        by_cases hj : j = L ⟨r, hr⟩
        · subst hj; simp [hL7 _, hxLr]
        · by_cases h7 : (blk P j).length = 7 <;> by_cases hxj : x ∈ blk P j <;> simp [hj, h7, hxj]
      rw [finSum_ite_eq] at hsplit; omega
    rcases (finCount_pos_iff _).mp hother_pos with ⟨j, hj7, hxj, hjne⟩
    rcases hLsurj j hj7 with ⟨s, hs⟩
    have hsr : s.val ≠ r := fun h => hjne (hs.symm.trans (congrArg L (Fin.ext h)))
    have hxLs : x ∈ blk P (L s) := hs.symm ▸ hxj
    have hxpt : x = pt r s.val := pt_eq_of_mem hr s.isLt (fun h => hsr h.symm) x hxLr hxLs
    exact ⟨s.val, s.isLt, hsr, hxpt ▸ hxB⟩
  · intro B hB5 r s1 s2 hr hs1 hs2 h1 h2 hm1 hm2
    have hBL : B ≠ L ⟨r, hr⟩ := fun h => by have := hL7 ⟨r, hr⟩; rw [← h] at this; omega
    have heq_pt : pt r s1 = pt r s2 :=
      inter_le_one P hBL hm1 hm2 (pt_mem_l hr hs1 h1) (pt_mem_l hr hs2 h2)
    have hboth := pt_only_two hr hs1 hs2 h1 (heq_pt ▸ pt_mem_r hr hs2 h2)
    omega

private theorem k8_mem_symm {P : NontrivialPBD5 33} (K : K8Ctx P) {B : BIdx P}
    {r s : Nat} (hr : r < 8) (hs : s < 8) (hrs : r ≠ s) (hm : K.pt r s ∈ blk P B) :
    K.pt s r ∈ blk P B :=
  K.pt_symm hr hs hrs ▸ hm

private theorem k8_mate_eq {P : NontrivialPBD5 33} (K : K8Ctx P) {B : BIdx P}
    (hB5 : (blk P B).length = 5) (r s1 s2 : Nat)
    (hr : r < 8) (hs1 : s1 < 8) (hs2 : s2 < 8) (h1 : r ≠ s1) (h2 : r ≠ s2)
    (hm1 : K.pt r s1 ∈ blk P B) (hm2 : K.pt r s2 ∈ blk P B) : s1 = s2 :=
  K.mate_uniq B hB5 hr hs1 hs2 h1 h2 hm1 hm2

private theorem eqEdgeN_of_eq {e1 e2 : Nat × Nat}
    (h : (e1.1 = e2.1 ∧ e1.2 = e2.2) ∨ (e1.1 = e2.2 ∧ e1.2 = e2.1)) :
    eqEdgeN e1 e2 = true := by
  unfold eqEdgeN
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

private theorem k5_pair_info (u0 t0 a0 : Nat) (hu0 : u0 < 5) (ht0 : t0 < 3) (ha0 : a0 < 5) (hne : u0 ≠ a0) :
    let p := k5PairOfN u0 t0
    p.1.1 < 5 ∧ p.1.2 < 5 ∧ p.1.1 ≠ p.1.2 ∧
    p.2.1 < 5 ∧ p.2.2 < 5 ∧ p.2.1 ≠ p.2.2 ∧
    (a0 = p.1.1 ∨ a0 = p.1.2 ∨ a0 = p.2.1 ∨ a0 = p.2.2) := by
  match u0, t0 with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2
  | 3, 0 | 3, 1 | 3, 2 | 4, 0 | 4, 1 | 4, 2 =>
    simp only [k5PairOfN, k4VertsN]; omega
  | _ + 5, _ | _, _ + 3 => omega

private theorem k5_pair_disj (uv tv : Nat) (huv : uv < 5) (htv : tv < 3) :
    let p := k5PairOfN uv tv
    p.1.1 < 5 ∧ p.1.2 < 5 ∧ p.1.1 ≠ p.1.2 ∧
    p.2.1 < 5 ∧ p.2.2 < 5 ∧ p.2.1 ≠ p.2.2 ∧
    p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 := by
  match uv, tv with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2
  | 3, 0 | 3, 1 | 3, 2 | 4, 0 | 4, 1 | 4, 2 =>
    simp only [k5PairOfN, k4VertsN]; omega
  | _ + 5, _ | _, _ + 3 => omega

private theorem ge3_of_ne_lt3 {vA vB vC s : Nat}
    (hA : vA < 3) (hB : vB < 3) (hC : vC < 3)
    (hvAB : vA ≠ vB) (hvAC : vA ≠ vC) (hvBC : vB ≠ vC)
    (hsA : s ≠ vA) (hsB : s ≠ vB) (hsC : s ≠ vC) : 3 ≤ s := by
  omega

private theorem mem_k4Verts_of_lt8 {u w0 w1 w2 w3 s : Nat}
    (hu : u < 5) (hk4 : k4VertsN u = [w0, w1, w2, w3])
    (hs3 : 3 ≤ s) (hs8 : s < 8) (hsu : s ≠ u + 3) :
    s = w0 + 3 ∨ s = w1 + 3 ∨ s = w2 + 3 ∨ s = w3 + 3 := by
  match u with
  | 0 => simp only [k4VertsN, List.cons.injEq, and_true] at hk4; rcases hk4 with ⟨rfl, rfl, rfl, rfl⟩; omega
  | 1 => simp only [k4VertsN, List.cons.injEq, and_true] at hk4; rcases hk4 with ⟨rfl, rfl, rfl, rfl⟩; omega
  | 2 => simp only [k4VertsN, List.cons.injEq, and_true] at hk4; rcases hk4 with ⟨rfl, rfl, rfl, rfl⟩; omega
  | 3 => simp only [k4VertsN, List.cons.injEq, and_true] at hk4; rcases hk4 with ⟨rfl, rfl, rfl, rfl⟩; omega
  | 4 => simp only [k4VertsN, List.cons.injEq, and_true] at hk4; rcases hk4 with ⟨rfl, rfl, rfl, rfl⟩; omega
  | _ + 5 => omega

private theorem k8_step_pairing {P : NontrivialPBD5 33} (K : K8Ctx P)
    (vA vB vC : Nat) (hA : vA < 3) (hB : vB < 3) (hC : vC < 3)
    (hvAB : vA ≠ vB) (hvAC : vA ≠ vC) (hvBC : vB ≠ vC)
    (u : Nat) (hu : u < 5) (B : BIdx P) (hB5 : (blk P B).length = 5)
    (hAB : K.pt vA vB ∈ blk P B) (hCu : K.pt vC (u + 3) ∈ blk P B)
    (w0 w1 w2 w3 : Nat) (hw0 : w0 < 5) (hw1 : w1 < 5) (hw2 : w2 < 5) (hw3 : w3 < 5)
    (h0u : w0 ≠ u) (h1u : w1 ≠ u) (h2u : w2 ≠ u) (_h3u : w3 ≠ u)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3) (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (_h23 : w2 ≠ w3)
    (hk4 : k4VertsN u = [w0, w1, w2, w3]) :
    ∃ t : Nat, t < 3 ∧
      let p := k5PairOfN u t
      K.pt (p.1.1 + 3) (p.1.2 + 3) ∈ blk P B ∧
      K.pt (p.2.1 + 3) (p.2.2 + 3) ∈ blk P B := by
  have hA8 : vA < 8 := Nat.lt_trans hA (by decide)
  have hB8 : vB < 8 := Nat.lt_trans hB (by decide)
  have hC8 : vC < 8 := Nat.lt_trans hC (by decide)
  have hu8 : u + 3 < 8 := Nat.add_lt_add_right hu 3
  have hvCu : vC ≠ u + 3 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hC (Nat.le_add_left 3 u))
  have hw08 : w0 + 3 < 8 := Nat.add_lt_add_right hw0 3
  have hw18 : w1 + 3 < 8 := Nat.add_lt_add_right hw1 3
  have hw28 : w2 + 3 < 8 := Nat.add_lt_add_right hw2 3
  have hw38 : w3 + 3 < 8 := Nat.add_lt_add_right hw3 3
  have hhit : ∃ x : Fin 33, x ∈ blk P B ∧ degK P x 7 = 2 :=
    ⟨K.pt vA vB, hAB, K.pt_c2 hA8 hB8 hvAB⟩
  have hBA : K.pt vB vA ∈ blk P B := k8_mem_symm K hA8 hB8 hvAB hAB
  have huC : K.pt (u + 3) vC ∈ blk P B := k8_mem_symm K hC8 hu8 hvCu hCu
  have hnot_pre : ∀ (z s : Nat), 3 ≤ z → z < 8 → z ≠ u + 3 →
      s < 8 → s ≠ z → K.pt z s ∈ blk P B → 3 ≤ s ∧ s ≠ u + 3 := by
    intro z s hz3 hz8 hzu hs8 hsz hmem
    have hmem' : K.pt s z ∈ blk P B := k8_mem_symm K hz8 hs8 hsz.symm hmem
    have hsA : s ≠ vA := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 s vB z hs8 hB8 hz8 hvAB hsz hAB hmem'
      exact Nat.not_lt.mpr hz3 (heq ▸ hB)
    have hsB : s ≠ vB := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 s vA z hs8 hA8 hz8 hvAB.symm hsz hBA hmem'
      exact Nat.not_lt.mpr hz3 (heq ▸ hA)
    have hsC : s ≠ vC := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 s (u + 3) z hs8 hu8 hz8 hvCu hsz hCu hmem'
      exact hzu heq.symm
    have hsu : s ≠ u + 3 := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 (u + 3) vC z hs8 hC8 hz8 hvCu.symm hsz huC hmem'
      exact Nat.not_lt.mpr hz3 (heq ▸ hC)
    exact ⟨ge3_of_ne_lt3 hA hB hC hvAB hvAC hvBC hsA hsB hsC, hsu⟩
  rcases K.mate_ex B hB5 hhit (w0 + 3) hw08 with ⟨s0, hs0lt, hs0ne, hs0mem⟩
  have ⟨hs0ge3, hs0neu⟩ := hnot_pre (w0 + 3) s0 (Nat.le_add_left 3 w0) hw08
    (fun h => h0u (Nat.add_right_cancel h)) hs0lt hs0ne hs0mem
  have hs0_cases : s0 = w1 + 3 ∨ s0 = w2 + 3 ∨ s0 = w3 + 3 := by
    rcases mem_k4Verts_of_lt8 hu hk4 hs0ge3 hs0lt hs0neu with h | h | h | h
    · exact absurd h hs0ne
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hs0_cases with rfl | rfl | rfl
  · have h10 : K.pt (w1 + 3) (w0 + 3) ∈ blk P B :=
      k8_mem_symm K hw08 hw18 (fun h => h01 (Nat.add_right_cancel h)) hs0mem
    rcases K.mate_ex B hB5 hhit (w2 + 3) hw28 with ⟨s2, hs2lt, hs2ne, hs2mem⟩
    have ⟨hs2ge3, hs2neu⟩ := hnot_pre (w2 + 3) s2 (Nat.le_add_left 3 w2) hw28
      (fun h => h2u (Nat.add_right_cancel h)) hs2lt hs2ne hs2mem
    have hs2' : K.pt s2 (w2 + 3) ∈ blk P B := k8_mem_symm K hw28 hs2lt hs2ne.symm hs2mem
    have hs2_ne0 : s2 ≠ w0 + 3 := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 (w0 + 3) (w1 + 3) (w2 + 3) hs2lt hw18 hw28
        (fun h' => h01 (Nat.add_right_cancel h')) hs2ne hs0mem hs2'
      exact h12 (Nat.add_right_cancel heq)
    have hs2_ne1 : s2 ≠ w1 + 3 := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 (w1 + 3) (w0 + 3) (w2 + 3) hs2lt hw08 hw28
        (fun h' => h01 (Nat.add_right_cancel h').symm) hs2ne h10 hs2'
      exact h02 (Nat.add_right_cancel heq)
    have hs2_eq : s2 = w3 + 3 := by
      rcases mem_k4Verts_of_lt8 hu hk4 hs2ge3 hs2lt hs2neu with h | h | h | h
      · exact absurd h hs2_ne0
      · exact absurd h hs2_ne1
      · exact absurd h hs2ne
      · exact h
    subst hs2_eq
    refine ⟨0, by decide, ?_⟩
    simp only [k5PairOfN, hk4]; exact ⟨hs0mem, hs2mem⟩
  · have h20 : K.pt (w2 + 3) (w0 + 3) ∈ blk P B :=
      k8_mem_symm K hw08 hw28 (fun h => h02 (Nat.add_right_cancel h)) hs0mem
    rcases K.mate_ex B hB5 hhit (w1 + 3) hw18 with ⟨s1, hs1lt, hs1ne, hs1mem⟩
    have ⟨hs1ge3, hs1neu⟩ := hnot_pre (w1 + 3) s1 (Nat.le_add_left 3 w1) hw18
      (fun h => h1u (Nat.add_right_cancel h)) hs1lt hs1ne hs1mem
    have hs1' : K.pt s1 (w1 + 3) ∈ blk P B := k8_mem_symm K hw18 hs1lt hs1ne.symm hs1mem
    have hs1_ne0 : s1 ≠ w0 + 3 := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 (w0 + 3) (w2 + 3) (w1 + 3) hs1lt hw28 hw18
        (fun h' => h02 (Nat.add_right_cancel h')) hs1ne hs0mem hs1'
      exact h12 (Nat.add_right_cancel heq).symm
    have hs1_ne2 : s1 ≠ w2 + 3 := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 (w2 + 3) (w0 + 3) (w1 + 3) hs1lt hw08 hw18
        (fun h' => h02 (Nat.add_right_cancel h').symm) hs1ne h20 hs1'
      exact h01 (Nat.add_right_cancel heq)
    have hs1_eq : s1 = w3 + 3 := by
      rcases mem_k4Verts_of_lt8 hu hk4 hs1ge3 hs1lt hs1neu with h | h | h | h
      · exact absurd h hs1_ne0
      · exact absurd h hs1ne
      · exact absurd h hs1_ne2
      · exact h
    subst hs1_eq
    refine ⟨1, by decide, ?_⟩
    simp only [k5PairOfN, hk4]; exact ⟨hs0mem, hs1mem⟩
  · have h30 : K.pt (w3 + 3) (w0 + 3) ∈ blk P B :=
      k8_mem_symm K hw08 hw38 (fun h => h03 (Nat.add_right_cancel h)) hs0mem
    rcases K.mate_ex B hB5 hhit (w1 + 3) hw18 with ⟨s1, hs1lt, hs1ne, hs1mem⟩
    have ⟨hs1ge3, hs1neu⟩ := hnot_pre (w1 + 3) s1 (Nat.le_add_left 3 w1) hw18
      (fun h => h1u (Nat.add_right_cancel h)) hs1lt hs1ne hs1mem
    have hs1' : K.pt s1 (w1 + 3) ∈ blk P B := k8_mem_symm K hw18 hs1lt hs1ne.symm hs1mem
    have hs1_ne0 : s1 ≠ w0 + 3 := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 (w0 + 3) (w3 + 3) (w1 + 3) hs1lt hw38 hw18
        (fun h' => h03 (Nat.add_right_cancel h')) hs1ne hs0mem hs1'
      exact h13 (Nat.add_right_cancel heq).symm
    have hs1_ne3 : s1 ≠ w3 + 3 := fun h => by
      subst h
      have heq := k8_mate_eq K hB5 (w3 + 3) (w0 + 3) (w1 + 3) hs1lt hw08 hw18
        (fun h' => h03 (Nat.add_right_cancel h').symm) hs1ne h30 hs1'
      exact h01 (Nat.add_right_cancel heq)
    have hs1_eq : s1 = w2 + 3 := by
      rcases mem_k4Verts_of_lt8 hu hk4 hs1ge3 hs1lt hs1neu with h | h | h | h
      · exact absurd h hs1_ne0
      · exact absurd h hs1ne
      · exact h
      · exact absurd h hs1_ne3
    subst hs1_eq
    refine ⟨2, by decide, ?_⟩
    simp only [k5PairOfN, hk4]; exact ⟨hs0mem, hs1mem⟩

private theorem k8_build_g {P : NontrivialPBD5 33} (K : K8Ctx P)
    (vA vB vC : Nat) (hA : vA < 3) (hB : vB < 3) (hC : vC < 3)
    (hvAB : vA ≠ vB) (hvAC : vA ≠ vC) (hvBC : vB ≠ vC) :
    ∃ (Bs : Nat → BIdx P) (g : G5),
      (∀ u : Nat, u < 5 → (blk P (Bs u)).length = 5 ∧
        K.pt vA vB ∈ blk P (Bs u) ∧ K.pt vC (u + 3) ∈ blk P (Bs u)) ∧
      (g.1 < 3 ∧ g.2.1 < 3 ∧ g.2.2.1 < 3 ∧ g.2.2.2.1 < 3 ∧ g.2.2.2.2 < 3) ∧
      isValidK5N g = true ∧
      (∀ u : Nat, u < 5 →
        let p := k5PairOfN u (gAt g u)
        K.pt (p.1.1 + 3) (p.1.2 + 3) ∈ blk P (Bs u) ∧
        K.pt (p.2.1 + 3) (p.2.2 + 3) ∈ blk P (Bs u)) := by
  have hBu_ex : ∀ u : Fin 5, ∃ B : BIdx P, (blk P B).length = 5 ∧
      K.pt vA vB ∈ blk P B ∧ K.pt vC (u.val + 3) ∈ blk P B := fun u =>
    k8_disj_blk5 K (by omega) (by omega) (by omega) (by omega) hvAB (by omega) hvAC (by omega) hvBC (by omega)
  let Bs : Nat → BIdx P := fun u => if h : u < 5 then Classical.choose (hBu_ex ⟨u, h⟩) else Classical.choose (hBu_ex ⟨0, by decide⟩)
  have hBs_spec : ∀ u : Nat, u < 5 → (blk P (Bs u)).length = 5 ∧
      K.pt vA vB ∈ blk P (Bs u) ∧ K.pt vC (u + 3) ∈ blk P (Bs u) := by
    intro u hu
    have heq : Bs u = Classical.choose (hBu_ex ⟨u, hu⟩) := diteT hu
    rw [heq]; exact Classical.choose_spec (hBu_ex ⟨u, hu⟩)
  have ht_ex : ∀ u : Fin 5, ∃ t : Nat, t < 3 ∧
      let p := k5PairOfN u.val t
      K.pt (p.1.1 + 3) (p.1.2 + 3) ∈ blk P (Bs u.val) ∧
      K.pt (p.2.1 + 3) (p.2.2 + 3) ∈ blk P (Bs u.val) := by
    intro u
    have hsp := hBs_spec u.val u.isLt
    match u with
    | ⟨0, _⟩ => exact k8_step_pairing K vA vB vC hA hB hC hvAB hvAC hvBC 0 (by omega) (Bs 0) hsp.1 hsp.2.1 hsp.2.2 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    | ⟨1, _⟩ => exact k8_step_pairing K vA vB vC hA hB hC hvAB hvAC hvBC 1 (by omega) (Bs 1) hsp.1 hsp.2.1 hsp.2.2 0 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    | ⟨2, _⟩ => exact k8_step_pairing K vA vB vC hA hB hC hvAB hvAC hvBC 2 (by omega) (Bs 2) hsp.1 hsp.2.1 hsp.2.2 0 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    | ⟨3, _⟩ => exact k8_step_pairing K vA vB vC hA hB hC hvAB hvAC hvBC 3 (by omega) (Bs 3) hsp.1 hsp.2.1 hsp.2.2 0 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    | ⟨4, _⟩ => exact k8_step_pairing K vA vB vC hA hB hC hvAB hvAC hvBC 4 (by omega) (Bs 4) hsp.1 hsp.2.1 hsp.2.2 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  let tOf : Fin 5 → Nat := fun u => Classical.choose (ht_ex u)
  have ht_spec : ∀ u : Fin 5, tOf u < 3 ∧
      let p := k5PairOfN u.val (tOf u)
      K.pt (p.1.1 + 3) (p.1.2 + 3) ∈ blk P (Bs u.val) ∧
      K.pt (p.2.1 + 3) (p.2.2 + 3) ∈ blk P (Bs u.val) :=
    fun u => Classical.choose_spec (ht_ex u)
  let g : G5 := (tOf ⟨0, by decide⟩, tOf ⟨1, by decide⟩, tOf ⟨2, by decide⟩,
                 tOf ⟨3, by decide⟩, tOf ⟨4, by decide⟩)
  have hgAt : ∀ (u : Nat) (hu : u < 5), gAt g u = tOf ⟨u, hu⟩ := by
    intro u hu; match u with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hg_valid : isValidK5N g = true := by
    unfold isValidK5N; dsimp only; rw [List.all_eq_true]
    intro e he
    have he_lt : e.1 < 5 ∧ e.2 < 5 ∧ e.1 ≠ e.2 := by
      simp only [allEdgesK5, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases k8_disj_blk5 K (p := vA) (q := vB) (a := e.1 + 3) (b := e.2 + 3)
      (by omega) (by omega) (by omega) (by omega)
      hvAB (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨B, hB5, hB_AB, hB_ab⟩
    rcases K.mate_ex B hB5 ⟨K.pt vA vB, hB_AB, K.pt_c2 (by omega) (by omega) hvAB⟩ vC (by omega) with
      ⟨w, hw8, hwC, hB_Cw⟩
    have hB_wC : K.pt w vC ∈ blk P B := k8_mem_symm K (by omega) hw8 hwC.symm hB_Cw
    have hB_BA : K.pt vB vA ∈ blk P B := k8_mem_symm K (by omega) (by omega) hvAB hB_AB
    have hB_ba : K.pt (e.2 + 3) (e.1 + 3) ∈ blk P B := k8_mem_symm K (by omega) (by omega) (by omega) hB_ab
    have hwA : w ≠ vA := fun h => by
      subst h
      have := k8_mate_eq K hB5 w vB vC hw8 (by omega) (by omega) hvAB hwC hB_AB hB_wC
      omega
    have hwB : w ≠ vB := fun h => by
      subst h
      have := k8_mate_eq K hB5 w vA vC hw8 (by omega) (by omega) hvAB.symm hwC hB_BA hB_wC
      omega
    have hwa : w ≠ e.1 + 3 := fun h => by
      subst h
      have := k8_mate_eq K hB5 (e.1 + 3) (e.2 + 3) vC hw8 (by omega) (by omega) (by omega) hwC hB_ab hB_wC
      omega
    have hwb : w ≠ e.2 + 3 := fun h => by
      subst h
      have := k8_mate_eq K hB5 (e.2 + 3) (e.1 + 3) vC hw8 (by omega) (by omega) (by omega) hwC hB_ba hB_wC
      omega
    have hw3 : 3 ≤ w := ge3_of_ne_lt3 hA hB hC hvAB hvAC hvBC hwA hwB hwC
    let uv : Nat := w - 3
    have huv5 : uv < 5 := by omega
    have huw : uv + 3 = w := by omega
    have hB_eq : B = Bs uv := by
      have hne_pt : K.pt vA vB ≠ K.pt vC w := fun h => by
        have := k8_pt_eq_iff K (by omega) (by omega) (by omega) hw8 hvAB (by omega) h; omega
      rcases unique_blk P hne_pt with ⟨B0, _, huniq⟩
      exact (huniq B ⟨hB_AB, hB_Cw⟩).trans (huniq (Bs uv) ⟨(hBs_spec uv huv5).2.1, huw ▸ (hBs_spec uv huv5).2.2⟩).symm
    have hab_in : K.pt (e.1 + 3) (e.2 + 3) ∈ blk P (Bs uv) := hB_eq ▸ hB_ab
    have htu : tOf ⟨uv, huv5⟩ < 3 := (ht_spec ⟨uv, huv5⟩).1
    let p := k5PairOfN uv (tOf ⟨uv, huv5⟩)
    have ⟨hm1, hm2⟩ : K.pt (p.1.1 + 3) (p.1.2 + 3) ∈ blk P (Bs uv) ∧
        K.pt (p.2.1 + 3) (p.2.2 + 3) ∈ blk P (Bs uv) := (ht_spec ⟨uv, huv5⟩).2
    have hBu5 := (hBs_spec uv huv5).1
    have hi : p.1.1 < 5 ∧ p.1.2 < 5 ∧ p.1.1 ≠ p.1.2 ∧
        p.2.1 < 5 ∧ p.2.2 < 5 ∧ p.2.1 ≠ p.2.2 ∧
        (e.1 = p.1.1 ∨ e.1 = p.1.2 ∨ e.1 = p.2.1 ∨ e.1 = p.2.2) :=
      k5_pair_info uv (tOf ⟨uv, huv5⟩) e.1 huv5 htu he_lt.1 (by omega)
    have hmatch_e : eqEdgeN p.1 e = true ∨ eqEdgeN p.2 e = true := by
      rcases hi.2.2.2.2.2.2 with h1 | h2 | h3 | h4
      · left
        have he2 := k8_mate_eq K hBu5 (e.1 + 3) (p.1.2 + 3) (e.2 + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [h1]; exact hm1) hab_in
        exact eqEdgeN_of_eq (Or.inl ⟨h1.symm, by omega⟩)
      · left
        have hm1' : K.pt (p.1.2 + 3) (p.1.1 + 3) ∈ blk P (Bs uv) :=
          k8_mem_symm K (by omega) (by omega) (by omega) hm1
        have he2 := k8_mate_eq K hBu5 (e.1 + 3) (p.1.1 + 3) (e.2 + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [h2]; exact hm1') hab_in
        exact eqEdgeN_of_eq (Or.inr ⟨by omega, h2.symm⟩)
      · right
        have he2 := k8_mate_eq K hBu5 (e.1 + 3) (p.2.2 + 3) (e.2 + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [h3]; exact hm2) hab_in
        exact eqEdgeN_of_eq (Or.inl ⟨h3.symm, by omega⟩)
      · right
        have hm2' : K.pt (p.2.2 + 3) (p.2.1 + 3) ∈ blk P (Bs uv) :=
          k8_mem_symm K (by omega) (by omega) (by omega) hm2
        have he2 := k8_mate_eq K hBu5 (e.1 + 3) (p.2.1 + 3) (e.2 + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [h4]; exact hm2') hab_in
        exact eqEdgeN_of_eq (Or.inr ⟨by omega, h4.symm⟩)
    rw [List.any_eq_true]
    refine ⟨p, ?_, by rcases hmatch_e with h | h <;> simp [h]⟩
    dsimp only [p]
    match uv with
    | 0 => simp [g]
    | 1 => simp [g]
    | 2 => simp [g]
    | 3 => simp [g]
    | 4 => simp [g]
    | _ + 5 => omega
  refine ⟨Bs, g, hBs_spec, ⟨(ht_spec ⟨0, by decide⟩).1, (ht_spec ⟨1, by decide⟩).1,
    (ht_spec ⟨2, by decide⟩).1, (ht_spec ⟨3, by decide⟩).1, (ht_spec ⟨4, by decide⟩).1⟩,
    hg_valid, ?_⟩
  intro u hu
  rw [hgAt u hu]
  exact (ht_spec ⟨u, hu⟩).2

private theorem no_pbd_33_k8_case (P : NontrivialPBD5 33)
    (hB7_8 : Bcount P 7 = 8)
    (hno6 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 7)
    (hpt2 : ∀ x : Fin 33,
      (degK P x 5 = 5 ∧ degK P x 6 = 0 ∧ degK P x 7 = 2) ∨
      (degK P x 5 = 8 ∧ degK P x 6 = 0 ∧ degK P x 7 = 0))
    (hc2_28 : finCount (fun x : Fin 33 => degK P x 7 = 2) = 28)
    (hcc_eq : finSum (fun x : Fin 33 => degK P x 7 * (degK P x 7 - 1)) =
      Bcount P 7 * (Bcount P 7 - 1)) : False := by
  rcases build_k8_ctx P hB7_8 hno6 hpt2 hc2_28 hcc_eq with ⟨K⟩
  rcases k8_build_g K 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with
    ⟨Bs1, g1, hBs1, hg1_lt, hg1_val, hpair1⟩
  rcases k8_build_g K 0 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with
    ⟨Bs2, g2, hBs2, hg2_lt, hg2_val, hpair2⟩
  have hg1_mem := mem_allValidK5 g1 hg1_lt.1 hg1_lt.2.1 hg1_lt.2.2.1 hg1_lt.2.2.2.1 hg1_lt.2.2.2.2 hg1_val
  have hg2_mem := mem_allValidK5 g2 hg2_lt.1 hg2_lt.2.1 hg2_lt.2.2.1 hg2_lt.2.2.2.1 hg2_lt.2.2.2.2 hg2_val
  have hshare : shareCoordG5 g1 g2 = true :=
    List.all_eq_true.mp (List.all_eq_true.mp all_valid_k5_collide g1 hg1_mem) g2 hg2_mem
  have hex_u : ∃ u : Nat, u < 5 ∧ gAt g1 u = gAt g2 u := by
    unfold shareCoordG5 at hshare
    simp only [Bool.or_eq_true, beq_iff_eq] at hshare
    rcases hshare with (((h0 | h1) | h2) | h3) | h4
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
    · exact ⟨4, by omega, h4⟩
  rcases hex_u with ⟨u, hu5, hu_eq⟩
  have ⟨h1_m1, h1_m2⟩ := hpair1 u hu5
  have ⟨h2_m1, h2_m2⟩ := hpair2 u hu5
  rw [← hu_eq] at h2_m1 h2_m2
  have htu : gAt g1 u < 3 := by
    match u with
    | 0 => exact hg1_lt.1
    | 1 => exact hg1_lt.2.1
    | 2 => exact hg1_lt.2.2.1
    | 3 => exact hg1_lt.2.2.2.1
    | 4 => exact hg1_lt.2.2.2.2
    | _ + 5 => omega
  let p := k5PairOfN u (gAt g1 u)
  have hd : p.1.1 < 5 ∧ p.1.2 < 5 ∧ p.1.1 ≠ p.1.2 ∧
      p.2.1 < 5 ∧ p.2.2 < 5 ∧ p.2.1 ≠ p.2.2 ∧
      p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 := k5_pair_disj u (gAt g1 u) hu5 htu
  have hpt12_ne : K.pt (p.1.1 + 3) (p.1.2 + 3) ≠ K.pt (p.2.1 + 3) (p.2.2 + 3) := fun h => by
    have := k8_pt_eq_iff K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    omega
  have hBs_eq : Bs1 u = Bs2 u := by
    rcases unique_blk P hpt12_ne with ⟨B0, _, huniq⟩
    exact (huniq (Bs1 u) ⟨h1_m1, h1_m2⟩).trans (huniq (Bs2 u) ⟨h2_m1, h2_m2⟩).symm
  have h01_in : K.pt 0 1 ∈ blk P (Bs1 u) := (hBs1 u hu5).2.1
  have h02_in : K.pt 0 2 ∈ blk P (Bs1 u) := hBs_eq ▸ (hBs2 u hu5).2.1
  have h01_ne : K.pt 0 1 ≠ K.pt 0 2 := fun h => by
    have := k8_pt_eq_iff K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    omega
  have hBL0 : Bs1 u ≠ K.L ⟨0, by decide⟩ := fun h => by
    have h7 := K.hL7 ⟨0, by decide⟩
    have h5 := (hBs1 u hu5).1
    rw [h] at h5; omega
  exact h01_ne (inter_le_one P hBL0 h01_in h02_in
    (K.pt_mem_l (by omega) (by omega) (by omega))
    (K.pt_mem_l (by omega) (by omega) (by omega)))

private theorem arith_33 (B5 B6 B7 n8 n3 n4 n5 n0 n1 n2 : Nat)
    (hpair : 20 * B5 + 30 * B6 + 42 * B7 = 1056)
    (htot : n8 + n3 + n4 + n5 + n0 + n1 + n2 = 33)
    (hsumA : 8 * n8 + 3 * n3 + 4 * n4 + 5 * n5 + n1 + 2 * n2 = 5 * B5)
    (hsumB : 4 * n3 + 2 * n4 + 4 * n0 + 2 * n1 = 6 * B6)
    (hsumC : n4 + 2 * n5 + 2 * n0 + 3 * n1 + 4 * n2 = 7 * B7)
    (hcc : 2 * n5 + 2 * n0 + 6 * n1 + 12 * n2 ≤ B7 * (B7 - 1))
    (hbb : 12 * n3 + 2 * n4 + 12 * n0 + 2 * n1 ≤ B6 * (B6 - 1))
    (hac : 4 * n4 + 10 * n5 + 3 * n1 + 8 * n2 ≤ B5 * B7)
    (hbc : 2 * n4 + 8 * n0 + 6 * n1 ≤ B6 * B7)
    (hn0_imp : n0 > 0 → B7 = 2)
    (hn1_imp : n1 > 0 → B7 = 3)
    (hn2_imp : n2 > 0 → B7 = 4)
    (hn3_le : n3 > 0 → 4 ≤ B6) :
    B5 = 36 ∧ B6 = 0 ∧ B7 = 8 ∧ n8 = 5 ∧ n3 = 0 ∧ n4 = 0 ∧ n5 = 28 ∧ n0 = 0 ∧ n1 = 0 ∧ n2 = 0 := by
  have hn0 : n0 = 0 := Classical.byContradiction fun h => by have := hn0_imp (by omega); omega
  have hn2 : n2 = 0 := Classical.byContradiction fun h => by have := hn2_imp (by omega); omega
  have hB7_cases : B7 = 3 ∨ B7 = 8 := by
    by_cases h3 : B7 = 3
    · exact Or.inl h3
    · have hn1 : n1 = 0 := Classical.byContradiction fun h => h3 (hn1_imp (by omega))
      omega
  rcases hB7_cases with hB7_3 | hB7_8
  · rw [hB7_3] at hpair hsumC hcc hac hbc
    have hB6_cases : B6 = 11 ∨ B6 = 13 := by omega
    rcases hB6_cases with hB6_11 | hB6_13
    · rw [hB6_11] at hpair hsumB hbb hbc; omega
    · rw [hB6_13] at hpair hsumB hbb hbc; omega
  · have hn1 : n1 = 0 := Classical.byContradiction fun h => by have := hn1_imp (by omega); omega
    rw [hB7_8] at hpair hsumC hcc hac hbc
    have hB6_cases : B6 = 0 ∨ B6 = 2 := by omega
    rcases hB6_cases with hB6_0 | hB6_2
    · rw [hB6_0] at hpair hsumB; omega
    · have hn3 : n3 = 0 := Classical.byContradiction fun h => by have := hn3_le (by omega); omega
      rw [hB6_2] at hsumB hbb; omega

theorem no_pbd_33 (P : NontrivialPBD5 33) : False := by
  have h567 := sizes_567_33 P
  let B5 := Bcount P 5
  let B6 := Bcount P 6
  let B7 := Bcount P 7
  have hpair : 20 * B5 + 30 * B6 + 42 * B7 = 1056 := global_pair_eq P h567
  let a := fun x : Fin 33 => degK P x 5
  let b := fun x : Fin 33 => degK P x 6
  let c := fun x : Fin 33 => degK P x 7
  have hpt : ∀ x : Fin 33,
      (a x = 8 ∧ b x = 0 ∧ c x = 0) ∨
      (a x = 3 ∧ b x = 4 ∧ c x = 0) ∨
      (a x = 4 ∧ b x = 2 ∧ c x = 1) ∨
      (a x = 5 ∧ b x = 0 ∧ c x = 2) ∨
      (a x = 0 ∧ b x = 4 ∧ c x = 2) ∨
      (a x = 1 ∧ b x = 2 ∧ c x = 3) ∨
      (a x = 2 ∧ b x = 0 ∧ c x = 4) := fun x => pt_types_33 (a x) (b x) (c x) (point_eq_abc P h567 x)
  let n8 := finCount (fun x : Fin 33 => a x = 8 ∧ b x = 0 ∧ c x = 0)
  let n3 := finCount (fun x : Fin 33 => a x = 3 ∧ b x = 4 ∧ c x = 0)
  let n4 := finCount (fun x : Fin 33 => a x = 4 ∧ b x = 2 ∧ c x = 1)
  let n5 := finCount (fun x : Fin 33 => a x = 5 ∧ b x = 0 ∧ c x = 2)
  let n0 := finCount (fun x : Fin 33 => a x = 0 ∧ b x = 4 ∧ c x = 2)
  let n1 := finCount (fun x : Fin 33 => a x = 1 ∧ b x = 2 ∧ c x = 3)
  let n2 := finCount (fun x : Fin 33 => a x = 2 ∧ b x = 0 ∧ c x = 4)
  have hsum_eval : ∀ (F : Nat → Nat → Nat → Nat),
      finSum (fun x : Fin 33 => F (a x) (b x) (c x)) =
      F 8 0 0 * n8 + F 3 4 0 * n3 + F 4 2 1 * n4 + F 5 0 2 * n5 +
      F 0 4 2 * n0 + F 1 2 3 * n1 + F 2 0 4 * n2 := by
    intro F
    dsimp only [n8, n3, n4, n5, n0, n1, n2]
    unfold finCount
    repeat rw [← finSum_mul_left]
    repeat rw [← finSum_add]
    exact finSum_congr _ _ (fun x => by
      rcases hpt x with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
                        ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> simp [ha, hb, hc])
  have htot : n8 + n3 + n4 + n5 + n0 + n1 + n2 = 33 := by
    have h := hsum_eval (fun _ _ _ => 1)
    rw [finSum_const] at h; omega
  have hsumA : 8 * n8 + 3 * n3 + 4 * n4 + 5 * n5 + n1 + 2 * n2 = 5 * B5 := by
    have h := hsum_eval (fun av _ _ => av)
    rw [sum_degK P 5] at h; omega
  have hsumB : 4 * n3 + 2 * n4 + 4 * n0 + 2 * n1 = 6 * B6 := by
    have h := hsum_eval (fun _ bv _ => bv)
    rw [sum_degK P 6] at h; omega
  have hsumC : n4 + 2 * n5 + 2 * n0 + 3 * n1 + 4 * n2 = 7 * B7 := by
    have h := hsum_eval (fun _ _ cv => cv)
    rw [sum_degK P 7] at h; omega
  have hcc : 2 * n5 + 2 * n0 + 6 * n1 + 12 * n2 ≤ B7 * (B7 - 1) := by
    have h := hsum_eval (fun _ _ cv => cv * (cv - 1))
    have hle : finSum (fun x : Fin 33 => c x * (c x - 1)) ≤ B7 * (B7 - 1) := sum_pair_same_le P 7
    omega
  have hbb : 12 * n3 + 2 * n4 + 12 * n0 + 2 * n1 ≤ B6 * (B6 - 1) := by
    have h := hsum_eval (fun _ bv _ => bv * (bv - 1))
    have hle : finSum (fun x : Fin 33 => b x * (b x - 1)) ≤ B6 * (B6 - 1) := sum_pair_same_le P 6
    omega
  have hac : 4 * n4 + 10 * n5 + 3 * n1 + 8 * n2 ≤ B5 * B7 := by
    have h := hsum_eval (fun av _ cv => av * cv)
    have hle : finSum (fun x : Fin 33 => a x * c x) ≤ B5 * B7 := sum_mul_le P (by decide : (5 : Nat) ≠ 7)
    omega
  have hbc : 2 * n4 + 8 * n0 + 6 * n1 ≤ B6 * B7 := by
    have h := hsum_eval (fun _ bv cv => bv * cv)
    have hle : finSum (fun x : Fin 33 => b x * c x) ≤ B6 * B7 := sum_mul_le P (by decide : (6 : Nat) ≠ 7)
    omega
  have hn0_imp : n0 > 0 → B7 = 2 := by
    intro hpos
    rcases (finCount_pos_iff _).mp hpos with ⟨x, ha, hb, hc⟩
    have hd : deg P x < 7 := by have : deg P x = a x + b x + c x := deg_eq_abc P h567 x; omega
    have : c x = B7 := deg_lt_7_imp_c_eq_B7 P x hd; omega
  have hn1_imp : n1 > 0 → B7 = 3 := by
    intro hpos
    rcases (finCount_pos_iff _).mp hpos with ⟨x, ha, hb, hc⟩
    have hd : deg P x < 7 := by have : deg P x = a x + b x + c x := deg_eq_abc P h567 x; omega
    have : c x = B7 := deg_lt_7_imp_c_eq_B7 P x hd; omega
  have hn2_imp : n2 > 0 → B7 = 4 := by
    intro hpos
    rcases (finCount_pos_iff _).mp hpos with ⟨x, ha, hb, hc⟩
    have hd : deg P x < 7 := by have : deg P x = a x + b x + c x := deg_eq_abc P h567 x; omega
    have : c x = B7 := deg_lt_7_imp_c_eq_B7 P x hd; omega
  have hn3_le : n3 > 0 → 4 ≤ B6 := by
    intro hpos
    rcases (finCount_pos_iff _).mp hpos with ⟨x, _, hb, _⟩
    have hle : b x ≤ B6 := degK_le_Bcount P x 6
    omega
  rcases arith_33 B5 B6 B7 n8 n3 n4 n5 n0 n1 n2 hpair htot hsumA hsumB hsumC hcc hbb hac hbc
      hn0_imp hn1_imp hn2_imp hn3_le with
    ⟨_, hB6_0, hB7_8, _, hn3_0, hn4_0, hn5_28, hn0_0, hn1_0, hn2_0⟩
  have hpt2 : ∀ x : Fin 33,
      (degK P x 5 = 5 ∧ degK P x 6 = 0 ∧ degK P x 7 = 2) ∨
      (degK P x 5 = 8 ∧ degK P x 6 = 0 ∧ degK P x 7 = 0) := by
    intro x
    rcases hpt x with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
                      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inr ⟨ha, hb, hc⟩
    · exfalso; have hpos : 0 < n3 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩; rw [hn3_0] at hpos; cases hpos
    · exfalso; have hpos : 0 < n4 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩; rw [hn4_0] at hpos; cases hpos
    · exact Or.inl ⟨ha, hb, hc⟩
    · exfalso; have hpos : 0 < n0 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩; rw [hn0_0] at hpos; cases hpos
    · exfalso; have hpos : 0 < n1 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩; rw [hn1_0] at hpos; cases hpos
    · exfalso; have hpos : 0 < n2 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩; rw [hn2_0] at hpos; cases hpos
  have hno6 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 7 := by
    intro i
    rcases h567 i with h5 | h6 | h7
    · exact Or.inl h5
    · exfalso; have hpos : 0 < B6 := (finCount_pos_iff _).mpr ⟨i, h6⟩; rw [hB6_0] at hpos; cases hpos
    · exact Or.inr h7
  have hc2_28 : finCount (fun x : Fin 33 => degK P x 7 = 2) = 28 := by
    have h1 : finCount (fun x : Fin 33 => degK P x 7 = 2) = n5 :=
      finCount_congr _ _ (fun x => by
        rcases hpt2 x with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> simp [a, b, c, ha, hb, hc])
    exact h1.trans hn5_28
  have hcc_eq : finSum (fun x : Fin 33 => degK P x 7 * (degK P x 7 - 1)) =
      Bcount P 7 * (Bcount P 7 - 1) := by
    have h := hsum_eval (fun _ _ cv => cv * (cv - 1))
    have hB7' : Bcount P 7 = 8 := hB7_8
    rw [hB7']
    exact h.trans (by rw [hn5_28, hn0_0, hn1_0, hn2_0]; simp)
  exact no_pbd_33_k8_case P hB7_8 hno6 hpt2 hc2_28 hcc_eq

-- ============================================================================
-- Section 7: Complete Proof of `no_pbd_32` (5x5 Reduced Latin Square Kernel!)
-- ============================================================================

abbrev Tuple4N := Nat × Nat × Nat × Nat

def rowValidN (r a b c d : Nat) : Bool :=
  a != 1 && b != 2 && c != 3 && d != 4 &&
  a != r && b != r && c != r && d != r &&
  a != b && a != c && a != d && b != c && b != d && c != d

def derangN (r : Nat) : List Tuple4N :=
  [0, 1, 2, 3, 4].flatMap fun a =>
  [0, 1, 2, 3, 4].flatMap fun b =>
  [0, 1, 2, 3, 4].flatMap fun c =>
  [0, 1, 2, 3, 4].filterMap fun d =>
    if rowValidN r a b c d then some (a, b, c, d) else none

def compatRowN (t1 t2 : Tuple4N) : Bool :=
  t1.1 != t2.1 && t1.2.1 != t2.2.1 && t1.2.2.1 != t2.2.2.1 && t1.2.2.2 != t2.2.2.2

abbrev RedLS5N := Tuple4N × Tuple4N × Tuple4N × Tuple4N

def allReducedLS5N : List RedLS5N :=
  let d1 := derangN 1
  let d2 := derangN 2
  let d3 := derangN 3
  let d4 := derangN 4
  d1.flatMap fun t1 =>
  (d2.filter (compatRowN t1)).flatMap fun t2 =>
  (d3.filter (fun t3 => compatRowN t1 t3 && compatRowN t2 t3)).flatMap fun t3 =>
  (d4.filter (fun t4 => compatRowN t1 t4 && compatRowN t2 t4 && compatRowN t3 t4)).map fun t4 =>
    (t1, t2, t3, t4)

def rowAtN (r : Nat) (t : Tuple4N) (c : Nat) : Nat :=
  match c with
  | 0 => r
  | 1 => t.1
  | 2 => t.2.1
  | 3 => t.2.2.1
  | _ => t.2.2.2

def evalLS5N (L : RedLS5N) (r c : Nat) : Nat :=
  match r with
  | 0 => c
  | 1 => rowAtN 1 L.1 c
  | 2 => rowAtN 2 L.2.1 c
  | 3 => rowAtN 3 L.2.2.1 c
  | _ => rowAtN 4 L.2.2.2 c

def k3sForMN (L : RedLS5N) (r0 c0 m : Nat) :
    List ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) :=
  let s0 := evalLS5N L r0 c0
  let syms := [0, 1, 2, 3, 4].filter (fun s => s != s0 && s != m)
  match syms with
  | [s1, s2, s3] =>
    let cellsOf (s : Nat) : List (Nat × Nat) :=
      [0, 1, 2, 3, 4].flatMap fun r =>
      if r == r0 then []
      else [0, 1, 2, 3, 4].filterMap fun c =>
        if c != c0 && evalLS5N L r c == s then some (r, c) else none
    (cellsOf s1).flatMap fun p1 =>
    (cellsOf s2).flatMap fun p2 =>
      if p2.1 == p1.1 || p2.2 == p1.2 then []
      else (cellsOf s3).filterMap fun p3 =>
        if p3.1 != p1.1 && p3.1 != p2.1 && p3.2 != p1.2 && p3.2 != p2.2 then
          some (p1, p2, p3)
        else none
  | _ => []

def triDisjointN (t1 t2 : (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) : Bool :=
  let a1 := t1.1; let a2 := t1.2.1; let a3 := t1.2.2
  let b1 := t2.1; let b2 := t2.2.1; let b3 := t2.2.2
  a1 != b1 && a1 != b2 && a1 != b3 &&
  a2 != b1 && a2 != b2 && a2 != b3 &&
  a3 != b1 && a3 != b2 && a3 != b3

def cellOkN (L : RedLS5N) (r0 c0 : Nat) : Bool :=
  let s0 := evalLS5N L r0 c0
  let ms := [0, 1, 2, 3, 4].filter (fun s => s != s0)
  match ms with
  | [m1, m2, m3, m4] =>
    let k1 := k3sForMN L r0 c0 m1
    let k2 := k3sForMN L r0 c0 m2
    let k3 := k3sForMN L r0 c0 m3
    let k4 := k3sForMN L r0 c0 m4
    k1.any fun t1 =>
    k2.any fun t2 =>
      triDisjointN t1 t2 &&
      k3.any fun t3 =>
        triDisjointN t1 t3 && triDisjointN t2 t3 &&
        k4.any fun t4 =>
          triDisjointN t1 t4 && triDisjointN t2 t4 && triDisjointN t3 t4
  | _ => false

private theorem all_reduced_ls5_fail_local :
    allReducedLS5N.all (fun L =>
      !cellOkN L 0 0 || !cellOkN L 0 1 || !cellOkN L 2 0 || !cellOkN L 2 1) = true := by
  decide

private theorem mem_list5 {x : Nat} (hx : x < 5) : x ∈ ([0, 1, 2, 3, 4] : List Nat) := by
  match x with
  | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | _ + 5 => omega

private theorem mem_derangN {r a b c d : Nat}
    (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5)
    (hv : rowValidN r a b c d = true) : (a, b, c, d) ∈ derangN r := by
  unfold derangN
  rw [List.mem_flatMap]; refine ⟨a, mem_list5 ha, ?_⟩
  rw [List.mem_flatMap]; refine ⟨b, mem_list5 hb, ?_⟩
  rw [List.mem_flatMap]; refine ⟨c, mem_list5 hc, ?_⟩
  rw [List.mem_filterMap]; refine ⟨d, mem_list5 hd, ?_⟩
  simp [hv]

private def HasCellK3s (M : Fin 5 → Fin 5 → Fin 5) (r0 c0 : Fin 5) : Prop :=
  ∃ (Q : Fin 5 → Fin 5 → Fin 5 × Fin 5),
    (∀ m s : Fin 5, m ≠ M r0 c0 → s ≠ M r0 c0 → s ≠ m →
      (Q m s).1 ≠ r0 ∧ (Q m s).2 ≠ c0 ∧ M (Q m s).1 (Q m s).2 = s) ∧
    (∀ m s1 s2 : Fin 5, m ≠ M r0 c0 → s1 ≠ M r0 c0 → s2 ≠ M r0 c0 → s1 ≠ m → s2 ≠ m → s1 ≠ s2 →
      (Q m s1).1 ≠ (Q m s2).1 ∧ (Q m s1).2 ≠ (Q m s2).2) ∧
    (∀ m1 m2 s1 s2 : Fin 5, m1 ≠ M r0 c0 → m2 ≠ M r0 c0 → m1 ≠ m2 →
      s1 ≠ M r0 c0 → s1 ≠ m1 → s2 ≠ M r0 c0 → s2 ≠ m2 →
      Q m1 s1 ≠ Q m2 s2)

private theorem hasCellK3s_isotopy {M : Fin 5 → Fin 5 → Fin 5}
    (pr pr_inv ps ps_inv : Fin 5 → Fin 5)
    (hpr1 : ∀ x, pr (pr_inv x) = x) (_hpr2 : ∀ x, pr_inv (pr x) = x)
    (hps1 : ∀ x, ps (ps_inv x) = x) (_hps2 : ∀ x, ps_inv (ps x) = x)
    (r0 c0 : Fin 5)
    (hcell : HasCellK3s M (pr r0) c0) :
    HasCellK3s (fun r c => ps (M (pr r) c)) r0 c0 := by
  rcases hcell with ⟨Q, h1, h2, h3⟩
  let Q' : Fin 5 → Fin 5 → Fin 5 × Fin 5 := fun m s =>
    let p := Q (ps_inv m) (ps_inv s)
    (pr_inv p.1, p.2)
  have hps_inj : ∀ a b, ps_inv a = ps_inv b → a = b := fun a b h => by
    have := congrArg ps h; rw [hps1, hps1] at this; exact this
  have hpr_inj : ∀ a b, pr_inv a = pr_inv b → a = b := fun a b h => by
    have := congrArg pr h; rw [hpr1, hpr1] at this; exact this
  refine ⟨Q', ?_, ?_, ?_⟩
  · intro m s hm hs hsm
    have hm' : ps_inv m ≠ M (pr r0) c0 := fun h => hm (by have := congrArg ps h; rw [hps1] at this; exact this)
    have hs' : ps_inv s ≠ M (pr r0) c0 := fun h => hs (by have := congrArg ps h; rw [hps1] at this; exact this)
    have hsm' : ps_inv s ≠ ps_inv m := fun h => hsm (hps_inj _ _ h)
    have ⟨hr, hc, hM⟩ := h1 (ps_inv m) (ps_inv s) hm' hs' hsm'
    refine ⟨fun h => hr (by have := congrArg pr h; rw [hpr1] at this; exact this), hc, ?_⟩
    dsimp only [Q']; rw [hpr1, hM, hps1]
  · intro m s1 s2 hm hs1 hs2 h1m h2m h12
    have hm' : ps_inv m ≠ M (pr r0) c0 := fun h => hm (by have := congrArg ps h; rw [hps1] at this; exact this)
    have hs1' : ps_inv s1 ≠ M (pr r0) c0 := fun h => hs1 (by have := congrArg ps h; rw [hps1] at this; exact this)
    have hs2' : ps_inv s2 ≠ M (pr r0) c0 := fun h => hs2 (by have := congrArg ps h; rw [hps1] at this; exact this)
    have h1m' : ps_inv s1 ≠ ps_inv m := fun h => h1m (hps_inj _ _ h)
    have h2m' : ps_inv s2 ≠ ps_inv m := fun h => h2m (hps_inj _ _ h)
    have h12' : ps_inv s1 ≠ ps_inv s2 := fun h => h12 (hps_inj _ _ h)
    have ⟨hr, hc⟩ := h2 (ps_inv m) (ps_inv s1) (ps_inv s2) hm' hs1' hs2' h1m' h2m' h12'
    exact ⟨fun h => hr (hpr_inj _ _ h), hc⟩
  · intro m1 m2 s1 s2 hm1 hm2 hm12 hs1 h1m hs2 h2m heq
    have hm1' : ps_inv m1 ≠ M (pr r0) c0 := fun h => hm1 (by have := congrArg ps h; rw [hps1] at this; exact this)
    have hm2' : ps_inv m2 ≠ M (pr r0) c0 := fun h => hm2 (by have := congrArg ps h; rw [hps1] at this; exact this)
    have hm12' : ps_inv m1 ≠ ps_inv m2 := fun h => hm12 (hps_inj _ _ h)
    have hs1' : ps_inv s1 ≠ M (pr r0) c0 := fun h => hs1 (by have := congrArg ps h; rw [hps1] at this; exact this)
    have h1m' : ps_inv s1 ≠ ps_inv m1 := fun h => h1m (hps_inj _ _ h)
    have hs2' : ps_inv s2 ≠ M (pr r0) c0 := fun h => hs2 (by have := congrArg ps h; rw [hps1] at this; exact this)
    have h2m' : ps_inv s2 ≠ ps_inv m2 := fun h => h2m (hps_inj _ _ h)
    dsimp only [Q'] at heq
    have hp1 : (Q (ps_inv m1) (ps_inv s1)).1 = (Q (ps_inv m2) (ps_inv s2)).1 :=
      hpr_inj _ _ (Prod.mk.inj heq).1
    have hp2 : (Q (ps_inv m1) (ps_inv s1)).2 = (Q (ps_inv m2) (ps_inv s2)).2 :=
      (Prod.mk.inj heq).2
    exact h3 (ps_inv m1) (ps_inv m2) (ps_inv s1) (ps_inv s2) hm1' hm2' hm12' hs1' h1m' hs2' h2m'
      (Prod.ext hp1 hp2)

private theorem bij_inv_fin5 (f : Fin 5 → Fin 5) (hinj : ∀ x y, f x = f y → x = y) :
    ∃ g : Fin 5 → Fin 5, (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x) := by
  have hsurj : ∀ y : Fin 5, ∃ x : Fin 5, f x = y := by
    have hsum : finSum (fun y : Fin 5 => finCount (fun x : Fin 5 => f x = y)) = 5 := by
      unfold finCount; rw [finSum_comm]
      have h1 : finSum (fun x : Fin 5 => finSum (fun y : Fin 5 => if f x = y then 1 else 0)) =
          finSum (fun _ : Fin 5 => 1) :=
        finSum_congr _ _ (fun x => finSum_ite_eq_symm (f x) 1)
      rw [h1, finSum_const]
    have hle : ∀ y : Fin 5, finCount (fun x : Fin 5 => f x = y) ≤ 1 := fun y =>
      finCount_le_one_of_unique _ (fun x1 x2 h1 h2 => hinj x1 x2 (h1.trans h2.symm))
    have heq := finSum_eq_of_le _ (fun _ : Fin 5 => 1) hle (by rw [hsum, finSum_const])
    intro y
    exact (finCount_pos_iff _).mp (by rw [heq y]; omega)
  let g : Fin 5 → Fin 5 := fun y => Classical.choose (hsurj y)
  have hg1 : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
  have hg2 : ∀ x, g (f x) = x := fun x => hinj (g (f x)) x (hg1 (f x))
  exact ⟨g, hg1, hg2⟩

private theorem mem_k3sForMN {L : RedLS5N} {M : Fin 5 → Fin 5 → Fin 5}
    (heval : ∀ r c : Fin 5, evalLS5N L r.val c.val = (M r c).val)
    {r0 c0 m : Fin 5} (_hm : m ≠ M r0 c0)
    {s1 s2 s3 : Fin 5}
    (hfilt : [0, 1, 2, 3, 4].filter (fun s => s != (M r0 c0).val && s != m.val) = [s1.val, s2.val, s3.val])
    {p1 p2 p3 : Fin 5 × Fin 5}
    (hp1 : p1.1 ≠ r0 ∧ p1.2 ≠ c0 ∧ M p1.1 p1.2 = s1)
    (hp2 : p2.1 ≠ r0 ∧ p2.2 ≠ c0 ∧ M p2.1 p2.2 = s2)
    (hp3 : p3.1 ≠ r0 ∧ p3.2 ≠ c0 ∧ M p3.1 p3.2 = s3)
    (h12 : p1.1 ≠ p2.1 ∧ p1.2 ≠ p2.2)
    (h13 : p1.1 ≠ p3.1 ∧ p1.2 ≠ p3.2)
    (h23 : p2.1 ≠ p3.1 ∧ p2.2 ≠ p3.2) :
    ((p1.1.val, p1.2.val), (p2.1.val, p2.2.val), (p3.1.val, p3.2.val)) ∈ k3sForMN L r0.val c0.val m.val := by
  unfold k3sForMN
  dsimp only
  rw [heval r0 c0, hfilt]
  have hmem_cell : ∀ (s : Fin 5) (p : Fin 5 × Fin 5),
      p.1 ≠ r0 → p.2 ≠ c0 → M p.1 p.2 = s →
      (p.1.val, p.2.val) ∈ [0, 1, 2, 3, 4].flatMap fun r =>
        if r == r0.val then []
        else [0, 1, 2, 3, 4].filterMap fun c =>
          if c != c0.val && evalLS5N L r c == s.val then some (r, c) else none := by
    intro s p hpr hpc hpM
    rw [List.mem_flatMap]; refine ⟨p.1.val, mem_list5 p.1.isLt, ?_⟩
    have hrne : (p.1.val == r0.val) = false := beq_false_of_ne (fun h => hpr (Fin.ext h))
    simp only [hrne, Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_filterMap]; refine ⟨p.2.val, mem_list5 p.2.isLt, ?_⟩
    have hcne : (p.2.val != c0.val) = true := by
      simp [bne, beq_false_of_ne (fun h => hpc (Fin.ext h))]
    have hMval : (evalLS5N L p.1.val p.2.val == s.val) = true := by
      rw [heval p.1 p.2, hpM]; simp
    simp [hcne, hMval]
  rw [List.mem_flatMap]; refine ⟨(p1.1.val, p1.2.val), hmem_cell s1 p1 hp1.1 hp1.2.1 hp1.2.2, ?_⟩
  rw [List.mem_flatMap]; refine ⟨(p2.1.val, p2.2.val), hmem_cell s2 p2 hp2.1 hp2.2.1 hp2.2.2, ?_⟩
  have h21_f : ((p2.1.val == p1.1.val) || (p2.2.val == p1.2.val)) = false := by
    have h1 : (p2.1.val == p1.1.val) = false := beq_false_of_ne (fun h => h12.1 (Fin.ext h.symm))
    have h2 : (p2.2.val == p1.2.val) = false := beq_false_of_ne (fun h => h12.2 (Fin.ext h.symm))
    simp [h1, h2]
  simp only [h21_f, Bool.false_eq_true, ↓reduceIte]
  rw [List.mem_filterMap]; refine ⟨(p3.1.val, p3.2.val), hmem_cell s3 p3 hp3.1 hp3.2.1 hp3.2.2, ?_⟩
  have hb1 : (p3.1.val != p1.1.val) = true := by simp [bne, beq_false_of_ne (fun h => h13.1 (Fin.ext h.symm))]
  have hb2 : (p3.1.val != p2.1.val) = true := by simp [bne, beq_false_of_ne (fun h => h23.1 (Fin.ext h.symm))]
  have hb3 : (p3.2.val != p1.2.val) = true := by simp [bne, beq_false_of_ne (fun h => h13.2 (Fin.ext h.symm))]
  have hb4 : (p3.2.val != p2.2.val) = true := by simp [bne, beq_false_of_ne (fun h => h23.2 (Fin.ext h.symm))]
  simp [hb1, hb2, hb3, hb4]

private theorem pair_bne_of_ne {a b : Fin 5 × Fin 5} (h : a ≠ b) :
    ((a.1.val, a.2.val) != (b.1.val, b.2.val)) = true := by
  have hne : (a.1.val, a.2.val) ≠ (b.1.val, b.2.val) := fun heq =>
    h (Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq)))
  simp [bne, beq_false_of_ne hne]

private theorem fin5_ne {a b : Nat} {ha : a < 5} {hb : b < 5} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin 5) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

private theorem filt4_fin5 (s0 : Fin 5) :
    ∃ m1 m2 m3 m4 : Fin 5,
      [0, 1, 2, 3, 4].filter (fun s => s != s0.val) = [m1.val, m2.val, m3.val, m4.val] ∧
      m1 ≠ s0 ∧ m2 ≠ s0 ∧ m3 ≠ s0 ∧ m4 ≠ s0 ∧
      m1 ≠ m2 ∧ m1 ≠ m3 ∧ m1 ≠ m4 ∧ m2 ≠ m3 ∧ m2 ≠ m4 ∧ m3 ≠ m4 := by
  match s0 with
  | ⟨0, _⟩ => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨2, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨3, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨4, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩

private theorem filt3_fin5 (s0 m : Fin 5) (hm : m ≠ s0) :
    ∃ s1 s2 s3 : Fin 5,
      [0, 1, 2, 3, 4].filter (fun s => s != s0.val && s != m.val) = [s1.val, s2.val, s3.val] ∧
      s1 ≠ s0 ∧ s2 ≠ s0 ∧ s3 ≠ s0 ∧ s1 ≠ m ∧ s2 ≠ m ∧ s3 ≠ m ∧
      s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 := by
  match s0, m with
  | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨0, _⟩, ⟨3, _⟩ => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨0, _⟩, ⟨4, _⟩ => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨1, _⟩, ⟨3, _⟩ => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨1, _⟩, ⟨4, _⟩ => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨2, _⟩, ⟨3, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨2, _⟩, ⟨4, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨3, _⟩, ⟨0, _⟩ => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨3, _⟩, ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨3, _⟩, ⟨2, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨3, _⟩, ⟨4, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨4, _⟩, ⟨0, _⟩ => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨4, _⟩, ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨4, _⟩, ⟨2, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨4, _⟩, ⟨3, _⟩ => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, rfl, fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide), fin5_ne (by decide)⟩
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
    exact absurd rfl hm

private theorem cellOkN_of_hasCellK3s {L : RedLS5N} {M : Fin 5 → Fin 5 → Fin 5}
    (heval : ∀ r c : Fin 5, evalLS5N L r.val c.val = (M r c).val)
    (r0 c0 : Fin 5) (hcell : HasCellK3s M r0 c0) :
    cellOkN L r0.val c0.val = true := by
  rcases hcell with ⟨Q, hQ1, hQ2, hQ3⟩
  let s0 := M r0 c0
  rcases filt4_fin5 s0 with ⟨m1, m2, m3, m4, hms, hm1, hm2, hm3, hm4, hm12, hm13, hm14, hm23, hm24, hm34⟩
  rcases filt3_fin5 s0 m1 hm1 with ⟨a1, a2, a3, hfa, ha1s, ha2s, ha3s, ha1m, ha2m, ha3m, ha12, ha13, ha23⟩
  rcases filt3_fin5 s0 m2 hm2 with ⟨b1, b2, b3, hfb, hb1s, hb2s, hb3s, hb1m, hb2m, hb3m, hb12, hb13, hb23⟩
  rcases filt3_fin5 s0 m3 hm3 with ⟨c1, c2, c3, hfc, hc1s, hc2s, hc3s, hc1m, hc2m, hc3m, hc12, hc13, hc23⟩
  rcases filt3_fin5 s0 m4 hm4 with ⟨d1, d2, d3, hfd, hd1s, hd2s, hd3s, hd1m, hd2m, hd3m, hd12, hd13, hd23⟩
  let toN := fun p : Fin 5 × Fin 5 => (p.1.val, p.2.val)
  let t1 := (toN (Q m1 a1), toN (Q m1 a2), toN (Q m1 a3))
  let t2 := (toN (Q m2 b1), toN (Q m2 b2), toN (Q m2 b3))
  let t3 := (toN (Q m3 c1), toN (Q m3 c2), toN (Q m3 c3))
  let t4 := (toN (Q m4 d1), toN (Q m4 d2), toN (Q m4 d3))
  have ht1 : t1 ∈ k3sForMN L r0.val c0.val m1.val :=
    mem_k3sForMN heval hm1 hfa (hQ1 m1 a1 hm1 ha1s ha1m) (hQ1 m1 a2 hm1 ha2s ha2m) (hQ1 m1 a3 hm1 ha3s ha3m)
      (hQ2 m1 a1 a2 hm1 ha1s ha2s ha1m ha2m ha12) (hQ2 m1 a1 a3 hm1 ha1s ha3s ha1m ha3m ha13)
      (hQ2 m1 a2 a3 hm1 ha2s ha3s ha2m ha3m ha23)
  have ht2 : t2 ∈ k3sForMN L r0.val c0.val m2.val :=
    mem_k3sForMN heval hm2 hfb (hQ1 m2 b1 hm2 hb1s hb1m) (hQ1 m2 b2 hm2 hb2s hb2m) (hQ1 m2 b3 hm2 hb3s hb3m)
      (hQ2 m2 b1 b2 hm2 hb1s hb2s hb1m hb2m hb12) (hQ2 m2 b1 b3 hm2 hb1s hb3s hb1m hb3m hb13)
      (hQ2 m2 b2 b3 hm2 hb2s hb3s hb2m hb3m hb23)
  have ht3 : t3 ∈ k3sForMN L r0.val c0.val m3.val :=
    mem_k3sForMN heval hm3 hfc (hQ1 m3 c1 hm3 hc1s hc1m) (hQ1 m3 c2 hm3 hc2s hc2m) (hQ1 m3 c3 hm3 hc3s hc3m)
      (hQ2 m3 c1 c2 hm3 hc1s hc2s hc1m hc2m hc12) (hQ2 m3 c1 c3 hm3 hc1s hc3s hc1m hc3m hc13)
      (hQ2 m3 c2 c3 hm3 hc2s hc3s hc2m hc3m hc23)
  have ht4 : t4 ∈ k3sForMN L r0.val c0.val m4.val :=
    mem_k3sForMN heval hm4 hfd (hQ1 m4 d1 hm4 hd1s hd1m) (hQ1 m4 d2 hm4 hd2s hd2m) (hQ1 m4 d3 hm4 hd3s hd3m)
      (hQ2 m4 d1 d2 hm4 hd1s hd2s hd1m hd2m hd12) (hQ2 m4 d1 d3 hm4 hd1s hd3s hd1m hd3m hd13)
      (hQ2 m4 d2 d3 hm4 hd2s hd3s hd2m hd3m hd23)
  have hdisj : ∀ (mi mj x1 x2 x3 y1 y2 y3 : Fin 5),
      mi ≠ s0 → mj ≠ s0 → mi ≠ mj →
      x1 ≠ s0 → x2 ≠ s0 → x3 ≠ s0 → x1 ≠ mi → x2 ≠ mi → x3 ≠ mi →
      y1 ≠ s0 → y2 ≠ s0 → y3 ≠ s0 → y1 ≠ mj → y2 ≠ mj → y3 ≠ mj →
      triDisjointN (toN (Q mi x1), toN (Q mi x2), toN (Q mi x3))
                   (toN (Q mj y1), toN (Q mj y2), toN (Q mj y3)) = true := by
    intro mi mj x1 x2 x3 y1 y2 y3 hmi hmj hmij hx1 hx2 hx3 hx1m hx2m hx3m hy1 hy2 hy3 hy1m hy2m hy3m
    unfold triDisjointN; dsimp only [toN]
    simp [pair_bne_of_ne (hQ3 mi mj x1 y1 hmi hmj hmij hx1 hx1m hy1 hy1m),
          pair_bne_of_ne (hQ3 mi mj x1 y2 hmi hmj hmij hx1 hx1m hy2 hy2m),
          pair_bne_of_ne (hQ3 mi mj x1 y3 hmi hmj hmij hx1 hx1m hy3 hy3m),
          pair_bne_of_ne (hQ3 mi mj x2 y1 hmi hmj hmij hx2 hx2m hy1 hy1m),
          pair_bne_of_ne (hQ3 mi mj x2 y2 hmi hmj hmij hx2 hx2m hy2 hy2m),
          pair_bne_of_ne (hQ3 mi mj x2 y3 hmi hmj hmij hx2 hx2m hy3 hy3m),
          pair_bne_of_ne (hQ3 mi mj x3 y1 hmi hmj hmij hx3 hx3m hy1 hy1m),
          pair_bne_of_ne (hQ3 mi mj x3 y2 hmi hmj hmij hx3 hx3m hy2 hy2m),
          pair_bne_of_ne (hQ3 mi mj x3 y3 hmi hmj hmij hx3 hx3m hy3 hy3m)]
  have hd12 : triDisjointN t1 t2 = true := hdisj m1 m2 a1 a2 a3 b1 b2 b3 hm1 hm2 hm12 ha1s ha2s ha3s ha1m ha2m ha3m hb1s hb2s hb3s hb1m hb2m hb3m
  have hd13 : triDisjointN t1 t3 = true := hdisj m1 m3 a1 a2 a3 c1 c2 c3 hm1 hm3 hm13 ha1s ha2s ha3s ha1m ha2m ha3m hc1s hc2s hc3s hc1m hc2m hc3m
  have hd23 : triDisjointN t2 t3 = true := hdisj m2 m3 b1 b2 b3 c1 c2 c3 hm2 hm3 hm23 hb1s hb2s hb3s hb1m hb2m hb3m hc1s hc2s hc3s hc1m hc2m hc3m
  have hd14 : triDisjointN t1 t4 = true := hdisj m1 m4 a1 a2 a3 d1 d2 d3 hm1 hm4 hm14 ha1s ha2s ha3s ha1m ha2m ha3m hd1s hd2s hd3s hd1m hd2m hd3m
  have hd24 : triDisjointN t2 t4 = true := hdisj m2 m4 b1 b2 b3 d1 d2 d3 hm2 hm4 hm24 hb1s hb2s hb3s hb1m hb2m hb3m hd1s hd2s hd3s hd1m hd2m hd3m
  have hd34 : triDisjointN t3 t4 = true := hdisj m3 m4 c1 c2 c3 d1 d2 d3 hm3 hm4 hm34 hc1s hc2s hc3s hc1m hc2m hc3m hd1s hd2s hd3s hd1m hd2m hd3m
  unfold cellOkN
  dsimp only
  rw [heval r0 c0, hms]
  rw [List.any_eq_true]; refine ⟨t1, ht1, ?_⟩
  rw [List.any_eq_true]; refine ⟨t2, ht2, ?_⟩
  simp only [hd12, Bool.true_and]
  rw [List.any_eq_true]; refine ⟨t3, ht3, ?_⟩
  simp only [hd13, hd23, Bool.true_and]
  rw [List.any_eq_true]; refine ⟨t4, ht4, ?_⟩
  simp [hd14, hd24, hd34]

private theorem no_pbd_32_latin_contradiction (M : Fin 5 → Fin 5 → Fin 5)
    (hrow_inj : ∀ r c1 c2 : Fin 5, M r c1 = M r c2 → c1 = c2)
    (hcol_inj : ∀ r1 r2 c : Fin 5, M r1 c = M r2 c → r1 = r2)
    (hcell : ∀ r0 c0 : Fin 5, HasCellK3s M r0 c0) : False := by
  rcases bij_inv_fin5 (M ⟨0, by decide⟩) (hrow_inj ⟨0, by decide⟩) with ⟨ps, hps_r, hps_l⟩
  let M1 : Fin 5 → Fin 5 → Fin 5 := fun r c => ps (M r c)
  have hM1_row0 : ∀ c : Fin 5, M1 ⟨0, by decide⟩ c = c := fun c => hps_l c
  have hM1_col_inj : ∀ r1 r2 c : Fin 5, M1 r1 c = M1 r2 c → r1 = r2 := fun r1 r2 c h => by
    have := congrArg (M ⟨0, by decide⟩) h; rw [hps_r, hps_r] at this; exact hcol_inj r1 r2 c this
  rcases bij_inv_fin5 (fun r => M1 r ⟨0, by decide⟩) (fun r1 r2 h => hM1_col_inj r1 r2 ⟨0, by decide⟩ h) with
    ⟨pr, hpr_r, hpr_l⟩
  let M2 : Fin 5 → Fin 5 → Fin 5 := fun r c => M1 (pr r) c
  have hpr0 : pr ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
    have h0 : M1 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := hM1_row0 ⟨0, by decide⟩
    exact hM1_col_inj (pr ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ ((hpr_r ⟨0, by decide⟩).trans h0.symm)
  have hM2_row0 : ∀ c : Fin 5, M2 ⟨0, by decide⟩ c = c := fun c => by
    dsimp only [M2]; rw [hpr0]; exact hM1_row0 c
  have hM2_col0 : ∀ r : Fin 5, M2 r ⟨0, by decide⟩ = r := fun r => hpr_r r
  have hM2_row_inj : ∀ r c1 c2 : Fin 5, M2 r c1 = M2 r c2 → c1 = c2 := fun r c1 c2 h => by
    have := congrArg (M ⟨0, by decide⟩) h; rw [hps_r, hps_r] at this; exact hrow_inj (pr r) c1 c2 this
  have hM2_col_inj : ∀ r1 r2 c : Fin 5, M2 r1 c = M2 r2 c → r1 = r2 := fun r1 r2 c h => by
    have h1 := hM1_col_inj (pr r1) (pr r2) c h
    have := congrArg (fun r => M1 r ⟨0, by decide⟩) h1
    rw [hpr_r, hpr_r] at this; exact this
  have hM2_cell : ∀ r0 c0 : Fin 5, HasCellK3s M2 r0 c0 := fun r0 c0 =>
    hasCellK3s_isotopy pr (fun r => M1 r ⟨0, by decide⟩) ps (M ⟨0, by decide⟩)
      hpr_l hpr_r hps_l hps_r r0 c0 (hcell (pr r0) c0)
  let rowT : Fin 5 → Tuple4N := fun r =>
    ((M2 r ⟨1, by decide⟩).val, (M2 r ⟨2, by decide⟩).val, (M2 r ⟨3, by decide⟩).val, (M2 r ⟨4, by decide⟩).val)
  let L : RedLS5N := (rowT ⟨1, by decide⟩, rowT ⟨2, by decide⟩, rowT ⟨3, by decide⟩, rowT ⟨4, by decide⟩)
  have heval : ∀ r c : Fin 5, evalLS5N L r.val c.val = (M2 r c).val := by
    intro r c
    match r with
    | ⟨0, _⟩ => exact (congrArg Fin.val (hM2_row0 c)).symm
    | ⟨1, _⟩ => match c with | ⟨0, _⟩ => exact (congrArg Fin.val (hM2_col0 ⟨1, by decide⟩)).symm | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
    | ⟨2, _⟩ => match c with | ⟨0, _⟩ => exact (congrArg Fin.val (hM2_col0 ⟨2, by decide⟩)).symm | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
    | ⟨3, _⟩ => match c with | ⟨0, _⟩ => exact (congrArg Fin.val (hM2_col0 ⟨3, by decide⟩)).symm | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
    | ⟨4, _⟩ => match c with | ⟨0, _⟩ => exact (congrArg Fin.val (hM2_col0 ⟨4, by decide⟩)).symm | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
  have hrow_derang : ∀ r : Fin 5, r ≠ ⟨0, by decide⟩ → rowT r ∈ derangN r.val := by
    intro r hr0
    refine mem_derangN (M2 r ⟨1, by decide⟩).isLt (M2 r ⟨2, by decide⟩).isLt
      (M2 r ⟨3, by decide⟩).isLt (M2 r ⟨4, by decide⟩).isLt ?_
    have hne_col : ∀ c : Fin 5, (M2 r c).val ≠ c.val := fun c h =>
      hr0 (hM2_col_inj r ⟨0, by decide⟩ c ((Fin.ext h).trans (hM2_row0 c).symm))
    have hne_row : ∀ c1 c2 : Fin 5, c1 ≠ c2 → (M2 r c1).val ≠ (M2 r c2).val := fun c1 c2 h12 h =>
      h12 (hM2_row_inj r c1 c2 (Fin.ext h))
    have hne_r : ∀ c : Fin 5, c ≠ ⟨0, by decide⟩ → (M2 r c).val ≠ r.val := fun c hc0 h =>
      hc0 (hM2_row_inj r c ⟨0, by decide⟩ ((Fin.ext h).trans (hM2_col0 r).symm))
    unfold rowValidN
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne_col ⟨1, by decide⟩, hne_col ⟨2, by decide⟩⟩,
      hne_col ⟨3, by decide⟩⟩, hne_col ⟨4, by decide⟩⟩,
      hne_r ⟨1, by decide⟩ (by decide)⟩, hne_r ⟨2, by decide⟩ (by decide)⟩,
      hne_r ⟨3, by decide⟩ (by decide)⟩, hne_r ⟨4, by decide⟩ (by decide)⟩,
      hne_row ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)⟩,
      hne_row ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)⟩,
      hne_row ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)⟩,
      hne_row ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)⟩,
      hne_row ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)⟩,
      hne_row ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)⟩
  have hcompat : ∀ r1 r2 : Fin 5, r1 ≠ r2 → compatRowN (rowT r1) (rowT r2) = true := by
    intro r1 r2 h12
    have hne : ∀ c : Fin 5, (M2 r1 c).val ≠ (M2 r2 c).val := fun c h =>
      h12 (hM2_col_inj r1 r2 c (Fin.ext h))
    unfold compatRowN; dsimp only [rowT]
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨hne ⟨1, by decide⟩, hne ⟨2, by decide⟩⟩, hne ⟨3, by decide⟩⟩, hne ⟨4, by decide⟩⟩
  have hL_mem : L ∈ allReducedLS5N := by
    unfold allReducedLS5N
    dsimp only
    rw [List.mem_flatMap]; refine ⟨rowT ⟨1, by decide⟩, hrow_derang ⟨1, by decide⟩ (by decide), ?_⟩
    rw [List.mem_flatMap]; refine ⟨rowT ⟨2, by decide⟩, List.mem_filter.mpr ⟨hrow_derang ⟨2, by decide⟩ (by decide), hcompat ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)⟩, ?_⟩
    rw [List.mem_flatMap]; refine ⟨rowT ⟨3, by decide⟩, List.mem_filter.mpr ⟨hrow_derang ⟨3, by decide⟩ (by decide), by rw [hcompat ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide), hcompat ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)]; rfl⟩, ?_⟩
    rw [List.mem_map]; refine ⟨rowT ⟨4, by decide⟩, List.mem_filter.mpr ⟨hrow_derang ⟨4, by decide⟩ (by decide), by rw [hcompat ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide), hcompat ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide), hcompat ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)]; rfl⟩, rfl⟩
  have hfail := List.all_eq_true.mp all_reduced_ls5_fail_local L hL_mem
  have h00 := cellOkN_of_hasCellK3s heval ⟨0, by decide⟩ ⟨0, by decide⟩ (hM2_cell ⟨0, by decide⟩ ⟨0, by decide⟩)
  have h01 := cellOkN_of_hasCellK3s heval ⟨0, by decide⟩ ⟨1, by decide⟩ (hM2_cell ⟨0, by decide⟩ ⟨1, by decide⟩)
  have h20 := cellOkN_of_hasCellK3s heval ⟨2, by decide⟩ ⟨0, by decide⟩ (hM2_cell ⟨2, by decide⟩ ⟨0, by decide⟩)
  have h21 := cellOkN_of_hasCellK3s heval ⟨2, by decide⟩ ⟨1, by decide⟩ (hM2_cell ⟨2, by decide⟩ ⟨1, by decide⟩)
  simp [h00, h01, h20, h21] at hfail

private structure Grid32Ctx (P : NontrivialPBD5 32) where
  L : BIdx P
  hL7 : (blk P L).length = 7
  hL_uniq : ∀ i : BIdx P, (blk P i).length = 7 → i = L
  Z : Fin 5 → Fin 32
  hZ_spec : ∀ s : Fin 5, degK P (Z s) 5 = 5 ∧ degK P (Z s) 6 = 1 ∧ degK P (Z s) 7 = 1
  hZ_inj : ∀ s1 s2 : Fin 5, Z s1 = Z s2 → s1 = s2
  hZ_L : ∀ s : Fin 5, Z s ∈ blk P L
  R : Fin 5 → BIdx P
  hR_spec : ∀ r : Fin 5, (blk P (R r)).length = 6
  C : Fin 5 → BIdx P
  hC_spec : ∀ c : Fin 5, (blk P (C c)).length = 6
  T : Fin 5 → BIdx P
  hT_spec : ∀ s : Fin 5, (blk P (T s)).length = 6 ∧ Z s ∈ blk P (T s)
  hL_not_both : ∀ {u w : Fin 32} {B : BIdx P}, u ∈ blk P L → w ∈ blk P L →
    u ≠ w → (blk P B).length ≠ 7 → u ∈ blk P B → w ∉ blk P B
  hx_row_ex : ∀ x : Fin 32, x ∉ blk P L → ∃ r : Fin 5, x ∈ blk P (R r)
  hx_col_ex : ∀ x : Fin 32, x ∉ blk P L → ∃ c : Fin 5, x ∈ blk P (C c)
  phi : Fin 5 → Fin 5 → Fin 32
  phi_notL : ∀ r c : Fin 5, phi r c ∉ blk P L
  phi_R : ∀ r c : Fin 5, phi r c ∈ blk P (R r)
  phi_C : ∀ r c : Fin 5, phi r c ∈ blk P (C c)
  phi_eq_of_RC : ∀ {x : Fin 32} {r c : Fin 5}, x ∈ blk P (R r) → x ∈ blk P (C c) → x = phi r c
  phi_inj : ∀ {r1 c1 r2 c2 : Fin 5}, phi r1 c1 = phi r2 c2 → r1 = r2 ∧ c1 = c2
  M : Fin 5 → Fin 5 → Fin 5
  hM_mem : ∀ r c : Fin 5, phi r c ∈ blk P (T (M r c))
  hM_uniq : ∀ {r c s : Fin 5}, phi r c ∈ blk P (T s) → M r c = s
  hrow_inj : ∀ r c1 c2 : Fin 5, M r c1 = M r c2 → c1 = c2
  hcol_inj : ∀ r1 r2 c : Fin 5, M r1 c = M r2 c → r1 = r2

private theorem build_grid_32 (P : NontrivialPBD5 32)
    (h567 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7)
    (hB6 : Bcount P 6 = 15) (hB7 : Bcount P 7 = 1)
    (hpt3 : ∀ x : Fin 32,
      (degK P x 5 = 4 ∧ degK P x 6 = 3 ∧ degK P x 7 = 0) ∨
      (degK P x 5 = 0 ∧ degK P x 6 = 5 ∧ degK P x 7 = 1) ∨
      (degK P x 5 = 5 ∧ degK P x 6 = 1 ∧ degK P x 7 = 1))
    (hn051 : finCount (fun x : Fin 32 => degK P x 5 = 0 ∧ degK P x 6 = 5 ∧ degK P x 7 = 1) = 2)
    (hn511 : finCount (fun x : Fin 32 => degK P x 5 = 5 ∧ degK P x 6 = 1 ∧ degK P x 7 = 1) = 5) :
    Nonempty (Grid32Ctx P) := by
  rcases (finCount_pos_iff (fun i : BIdx P => (blk P i).length = 7)).mp (by change 0 < Bcount P 7; omega) with ⟨L, hL7⟩
  have hL_uniq : ∀ i : BIdx P, (blk P i).length = 7 → i = L := by
    intro i hi7
    exact Classical.byContradiction fun hne => by
      have hsub : finSum (fun j : BIdx P => if j = i ∨ j = L then 1 else 0) ≤ Bcount P 7 := by
        unfold Bcount finCount
        refine finSum_le _ _ (fun j => ?_)
        by_cases h : j = i ∨ j = L
        · rw [iteT h]; rcases h with rfl | rfl <;> simp [hi7, hL7]
        · rw [iteF h]; exact Nat.zero_le _
      have heq2 : finSum (fun j : BIdx P => if j = i ∨ j = L then 1 else 0) = 2 := by
        have hsp : finSum (fun j : BIdx P => if j = i ∨ j = L then 1 else 0) =
            finSum (fun j : BIdx P => if j = i then 1 else 0) +
            finSum (fun j : BIdx P => if j = L then 1 else 0) := by
          rw [← finSum_add]
          refine finSum_congr _ _ (fun j => ?_)
          by_cases h1 : j = i
          · have h2 : j ≠ L := fun h => hne (h1.symm.trans h)
            rw [iteT (Or.inl h1), iteT h1, iteF h2]
          · by_cases h2 : j = L
            · rw [iteT (Or.inr h2), iteF h1, iteT h2]
            · rw [iteF (fun h => h.elim h1 h2), iteF h1, iteF h2]
        rw [hsp, finSum_ite_eq, finSum_ite_eq]
      omega
  have hmemL_iff : ∀ x : Fin 32, x ∈ blk P L ↔ degK P x 7 = 1 := fun x => by
    constructor
    · intro hxL
      have hpos : 0 < degK P x 7 := (finCount_pos_iff _).mpr ⟨L, hL7, hxL⟩
      rcases hpt3 x with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> omega
    · intro hc1
      rcases (finCount_pos_iff _).mp (by omega : 0 < degK P x 7) with ⟨j, hj7, hxj⟩
      rw [hL_uniq j hj7] at hxj; exact hxj
  rcases enum_of_finCount _ hn051 with ⟨Y, hY_spec, hY_inj, _⟩
  let y0 := Y ⟨0, by decide⟩; let y1 := Y ⟨1, by decide⟩
  have hy0_ne_y1 : y0 ≠ y1 := fun h => Nat.zero_ne_one (congrArg Fin.val (hY_inj ⟨0, by decide⟩ ⟨1, by decide⟩ h))
  have hy0_L : y0 ∈ blk P L := (hmemL_iff y0).mpr (hY_spec ⟨0, by decide⟩).2.2
  have hy1_L : y1 ∈ blk P L := (hmemL_iff y1).mpr (hY_spec ⟨1, by decide⟩).2.2
  rcases enum_of_finCount _ hn511 with ⟨Z, hZ_spec, hZ_inj, _⟩
  have hZ_L : ∀ s : Fin 5, Z s ∈ blk P L := fun s => (hmemL_iff (Z s)).mpr (hZ_spec s).2.2
  rcases enum_of_finCount _ (hY_spec ⟨0, by decide⟩).2.1 with ⟨R, hR_spec, hR_inj, hR_surj⟩
  rcases enum_of_finCount _ (hY_spec ⟨1, by decide⟩).2.1 with ⟨C, hC_spec, hC_inj, hC_surj⟩
  have hT_ex : ∀ s : Fin 5, ∃ i : BIdx P, (blk P i).length = 6 ∧ Z s ∈ blk P i := fun s =>
    (finCount_pos_iff _).mp (by change 0 < degK P (Z s) 6; have := (hZ_spec s).2.1; omega)
  let T : Fin 5 → BIdx P := fun s => Classical.choose (hT_ex s)
  have hT_spec : ∀ s : Fin 5, (blk P (T s)).length = 6 ∧ Z s ∈ blk P (T s) :=
    fun s => Classical.choose_spec (hT_ex s)
  have hL_not_both : ∀ {u w : Fin 32} {B : BIdx P}, u ∈ blk P L → w ∈ blk P L →
      u ≠ w → (blk P B).length ≠ 7 → u ∈ blk P B → w ∉ blk P B := by
    intro u w B huL hwL huw hB7' huB hwB
    have hBL : B ≠ L := fun h => hB7' (h ▸ hL7)
    exact huw (inter_le_one P hBL huB hwB huL hwL)
  have hR_ne_C : ∀ r c : Fin 5, R r ≠ C c := fun r c h =>
    hL_not_both hy0_L hy1_L hy0_ne_y1 (by have := (hR_spec r).1; omega) (hR_spec r).2 (h ▸ (hC_spec c).2)
  have hR_ne_T : ∀ r s : Fin 5, R r ≠ T s := fun r s h => by
    have hne : y0 ≠ Z s := fun heq => by
      have h1 : degK P y0 5 = 0 := (hY_spec ⟨0, by decide⟩).1; have h2 := (hZ_spec s).1; rw [heq] at h1; omega
    exact hL_not_both hy0_L (hZ_L s) hne (by have := (hR_spec r).1; omega) (hR_spec r).2 (h ▸ (hT_spec s).2)
  have hC_ne_T : ∀ c s : Fin 5, C c ≠ T s := fun c s h => by
    have hne : y1 ≠ Z s := fun heq => by
      have h1 : degK P y1 5 = 0 := (hY_spec ⟨1, by decide⟩).1; have h2 := (hZ_spec s).1; rw [heq] at h1; omega
    exact hL_not_both hy1_L (hZ_L s) hne (by have := (hC_spec c).1; omega) (hC_spec c).2 (h ▸ (hT_spec s).2)
  have hT_inj : ∀ s1 s2 : Fin 5, T s1 = T s2 → s1 = s2 := fun s1 s2 h =>
    Classical.byContradiction fun hne =>
      hL_not_both (hZ_L s1) (hZ_L s2) (fun heq => hne (hZ_inj s1 s2 heq))
        (by have := (hT_spec s1).1; omega) (hT_spec s1).2 (h ▸ (hT_spec s2).2)
  have h6_class : ∀ i : BIdx P, (blk P i).length = 6 →
      (∃ r : Fin 5, i = R r) ∨ (∃ c : Fin 5, i = C c) ∨ (∃ s : Fin 5, i = T s) := by
    have hsum15 : finCount (fun i : BIdx P => (blk P i).length = 6 ∧
        ((∃ r : Fin 5, i = R r) ∨ (∃ c : Fin 5, i = C c) ∨ (∃ s : Fin 5, i = T s))) = 15 := by
      have hsp : finCount (fun i : BIdx P => (blk P i).length = 6 ∧
          ((∃ r : Fin 5, i = R r) ∨ (∃ c : Fin 5, i = C c) ∨ (∃ s : Fin 5, i = T s))) =
          finSum (fun _ : Fin 5 => 1) + finSum (fun _ : Fin 5 => 1) + finSum (fun _ : Fin 5 => 1) := by
        have h1 : finSum (fun _ : Fin 5 => 1) = finCount (fun i : BIdx P => ∃ r : Fin 5, i = R r) := by
          have ha : finSum (fun _ : Fin 5 => 1) =
              finSum (fun r : Fin 5 => finSum (fun i : BIdx P => if i = R r then 1 else 0)) :=
            finSum_congr _ _ (fun r => (finSum_ite_eq (R r) 1).symm)
          rw [ha, finSum_comm]; unfold finCount
          refine finSum_congr _ _ (fun i => ?_)
          by_cases h : ∃ r : Fin 5, i = R r
          · rw [iteT h]; rcases h with ⟨r0, hr0⟩
            exact finCount_eq_one_of_exists_unique (fun r : Fin 5 => i = R r)
              ⟨r0, hr0, fun r hr => hR_inj r r0 (hr.symm.trans hr0)⟩
          · rw [iteF h]; exact (finSum_eq_zero_iff _).mpr (fun r => by
              by_cases hr : i = R r
              · exact absurd ⟨r, hr⟩ h
              · rw [iteF hr])
        have h2 : finSum (fun _ : Fin 5 => 1) = finCount (fun i : BIdx P => ∃ c : Fin 5, i = C c) := by
          have ha : finSum (fun _ : Fin 5 => 1) =
              finSum (fun c : Fin 5 => finSum (fun i : BIdx P => if i = C c then 1 else 0)) :=
            finSum_congr _ _ (fun c => (finSum_ite_eq (C c) 1).symm)
          rw [ha, finSum_comm]; unfold finCount
          refine finSum_congr _ _ (fun i => ?_)
          by_cases h : ∃ c : Fin 5, i = C c
          · rw [iteT h]; rcases h with ⟨c0, hc0⟩
            exact finCount_eq_one_of_exists_unique (fun c : Fin 5 => i = C c)
              ⟨c0, hc0, fun c hc => hC_inj c c0 (hc.symm.trans hc0)⟩
          · rw [iteF h]; exact (finSum_eq_zero_iff _).mpr (fun c => by
              by_cases hc : i = C c
              · exact absurd ⟨c, hc⟩ h
              · rw [iteF hc])
        have h3 : finSum (fun _ : Fin 5 => 1) = finCount (fun i : BIdx P => ∃ s : Fin 5, i = T s) := by
          have ha : finSum (fun _ : Fin 5 => 1) =
              finSum (fun s : Fin 5 => finSum (fun i : BIdx P => if i = T s then 1 else 0)) :=
            finSum_congr _ _ (fun s => (finSum_ite_eq (T s) 1).symm)
          rw [ha, finSum_comm]; unfold finCount
          refine finSum_congr _ _ (fun i => ?_)
          by_cases h : ∃ s : Fin 5, i = T s
          · rw [iteT h]; rcases h with ⟨s0, hs0⟩
            exact finCount_eq_one_of_exists_unique (fun s : Fin 5 => i = T s)
              ⟨s0, hs0, fun s hs => hT_inj s s0 (hs.symm.trans hs0)⟩
          · rw [iteF h]; exact (finSum_eq_zero_iff _).mpr (fun s => by
              by_cases hs : i = T s
              · exact absurd ⟨s, hs⟩ h
              · rw [iteF hs])
        have h123 : finSum (fun _ : Fin 5 => 1) + finSum (fun _ : Fin 5 => 1) + finSum (fun _ : Fin 5 => 1) =
            finCount (fun i : BIdx P => ∃ r : Fin 5, i = R r) +
            finCount (fun i : BIdx P => ∃ c : Fin 5, i = C c) +
            finCount (fun i : BIdx P => ∃ s : Fin 5, i = T s) := by
          rw [← h1, ← h2, ← h3]
        rw [h123]; unfold finCount; rw [← finSum_add, ← finSum_add]
        refine finSum_congr _ _ (fun i => ?_)
        by_cases hr : ∃ r : Fin 5, i = R r
        · rcases hr with ⟨r, rfl⟩
          have hnc : ¬ ∃ c : Fin 5, R r = C c := fun ⟨c, h⟩ => hR_ne_C r c h
          have hnt : ¬ ∃ s : Fin 5, R r = T s := fun ⟨s, h⟩ => hR_ne_T r s h
          rw [iteT ⟨(hR_spec r).1, Or.inl ⟨r, rfl⟩⟩, iteT ⟨r, rfl⟩, iteF hnc, iteF hnt]
        · by_cases hc : ∃ c : Fin 5, i = C c
          · rcases hc with ⟨c, rfl⟩
            have hnt : ¬ ∃ s : Fin 5, C c = T s := fun ⟨s, h⟩ => hC_ne_T c s h
            rw [iteT ⟨(hC_spec c).1, Or.inr (Or.inl ⟨c, rfl⟩)⟩, iteF hr, iteT ⟨c, rfl⟩, iteF hnt]
          · by_cases ht : ∃ s : Fin 5, i = T s
            · rcases ht with ⟨s, rfl⟩
              rw [iteT ⟨(hT_spec s).1, Or.inr (Or.inr ⟨s, rfl⟩)⟩, iteF hr, iteF hc, iteT ⟨s, rfl⟩]
            · have hnone : ¬ ((blk P i).length = 6 ∧ ((∃ r, i = R r) ∨ (∃ c, i = C c) ∨ (∃ s, i = T s))) :=
                fun h => h.2.elim hr (fun h' => h'.elim hc ht)
              rw [iteF hnone, iteF hr, iteF hc, iteF ht]
      rw [hsp, finSum_const]
    have heq := finSum_eq_of_le _ _
      (fun i : BIdx P => by
        by_cases h1 : (blk P i).length = 6 ∧ ((∃ r, i = R r) ∨ (∃ c, i = C c) ∨ (∃ s, i = T s))
        · rw [iteT h1, iteT h1.1]; exact Nat.le_refl 1
        · rw [iteF h1]; exact Nat.zero_le _)
      (hsum15.trans hB6.symm)
    intro i hi6
    have hi := heq i; rw [iteT hi6] at hi
    exact Classical.byContradiction fun hnot => by
      have hnb : ¬ ((blk P i).length = 6 ∧ ((∃ r, i = R r) ∨ (∃ c, i = C c) ∨ (∃ s, i = T s))) :=
        fun h => hnot h.2
      rw [iteF hnb] at hi; cases hi
  have hx_row_ex : ∀ x : Fin 32, x ∉ blk P L → ∃ r : Fin 5, x ∈ blk P (R r) := by
    intro x hxL
    have hne : x ≠ y0 := fun h => hxL (h ▸ hy0_L)
    rcases unique_blk P hne with ⟨B, ⟨hxB, hy0B⟩, _⟩
    have hB6' : (blk P B).length = 6 := by
      rcases h567 B with h5 | h6 | h7
      · exfalso
        have hpos : 0 < degK P y0 5 := (finCount_pos_iff _).mpr ⟨B, h5, hy0B⟩
        have : degK P y0 5 = 0 := (hY_spec ⟨0, by decide⟩).1; omega
      · exact h6
      · exfalso; rw [hL_uniq B h7] at hxB; exact hxL hxB
    rcases hR_surj B ⟨hB6', hy0B⟩ with ⟨r, hr⟩
    exact ⟨r, hr ▸ hxB⟩
  have hx_col_ex : ∀ x : Fin 32, x ∉ blk P L → ∃ c : Fin 5, x ∈ blk P (C c) := by
    intro x hxL
    have hne : x ≠ y1 := fun h => hxL (h ▸ hy1_L)
    rcases unique_blk P hne with ⟨B, ⟨hxB, hy1B⟩, _⟩
    have hB6' : (blk P B).length = 6 := by
      rcases h567 B with h5 | h6 | h7
      · exfalso
        have hpos : 0 < degK P y1 5 := (finCount_pos_iff _).mpr ⟨B, h5, hy1B⟩
        have : degK P y1 5 = 0 := (hY_spec ⟨1, by decide⟩).1; omega
      · exact h6
      · exfalso; rw [hL_uniq B h7] at hxB; exact hxL hxB
    rcases hC_surj B ⟨hB6', hy1B⟩ with ⟨c, hc⟩
    exact ⟨c, hc ▸ hxB⟩
  have hphi_ex : ∀ r c : Fin 5, ∃ x : Fin 32, x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c) := by
    have h25 : finCount (fun x : Fin 32 => x ∉ blk P L) = 25 := by
      have := finCount_not (fun x : Fin 32 => x ∈ blk P L)
      rw [finCount_mem_of_nodup (blk P L) (blk_nodup P L), hL7] at this; omega
    have hsum25 : finSum (fun r : Fin 5 =>
        finSum (fun c : Fin 5 =>
          finCount (fun x : Fin 32 => x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c)))) = 25 := by
      have hcomm1 : finSum (fun r : Fin 5 =>
          finSum (fun c : Fin 5 =>
            finCount (fun x : Fin 32 => x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c)))) =
          finSum (fun x : Fin 32 =>
            finSum (fun r : Fin 5 =>
              finSum (fun c : Fin 5 =>
                if x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c) then 1 else 0))) := by
        unfold finCount
        have h1 : finSum (fun r : Fin 5 =>
            finSum (fun c : Fin 5 =>
              finSum (fun x : Fin 32 =>
                if x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c) then 1 else 0))) =
            finSum (fun r : Fin 5 =>
              finSum (fun x : Fin 32 =>
                finSum (fun c : Fin 5 =>
                  if x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c) then 1 else 0))) :=
          finSum_congr _ _ (fun _ => finSum_comm _)
        rw [h1, finSum_comm]
      rw [hcomm1, ← h25]; unfold finCount
      refine finSum_congr _ _ (fun x => ?_)
      by_cases hxL : x ∉ blk P L
      · rw [iteT hxL]
        rcases hx_row_ex x hxL with ⟨r0, hr0⟩
        rcases hx_col_ex x hxL with ⟨c0, hc0⟩
        have hr_uniq : ∀ r : Fin 5, x ∈ blk P (R r) → r = r0 := fun r hr =>
          Classical.byContradiction fun hne =>
            have hxy : x = y0 := inter_le_one P (fun heq => hne (hR_inj _ _ heq)) hr (hR_spec r).2 hr0 (hR_spec r0).2
            hxL (hxy ▸ hy0_L)
        have hc_uniq : ∀ c : Fin 5, x ∈ blk P (C c) → c = c0 := fun c hc =>
          Classical.byContradiction fun hne =>
            have hxy : x = y1 := inter_le_one P (fun heq => hne (hC_inj _ _ heq)) hc (hC_spec c).2 hc0 (hC_spec c0).2
            hxL (hxy ▸ hy1_L)
        have hinner : ∀ r : Fin 5,
            finSum (fun c : Fin 5 => if x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c) then 1 else 0) =
            if r = r0 then 1 else 0 := fun r => by
          by_cases hrr0 : r = r0
          · subst hrr0; rw [iteT rfl]
            exact finCount_eq_one_of_exists_unique _ ⟨c0, ⟨hxL, hr0, hc0⟩, fun c ⟨_, _, hc⟩ => hc_uniq c hc⟩
          · rw [iteF hrr0]
            exact (finSum_eq_zero_iff _).mpr (fun c => by
              by_cases h : x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c)
              · exact absurd (hr_uniq r h.2.1) hrr0
              · rw [iteF h])
        rw [finSum_congr _ _ hinner, finSum_ite_eq]
      · rw [iteF hxL]
        exact (finSum_eq_zero_iff _).mpr (fun _ => (finSum_eq_zero_iff _).mpr (fun _ => by simp [hxL]))
    have hle_in : ∀ r c : Fin 5,
        finCount (fun x : Fin 32 => x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c)) ≤ 1 := fun r c =>
      Nat.le_trans (finCount_le _ _ (fun _ h => h.2)) (inter_card_le_one P (hR_ne_C r c))
    have hle_out : ∀ r : Fin 5,
        finSum (fun c : Fin 5 => finCount (fun x : Fin 32 => x ∉ blk P L ∧ x ∈ blk P (R r) ∧ x ∈ blk P (C c))) ≤ 5 :=
      fun r => Nat.le_trans (finSum_le _ (fun _ => 1) (hle_in r)) (by rw [finSum_const]; exact Nat.le_refl 5)
    have heq_out := finSum_eq_of_le _ (fun _ : Fin 5 => 5) hle_out (by rw [hsum25, finSum_const])
    intro r c
    have heq_in := finSum_eq_of_le _ (fun _ : Fin 5 => 1) (hle_in r) (by rw [heq_out r, finSum_const]) c
    exact (finCount_pos_iff _).mp (by rw [heq_in]; omega)
  let phi : Fin 5 → Fin 5 → Fin 32 := fun r c => Classical.choose (hphi_ex r c)
  have phi_notL : ∀ r c : Fin 5, phi r c ∉ blk P L := fun r c => (Classical.choose_spec (hphi_ex r c)).1
  have phi_R : ∀ r c : Fin 5, phi r c ∈ blk P (R r) := fun r c => (Classical.choose_spec (hphi_ex r c)).2.1
  have phi_C : ∀ r c : Fin 5, phi r c ∈ blk P (C c) := fun r c => (Classical.choose_spec (hphi_ex r c)).2.2
  have phi_eq_of_RC : ∀ {x : Fin 32} {r c : Fin 5}, x ∈ blk P (R r) → x ∈ blk P (C c) → x = phi r c :=
    fun hxR hxC => inter_le_one P (hR_ne_C _ _) hxR (phi_R _ _) hxC (phi_C _ _)
  have phi_inj : ∀ {r1 c1 r2 c2 : Fin 5}, phi r1 c1 = phi r2 c2 → r1 = r2 ∧ c1 = c2 := by
    intro r1 c1 r2 c2 h
    have hr : r1 = r2 := Classical.byContradiction fun hne =>
      phi_notL r1 c1 (inter_le_one P (fun heq => hne (hR_inj _ _ heq))
        (phi_R r1 c1) (hR_spec r1).2 (h ▸ phi_R r2 c2) (hR_spec r2).2 ▸ hy0_L)
    have hc : c1 = c2 := Classical.byContradiction fun hne =>
      phi_notL r1 c1 (inter_le_one P (fun heq => hne (hC_inj _ _ heq))
        (phi_C r1 c1) (hC_spec c1).2 (h ▸ phi_C r2 c2) (hC_spec c2).2 ▸ hy1_L)
    exact ⟨hr, hc⟩
  have hphi_b3 : ∀ r c : Fin 5, degK P (phi r c) 6 = 3 := by
    intro r c
    rcases hpt3 (phi r c) with ⟨_, hb, _⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · exact hb
    · exfalso; exact phi_notL r c ((hmemL_iff (phi r c)).mpr hc)
    · exfalso; exact phi_notL r c ((hmemL_iff (phi r c)).mpr hc)
  have hsym_ex : ∀ r c : Fin 5, ∃ s : Fin 5, phi r c ∈ blk P (T s) := by
    intro r c
    let x := phi r c
    have hbx3 : degK P x 6 = 3 := hphi_b3 r c
    have hthird : 0 < finCount (fun i : BIdx P => (blk P i).length = 6 ∧ x ∈ blk P i ∧ i ≠ R r ∧ i ≠ C c) := by
      have hsp : finCount (fun i : BIdx P => (blk P i).length = 6 ∧ x ∈ blk P i ∧ i ≠ R r ∧ i ≠ C c) +
          finSum (fun i : BIdx P => if i = R r then 1 else 0) +
          finSum (fun i : BIdx P => if i = C c then 1 else 0) = degK P x 6 := by
        unfold degK finCount; rw [← finSum_add, ← finSum_add]
        refine finSum_congr _ _ (fun i => ?_)
        by_cases h1 : i = R r
        · have h2 : i ≠ C c := fun h => hR_ne_C r c (h1.symm.trans h)
          subst h1; simp [(hR_spec r).1, phi_R r c, h2, x]
        · by_cases h2 : i = C c
          · subst h2; simp [(hC_spec c).1, phi_C r c, h1, x]
          · by_cases h6 : (blk P i).length = 6 <;> by_cases hxi : x ∈ blk P i <;> simp [h1, h2, h6, hxi]
      rw [finSum_ite_eq, finSum_ite_eq] at hsp; omega
    rcases (finCount_pos_iff _).mp hthird with ⟨i, hi6, hxi, hiR, hiC⟩
    rcases h6_class i hi6 with ⟨r', rfl⟩ | ⟨c', rfl⟩ | ⟨s, rfl⟩
    · exfalso
      have hxe : phi r c = y0 := inter_le_one P hiR hxi (hR_spec r').2 (phi_R r c) (hR_spec r).2
      exact phi_notL r c (hxe ▸ hy0_L)
    · exfalso
      have hxe : phi r c = y1 := inter_le_one P hiC hxi (hC_spec c').2 (phi_C r c) (hC_spec c).2
      exact phi_notL r c (hxe ▸ hy1_L)
    · exact ⟨s, hxi⟩
  let M : Fin 5 → Fin 5 → Fin 5 := fun r c => Classical.choose (hsym_ex r c)
  have hM_mem : ∀ r c : Fin 5, phi r c ∈ blk P (T (M r c)) := fun r c => Classical.choose_spec (hsym_ex r c)
  have hM_uniq : ∀ {r c s : Fin 5}, phi r c ∈ blk P (T s) → M r c = s := fun {r c s} hmem =>
    Classical.byContradiction fun hne => by
      have hsub :
          finSum (fun j : BIdx P => if j = R r then 1 else 0) +
          finSum (fun j : BIdx P => if j = C c then 1 else 0) +
          finSum (fun j : BIdx P => if j = T (M r c) then 1 else 0) +
          finSum (fun j : BIdx P => if j = T s then 1 else 0) ≤ degK P (phi r c) 6 := by
        unfold degK finCount
        rw [← finSum_add, ← finSum_add, ← finSum_add]
        refine finSum_le _ _ (fun j => ?_)
        have h34 : T (M r c) ≠ T s := fun h => hne (hT_inj _ _ h)
        by_cases hj1 : j = R r
        · subst hj1; simp [hR_ne_C r c, hR_ne_T r (M r c), hR_ne_T r s, (hR_spec r).1, phi_R r c]
        · by_cases hj2 : j = C c
          · subst hj2; simp [hj1, hC_ne_T c (M r c), hC_ne_T c s, (hC_spec c).1, phi_C r c]
          · by_cases hj3 : j = T (M r c)
            · subst hj3; simp [hj1, hj2, h34, (hT_spec (M r c)).1, hM_mem r c]
            · by_cases hj4 : j = T s
              · subst hj4; simp [hj1, hj2, hj3, (hT_spec s).1, hmem]
              · simp [hj1, hj2, hj3, hj4]
      rw [finSum_ite_eq, finSum_ite_eq, finSum_ite_eq, finSum_ite_eq] at hsub
      have h3 := hphi_b3 r c
      omega
  have hrow_inj : ∀ r c1 c2 : Fin 5, M r c1 = M r c2 → c1 = c2 := fun r c1 c2 h =>
    (phi_inj (inter_le_one P (hR_ne_T r (M r c1)) (phi_R r c1) (phi_R r c2) (hM_mem r c1) (h ▸ hM_mem r c2))).2
  have hcol_inj : ∀ r1 r2 c : Fin 5, M r1 c = M r2 c → r1 = r2 := fun r1 r2 c h =>
    (phi_inj (inter_le_one P (hC_ne_T c (M r1 c)) (phi_C r1 c) (phi_C r2 c) (hM_mem r1 c) (h ▸ hM_mem r2 c))).1
  exact ⟨{
    L := L, hL7 := hL7, hL_uniq := hL_uniq, Z := Z, hZ_spec := hZ_spec, hZ_inj := hZ_inj, hZ_L := hZ_L,
    R := R, hR_spec := fun r => (hR_spec r).1, C := C, hC_spec := fun c => (hC_spec c).1,
    T := T, hT_spec := hT_spec, hL_not_both := hL_not_both,
    hx_row_ex := hx_row_ex, hx_col_ex := hx_col_ex,
    phi := phi, phi_notL := phi_notL, phi_R := phi_R, phi_C := phi_C,
    phi_eq_of_RC := phi_eq_of_RC, phi_inj := phi_inj,
    M := M, hM_mem := hM_mem, hM_uniq := hM_uniq, hrow_inj := hrow_inj, hcol_inj := hcol_inj
  }⟩

private theorem grid32_hasCellK3s {P : NontrivialPBD5 32} (G : Grid32Ctx P)
    (h567 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7)
    (r0 c0 : Fin 5) : HasCellK3s G.M r0 c0 := by
  let x0 := G.phi r0 c0
  let s0 := G.M r0 c0
  have hQm_ex : ∀ m : Fin 5, m ≠ s0 → ∃ B : BIdx P, (blk P B).length = 5 ∧ x0 ∈ blk P B ∧ G.Z m ∈ blk P B := by
    intro m hm
    have hne : x0 ≠ G.Z m := fun h => G.phi_notL r0 c0 (by change x0 ∈ blk P G.L; rw [h]; exact G.hZ_L m)
    rcases unique_blk P hne with ⟨B, ⟨hxB, hzB⟩, _⟩
    have hB5' : (blk P B).length = 5 := by
      rcases h567 B with h5 | h6 | h7
      · exact h5
      · exfalso
        have hBT : B = G.T m := Classical.byContradiction fun hneBT => by
          have hge2 : 2 ≤ degK P (G.Z m) 6 := by
            have hsub : finSum (fun j : BIdx P => if j = B ∨ j = G.T m then 1 else 0) ≤ degK P (G.Z m) 6 := by
              unfold degK finCount
              refine finSum_le _ _ (fun j => ?_)
              by_cases h : j = B ∨ j = G.T m
              · rw [iteT h]; rcases h with rfl | rfl
                · rw [iteT ⟨h6, hzB⟩]; exact Nat.le_refl 1
                · rw [iteT ⟨(G.hT_spec m).1, (G.hT_spec m).2⟩]; exact Nat.le_refl 1
              · rw [iteF h]; exact Nat.zero_le _
            have heq2 : finSum (fun j : BIdx P => if j = B ∨ j = G.T m then 1 else 0) = 2 := by
              have hsp : finSum (fun j : BIdx P => if j = B ∨ j = G.T m then 1 else 0) =
                  finSum (fun j : BIdx P => if j = B then 1 else 0) +
                  finSum (fun j : BIdx P => if j = G.T m then 1 else 0) := by
                rw [← finSum_add]; refine finSum_congr _ _ (fun j => ?_)
                by_cases h1 : j = B
                · have h2 : j ≠ G.T m := fun h => hneBT (h1.symm.trans h)
                  rw [iteT (Or.inl h1), iteT h1, iteF h2]
                · by_cases h2 : j = G.T m
                  · rw [iteT (Or.inr h2), iteF h1, iteT h2]
                  · rw [iteF (fun h => h.elim h1 h2), iteF h1, iteF h2]
              rw [hsp, finSum_ite_eq, finSum_ite_eq]
            omega
          have := (G.hZ_spec m).2.1; omega
        exact hm (G.hM_uniq (hBT ▸ hxB)).symm
      · exfalso; rw [G.hL_uniq B h7] at hxB; exact G.phi_notL r0 c0 hxB
    exact ⟨B, hB5', hxB, hzB⟩
  let Qblk : Fin 5 → BIdx P := fun m =>
    if h : m ≠ s0 then Classical.choose (hQm_ex m h) else G.L
  have hQb_spec : ∀ {m : Fin 5}, m ≠ s0 →
      (blk P (Qblk m)).length = 5 ∧ x0 ∈ blk P (Qblk m) ∧ G.Z m ∈ blk P (Qblk m) := by
    intro m hm
    have heq : Qblk m = Classical.choose (hQm_ex m hm) := diteT hm
    rw [heq]; exact Classical.choose_spec (hQm_ex m hm)
  have hQb_other_rc : ∀ {m : Fin 5} (hm : m ≠ s0) {w : Fin 32},
      w ∈ blk P (Qblk m) → w ≠ x0 → w ≠ G.Z m →
      ∃ r c : Fin 5, w = G.phi r c ∧ r ≠ r0 ∧ c ≠ c0 ∧ G.M r c ≠ s0 ∧ G.M r c ≠ m := by
    intro m hm w hwQ hwx hwz
    have hB5' := (hQb_spec hm).1
    have hwNotL : w ∉ blk P G.L := fun hwL =>
      G.hL_not_both (G.hZ_L m) hwL (fun h => hwz h.symm) (by omega) (hQb_spec hm).2.2 hwQ
    rcases G.hx_row_ex w hwNotL with ⟨r, hr⟩
    rcases G.hx_col_ex w hwNotL with ⟨c, hc⟩
    have hweq : w = G.phi r c := G.phi_eq_of_RC hr hc
    have hrne : r ≠ r0 := fun h => by
      subst h
      have hQR : Qblk m ≠ G.R r := fun heq => by have := G.hR_spec r; rw [← heq] at this; omega
      exact hwx (inter_le_one P hQR hwQ (hQb_spec hm).2.1 hr (G.phi_R r c0))
    have hcne : c ≠ c0 := fun h => by
      subst h
      have hQC : Qblk m ≠ G.C c := fun heq => by have := G.hC_spec c; rw [← heq] at this; omega
      exact hwx (inter_le_one P hQC hwQ (hQb_spec hm).2.1 hc (G.phi_C r0 c))
    have hs0ne : G.M r c ≠ s0 := fun h => by
      have hQT : Qblk m ≠ G.T s0 := fun heq => by have := (G.hT_spec s0).1; rw [← heq] at this; omega
      exact hwx (inter_le_one P hQT hwQ (hQb_spec hm).2.1 (hweq ▸ (h ▸ G.hM_mem r c)) (G.hM_mem r0 c0))
    have hmne : G.M r c ≠ m := fun h => by
      have hQT : Qblk m ≠ G.T m := fun heq => by have := (G.hT_spec m).1; rw [← heq] at this; omega
      exact hwz (inter_le_one P hQT hwQ (hQb_spec hm).2.2 (hweq ▸ (h ▸ G.hM_mem r c)) (G.hT_spec m).2)
    exact ⟨r, c, hweq, hrne, hcne, hs0ne, hmne⟩
  have hcell_for : ∀ (m s : Fin 5), m ≠ s0 → s ≠ s0 → s ≠ m →
      ∃ p : Fin 5 × Fin 5, G.phi p.1 p.2 ∈ blk P (Qblk m) ∧ p.1 ≠ r0 ∧ p.2 ≠ c0 ∧ G.M p.1 p.2 = s := by
    intro m s hm hs hsm
    have hB5' := (hQb_spec hm).1
    have hcnt3 : finCount (fun w : Fin 32 => w ∈ blk P (Qblk m) ∧ w ≠ x0 ∧ w ≠ G.Z m) = 3 := by
      have hsp : finCount (fun w : Fin 32 => w ∈ blk P (Qblk m) ∧ w ≠ x0 ∧ w ≠ G.Z m) +
          finSum (fun w : Fin 32 => if w = x0 then 1 else 0) +
          finSum (fun w : Fin 32 => if w = G.Z m then 1 else 0) =
          finCount (fun w : Fin 32 => w ∈ blk P (Qblk m)) := by
        unfold finCount; rw [← finSum_add, ← finSum_add]
        refine finSum_congr _ _ (fun w => ?_)
        have hx0z : x0 ≠ G.Z m := fun h => G.phi_notL r0 c0 (by change x0 ∈ blk P G.L; rw [h]; exact G.hZ_L m)
        by_cases h1 : w = x0
        · subst h1; simp [(hQb_spec hm).2.1, hx0z]
        · by_cases h2 : w = G.Z m
          · subst h2; simp [(hQb_spec hm).2.2, h1]
          · by_cases hwQ : w ∈ blk P (Qblk m) <;> simp [h1, h2, hwQ]
      rw [finSum_ite_eq, finSum_ite_eq, finCount_mem_of_nodup (blk P (Qblk m)) (blk_nodup P (Qblk m)), hB5'] at hsp
      omega
    have hsum_t : finSum (fun t : Fin 5 =>
        finCount (fun w : Fin 32 => w ∈ blk P (Qblk m) ∧ w ≠ x0 ∧ w ≠ G.Z m ∧ w ∈ blk P (G.T t))) = 3 := by
      unfold finCount; rw [finSum_comm, ← hcnt3]; unfold finCount
      refine finSum_congr _ _ (fun w => ?_)
      by_cases hw : w ∈ blk P (Qblk m) ∧ w ≠ x0 ∧ w ≠ G.Z m
      · rw [iteT hw]
        rcases hQb_other_rc hm hw.1 hw.2.1 hw.2.2 with ⟨r, c, rfl, _, _, _, _⟩
        exact finCount_eq_one_of_exists_unique _ ⟨G.M r c, ⟨hw.1, hw.2.1, hw.2.2, G.hM_mem r c⟩,
          fun t ⟨_, _, _, ht⟩ => (G.hM_uniq ht).symm⟩
      · rw [iteF hw]
        exact (finSum_eq_zero_iff _).mpr (fun t => by
          by_cases h : w ∈ blk P (Qblk m) ∧ w ≠ x0 ∧ w ≠ G.Z m ∧ w ∈ blk P (G.T t)
          · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hw
          · rw [iteF h])
    have hle_t : ∀ t : Fin 5,
        finCount (fun w : Fin 32 => w ∈ blk P (Qblk m) ∧ w ≠ x0 ∧ w ≠ G.Z m ∧ w ∈ blk P (G.T t)) ≤
        if t ≠ s0 ∧ t ≠ m then 1 else 0 := by
      intro t
      by_cases ht : t ≠ s0 ∧ t ≠ m
      · rw [iteT ht]
        have hQT : Qblk m ≠ G.T t := fun h => by have := (G.hT_spec t).1; rw [← h] at this; omega
        exact Nat.le_trans (finCount_le _ _ (fun _ h => ⟨h.1, h.2.2.2⟩)) (inter_card_le_one P hQT)
      · rw [iteF ht]
        have h0 : finCount (fun w : Fin 32 => w ∈ blk P (Qblk m) ∧ w ≠ x0 ∧ w ≠ G.Z m ∧ w ∈ blk P (G.T t)) = 0 :=
          (finCount_eq_zero_iff _).mpr (fun w ⟨hwQ, hwx, hwz, hwT⟩ => by
            rcases hQb_other_rc hm hwQ hwx hwz with ⟨r, c, rfl, _, _, hs0ne, hmne⟩
            have hteq := G.hM_uniq hwT
            exact ht ⟨hteq ▸ hs0ne, hteq ▸ hmne⟩)
        omega
    have hsum_3 : finSum (fun t : Fin 5 => if t ≠ s0 ∧ t ≠ m then 1 else 0) = 3 := by
      have hsp : finSum (fun t : Fin 5 => if t ≠ s0 ∧ t ≠ m then 1 else 0) +
          finSum (fun t : Fin 5 => if t = s0 then 1 else 0) +
          finSum (fun t : Fin 5 => if t = m then 1 else 0) = finSum (fun _ : Fin 5 => 1) := by
        rw [← finSum_add, ← finSum_add]
        refine finSum_congr _ _ (fun t => ?_)
        by_cases h1 : t = s0
        · subst h1; simp [hm.symm]
        · by_cases h2 : t = m
          · subst h2; simp [hm]
          · simp [h1, h2]
      rw [finSum_ite_eq, finSum_ite_eq, finSum_const] at hsp; omega
    have heq_t := finSum_eq_of_le _ _ hle_t (hsum_t.trans hsum_3.symm) s
    rw [iteT ⟨hs, hsm⟩] at heq_t
    have hpos_t : 0 < finCount (fun w : Fin 32 => w ∈ blk P (Qblk m) ∧ w ≠ x0 ∧ w ≠ G.Z m ∧ w ∈ blk P (G.T s)) := by
      rw [heq_t]; exact Nat.zero_lt_one
    rcases (finCount_pos_iff _).mp hpos_t with ⟨w, hwQ, hwx, hwz, hwT⟩
    rcases hQb_other_rc hm hwQ hwx hwz with ⟨r, c, rfl, hrne, hcne, _, _⟩
    exact ⟨(r, c), hwQ, hrne, hcne, G.hM_uniq hwT⟩
  let Q : Fin 5 → Fin 5 → Fin 5 × Fin 5 := fun m s =>
    if h : m ≠ s0 ∧ s ≠ s0 ∧ s ≠ m then Classical.choose (hcell_for m s h.1 h.2.1 h.2.2)
    else (⟨0, by decide⟩, ⟨0, by decide⟩)
  have hQ_spec : ∀ {m s : Fin 5}, m ≠ s0 → s ≠ s0 → s ≠ m →
      G.phi (Q m s).1 (Q m s).2 ∈ blk P (Qblk m) ∧ (Q m s).1 ≠ r0 ∧ (Q m s).2 ≠ c0 ∧ G.M (Q m s).1 (Q m s).2 = s := by
    intro m s hm hs hsm
    have hc : m ≠ s0 ∧ s ≠ s0 ∧ s ≠ m := ⟨hm, hs, hsm⟩
    have heq : Q m s = Classical.choose (hcell_for m s hm hs hsm) := diteT hc
    rw [heq]; exact Classical.choose_spec (hcell_for m s hm hs hsm)
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro m s hm hs hsm
    have ⟨_, h1, h2, h3⟩ := hQ_spec hm hs hsm
    exact ⟨h1, h2, h3⟩
  · intro m s1 s2 hm hs1 hs2 h1m h2m h12
    have ⟨hm1, _, _, hM1⟩ := hQ_spec hm hs1 h1m
    have ⟨hm2, _, _, hM2⟩ := hQ_spec hm hs2 h2m
    have hne_pt : G.phi (Q m s1).1 (Q m s1).2 ≠ G.phi (Q m s2).1 (Q m s2).2 := fun h => by
      have ⟨hr, hc⟩ := G.phi_inj h
      have : s1 = s2 := hM1.symm.trans ((by rw [hr, hc] : G.M (Q m s1).1 (Q m s1).2 = G.M (Q m s2).1 (Q m s2).2).trans hM2)
      exact h12 this
    have hB5' := (hQb_spec hm).1
    refine ⟨fun hr => ?_, fun hc => ?_⟩
    · have hQR : Qblk m ≠ G.R (Q m s1).1 := fun h => by have := G.hR_spec (Q m s1).1; rw [← h] at this; omega
      exact hne_pt (inter_le_one P hQR hm1 hm2 (G.phi_R _ _) (hr ▸ G.phi_R _ _))
    · have hQC : Qblk m ≠ G.C (Q m s1).2 := fun h => by have := G.hC_spec (Q m s1).2; rw [← h] at this; omega
      exact hne_pt (inter_le_one P hQC hm1 hm2 (G.phi_C _ _) (hc ▸ G.phi_C _ _))
  · intro m1 m2 s1 s2 hm1 hm2 hm12 hs1 h1m hs2 h2m heq
    have ⟨hp1, hr1, _, _⟩ := hQ_spec hm1 hs1 h1m
    have ⟨hp2, _, _, _⟩ := hQ_spec hm2 hs2 h2m
    have hQne : Qblk m1 ≠ Qblk m2 := fun h =>
      G.hL_not_both (G.hZ_L m1) (G.hZ_L m2) (fun heqZ => hm12 (G.hZ_inj _ _ heqZ))
        (by have := (hQb_spec hm1).1; omega) (hQb_spec hm1).2.2 (h ▸ (hQb_spec hm2).2.2)
    have hp2' : G.phi (Q m1 s1).1 (Q m1 s1).2 ∈ blk P (Qblk m2) := by rw [heq]; exact hp2
    have heq_x0 : G.phi (Q m1 s1).1 (Q m1 s1).2 = x0 :=
      inter_le_one P hQne hp1 (hQb_spec hm1).2.1 hp2' (hQb_spec hm2).2.1
    exact hr1 (G.phi_inj heq_x0).1

private theorem no_pbd_32_b7_1 (P : NontrivialPBD5 32)
    (h567 : ∀ i : BIdx P, (blk P i).length = 5 ∨ (blk P i).length = 6 ∨ (blk P i).length = 7)
    (hB6 : Bcount P 6 = 15) (hB7 : Bcount P 7 = 1)
    (hpt3 : ∀ x : Fin 32,
      (degK P x 5 = 4 ∧ degK P x 6 = 3 ∧ degK P x 7 = 0) ∨
      (degK P x 5 = 0 ∧ degK P x 6 = 5 ∧ degK P x 7 = 1) ∨
      (degK P x 5 = 5 ∧ degK P x 6 = 1 ∧ degK P x 7 = 1))
    (hn051 : finCount (fun x : Fin 32 => degK P x 5 = 0 ∧ degK P x 6 = 5 ∧ degK P x 7 = 1) = 2)
    (hn511 : finCount (fun x : Fin 32 => degK P x 5 = 5 ∧ degK P x 6 = 1 ∧ degK P x 7 = 1) = 5) :
    False := by
  rcases build_grid_32 P h567 hB6 hB7 hpt3 hn051 hn511 with ⟨G⟩
  exact no_pbd_32_latin_contradiction G.M G.hrow_inj G.hcol_inj (grid32_hasCellK3s G h567)

private theorem arith_32 (B5 B6 B7 n430 n511 n051 n132 n213 : Nat)
    (hpair : 20 * B5 + 30 * B6 + 42 * B7 = 992)
    (htot : n430 + n511 + n051 + n132 + n213 = 32)
    (hsumA : 4 * n430 + 5 * n511 + n132 + 2 * n213 = 5 * B5)
    (hsumB : 3 * n430 + n511 + 5 * n051 + 3 * n132 + n213 = 6 * B6)
    (_hsumC : n511 + n051 + 2 * n132 + 3 * n213 = 7 * B7)
    (_hac : 5 * n511 + 2 * n132 + 6 * n213 ≤ B5 * B7)
    (hbc : n511 + 5 * n051 + 6 * n132 + 3 * n213 ≤ B6 * B7)
    (hn132_imp : n132 > 0 → B7 = 2)
    (hn213_imp : n213 > 0 → B7 = 3) :
    B5 = 25 ∧ B6 = 15 ∧ B7 = 1 ∧ n051 = 2 ∧ n511 = 5 ∧ n430 = 25 ∧ n132 = 0 ∧ n213 = 0 := by
  have hn132 : n132 = 0 := Classical.byContradiction fun h => by have := hn132_imp (by omega); omega
  have hn213 : n213 = 0 := Classical.byContradiction fun h => by have := hn213_imp (by omega); omega
  have hB7_1 : B7 = 1 := by omega
  rw [hB7_1] at hpair hbc
  omega

private theorem pt_types_32 (a b c : Nat) (h : 4 * a + 5 * b + 6 * c = 31) :
    (a = 4 ∧ b = 3 ∧ c = 0) ∨
    (a = 5 ∧ b = 1 ∧ c = 1) ∨
    (a = 0 ∧ b = 5 ∧ c = 1) ∨
    (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 2 ∧ b = 1 ∧ c = 3) := by
  match c with
  | 0 => left; omega
  | 1 =>
    by_cases hb : b = 1
    · right; left; omega
    · right; right; left; omega
  | 2 => right; right; right; left; omega
  | 3 => right; right; right; right; omega
  | _ + 4 => omega

theorem no_pbd_32 (P : NontrivialPBD5 32) : False := by
  have h567 := sizes_567_32 P
  let B5 := Bcount P 5
  let B6 := Bcount P 6
  let B7 := Bcount P 7
  have hpair : 20 * B5 + 30 * B6 + 42 * B7 = 992 := global_pair_eq P h567
  let a := fun x : Fin 32 => degK P x 5
  let b := fun x : Fin 32 => degK P x 6
  let c := fun x : Fin 32 => degK P x 7
  have hpt : ∀ x : Fin 32,
      (a x = 4 ∧ b x = 3 ∧ c x = 0) ∨
      (a x = 5 ∧ b x = 1 ∧ c x = 1) ∨
      (a x = 0 ∧ b x = 5 ∧ c x = 1) ∨
      (a x = 1 ∧ b x = 3 ∧ c x = 2) ∨
      (a x = 2 ∧ b x = 1 ∧ c x = 3) := fun x => pt_types_32 (a x) (b x) (c x) (point_eq_abc P h567 x)
  let n430 := finCount (fun x : Fin 32 => a x = 4 ∧ b x = 3 ∧ c x = 0)
  let n511 := finCount (fun x : Fin 32 => a x = 5 ∧ b x = 1 ∧ c x = 1)
  let n051 := finCount (fun x : Fin 32 => a x = 0 ∧ b x = 5 ∧ c x = 1)
  let n132 := finCount (fun x : Fin 32 => a x = 1 ∧ b x = 3 ∧ c x = 2)
  let n213 := finCount (fun x : Fin 32 => a x = 2 ∧ b x = 1 ∧ c x = 3)
  have hsum_eval : ∀ (F : Nat → Nat → Nat → Nat),
      finSum (fun x : Fin 32 => F (a x) (b x) (c x)) =
      F 4 3 0 * n430 + F 5 1 1 * n511 + F 0 5 1 * n051 + F 1 3 2 * n132 + F 2 1 3 * n213 := by
    intro F
    dsimp only [n430, n511, n051, n132, n213]
    unfold finCount
    repeat rw [← finSum_mul_left]
    repeat rw [← finSum_add]
    exact finSum_congr _ _ (fun x => by
      rcases hpt x with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
        simp [ha, hb, hc])
  have htot : n430 + n511 + n051 + n132 + n213 = 32 := by
    have h := hsum_eval (fun _ _ _ => 1); rw [finSum_const] at h; omega
  have hsumA : 4 * n430 + 5 * n511 + n132 + 2 * n213 = 5 * B5 := by
    have h := hsum_eval (fun av _ _ => av); rw [sum_degK P 5] at h; omega
  have hsumB : 3 * n430 + n511 + 5 * n051 + 3 * n132 + n213 = 6 * B6 := by
    have h := hsum_eval (fun _ bv _ => bv); rw [sum_degK P 6] at h; omega
  have hsumC : n511 + n051 + 2 * n132 + 3 * n213 = 7 * B7 := by
    have h := hsum_eval (fun _ _ cv => cv); rw [sum_degK P 7] at h; omega
  have hac : 5 * n511 + 2 * n132 + 6 * n213 ≤ B5 * B7 := by
    have h := hsum_eval (fun av _ cv => av * cv)
    have hle : finSum (fun x : Fin 32 => a x * c x) ≤ B5 * B7 := sum_mul_le P (by decide : (5 : Nat) ≠ 7)
    omega
  have hbc : n511 + 5 * n051 + 6 * n132 + 3 * n213 ≤ B6 * B7 := by
    have h := hsum_eval (fun _ bv cv => bv * cv)
    have hle : finSum (fun x : Fin 32 => b x * c x) ≤ B6 * B7 := sum_mul_le P (by decide : (6 : Nat) ≠ 7)
    omega
  have hn132_imp : n132 > 0 → B7 = 2 := by
    intro hpos; rcases (finCount_pos_iff _).mp hpos with ⟨x, ha, hb, hc⟩
    have hd : deg P x < 7 := by have : deg P x = a x + b x + c x := deg_eq_abc P h567 x; omega
    have : c x = B7 := deg_lt_7_imp_c_eq_B7 P x hd; omega
  have hn213_imp : n213 > 0 → B7 = 3 := by
    intro hpos; rcases (finCount_pos_iff _).mp hpos with ⟨x, ha, hb, hc⟩
    have hd : deg P x < 7 := by have : deg P x = a x + b x + c x := deg_eq_abc P h567 x; omega
    have : c x = B7 := deg_lt_7_imp_c_eq_B7 P x hd; omega
  rcases arith_32 B5 B6 B7 n430 n511 n051 n132 n213 hpair htot hsumA hsumB hsumC hac hbc
      hn132_imp hn213_imp with
    ⟨_, hB6, hB7_1, hn051_2, hn511_5, _, hn132, hn213⟩
  have hpt3 : ∀ x : Fin 32,
      (degK P x 5 = 4 ∧ degK P x 6 = 3 ∧ degK P x 7 = 0) ∨
      (degK P x 5 = 0 ∧ degK P x 6 = 5 ∧ degK P x 7 = 1) ∨
      (degK P x 5 = 5 ∧ degK P x 6 = 1 ∧ degK P x 7 = 1) := by
    intro x
    rcases hpt x with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inl ⟨ha, hb, hc⟩
    · exact Or.inr (Or.inr ⟨ha, hb, hc⟩)
    · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)
    · exfalso; have hpos : 0 < n132 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩; rw [hn132] at hpos; cases hpos
    · exfalso; have hpos : 0 < n213 := (finCount_pos_iff _).mpr ⟨x, ha, hb, hc⟩; rw [hn213] at hpos; cases hpos
  exact no_pbd_32_b7_1 P h567 hB6 hB7_1 hpt3 hn051_2 hn511_5

-- ============================================================================
-- Section 8: Main Theorem — 32, 33, and 34 Are Essential in N_5^infty
-- ============================================================================

theorem essential_32_33_34_in_N5 :
    (NontrivialPBD5 32 → False) ∧
    (NontrivialPBD5 33 → False) ∧
    (NontrivialPBD5 34 → False) :=
  ⟨no_pbd_32, no_pbd_33, no_pbd_34⟩

#print axioms pbd_31_exists
#print axioms no_pbd_32
#print axioms no_pbd_33
#print axioms no_pbd_34
#print axioms essential_32_33_34_in_N5

end PbdEssential323334
