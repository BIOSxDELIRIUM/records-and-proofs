module

public import ClosedCycles.Tables
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic

/-!
# The search for closed labelings of the cycle with 14 vertices

A set of indices is a number `v < 2 ^ 14`, `ev x v` is the sum of the labels with these indices. A set
of such `v` is a number `F` with `2 ^ 14` bits. During the search `F` contains only `v` with
`ev x v ≠ 0`. There are 28 questions with 14 possible answers each: which label is the sum along edge
`c`, and along which edge is label `q` the sum? An answer says that `ev x r = 0` for some `r`, and
then `F` can be enlarged by `F + r`. Every branch ends with a question all of whose answers are in
`F`. The questions to ask are given by a number, whose correctness does not matter.
-/

@[expose] public section

namespace ClosedCycles

/-- The set `F + 2 ^ b`. -/
def tr (F b : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land F (mask b)) (Nat.pow 2 b))
    (Nat.land (Nat.shiftRight F (Nat.pow 2 b)) (mask b))

/-- The three indices of answer `j` to question `c`: `c`, `c + 1`, `j` or `j`, `j + 1`, `c - 14`. -/
def fst (c j : Nat) : Nat := bif Nat.ble 14 c then Nat.mod j 14 else c

@[inherit_doc fst]
def snd (c j : Nat) : Nat := Nat.mod (Nat.succ (fst c j)) 14

@[inherit_doc fst]
def trd (c j : Nat) : Nat := bif Nat.ble 14 c then Nat.mod (Nat.sub c 14) 14 else Nat.mod j 14

/-- The vector of answer `j` to question `c`. -/
def rel (c j : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.pow 2 (fst c j)) (Nat.pow 2 (snd c j))) (Nat.pow 2 (trd c j))

/-- `F` together with `F + r`, where `r` is the vector of answer `j` to question `c`. -/
def add (F c j : Nat) : Nat := Nat.lor F (tr (tr (tr F (fst c j)) (snd c j)) (trd c j))

/-- All answers to question `c`: those named in the digits `s` are refuted by `g`, the others are in
`F`. The result is the rest of the digits, or 0. -/
noncomputable def loop (g : Nat → Nat → Nat) (c F : Nat) (fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ ih s acc =>
      Nat.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) 0 (Nat.shiftRight s 5)
          (Nat.beq (Nat.land (answers c) (Nat.lor F acc)) (answers c)))
        (fun j _ => Nat.rec (motive := fun _ => Nat) 0
          (fun s' _ => ih (Nat.succ s') (Nat.lor acc (Nat.pow 2 (rel c j))))
          (Nat.rec (motive := fun _ => Nat) 0 (fun F' _ => g (Nat.succ F') (Nat.shiftRight s 5))
            (add F c j)))
        (Nat.land s 31)) fuel

/-- Refutation of `F` with the digits `s`; `K` is a list of sets that are refuted already. The
result is the rest of the digits, or 0. -/
noncomputable def go (K : List Nat) (depth : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ ih F s =>
      Nat.rec (motive := fun _ => Nat) 0
        (fun c _ => Bool.rec (motive := fun _ => Nat)
          (loop ih c F 15 (Nat.shiftRight s 5) 0)
          (Bool.rec (motive := fun _ => Nat) 0 (Nat.shiftRight s 15)
            (Nat.beq (K.getD (Nat.land (Nat.shiftRight s 5) 1023) 1) F))
          (Nat.beq c 30))
        (Nat.land s 31)) depth

/-! ### Correctness -/

/-- A closed labeling of the cycle with 14 vertices. -/
structure Closed {G : Type*} [AddCommGroup G] (x : Fin 14 → G) : Prop where
  two : ∀ g : G, g + g = 0
  inj : Function.Injective x
  range : Set.range (fun i => x i + x (i + 1)) = Set.range x

variable {G : Type*} [AddCommGroup G] (x : Fin 14 → G)

/-- The sum of the labels with indices in `v`. -/
def ev (v : Nat) : G := ∑ i : Fin 14, if v.testBit i then x i else 0

/-- All members of `F` have a sum different from 0. -/
def Inv (F : Nat) : Prop := ∀ v, F.testBit v = true → ev x v ≠ 0

/-- All sets of the list are refuted. -/
def Known (K : List Nat) : Prop := ∀ F ∈ K, ¬ Inv x F

theorem Known.nil : Known x [] := fun F hF => by simp at hF

variable {x}

theorem Known.snoc {K K' : List Nat} {F : Nat} (h : Known x K) (e : K' = K ++ [F])
    (hF : ¬ Inv x F) : Known x K' := by
  subst e
  intro F' h'
  rcases List.mem_append.1 h' with h' | h'
  · exact h F' h'
  · rw [List.mem_singleton] at h'; exact h' ▸ hF

theorem ev_two_pow (a : Fin 14) : ev x (2 ^ a.val) = x a := by
  unfold ev
  simp only [Nat.testBit_two_pow]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have : ¬ a.val = b.val := fun h => hb (Fin.ext h).symm
    simp [this]
  · simp

theorem ev_xor (h : Closed x) (u v : Nat) : ev x (u ^^^ v) = ev x u + ev x v := by
  unfold ev
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases u.testBit i <;> cases v.testBit i <;> simp [h.two]

theorem mask_ok : ∀ b < 14, mask b < 2 ^ 16384 ∧ ∀ h < 128, ∀ l < 128,
    (mask b).testBit (128 * h + l) = true → 128 * h + l + 2 ^ b = (128 * h + l) ^^^ 2 ^ b := by
  decide +kernel

set_option exponentiation.threshold 20000 in
theorem mask_spec {b u : Nat} (h : (mask b).testBit u = true) : b < 14 ∧ u + 2 ^ b = u ^^^ 2 ^ b := by
  have hb : b < 14 := by
    by_contra hb
    have : mask b = 0 := by
      unfold mask
      split <;> omega
    rw [this] at h; simp at h
  obtain ⟨h1, h2⟩ := mask_ok b hb
  have hu : u < 16384 := by
    by_contra hu
    rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hu)))] at h
    simp at h
  have h3 := h2 (u / 128) (by omega) (u % 128) (by omega)
  rw [Nat.div_add_mod] at h3
  exact ⟨hb, h3 h⟩

/-- Every member of `tr F b` comes from a member of `F`. -/
theorem tr_spec (h : Closed x) {F v b : Nat} (hv : (tr F b).testBit v = true) :
    ∃ w, F.testBit w = true ∧ ev x v = ev x w + ev x (2 ^ b) := by
  change (((F &&& mask b) <<< (2 ^ b)) ||| ((F >>> (2 ^ b)) &&& mask b)).testBit v = true at hv
  rw [Nat.testBit_or, Bool.or_eq_true] at hv
  rcases hv with hv | hv
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have h1 : 2 ^ b ≤ v := by simpa using h1
    have h4 := (mask_spec h3).2
    rw [Nat.sub_add_cancel h1] at h4
    exact ⟨_, h2, by rw [← ev_xor h, ← h4]⟩
  · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hv
    obtain ⟨h1, h2⟩ := hv
    have h4 := (mask_spec h2).2
    refine ⟨_, h1, ?_⟩
    rw [Nat.add_comm, h4, ev_xor h, add_assoc, h.two, add_zero]

theorem add_inv (h : Closed x) {F c j : Nat} (hF : Inv x F) (hr : ev x (rel c j) = 0) :
    Inv x (add F c j) := by
  intro v hv
  change (F ||| tr (tr (tr F (fst c j)) (snd c j)) (trd c j)).testBit v = true at hv
  rw [Nat.testBit_or, Bool.or_eq_true] at hv
  rcases hv with hv | hv
  · exact hF v hv
  · obtain ⟨w₁, h1, e1⟩ := tr_spec h hv
    obtain ⟨w₂, h2, e2⟩ := tr_spec h h1
    obtain ⟨w₃, h3, e3⟩ := tr_spec h h2
    have hr' : ev x (2 ^ fst c j ^^^ 2 ^ snd c j ^^^ 2 ^ trd c j) = 0 := hr
    rw [ev_xor h, ev_xor h] at hr'
    have : ev x v = ev x w₃ := by
      rw [e1, e2, e3, add_assoc, add_assoc, ← add_assoc (ev x (2 ^ fst c j)), hr', add_zero]
    rw [this]; exact hF w₃ h3

theorem answers_ok : ∀ c < 28, ∀ j < 14, (answers c).testBit (rel c j) = true := by decide +kernel

theorem rel_eq : ∀ i q : Fin 14, rel i q = 2 ^ i.val ^^^ 2 ^ (i + 1).val ^^^ 2 ^ q.val ∧
    rel (14 + q) i = 2 ^ i.val ^^^ 2 ^ (i + 1).val ^^^ 2 ^ q.val := by decide +kernel

theorem ev_rel (h : Closed x) (i q : Fin 14) (hiq : x i + x (i + 1) = x q) :
    ev x (rel i q) = 0 ∧ ev x (rel (14 + q) i) = 0 := by
  obtain ⟨e1, e2⟩ := rel_eq i q
  have e : ev x (2 ^ i.val ^^^ 2 ^ (i + 1).val ^^^ 2 ^ q.val) = 0 := by
    rw [ev_xor h, ev_xor h, ev_two_pow, ev_two_pow, ev_two_pow, hiq, h.two]
  exact ⟨by rw [e1, e], by rw [e2, e]⟩

theorem exists_answer (h : Closed x) (c : Nat) :
    ∃ r, (answers c).testBit r = true ∧ ev x r = 0 := by
  rcases Nat.lt_or_ge c 14 with h1 | h1
  · have : x ⟨c, h1⟩ + x (⟨c, h1⟩ + 1) ∈ Set.range x := h.range ▸ ⟨⟨c, h1⟩, rfl⟩
    obtain ⟨q, hq⟩ := this
    exact ⟨_, answers_ok c (by omega) q q.isLt, (ev_rel h ⟨c, h1⟩ q hq.symm).1⟩
  · rcases Nat.lt_or_ge c 28 with h2 | h2
    · have : x ⟨c - 14, by omega⟩ ∈ Set.range fun i => x i + x (i + 1) := h.range ▸ ⟨_, rfl⟩
      obtain ⟨i, hi⟩ := this
      have h3 := (ev_rel h i ⟨c - 14, by omega⟩ hi).2
      have h4 : 14 + (c - 14) = c := by omega
      simp only [h4] at h3
      exact ⟨_, answers_ok c h2 i i.isLt, h3⟩
    · have : answers c = 1 := by
        unfold answers
        split <;> omega
      exact ⟨0, by rw [this]; rfl, by simp [ev]⟩

theorem loop_sound (h : Closed x) {g : Nat → Nat → Nat} (hg : ∀ F s, g F s ≠ 0 → ¬ Inv x F)
    {c F : Nat} (hF : Inv x F) (fuel : Nat) : ∀ s acc, Inv x acc → loop g c F fuel s acc = 0 := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro s acc hacc
    have e : loop g c F (fuel + 1) s acc =
      Nat.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) 0 (Nat.shiftRight s 5)
          (Nat.beq (Nat.land (answers c) (Nat.lor F acc)) (answers c)))
        (fun j _ => Nat.rec (motive := fun _ => Nat) 0
          (fun s' _ => loop g c F fuel (Nat.succ s') (Nat.lor acc (Nat.pow 2 (rel c j))))
          (Nat.rec (motive := fun _ => Nat) 0 (fun F' _ => g (Nat.succ F') (Nat.shiftRight s 5))
            (add F c j)))
        (Nat.land s 31) := rfl
    rw [e]
    rcases Nat.land s 31 with _ | j
    · rcases hb : Nat.beq (Nat.land (answers c) (Nat.lor F acc)) (answers c) with _ | _
      · rfl
      · exfalso
        have hb' : answers c &&& (F ||| acc) = answers c := Nat.eq_of_beq_eq_true hb
        obtain ⟨r, h1, h2⟩ := exists_answer h c
        rw [← hb', Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1.2 with h3 | h3
        · exact hF r h3 h2
        · exact hacc r h3 h2
    · have key : Nat.rec (motive := fun _ => Nat) 0
          (fun F' _ => g (Nat.succ F') (Nat.shiftRight s 5)) (add F c j) ≠ 0 →
          ev x (rel c j) ≠ 0 := by
        intro h1 h2
        have h3 := add_inv h hF h2
        rcases hA : add F c j with _ | F'
        · rw [hA] at h1; exact h1 rfl
        · rw [hA] at h1 h3; exact hg _ _ h1 h3
      change Nat.rec (motive := fun _ => Nat) 0 _ (Nat.rec (motive := fun _ => Nat) 0
          (fun F' _ => g (Nat.succ F') (Nat.shiftRight s 5)) (add F c j)) = 0
      rcases hs : Nat.rec (motive := fun _ => Nat) 0
          (fun F' _ => g (Nat.succ F') (Nat.shiftRight s 5)) (add F c j) with _ | s'
      · rfl
      · apply ih
        intro v hv
        change (acc ||| 2 ^ rel c j).testBit v = true at hv
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hv
        rcases hv with hv | hv
        · exact hacc v hv
        · rw [← hv]; exact key (by rw [hs]; exact Nat.succ_ne_zero s')

theorem go_sound (h : Closed x) {K : List Nat} (hK : Known x K) {d F s : Nat}
    (hgo : go K d F s ≠ 0) : ¬ Inv x F := by
  induction d generalizing F s with
  | zero => exact absurd rfl hgo
  | succ d ih =>
    intro hF
    apply hgo
    have e : go K (d + 1) F s =
      Nat.rec (motive := fun _ => Nat) 0
        (fun c _ => Bool.rec (motive := fun _ => Nat)
          (loop (go K d) c F 15 (Nat.shiftRight s 5) 0)
          (Bool.rec (motive := fun _ => Nat) 0 (Nat.shiftRight s 15)
            (Nat.beq (K.getD (Nat.land (Nat.shiftRight s 5) 1023) 1) F))
          (Nat.beq c 30))
        (Nat.land s 31) := rfl
    rw [e]
    rcases Nat.land s 31 with _ | c
    · rfl
    · change Bool.rec (motive := fun _ => Nat) _ _ (Nat.beq c 30) = 0
      rcases Nat.beq c 30 with _ | _
      · exact loop_sound h (fun F s => ih) hF 15 _ _ (fun v hv => by simp at hv)
      · change Bool.rec (motive := fun _ => Nat) 0 _ (Nat.beq (K.getD _ 1) F) = 0
        rcases hb : Nat.beq (K.getD (Nat.land (Nat.shiftRight s 5) 1023) 1) F with _ | _
        · rfl
        · exfalso
          have hb := Nat.eq_of_beq_eq_true hb
          rw [List.getD_eq_getElem?_getD] at hb
          rcases hl : K[Nat.land (Nat.shiftRight s 5) 1023]? with _ | F'
          · rw [hl] at hb
            have hb : 1 = F := hb
            exact hF 0 (by rw [← hb]; rfl) (by simp [ev])
          · rw [hl] at hb
            have hb : F' = F := hb
            exact hK F' (List.mem_of_getElem? hl) (hb ▸ hF)

end ClosedCycles
