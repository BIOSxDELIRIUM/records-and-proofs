module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic

/-!
# A checker for refutations by unit propagation, made for evaluation in the kernel

There are `V` Boolean variables and `W = 2 * V` literals: literal `l < V` says "variable `l` is
true", literal `V + l` says "variable `l` is false". A clause is a natural number whose bits below
`W` are its literals. All clauses of a refutation, given and derived, are stored in one fixed tree
`t`, 64 in every leaf, and are numbered from 64 on. A derived clause is checked against its *hints*,
the numbers of earlier clauses which give, one after the other, a new literal by unit propagation
and at last a contradiction. The tree does not change, so the steps can be checked in separate
theorems. Everything is written with recursors and with the operations on numbers that the kernel
computes quickly.
-/

@[expose] public section

namespace Folkman

/-- A binary tree with numbers at its leaves; `node p l r`: indices below `p` are on the left. -/
inductive T where
  | leaf (c : Nat)
  | node (p : Nat) (l r : T)

/-- The leaf with index `i`. -/
noncomputable def T.get (t : T) (i : Nat) : Nat :=
  T.rec (motive := fun _ => Nat) (fun c => c)
    (fun p _ _ l r => Bool.rec (motive := fun _ => Nat) l r (Nat.ble p i)) t

/-- Clause number `i`, with other clauses in the bits from `W` on. Numbers below 64 stand for the
clause `F` with all literals. -/
noncomputable def fetch (W F : Nat) (t : T) (i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) F
    (fun b _ => Nat.shiftRight (t.get b) (Nat.mul W (Nat.land i 63))) (Nat.shiftRight i 6)

/-- Unit propagation. `H` holds the hints, 20 bits each, as distances from `i`; every literal that is
missing in `B` is false. The hints must lead to a clause without a literal in `B`. -/
noncomputable def run (V W F : Nat) (t : T) (i : Nat) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih H B =>
      Nat.rec (motive := fun _ => Bool) true
        (fun r _ => Nat.rec (motive := fun _ => Bool)
          (ih (Nat.shiftRight H 20) (Nat.xor B (Nat.mod (Nat.shiftLeft (Nat.succ r) V) F)))
          (fun _ _ => false) (Nat.land (Nat.succ r) r))
        (Nat.land (fetch W F t (Nat.sub i (Nat.land H 1048575))) B)) fuel

/-- The hints of consecutive steps; `two j l r`: the steps `l` up to clause `j`, then the steps `r`. -/
inductive S where
  | one (H : Nat)
  | two (j : Nat) (l r : S)

/-- The clauses number `i + 1`, ..., `e` follow by the given hints. -/
noncomputable def steps (V W F : Nat) (t : T) (s : S) : Nat → Nat → Bool :=
  S.rec (motive := fun _ => Nat → Nat → Bool)
    (fun H i e => Bool.rec (motive := fun _ => Bool) false
      (run V W F t i 1000 H (Nat.xor F (Nat.land F (fetch W F t e)))) (Nat.beq (Nat.succ i) e))
    (fun j _ _ l r i e => Bool.rec (motive := fun _ => Bool) false (r j e) (l i j)) s

/-! ### Correctness -/

/-- Literal `l` is true under the assignment `σ`. -/
def LitTrue (V : Nat) (σ : Nat → Bool) (l : Nat) : Prop :=
  (l < V ∧ σ l = true) ∨ (V ≤ l ∧ l < 2 * V ∧ σ (l - V) = false)

/-- Clause `c` is satisfied by `σ`. -/
def Sat (V : Nat) (σ : Nat → Bool) (c : Nat) : Prop :=
  ∃ l, c.testBit l = true ∧ LitTrue V σ l

/-- All clauses with numbers up to `i` are satisfied. -/
def Upto (V : Nat) (t : T) (σ : Nat → Bool) (i : Nat) : Prop :=
  ∀ j ≤ i, Sat V σ (fetch (2 * V) (2 ^ (2 * V) - 1) t j)

theorem LitTrue.lt {V : Nat} {σ : Nat → Bool} {l : Nat} (h : LitTrue V σ l) : l < 2 * V := by
  unfold LitTrue at h; omega

theorem LitTrue.unique {V : Nat} {σ : Nat → Bool} {j l : Nat} (hj : LitTrue V σ j)
    (hl : LitTrue V σ l) : l ≠ (j + V) % (2 * V) := by
  rintro rfl
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at hl
    rcases hl with ⟨h3, _⟩ | ⟨_, _, h5⟩
    · omega
    · simp [h2] at h5
  · have : (j + V) % (2 * V) = j - V := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [this] at hl
    rcases hl with ⟨_, h5⟩ | ⟨h4, _⟩
    · simp [h3] at h5
    · omega

theorem two_pow_mod_mersenne {V x : Nat} (hV : 0 < V) (hx : x < 2 * V + 2 * V) :
    2 ^ x % (2 ^ (2 * V) - 1) = 2 ^ (x % (2 * V)) := by
  have key : ∀ y, y < 2 * V → 2 ^ y < 2 ^ (2 * V) - 1 := by
    intro y hy
    have h1 : 2 ^ y ≤ 2 ^ (2 * V - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (2 * V) = 2 * 2 ^ (2 * V - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : 2 ^ 1 ≤ 2 ^ (2 * V - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h : x < 2 * V
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (key x h)]
  · have hx' : x % (2 * V) = x - 2 * V := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hx']
    have e : 2 ^ x = 2 ^ (x - 2 * V) + (2 ^ (2 * V) - 1) * 2 ^ (x - 2 * V) := by
      have : 2 ^ x = 2 ^ (2 * V) * 2 ^ (x - 2 * V) := by rw [← pow_add]; congr 1; omega
      have h1 : 1 ≤ 2 ^ (2 * V) := Nat.one_le_two_pow
      rw [this, Nat.sub_mul, one_mul]
      have : 2 ^ (x - 2 * V) ≤ 2 ^ (2 * V) * 2 ^ (x - 2 * V) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (key _ (by omega))]

theorem eq_two_pow_of_land {r : Nat} (h : (r + 1) &&& r = 0) : ∃ j, r + 1 = 2 ^ j := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have h2 : ((r + 1) / 2) &&& (r / 2) = 0 := by rw [← Nat.and_div_two, h]
    rcases Nat.even_or_odd' r with ⟨q, hq | hq⟩
    · have e1 : (r + 1) / 2 = q := by omega
      have e2 : r / 2 = q := by omega
      rw [e1, e2, Nat.and_self] at h2
      exact ⟨0, by omega⟩
    · have e1 : (r + 1) / 2 = q + 1 := by omega
      have e2 : r / 2 = q := by omega
      rw [e1, e2] at h2
      obtain ⟨j, hj⟩ := ih q (by omega) h2
      exact ⟨j + 1, by rw [pow_succ]; omega⟩

theorem run_sound {V : Nat} (hV : 0 < V) {t : T} {σ : Nat → Bool} {i : Nat} (hi : Upto V t σ i)
    (fuel : Nat) : ∀ H B : Nat, B < 2 ^ (2 * V) → (∀ l, LitTrue V σ l → B.testBit l = true) →
      run V (2 * V) (2 ^ (2 * V) - 1) t i fuel H B = false := by
  induction fuel with
  | zero => intro H B _ _; rfl
  | succ fuel ih =>
    intro H B hB hl
    obtain ⟨l, h1, h2⟩ := hi (Nat.sub i (Nat.land H 1048575)) (Nat.sub_le _ _)
    set C := fetch (2 * V) (2 ^ (2 * V) - 1) t (Nat.sub i (Nat.land H 1048575)) with hC
    have h3 : (Nat.land C B).testBit l = true := by
      change (C &&& B).testBit l = true
      simp [h1, hl l h2]
    have e : run V (2 * V) (2 ^ (2 * V) - 1) t i (fuel + 1) H B =
      Nat.rec (motive := fun _ => Bool) true
        (fun r _ => Nat.rec (motive := fun _ => Bool)
          (run V (2 * V) (2 ^ (2 * V) - 1) t i fuel (Nat.shiftRight H 20)
            (Nat.xor B (Nat.mod (Nat.shiftLeft (Nat.succ r) V) (2 ^ (2 * V) - 1))))
          (fun _ _ => false) (Nat.land (Nat.succ r) r)) (Nat.land C B) := rfl
    rw [e]
    rcases hr : Nat.land C B with _ | r
    · rw [hr] at h3; simp at h3
    · change Nat.rec (motive := fun _ => Bool) _ (fun _ _ => false) (Nat.land (Nat.succ r) r) = false
      rcases hp : Nat.land (Nat.succ r) r with _ | p
      · obtain ⟨j, hj⟩ := eq_two_pow_of_land hp
        rw [hr, hj, Nat.testBit_two_pow] at h3
        have hjl : j = l := by simpa using h3
        subst hjl
        have hjV := h2.lt
        have e2 : Nat.mod (Nat.shiftLeft (Nat.succ r) V) (2 ^ (2 * V) - 1) =
            2 ^ ((j + V) % (2 * V)) := by
          change ((r + 1) <<< V) % (2 ^ (2 * V) - 1) = _
          rw [hj, Nat.shiftLeft_eq, ← pow_add]
          exact two_pow_mod_mersenne hV (by omega)
        change run V (2 * V) (2 ^ (2 * V) - 1) t i fuel (Nat.shiftRight H 20)
            (Nat.xor B (Nat.mod (Nat.shiftLeft (Nat.succ r) V) (2 ^ (2 * V) - 1))) = false
        rw [e2]
        apply ih
        · exact Nat.xor_lt_two_pow hB
            (Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by omega)))
        · intro l' hl'
          change (B ^^^ 2 ^ ((j + V) % (2 * V))).testBit l' = true
          rw [Nat.testBit_xor, hl l' hl', Nat.testBit_two_pow]
          have := h2.unique hl'
          simp [Ne.symm this]
      · rfl

theorem steps_sound {V : Nat} (hV : 0 < V) {t : T} {σ : Nat → Bool} (s : S) :
    ∀ i e, steps V (2 * V) (2 ^ (2 * V) - 1) t s i e = true → Upto V t σ i → Upto V t σ e := by
  induction s with
  | two k l r hl hr =>
    intro i e h hi
    have h' : Bool.rec (motive := fun _ => Bool) false
      (steps V (2 * V) (2 ^ (2 * V) - 1) t r k e) (steps V (2 * V) (2 ^ (2 * V) - 1) t l i k) = true := h
    rcases h1 : steps V (2 * V) (2 ^ (2 * V) - 1) t l i k with _ | _
    · rw [h1] at h'; exact absurd h' (by simp)
    · rw [h1] at h'; exact hr k e h' (hl i k h1 hi)
  | one H =>
    intro i e h hi
    set C := fetch (2 * V) (2 ^ (2 * V) - 1) t e with hC
    have h' : Bool.rec (motive := fun _ => Bool) false
      (run V (2 * V) (2 ^ (2 * V) - 1) t i 1000 H
        (Nat.xor (2 ^ (2 * V) - 1) (Nat.land (2 ^ (2 * V) - 1) C))) (Nat.beq (Nat.succ i) e) = true := h
    rcases he : Nat.beq (Nat.succ i) e with _ | _
    · rw [he] at h'; exact absurd h' (by simp)
    · rw [he] at h'
      have he := Nat.eq_of_beq_eq_true he
      intro j hj
      rcases Nat.lt_or_ge i j with hij | hij
      · have : j = e := by omega
        subst this
        by_contra hs
        have hF : 2 ^ (2 * V) - 1 < 2 ^ (2 * V) := Nat.sub_lt (by positivity) one_pos
        have := run_sound hV hi 1000 H
          (Nat.xor (2 ^ (2 * V) - 1) (Nat.land (2 ^ (2 * V) - 1) C))
          (Nat.xor_lt_two_pow hF (lt_of_le_of_lt Nat.and_le_left hF)) ?_
        · exact absurd (h'.symm.trans this) (by simp)
        · intro l hl
          change ((2 ^ (2 * V) - 1) ^^^ ((2 ^ (2 * V) - 1) &&& C)).testBit l = true
          have hC0 : C.testBit l = false := by
            by_contra h0
            exact hs ⟨l, by simpa using h0, hl⟩
          simp [Nat.testBit_two_pow_sub_one, hC0, hl.lt]
      · exact hi j hij

/-- If the clauses up to `i` hold, then the clauses up to `e` hold. -/
def Gives (V : Nat) (t : T) (i e : Nat) : Prop := ∀ σ, Upto V t σ i → Upto V t σ e

theorem Gives.refl (V : Nat) (t : T) (i : Nat) : Gives V t i i := fun _ h => h

theorem Gives.trans {V : Nat} {t : T} {i j e : Nat} (h : Gives V t i j) (h' : Gives V t j e) :
    Gives V t i e := fun σ hi => h' σ (h σ hi)

theorem gives_of_steps {V W F : Nat} {t : T} {e : Nat} (hV : 0 < V) (hW : W = 2 * V)
    (hF : F = 2 ^ (2 * V) - 1) (s : S) (i : Nat) (h : steps V W F t s i e = true) :
    Gives V t i e := by
  subst hW hF
  exact fun σ hi => steps_sound hV s i e h hi

theorem not_sat_of_land {V : Nat} {σ : Nat → Bool} {c : Nat}
    (h : Nat.beq (Nat.land (2 ^ (2 * V) - 1) c) 0 = true) : ¬ Sat V σ c := by
  rintro ⟨l, h1, h2⟩
  have h0 : (2 ^ (2 * V) - 1) &&& c = 0 := Nat.eq_of_beq_eq_true h
  have : ((2 ^ (2 * V) - 1) &&& c).testBit l = true := by
    simp [Nat.testBit_two_pow_sub_one, h1, h2.lt]
  rw [h0] at this; simp at this

end Folkman
