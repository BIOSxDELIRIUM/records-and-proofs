import OrthoplexPackings.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Checking a row of a matrix product with a few operations on huge integers

A row `S j 0, S j 1, …` of the approximate inverse is stored as one number `T j` whose digits in base `2 ^ W` are
`S j l + 2 ^ (u - 1)`. A linear combination of rows is then a linear combination of these numbers, and one bitwise `and`
shows that all entries of the result are small. The kernel does each of these steps with one call of GMP. -/

namespace Orthoplex

open Finset

/-! ### Sums by recursion -/

theorem sumTo_eq (k : ℕ) (f : ℕ → ℤ) : sumTo k f = ∑ j ∈ range k, f j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]; rfl

theorem sum_fin_eq_sumTo (k : ℕ) (f : ℕ → ℤ) : ∑ j : Fin k, f j = sumTo k f := by
  rw [sumTo_eq, Finset.sum_range]

/-! ### Digits -/

theorem dig_eq (W x l : ℕ) : dig W x l = x / (2 ^ W) ^ l % 2 ^ W := by
  rw [dig, Nat.shiftRight_eq_div_pow, pow_mul]

theorem dig_zero (W x : ℕ) : dig W x 0 = x % 2 ^ W := by simp [dig_eq]

theorem dig_succ (W x l : ℕ) : dig W x (l + 1) = dig W (x / 2 ^ W) l := by
  rw [dig_eq, dig_eq, pow_succ', Nat.div_div_eq_div_mul]

theorem ones_eq {W : ℕ} (hW : 0 < W) (k : ℕ) : ones W k = ∑ l ∈ range k, (2 ^ W) ^ l := by
  rw [ones, pow_mul, Nat.geomSum_eq (Nat.one_lt_two_pow hW.ne')]

theorem ones_succ {W : ℕ} (hW : 0 < W) (k : ℕ) : ones W (k + 1) = 2 ^ W * ones W k + 1 := by
  rw [ones_eq hW, ones_eq hW, sum_range_succ', mul_sum]
  simp [pow_succ']

/-- A number with `k` digits is the sum of its digits. -/
theorem sum_dig (W k x : ℕ) (hx : x < (2 ^ W) ^ k) : ∑ l ∈ range k, dig W x l * (2 ^ W) ^ l = x := by
  induction k generalizing x with
  | zero => simp at hx; simp [hx]
  | succ k ih =>
    have h := ih (x / 2 ^ W) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
    rw [sum_range_succ', dig_zero, pow_zero, mul_one]
    simp only [dig_succ, pow_succ', mul_left_comm _ (2 ^ W)]
    rw [← mul_sum, h, Nat.div_add_mod]

/-- One digit: if `y < 2 ^ W` has no bit in common with `2 ^ W - 2 ^ u`, then `y < 2 ^ u`. -/
theorem lt_of_and_eq_zero {W u y : ℕ} (hu : u ≤ W) (hy : y < 2 ^ W) (h : y &&& (2 ^ W - 2 ^ u) = 0) : y < 2 ^ u := by
  have h1 : (y &&& (2 ^ W - 2 ^ u)) / 2 ^ u = y / 2 ^ u := by
    have e : 2 ^ W - 2 ^ u = 2 ^ u * (2 ^ (W - u) - 1) := by
      rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hu, mul_one]
    rw [Nat.and_div_two_pow, e, Nat.mul_div_cancel_left _ (by positivity), Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.add_sub_cancel' hu]))
  rw [h, Nat.zero_div] at h1
  exact (Nat.div_eq_zero_iff_lt (by positivity)).1 h1.symm

theorem dig_lt_of_and {W u : ℕ} (hW : 0 < W) (hu : u ≤ W) (k x : ℕ)
    (h : x &&& (ones W k * (2 ^ W - 2 ^ u)) = 0) (l : ℕ) (hl : l < k) : dig W x l < 2 ^ u := by
  induction k generalizing x l with
  | zero => omega
  | succ k ih =>
    have hm : 2 ^ W - 2 ^ u < 2 ^ W := Nat.sub_lt (by positivity) (by positivity)
    have e : ones W (k + 1) * (2 ^ W - 2 ^ u) = 2 ^ W * (ones W k * (2 ^ W - 2 ^ u)) + (2 ^ W - 2 ^ u) := by
      rw [ones_succ hW]; ring
    rw [e] at h
    cases l with
    | zero =>
      rw [dig_zero]
      refine lt_of_and_eq_zero hu (Nat.mod_lt _ (by positivity)) ?_
      have := congrArg (· % 2 ^ W) h
      simpa [Nat.and_mod_two_pow, Nat.mul_add_mod, Nat.mod_eq_of_lt hm] using this
    | succ l =>
      rw [dig_succ]
      refine ih _ ?_ l (by omega)
      have := congrArg (· / 2 ^ W) h
      simpa [Nat.and_div_two_pow, Nat.mul_add_div (show 0 < 2 ^ W by positivity), Nat.div_eq_of_lt hm] using this

theorem lt_of_smallDigits {W k u x : ℕ} (h : smallDigits W k u x = true) : x < (2 ^ W) ^ k := by
  simp only [smallDigits, Bool.and_eq_true, Nat.beq_eq] at h
  have h1 := h.1
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), pow_mul] at h1
  exact h1

/-- The digits of a number that passes `smallDigits` really are small. -/
theorem dig_lt {W k u x : ℕ} (hW : 0 < W) (hu : u ≤ W) (h : smallDigits W k u x = true) (l : ℕ) (hl : l < k) :
    dig W x l < 2 ^ u := by
  simp only [smallDigits, Bool.and_eq_true, Nat.beq_eq] at h
  exact dig_lt_of_and hW hu k x h.2 l hl

/-- Digit strings with digits of absolute value below the base are determined by their value. -/
theorem digits_eq_zero {B : ℤ} (k : ℕ) (a : ℕ → ℤ) (ha : ∀ l < k, |a l| < B)
    (h : ∑ l ∈ range k, a l * B ^ l = 0) : ∀ l < k, a l = 0 := by
  induction k generalizing a with
  | zero => intro l hl; omega
  | succ k ih =>
    have hB : 0 < B := (abs_nonneg _).trans_lt (ha 0 k.succ_pos)
    have e : ∑ l ∈ range (k + 1), a l * B ^ l = B * ∑ l ∈ range k, a (l + 1) * B ^ l + a 0 := by
      rw [sum_range_succ', mul_sum]
      simp [pow_succ', mul_left_comm]
    rw [e] at h
    have h0 : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd (m := B) ⟨-∑ l ∈ range k, a (l + 1) * B ^ l, by linarith⟩
      (ha 0 k.succ_pos)
    rw [h0, add_zero] at h
    have h2 := ih (fun l => a (l + 1)) (fun l hl => ha _ (by omega)) ((mul_eq_zero.1 h).resolve_left hB.ne')
    intro l hl
    cases l with
    | zero => exact h0
    | succ l => exact h2 l (by omega)

/-! ### The row check -/

/-- `∑_{l < k} r l * 2 ^ (W l)`, where `r l` is the `l`-th entry of `∑_j c j * S j - tgt * e_e`. -/
def rowValue (W k u e : ℕ) (T : ℕ → ℕ) (c : ℕ → ℤ) (tgt : ℤ) : ℤ :=
  sumTo k (fun j => c j * T j) - 2 ^ (u - 1) * sumTo k c * ones W k - tgt * 2 ^ (W * e)

/-- The row check for a sum over an arbitrary finite set of indices. -/
theorem packed_core {W k u t e : ℕ} (s : Finset ℕ) {T : ℕ → ℕ} {c : ℕ → ℤ} {tgt v : ℤ} (hW : 0 < W) (hu : u ≤ W)
    (htW : t + 1 ≤ W) (he : e < k) (hT : ∀ j ∈ s, smallDigits W k u (T j) = true)
    (hbig : (∑ j ∈ s, |c j|) * 2 ^ u + |tgt| + 2 ^ (t + 1) ≤ 2 ^ (W - 1))
    (hv : v = ∑ j ∈ s, c j * T j - 2 ^ (u - 1) * (∑ j ∈ s, c j) * ones W k - tgt * 2 ^ (W * e) + 2 ^ t * ones W k)
    (hnonneg : 0 ≤ v) (hsmall : smallDigits W k (t + 1) v.toNat = true) :
    ∀ l < k, |∑ j ∈ s, c j * ((dig W (T j) l : ℤ) - 2 ^ (u - 1)) - (if e = l then tgt else 0)| ≤ 2 ^ t := by
  set r : ℕ → ℤ := fun l => ∑ j ∈ s, c j * ((dig W (T j) l : ℤ) - 2 ^ (u - 1)) - (if e = l then tgt else 0) with hr
  have hones : (ones W k : ℤ) = ∑ l ∈ range k, ((2 : ℤ) ^ W) ^ l := by rw [ones_eq hW]; push_cast; rfl
  -- `v` has the digits `r l + 2 ^ t`
  have hval : v = ∑ l ∈ range k, (r l + 2 ^ t) * ((2 : ℤ) ^ W) ^ l := by
    have h1 : ∑ j ∈ s, c j * (T j : ℤ) = ∑ l ∈ range k, (∑ j ∈ s, c j * (dig W (T j) l : ℤ)) * ((2 : ℤ) ^ W) ^ l := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      conv_lhs => rw [← sum_dig W k (T j) (lt_of_smallDigits (hT j hj))]
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    have h2 : tgt * 2 ^ (W * e) = ∑ l ∈ range k, (if e = l then tgt else 0) * ((2 : ℤ) ^ W) ^ l := by
      simp [ite_mul, he, pow_mul]
    rw [hv, h1, h2, hones, mul_sum (range k), mul_sum (range k), ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [hr, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  -- the entries `r l` are far smaller than the base
  have hrb : ∀ l < k, |r l| ≤ (∑ j ∈ s, |c j|) * 2 ^ u + |tgt| := by
    intro l hl
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : (dig W (T j) l : ℤ) < 2 ^ u := by exact_mod_cast dig_lt hW hu (hT j hj) l hl
      have h2 : (2 : ℤ) ^ (u - 1) ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (0 : ℤ) < 2 ^ (u - 1) := by positivity
      rw [abs_le]; constructor <;> omega
    · split_ifs <;> simp
  have hWW : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ', Nat.sub_add_cancel hW]
  have htt : (2 : ℤ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' _ _
  have ht0 : (0 : ℤ) < 2 ^ t := by positivity
  -- hence they agree with the true digits of `v`, which are below `2 ^ (t + 1)`
  have hd : ∀ l < k, 0 ≤ (dig W v.toNat l : ℤ) ∧ (dig W v.toNat l : ℤ) < 2 ^ (t + 1) := fun l hl =>
    ⟨by positivity, by exact_mod_cast dig_lt hW htW hsmall l hl⟩
  have key := digits_eq_zero (B := 2 ^ W) k (fun l => r l + 2 ^ t - dig W v.toNat l) (by
      intro l hl
      have h1 := abs_le.1 (hrb l hl)
      have h2 := hd l hl
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) (by
      have h1 : v = ∑ l ∈ range k, (dig W v.toNat l : ℤ) * ((2 : ℤ) ^ W) ^ l := by
        conv_lhs => rw [← Int.toNat_of_nonneg hnonneg, ← sum_dig W k v.toNat (lt_of_smallDigits hsmall)]
        push_cast; rfl
      simp only [sub_mul (_ + _), sum_sub_distrib]
      rw [← hval, ← h1, sub_self])
  intro l hl
  have h1 : r l + 2 ^ t - dig W v.toNat l = 0 := key l hl
  have h2 := hd l hl
  change |r l| ≤ _
  rw [abs_le]; constructor <;> linarith [h2.1, h2.2]

theorem packed_row {W k u t e : ℕ} {T : ℕ → ℕ} {c : ℕ → ℤ} {tgt : ℤ} (hW : 0 < W) (hu : u ≤ W) (htW : t + 1 ≤ W)
    (he : e < k) (hT : ∀ j < k, smallDigits W k u (T j) = true)
    (hbig : sumTo k (fun j => |c j|) * 2 ^ u + |tgt| + 2 ^ (t + 1) ≤ 2 ^ (W - 1))
    (hnonneg : 0 ≤ rowValue W k u e T c tgt + 2 ^ t * ones W k)
    (hsmall : smallDigits W k (t + 1) (rowValue W k u e T c tgt + 2 ^ t * ones W k).toNat = true) :
    ∀ l < k, |sumTo k (fun j => c j * ((dig W (T j) l : ℤ) - 2 ^ (u - 1))) - (if e = l then tgt else 0)| ≤ 2 ^ t := by
  intro l hl
  rw [sumTo_eq] at hbig ⊢
  exact packed_core (range k) hW hu htW he (fun j hj => hT j (mem_range.1 hj)) hbig
    (by rw [rowValue, sumTo_eq, sumTo_eq]) hnonneg hsmall l hl

/-! ### Only the nonzero coefficients

In the certificate `c j` vanishes unless the equations `j` and `e` share a subspace, so the sums run over the short list
`indices k (share e)`. -/

/-- `∑_{j ∈ J} f j` by plain recursion. -/
def sumOver (J : List ℕ) (f : ℕ → ℤ) : ℤ := List.rec 0 (fun j _ acc => acc + f j) J

/-- The numbers `j < k` with `p j`, in decreasing order. -/
def indices (k : ℕ) (p : ℕ → Bool) : List ℕ := Nat.rec [] (fun j acc => bif p j then j :: acc else acc) k

/-- `p j` for all `j < k`. -/
def allTo (k : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun j acc => p j && acc) k

theorem sumOver_eq {J : List ℕ} (hJ : J.Nodup) (f : ℕ → ℤ) : sumOver J f = ∑ j ∈ J.toFinset, f j := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    rw [List.nodup_cons] at hJ
    rw [List.toFinset_cons, sum_insert (by simpa using hJ.1), ← ih hJ.2, add_comm]; rfl

theorem indices_succ (k : ℕ) (p : ℕ → Bool) :
    indices (k + 1) p = bif p k then k :: indices k p else indices k p := rfl

theorem mem_indices {k : ℕ} {p : ℕ → Bool} {j : ℕ} : j ∈ indices k p ↔ j < k ∧ p j = true := by
  induction k with
  | zero => simp [indices]
  | succ k ih =>
    rw [indices_succ]
    cases h : p k
    · rw [Bool.cond_false, ih]
      refine ⟨fun h' => ⟨by omega, h'.2⟩, fun h' => ⟨lt_of_le_of_ne (by omega) ?_, h'.2⟩⟩
      rintro rfl; simp [h] at h'
    · rw [Bool.cond_true, List.mem_cons, ih]
      refine ⟨?_, fun h' => ?_⟩
      · rintro (rfl | h') <;> [exact ⟨by omega, h⟩; exact ⟨by omega, h'.2⟩]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h'.1 with h1 | h1 <;> [exact .inr ⟨h1, h'.2⟩; exact .inl h1]

theorem nodup_indices (k : ℕ) (p : ℕ → Bool) : (indices k p).Nodup := by
  induction k with
  | zero => simp [indices]
  | succ k ih =>
    rw [indices_succ]
    cases p k
    · exact ih
    · exact List.nodup_cons.2 ⟨fun h => absurd (mem_indices.1 h).1 (lt_irrefl k), ih⟩

theorem allTo_iff {k : ℕ} {p : ℕ → Bool} : allTo k p = true ↔ ∀ j < k, p j = true := by
  induction k with
  | zero => simp [allTo]
  | succ k ih =>
    change (p k && allTo k p) = true ↔ _
    rw [Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

/-- `rowValue` with the sums over the list `J`. -/
def rowValueOn (J : List ℕ) (W k u e : ℕ) (T : ℕ → ℕ) (c : ℕ → ℤ) (tgt : ℤ) : ℤ :=
  sumOver J (fun j => c j * T j) - 2 ^ (u - 1) * sumOver J c * ones W k - tgt * 2 ^ (W * e)

/-- `packed_row` with the sums over a list `J` that contains every index `j < k` with `c j ≠ 0`. -/
theorem packed_row_on {W k u t e : ℕ} {J : List ℕ} {T : ℕ → ℕ} {c : ℕ → ℤ} {tgt : ℤ} (hW : 0 < W) (hu : u ≤ W)
    (htW : t + 1 ≤ W) (he : e < k) (hJ : J.Nodup) (hJk : ∀ j ∈ J, j < k) (hc : ∀ j < k, c j ≠ 0 → j ∈ J)
    (hT : ∀ j ∈ J, smallDigits W k u (T j) = true)
    (hbig : sumOver J (fun j => |c j|) * 2 ^ u + |tgt| + 2 ^ (t + 1) ≤ 2 ^ (W - 1))
    (hnonneg : 0 ≤ rowValueOn J W k u e T c tgt + 2 ^ t * ones W k)
    (hsmall : smallDigits W k (t + 1) (rowValueOn J W k u e T c tgt + 2 ^ t * ones W k).toNat = true) :
    ∀ l < k, |sumTo k (fun j => c j * ((dig W (T j) l : ℤ) - 2 ^ (u - 1))) - (if e = l then tgt else 0)| ≤ 2 ^ t := by
  intro l hl
  have hsub : J.toFinset ⊆ range k := fun j hj => mem_range.2 (hJk j (List.mem_toFinset.1 hj))
  rw [sumTo_eq, ← sum_subset hsub fun j hj hj' => ?_]
  · rw [sumOver_eq hJ] at hbig
    exact packed_core J.toFinset hW hu htW he (fun j hj => hT j (List.mem_toFinset.1 hj)) hbig
      (by rw [rowValueOn, sumOver_eq hJ, sumOver_eq hJ]) hnonneg hsmall l hl
  · rw [not_not.1 fun h => hj' (List.mem_toFinset.2 (hc j (mem_range.1 hj) h)), zero_mul]

/-- `0 ≤ x`, and `smallDigits` holds for it. Taking `x` as an argument lets the kernel compute it once. -/
def smallInt (W k u : ℕ) : ℤ → Bool
  | .ofNat x => smallDigits W k u x
  | .negSucc _ => false

/-- The hypotheses of `packed_row_on` that depend on the row, as one Boolean. -/
def rowCheck (J : List ℕ) (W k u t e : ℕ) (T : ℕ → ℕ) (c : ℕ → ℤ) (tgt : ℤ) : Bool :=
  decide (sumOver J (fun j => |c j|) * 2 ^ u + |tgt| + 2 ^ (t + 1) ≤ 2 ^ (W - 1)) &&
    smallInt W k (t + 1) (rowValueOn J W k u e T c tgt + 2 ^ t * ones W k)

/-- The form used for certificates: `p j` is a quick test that is true whenever `c j ≠ 0`. -/
theorem packed_row_of_check {W k u t e : ℕ} {p : ℕ → Bool} {T : ℕ → ℕ} {c : ℕ → ℤ} {tgt : ℤ} (hW : 0 < W)
    (hu : u ≤ W) (htW : t + 1 ≤ W) (he : e < k) (hp : ∀ j < k, p j = false → c j = 0)
    (hT : allTo k (fun j => smallDigits W k u (T j)) = true)
    (h : rowCheck (indices k p) W k u t e T c tgt = true) :
    ∀ l < k, |sumTo k (fun j => c j * ((dig W (T j) l : ℤ) - 2 ^ (u - 1))) - (if e = l then tgt else 0)| ≤ 2 ^ t := by
  rw [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbig, h⟩ := h
  have h' : 0 ≤ rowValueOn (indices k p) W k u e T c tgt + 2 ^ t * ones W k ∧ smallDigits W k (t + 1)
      (rowValueOn (indices k p) W k u e T c tgt + 2 ^ t * ones W k).toNat = true := by
    generalize rowValueOn (indices k p) W k u e T c tgt + 2 ^ t * ones W k = v at h
    cases v with
    | ofNat x => exact ⟨Int.natCast_nonneg x, h⟩
    | negSucc x => simp [smallInt] at h
  refine packed_row_on hW hu htW he (nodup_indices k p) (fun j hj => (mem_indices.1 hj).1) (fun j hj hcj => ?_)
    (fun j hj => allTo_iff.1 hT j (mem_indices.1 hj).1) hbig h'.1 h'.2
  exact mem_indices.2 ⟨hj, by_contra fun h0 => hcj (hp j hj (by simpa using h0))⟩

/-! ### Entries of `K = J Jᵀ`

Row `e` of `J` has two nonzero blocks, at the subspaces `fst e` and `snd e`, so an entry of `K` is a sum of at most four
inner products of blocks. -/

/-- A sum over all subspaces `x ∈ s` of products of rows with two blocks each. -/
theorem sum_two_blocks {ι α : Type*} [DecidableEq ι] (s : Finset ι) (t : Finset α) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (i' j' : ι) (f g f' g' : α → ℤ) :
    ∑ x ∈ s, ∑ q ∈ t, ((if i = x then f q else 0) + (if j = x then g q else 0)) *
        ((if i' = x then f' q else 0) + (if j' = x then g' q else 0)) =
      (if i = i' then ∑ q ∈ t, f q * f' q else 0) + (if i = j' then ∑ q ∈ t, f q * g' q else 0) +
        ((if j = i' then ∑ q ∈ t, g q * f' q else 0) + (if j = j' then ∑ q ∈ t, g q * g' q else 0)) := by
  have key : ∀ i ∈ s, ∀ (i' : ι) (f f' : α → ℤ),
      ∑ x ∈ s, ∑ q ∈ t, (if i = x then f q else 0) * (if i' = x then f' q else 0) =
        if i = i' then ∑ q ∈ t, f q * f' q else 0 := by
    intro i hi i' f f'
    rw [sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd hi h)]
    by_cases h : i = i'
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [add_mul, mul_add, sum_add_distrib, key i hi, key j hj]
  ring

/-- The same with `sumTo`: `p`, `q` are the block positions of one row, `p'`, `q'` those of the other. -/
theorem sumTo_two_blocks {N M p q : ℕ} (hp : p < N) (hq : q < N) (p' q' : ℕ) (f g f' g' : ℕ → ℤ) :
    sumTo N (fun x => sumTo M fun y => ((if p = x then f y else 0) + (if q = x then g y else 0)) *
        ((if p' = x then f' y else 0) + (if q' = x then g' y else 0))) =
      (if p = p' then sumTo M (fun y => f y * f' y) else 0) + (if p = q' then sumTo M (fun y => f y * g' y) else 0) +
        ((if q = p' then sumTo M (fun y => g y * f' y) else 0) +
          (if q = q' then sumTo M (fun y => g y * g' y) else 0)) := by
  simp only [sumTo_eq]
  exact sum_two_blocks _ _ (mem_range.2 hp) (mem_range.2 hq) p' q' f g f' g'

/-- The inner product of two `n × m` blocks. -/
def blockDot (n m : ℕ) (A B : ℕ → ℕ → ℤ) : ℤ := sumTo n fun a => sumTo m fun c => A a c * B a c

/-- Entry `e, j` of `K`, when equation `e` joins the subspaces `p e` and `q e` and has the blocks `gl e` and `gr e`. -/
def kEntry (n m : ℕ) (p q : ℕ → ℕ) (gl gr : ℕ → ℕ → ℕ → ℤ) (e j : ℕ) : ℤ :=
  (bif Nat.beq (p e) (p j) then blockDot n m (gl e) (gl j) else 0) +
      (bif Nat.beq (p e) (q j) then blockDot n m (gl e) (gr j) else 0) +
    ((bif Nat.beq (q e) (p j) then blockDot n m (gr e) (gl j) else 0) +
      (bif Nat.beq (q e) (q j) then blockDot n m (gr e) (gr j) else 0))

/-- Equations `e` and `j` have a subspace in common. -/
def share (p q : ℕ → ℕ) (e j : ℕ) : Bool :=
  Nat.beq (p e) (p j) || Nat.beq (p e) (q j) || (Nat.beq (q e) (p j) || Nat.beq (q e) (q j))

theorem kEntry_eq_zero {n m : ℕ} {p q : ℕ → ℕ} (gl gr : ℕ → ℕ → ℕ → ℤ) {e j : ℕ} (h : share p q e j = false) :
    kEntry n m p q gl gr e j = 0 := by
  simp only [share, Bool.or_eq_false_iff] at h
  simp [kEntry, h]

namespace Cert

variable {N n m k : ℕ} {C : Cert N n m k}

theorem K_eq_kEntry {p q : ℕ → ℕ} {gl gr : ℕ → ℕ → ℕ → ℤ} (hp : ∀ e : Fin k, (C.fst e : ℕ) = p e)
    (hq : ∀ e : Fin k, (C.snd e : ℕ) = q e) (hgl : ∀ (e : Fin k) a c, C.gl e a c = gl e a c)
    (hgr : ∀ (e : Fin k) a c, C.gr e a c = gr e a c) (e j : Fin k) : C.K e j = kEntry n m p q gl gr e j := by
  have hdot : ∀ A B : ℕ → ℕ → ℤ, ∑ x : Fin n × Fin m, A x.1 x.2 * B x.1 x.2 = blockDot n m A B := fun A B => by
    rw [Fintype.sum_prod_type, blockDot, ← sum_fin_eq_sumTo]
    exact sum_congr rfl fun a _ => sum_fin_eq_sumTo m fun c => A a c * B a c
  have h := sum_two_blocks univ (univ : Finset (Fin n × Fin m)) (mem_univ (C.fst e)) (mem_univ (C.snd e)) (C.fst j)
    (C.snd j) (fun x => gl e x.1 x.2) (fun x => gr e x.1 x.2) (fun x => gl j x.1 x.2) (fun x => gr j x.1 x.2)
  simp only [hdot, Fin.ext_iff, hp, hq] at h
  have hK : C.K e j = ∑ i, ∑ x : Fin n × Fin m, C.G e i x.1 x.2 * C.G j i x.1 x.2 := by
    simp only [Fintype.sum_prod_type]; rfl
  have hG : ∀ (e : Fin k) i a c, C.G e i a c =
      (if p e = i then gl e a c else 0) + (if q e = i then gr e a c else 0) := fun e i a c => by
    simp only [G, Matrix.add_apply, ← hgl, ← hgr, ← hp, ← hq, ← Fin.ext_iff]
    split_ifs <;> rfl
  have hb : ∀ (a b : ℕ) (x : ℤ), (bif Nat.beq a b then x else 0) = if a = b then x else 0 := fun a b x => by
    by_cases hab : a = b <;> simp [hab]
  simp only [hK, hG, h, kEntry, hb]

variable {W u t : ℕ} {T p q : ℕ → ℕ} {gl gr : ℕ → ℕ → ℕ → ℤ}

/-- The bound `Valid.S_le` for a packed matrix `S`. -/
theorem S_le_of_packed (hW : 0 < W) (hu0 : 0 < u) (hu : u ≤ W)
    (hS : ∀ j l : Fin k, C.S j l = (dig W (T j) l : ℤ) - 2 ^ (u - 1))
    (hT : allTo k (fun j => smallDigits W k u (T j)) = true) (hmax : 2 ^ (u - 1) ≤ C.smax) :
    ∀ e l, |C.S e l| ≤ C.smax := by
  intro e l
  have h1 : (dig W (T e) l : ℤ) < 2 ^ u := by exact_mod_cast dig_lt hW hu (allTo_iff.1 hT e e.2) l l.2
  have h2 : (2 : ℤ) ^ u = 2 * 2 ^ (u - 1) := by rw [← pow_succ', Nat.sub_add_cancel hu0]
  have h3 : ((2 ^ (u - 1) : ℕ) : ℤ) ≤ C.smax := by exact_mod_cast hmax
  push_cast at h3
  rw [hS, abs_le]; constructor <;> omega

/-- The field `Valid.inv` from one Boolean for each row. The hypothesis `h` can be proved in pieces. -/
theorem inv_of_packed (hW : 0 < W) (hu : u ≤ W) (htW : t + 1 ≤ W)
    (hp : ∀ e : Fin k, (C.fst e : ℕ) = p e) (hq : ∀ e : Fin k, (C.snd e : ℕ) = q e)
    (hgl : ∀ (e : Fin k) a c, C.gl e a c = gl e a c) (hgr : ∀ (e : Fin k) a c, C.gr e a c = gr e a c)
    (hS : ∀ j l : Fin k, C.S j l = (dig W (T j) l : ℤ) - 2 ^ (u - 1))
    (hT : allTo k (fun j => smallDigits W k u (T j)) = true) (hmax : 2 ^ t ≤ C.rmax)
    (h : ∀ e < k,
      rowCheck (indices k (share p q e)) W k u t e T (kEntry n m p q gl gr e) (2 ^ (2 * C.b + C.s)) = true) :
    ∀ e l, |(C.K * C.S) e l - (if e = l then 2 ^ (2 * C.b + C.s) else 0)| ≤ C.rmax := by
  intro e l
  have h1 := packed_row_of_check hW hu htW e.2 (fun j _ hj => kEntry_eq_zero gl gr hj) hT (h e e.2) l l.2
  rw [← sum_fin_eq_sumTo] at h1
  have h3 : ((2 ^ t : ℕ) : ℤ) ≤ C.rmax := by exact_mod_cast hmax
  push_cast at h3
  simp only [Matrix.mul_apply, K_eq_kEntry hp hq hgl hgr, hS, Fin.ext_iff]
  exact h1.trans h3

end Cert

/-! ### An example

Six equations between four subspaces, one for each pair, with blocks of size `1 × 2`. The matrix `S` is the rounded
inverse of `K`; its rows are the literals in `T`. The kernel evaluates every hypothesis. -/

namespace PackedExample

/-- The subspaces that equation `e` joins, one octal digit each. -/
def p (e : ℕ) : ℕ := dig 3 0o211000 e
def q (e : ℕ) : ℕ := dig 3 0o332321 e

/-- The blocks, one byte for each entry, shifted by 16. -/
def gl (e a c : ℕ) : ℤ := (dig 8 2822875345446368957698284048 (2 * e + (2 * a + c)) : ℤ) - 16
def gr (e a c : ℕ) : ℤ := (dig 8 9626822734088263723027464712 (2 * e + (2 * a + c)) : ℤ) - 16

/-- The rows of `S`, six digits in base `2 ^ 21`, shifted by `2 ^ 8`. -/
def T (j : ℕ) : ℕ := [11074200750098982862301019565457905, 10303468895017736753891793155653964,
  12453405183431634526332631623139655, 9451608736177436887989064654913808, 9938388249489227586040396490211592,
  15617460133803148162820536312791313].getD j 0

/-- Only the fields that `K * S` depends on are meaningful here. -/
def C : Cert 4 1 2 6 where
  D := 1
  X := 0
  fst e := ⟨p e, by revert e; decide +kernel⟩
  snd e := ⟨q e, by revert e; decide +kernel⟩
  b := 4
  gl e := fun a c => gl e a c
  gr e := fun a c => gr e a c
  s := 8
  S := fun j l => (dig 21 (T j) l : ℤ) - 2 ^ 8
  smax := 256
  rmax := 512

theorem T_small : allTo 6 (fun j => smallDigits 21 6 9 (T j)) = true := by decide +kernel

theorem rows : allTo 6 (fun e => rowCheck (indices 6 (share p q e)) 21 6 9 9 e T (kEntry 1 2 p q gl gr e)
    (2 ^ (2 * 4 + 8))) = true := by decide +kernel

theorem S_le : ∀ e l, |C.S e l| ≤ C.smax :=
  Cert.S_le_of_packed (W := 21) (u := 9) (T := T) (by decide) (by decide) (by decide) (fun _ _ => rfl) T_small
    (by decide +kernel)

theorem inv : ∀ e l, |(C.K * C.S) e l - (if e = l then 2 ^ (2 * C.b + C.s) else 0)| ≤ C.rmax :=
  Cert.inv_of_packed (W := 21) (u := 9) (t := 9) (T := T) (p := p) (q := q) (gl := gl) (gr := gr) (by decide)
    (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    T_small (by decide +kernel) (allTo_iff.1 rows)

/-- The hypotheses of `packed_row` itself, for the row `e = 2`. -/
example : ∀ l < 6, |sumTo 6 (fun j => kEntry 1 2 p q gl gr 2 j * ((dig 21 (T j) l : ℤ) - 2 ^ (9 - 1))) -
    (if 2 = l then 65536 else 0)| ≤ 2 ^ 9 :=
  packed_row (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PackedExample

end Orthoplex
