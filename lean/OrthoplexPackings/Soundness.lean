import OrthoplexPackings.Assemble
import OrthoplexPackings.Check

/-! # Why these computations are enough

`Checks.valid`: a `PackedCert` that passes the checks is a valid certificate.
`Checks.packing`: together with the checks of the groups it gives a packing. -/

namespace Orthoplex

open Finset Matrix

/-! ### The inner product of two rows takes one multiplication -/

theorem digSum_eq (w q x : ℕ) : digSum w q x = ∑ l ∈ range q, dig w x l := by
  induction q with
  | zero => rfl
  | succ q ih => rw [sum_range_succ, ← ih]; rfl

theorem abs_entry_le {h q x l : ℕ} (hx : isRow h q x = true) (hl : l < q) : |entry h x l| ≤ 2 ^ h := by
  have h1 : (dig (2 * h + 10) x l : ℤ) < 2 ^ (h + 1) := by exact_mod_cast dig_lt (by omega) (by omega) hx l hl
  rw [pow_succ] at h1
  rw [entry, abs_le]; constructor <;> linarith [Int.natCast_nonneg (dig (2 * h + 10) x l)]

/-- The product of a number with the digits `a i` and a number with the digits `dig w y i` in reversed order. -/
theorem mul_reversed {w M y q : ℕ} {a : ℕ → ℕ} (ha : ∀ i ≤ q, a i ≤ M) (hy : ∀ i ≤ q, dig w y i ≤ M) :
    ∃ low high, (∑ i ∈ range (q + 1), a i * (2 ^ w) ^ i) * reversed w (q + 1) y =
        low + (2 ^ w) ^ q * (∑ i ∈ range (q + 1), a i * dig w y i + 2 ^ w * high) ∧
      low ≤ (q + 1) * M ^ 2 * ∑ i ∈ range q, (2 ^ w) ^ i := by
  induction q with
  | zero => exact ⟨0, 0, by simp [reversed], by simp⟩
  | succ q ih =>
    obtain ⟨low, high, h, hl⟩ := ih (fun i hi => ha i (by omega)) (fun i hi => hy i (by omega))
    set F := ∑ i ∈ range (q + 1), a i * (2 ^ w) ^ i
    have hF : F ≤ M * ∑ i ∈ range (q + 1), (2 ^ w) ^ i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (ha i (by have := mem_range.1 hi; omega))
    have hO : ∑ i ∈ range (q + 1), (2 ^ w) ^ i = 2 ^ w * ∑ i ∈ range q, (2 ^ w) ^ i + 1 := by
      rw [sum_range_succ', mul_sum]; simp [pow_succ']
    refine ⟨2 ^ w * low + dig w y (q + 1) * F, high + a (q + 1) * reversed w (q + 1) y, ?_, ?_⟩
    · rw [show reversed w (q + 1 + 1) y = reversed w (q + 1) y <<< w + dig w y (q + 1) from rfl, Nat.shiftLeft_eq,
        sum_range_succ, sum_range_succ _ (q + 1)]
      calc _ = 2 ^ w * (F * reversed w (q + 1) y) + dig w y (q + 1) * F +
            a (q + 1) * (2 ^ w) ^ (q + 1) * (reversed w (q + 1) y * 2 ^ w + dig w y (q + 1)) := by ring
        _ = _ := by rw [h]; ring
    · have h1 := Nat.mul_le_mul (hy _ le_rfl) hF
      have h2 := Nat.mul_le_mul_left (2 ^ w) hl
      calc _ ≤ 2 ^ w * ((q + 1) * M ^ 2 * ∑ i ∈ range q, (2 ^ w) ^ i) + M * (M * ∑ i ∈ range (q + 1), (2 ^ w) ^ i) :=
            add_le_add h2 h1
        _ ≤ _ := by rw [hO]; nlinarith [Nat.zero_le (M ^ 2)]

/-- `rowDot` is the inner product. -/
theorem rowDot_eq {h q x y : ℕ} (hq : 0 < q) (hq' : q ≤ 128) (hx : isRow h q x = true) (hy : isRow h q y = true) :
    rowDot h q x y = ∑ l ∈ range q, entry h x l * entry h y l := by
  have hxl := fun l hl => dig_lt (by omega) (by omega) hx l hl
  have hyl := fun l hl => dig_lt (by omega) (by omega) hy l hl
  have key : dig (2 * h + 10) (x * reversed (2 * h + 10) q y) (q - 1) =
      ∑ l ∈ range q, dig (2 * h + 10) x l * dig (2 * h + 10) y l := by
    conv_lhs => rw [← sum_dig _ _ _ (lt_of_smallDigits hx)]
    obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    obtain ⟨low, high, e, hl⟩ := mul_reversed (q := q) (M := 2 ^ (h + 1)) (fun i hi => (hxl i (by omega)).le)
      fun i hi => (hyl i (by omega)).le
    have hB : (q + 1) * (2 ^ (h + 1)) ^ 2 < 2 ^ (2 * h + 10) := by
      have h1 : (2 ^ (h + 1)) ^ 2 * 2 ^ 8 = 2 ^ (2 * h + 10) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      have h2 : 0 < (2 ^ (h + 1)) ^ 2 := by positivity
      nlinarith
    have hd : ∑ i ∈ range (q + 1), dig (2 * h + 10) x i * dig (2 * h + 10) y i ≤ (q + 1) * (2 ^ (h + 1)) ^ 2 :=
      (sum_le_card_nsmul _ _ ((2 ^ (h + 1)) ^ 2) fun i hi => by
        have hi := mem_range.1 hi
        rw [pow_two]; exact Nat.mul_le_mul (hxl i hi).le (hyl i hi).le).trans (by simp)
    have hlow : low < (2 ^ (2 * h + 10)) ^ q := by
      have h1 := geom_sum_mul_add (2 ^ (2 * h + 10) - 1) q
      rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h1
      rw [← h1, mul_comm _ (_ - 1)]
      exact Nat.lt_succ_of_le (hl.trans (Nat.mul_le_mul_right _ (by omega)))
    rw [e, Nat.add_sub_cancel, dig_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd.trans_lt hB)]
  rw [rowDot, key, digSum_eq, digSum_eq]
  simp only [entry, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ### Blocks -/

/-- The sum over a block of `n` rows and `m` columns, written as a single sum. -/
theorem sumTo_sumTo (n m : ℕ) (f : ℕ → ℤ) :
    sumTo n (fun a => sumTo m fun c => f (m * a + c)) = ∑ i ∈ range (n * m), f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ← ih, mul_comm n m, ← sumTo_eq m]; rfl

theorem index_lt {n m : ℕ} (a : Fin n) (c : Fin m) : m * a + c < n * m := by
  have h := Nat.mul_le_mul_left m a.2
  rw [Nat.mul_succ, mul_comm m n] at h
  omega

/-- To prove `P e` for all `e < k`, treat blocks of `c` consecutive numbers separately. -/
theorem forall_of_blocks {k : ℕ} {P : ℕ → Prop} (c r : ℕ) (hk : k ≤ c * r)
    (h : ∀ i < r, ∀ j < c, c * i + j < k → P (c * i + j)) : ∀ e < k, P e := by
  intro e he
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk; omega
  have h1 := h (e / c) (Nat.div_lt_of_lt_mul (he.trans_le hk)) (e % c) (Nat.mod_lt e hc)
  rw [Nat.div_add_mod] at h1
  exact h1 he

namespace PackedCert

variable {N n m k : ℕ} {d : PackedCert N n m k}

/-! ### The formulas for the kernel are correct -/

theorem Checks.ip_eq (hd : d.Checks) (i j : Fin N) (a b : Fin n) :
    (d.toCert.X i * (d.toCert.X j)ᵀ) a b = d.ip i j a b := by
  rw [ip, rowDot_eq hd.m_pos (hd.m_le.trans (by norm_num)) (hd.centre _ (index_lt i a)) (hd.centre _ (index_lt j b)),
    Matrix.mul_apply, sum_range]
  rfl

theorem Checks.tr4_eq (hd : d.Checks) (i j : Fin N) : d.toCert.tr4 i j = d.tr4 i j := by
  simp only [Cert.tr4, hd.ip_eq, tr4, ← sum_fin_eq_sumTo, pow_two]

theorem Checks.grad5_eq (hd : d.Checks) (i j : Fin N) (a : Fin n) (c : Fin m) :
    d.toCert.grad5 i j a c = d.grad5 i j a c := by
  have h : d.toCert.grad5 i j = (2 : ℤ) • (d.toCert.X i * (d.toCert.X j)ᵀ *
      (((d.D : ℤ) ^ 2) • d.toCert.X j - (d.toCert.X i * (d.toCert.X j)ᵀ)ᵀ * d.toCert.X i)) := by
    rw [Cert.grad5, Matrix.mul_assoc _ (d.toCert.X j), Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc (d.toCert.X j)]
    rfl
  simp only [h, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.mul_apply (N := d.toCert.X i),
    Matrix.mul_apply (N := (d.D : ℤ) ^ 2 • d.toCert.X j - _), Matrix.transpose_apply (d.toCert.X i * _), hd.ip_eq,
    grad5, z, ← sum_fin_eq_sumTo]
  rfl

theorem Checks.kEntry_eq (hd : d.Checks) (e j : Fin k) : d.toCert.K e j = d.kEntry e j := by
  have h : ∀ {i i' : ℕ}, i < 2 * k → i' < 2 * k → blockDot n m (fun a c => d.g i (m * a + c))
      (fun a c => d.g i' (m * a + c)) = d.dot i i' := fun hi hi' => by
    rw [dot, rowDot_eq (Nat.mul_pos hd.n_pos hd.m_pos) (Nat.mul_le_mul hd.n_le hd.m_le) (hd.jacobian _ hi)
      (hd.jacobian _ hi')]
    exact sumTo_sumTo n m fun l => d.g _ l * d.g _ l
  have he := e.2
  have hj := j.2
  rw [Cert.K_eq_kEntry (p := d.p) (q := d.q) (gl := fun e a c => d.g (2 * e) (m * a + c))
    (gr := fun e a c => d.g (2 * e + 1) (m * a + c)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl]
  rw [Orthoplex.kEntry, kEntry, h (by omega) (by omega), h (by omega) (by omega), h (by omega) (by omega),
    h (by omega) (by omega)]

/-! ### The two results -/

/-- A certificate that passes all checks is valid. -/
theorem Checks.valid (hd : d.Checks) : d.toCert.Valid where
  n_le := hd.n_le
  m_pos := hd.m_pos
  m_le := hd.m_le
  D_pos := hd.D_pos
  ne e h := (d.lt e e.2).1.ne (congrArg Fin.val h)
  entry i a c := by rw [Int.abs_eq_natAbs]; exact_mod_cast hd.le_D i i.2 a a.2 c c.2
  gram i a b := by
    rw [Matrix.sub_apply, hd.ip_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Fin.ext_iff, Int.abs_eq_natAbs]
    exact_mod_cast hd.gram i i.2 a a.2 b b.2
  resid e := by rw [hd.tr4_eq, Int.abs_eq_natAbs]; exact_mod_cast (hd.equation e e.2).1
  gradl e a c := by rw [hd.grad5_eq, Int.abs_eq_natAbs]; exact_mod_cast ((hd.equation e e.2).2 a a.2 c c.2).1
  gradr e a c := by rw [hd.grad5_eq, Int.abs_eq_natAbs]; exact_mod_cast ((hd.equation e e.2).2 a a.2 c c.2).2
  gl_le e a c := abs_entry_le (hd.jacobian _ (by have := e.2; omega)) (index_lt a c)
  gr_le e a c := abs_entry_le (hd.jacobian _ (by have := e.2; omega)) (index_lt a c)
  S_le := Cert.S_le_of_packed (hd.digits.1.trans_le hd.digits.2.1) hd.digits.1 hd.digits.2.1 (fun _ _ => rfl) hd.inverse
    le_rfl
  inv e l := by
    have h := packed_row_of_check (hd.digits.1.trans_le hd.digits.2.1) hd.digits.2.1 hd.digits.2.2 e.2 (fun j _ hj => by
      simp only [share, Bool.or_eq_false_iff] at hj
      simp [kEntry, hj]) hd.inverse (hd.row e e.2) l l.2
    rw [← sum_fin_eq_sumTo] at h
    simp only [Matrix.mul_apply, hd.kEntry_eq, Fin.ext_iff]
    exact h.trans_eq (Nat.cast_pow 2 d.t).symm
  small_inv := hd.small_inv
  small_round := hd.small_round
  small_step := hd.small_step

theorem tr4_comm (C : Cert N n m k) (i j : Fin N) : C.tr4 i j = C.tr4 j i := by
  have h : C.X j * (C.X i)ᵀ = (C.X i * (C.X j)ᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Cert.tr4, Cert.tr4, h, sum_comm]; rfl

/-- The packing that a certificate describes. -/
theorem Checks.packing (hd : d.Checks) {sizes : List ℕ} {idx : ℕ → ℕ → ℕ} (hg : d.Groups sizes idx) :
    ∃ P : Fin N → Matrix (Fin m) (Fin m) ℝ, (∀ i, IsProj n (P i)) ∧
      ∀ i j, i ≠ j → (P i * P j).trace ≤ (n : ℝ) ^ 2 / m := by
  refine packing_of_cert d.toCert hd.valid (fun i => ⟨groupOf sizes i, hg.group_lt i i.2⟩)
    (fun c => ⟨lastOf sizes c, (hg.last c c.2).1⟩) (fun c => Fin.ext (hg.last c c.2).2) hg.count ?_ ?_
  · intro i j hij he
    simp only [ne_eq, Fin.ext_iff] at hij he
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · obtain ⟨h1, h2, h3⟩ := hg.cover j j.2 i h ⟨hij, he⟩
      exact ⟨⟨_, h1⟩, .inl ⟨Fin.ext h2, Fin.ext h3⟩⟩
    · exact absurd (congrArg _ h) hij
    · obtain ⟨h1, h2, h3⟩ := hg.cover i i.2 j h ⟨Ne.symm hij, he.symm⟩
      exact ⟨⟨_, h1⟩, .inr ⟨Fin.ext h2, Fin.ext h3⟩⟩
  · intro i j hij hc
    simp only [Fin.ext_iff] at hc
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · rw [tr4_comm, hd.tr4_eq]; exact hg.inside j j.2 i h hc.symm
    · rw [hd.tr4_eq]; exact hg.inside i i.2 j h hc

end PackedCert

end Orthoplex
