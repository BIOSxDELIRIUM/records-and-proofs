import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import OrthoplexPackings.Defs

/-!
# The orthoplex bound, and the equations that come for free

A projection `P` of rank `n` is sent to `P - (n / m) 1`, a vector of the space `T` of symmetric matrices with trace
zero. For the inner product `tr (A B)` of `T` one has `⟪P - (n / m) 1, Q - (n / m) 1⟫ = tr (P Q) - n ^ 2 / m`, so both
theorems are statements about signs of inner products in a Euclidean space of dimension at most `dimS m`. They rest on
one classical fact, `LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero` in Mathlib: vectors in an open
half-space with pairwise nonpositive inner products are linearly independent.
-/

namespace Orthoplex

open Matrix Module

/-! ### Vectors in a real space `E` with a positive definite form `B`, the inner product -/

section Euclidean

variable {E ι γ : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  {B : LinearMap.BilinForm ℝ E}

/-- Rankin: among more than `dim E + 1` vectors two have a nonnegative inner product. -/
theorem exists_inner_nonneg (hB : B.toQuadraticMap.PosDef) (v : ι → E) (hcard : finrank ℝ E + 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ 0 ≤ B (v i) (v j) := by
  classical
  by_contra! hneg
  obtain ⟨w⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  -- all vectors but `v w` lie in the half-space `B (v w) < 0`, hence they are independent
  have hli : LinearIndependent ℝ fun i : {i // i ≠ w} => v i :=
    B.linearIndependent_of_pairwise_le_zero hB (-B (v w)) _ (fun i => by simpa using hneg w i i.2.symm)
      fun i j hij => (hneg i j (Subtype.coe_injective.ne hij)).le
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at this
  omega

/-- Vectors in groups, one of them distinguished in each group: inner products are negative inside a group, and zero
between different groups unless both vectors are distinguished. If there are at least `dim E` vectors that are not
distinguished, then the distinguished ones are orthogonal to each other, too. -/
theorem inner_extra_eq_zero [Fintype γ] (hB : B.toQuadraticMap.PosDef) (v : ι → E) (comp : ι → γ) (extra : γ → ι)
    (hextra : ∀ c, comp (extra c) = c)
    (hin : ∀ i j, i ≠ j → comp i = comp j → B (v i) (v j) < 0)
    (hout : ∀ i j, comp i ≠ comp j → (i ≠ extra (comp i) ∨ j ≠ extra (comp j)) → B (v i) (v j) = 0)
    (hcard : finrank ℝ E + Fintype.card γ ≤ Fintype.card ι) {a b : γ} (hab : a ≠ b) :
    B (v (extra a)) (v (extra b)) = 0 := by
  classical
  let κ := {i // i ≠ extra (comp i)}
  -- the functional `-∑ c, B (v (extra c))` is positive on every `v k`, `k : κ`, so these vectors are independent
  have hli : LinearIndependent ℝ fun k : κ => v k := by
    refine B.linearIndependent_of_pairwise_le_zero hB (-∑ c, B (v (extra c))) _ (fun k => ?_) fun k l hkl => ?_
    · have h : ∑ c, B (v (extra c)) (v k) = B (v (extra (comp k))) (v k) :=
        Finset.sum_eq_single _ (fun c _ hc => hout _ _ (by rwa [hextra]) (.inr k.2)) (by simp)
      simpa [h] using hin _ _ k.2.symm (hextra _)
    · by_cases h : comp k = comp l
      · exact (hin _ _ (Subtype.coe_injective.ne hkl) h).le
      · exact (hout _ _ h (.inl k.2)).le
  -- there are `card ι - card γ ≥ dim E` of them, so they span `E`
  have hκ : Fintype.card ι = Fintype.card κ + Fintype.card γ := by
    have e : {i // ¬ i ≠ extra (comp i)} ≃ γ :=
      ⟨fun i => comp i, fun c => ⟨extra c, by simp [hextra]⟩, fun i => Subtype.ext (not_not.mp i.2).symm, hextra⟩
    rw [← Fintype.card_congr e, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _)]
  have hspan := hli.span_eq_top_of_card_eq_finrank' (le_antisymm hli.fintype_card_le_finrank (by omega))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan ▸ Submodule.mem_top (x := v (extra a)))
  -- split `v (extra a) = s + t` into the part in group `a` and the rest; `t` is orthogonal to group `a` and to `t`
  let s := ∑ k ∈ Finset.univ.filter fun k : κ => comp k = a, c k • v k
  let t := ∑ k ∈ Finset.univ.filter fun k : κ => comp k ≠ a, c k • v k
  have hst : v (extra a) = s + t := by rw [← hc, Finset.sum_filter_add_sum_filter_not]
  have hs : ∀ j, comp j ≠ a → B s (v j) = 0 := fun j hj => by
    simp only [s, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hout k j (by rw [(Finset.mem_filter.mp hk).2]; exact hj.symm) (.inl k.2), smul_zero]
  have ht : B t t = 0 := by
    have h : ∀ k : κ, comp k ≠ a → B t (v k) = 0 := fun k hk => by
      have := hout (extra a) k (by rw [hextra]; exact hk.symm) (.inr k.2)
      rwa [hst, map_add, LinearMap.add_apply, hs k hk, zero_add] at this
    refine (map_sum (B t) _ _).trans (Finset.sum_eq_zero fun k hk => ?_)
    rw [map_smul, h k (Finset.mem_filter.mp hk).2, smul_zero]
  rw [hst, hB.anisotropic t ht, add_zero]
  exact hs _ (by rw [hextra]; exact hab.symm)

end Euclidean

/-! ### The Euclidean space of symmetric matrices with trace zero -/

variable {m n : ℕ}

/-- The space of symmetric `m × m` matrices with trace zero. -/
def symmTraceZero (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {A | Aᵀ = A ∧ A.trace = 0}
  add_mem' hA hB := ⟨by rw [transpose_add, hA.1, hB.1], by rw [trace_add, hA.2, hB.2, add_zero]⟩
  zero_mem' := ⟨transpose_zero, trace_zero _ _⟩
  smul_mem' c A hA := ⟨by rw [transpose_smul, hA.1], by rw [trace_smul, hA.2, smul_zero]⟩

/-- The inner product `tr (A B)` on symmetric matrices with trace zero. -/
def traceInner (m : ℕ) : LinearMap.BilinForm ℝ (symmTraceZero m) :=
  LinearMap.mk₂ ℝ (fun A B => (A.1 * B.1).trace) (by simp [add_mul]) (by simp) (by simp [mul_add]) (by simp)

theorem traceInner_apply (A B : symmTraceZero m) : traceInner m A B = (A.1 * B.1).trace := rfl

/-- `tr (A B)` is positive definite: `tr (A A)` is the sum of the squares of the entries of `A`. -/
theorem traceInner_posDef : (traceInner m).toQuadraticMap.PosDef := by
  intro A hA
  have h : (traceInner m).toQuadraticMap A = ∑ j, ∑ i, A.1 i j * A.1 i j := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, traceInner_apply]
    nth_rw 1 [← A.2.1]
    rfl
  have h0 : ∀ j, 0 ≤ ∑ i, A.1 i j * A.1 i j := fun j => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine lt_of_le_of_ne (h ▸ Finset.sum_nonneg fun j _ => h0 j) fun h' => hA (Subtype.ext (Matrix.ext fun i j => ?_))
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j).mp (h'.trans h).symm j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp hj i (Finset.mem_univ i))

/-- Symmetric matrices are functions on unordered pairs, a space of dimension `m (m + 1) / 2`; those with trace zero are
a proper subspace, because it does not contain the identity. -/
theorem finrank_symmTraceZero_le (hm : 0 < m) : finrank ℝ (symmTraceZero m) ≤ dimS m := by
  let L : (Sym2 (Fin m) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun f := of fun i j => f s(i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hL : ∀ A : Matrix (Fin m) (Fin m) ℝ, Aᵀ = A → A ∈ LinearMap.range L := fun A hA =>
    ⟨Sym2.lift ⟨A, fun i j => congrFun₂ hA j i⟩, rfl⟩
  have hlt : symmTraceZero m < LinearMap.range L := by
    refine lt_of_le_of_ne (fun A hA => hL A hA.1) fun h => ?_
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).trace = 0 := (h ▸ hL 1 transpose_one : 1 ∈ symmTraceZero m).2
    simp [hm.ne'] at h1
  have h := (Submodule.finrank_lt_finrank_of_lt hlt).trans_le (LinearMap.finrank_range_le L)
  rw [finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right] at h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have : (k + 1 + 1) * (k + 1) = k * (k + 1 + 2) + 2 := by ring
  simp only [dimS, Nat.add_sub_cancel] at h ⊢
  omega

/-- The vector `P - (n / m) 1` of a projection `P` of rank `n`. -/
noncomputable def IsProj.vec {P : Matrix (Fin m) (Fin m) ℝ} (h : IsProj n P) (hm : 0 < m) : symmTraceZero m :=
  ⟨P - ((n : ℝ) / m) • 1, by rw [transpose_sub, transpose_smul, transpose_one, h.symm], by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [h.rank, this]⟩

/-- `⟪P - (n / m) 1, Q - (n / m) 1⟫ = tr (P Q) - n ^ 2 / m`. -/
theorem IsProj.traceInner_vec {P Q : Matrix (Fin m) (Fin m) ℝ} (hP : IsProj n P) (hQ : IsProj n Q) (hm : 0 < m) :
    traceInner m (hP.vec hm) (hQ.vec hm) = (P * Q).trace - (n : ℝ) ^ 2 / m := by
  have : (m : ℝ) ≠ 0 := by positivity
  simp [traceInner_apply, IsProj.vec, sub_mul, mul_sub, hP.rank, hQ.rank]
  field_simp
  ring

/-! ### The two theorems about projections -/

/-- The orthoplex bound of Conway, Hardin and Sloane (Rankin's bound for the vectors `P i - (n / m) 1`): among more than
`dimS m + 1` subspaces two have `tr (P Q) ≥ n ^ 2 / m`, that is, squared chordal distance at most `n (m - n) / m`. -/
theorem upper_bound {m n : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] (P : ι → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, IsProj n (P i)) (hcard : dimS m + 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ (n : ℝ) ^ 2 / m ≤ (P i * P j).trace := by
  have hdim := finrank_symmTraceZero_le hm
  obtain ⟨i, j, hij, h⟩ := exists_inner_nonneg traceInner_posDef (fun i => (hP i).vec hm) (by omega)
  exact ⟨i, j, hij, by simpa [IsProj.traceInner_vec] using h⟩

/-- The simplex bound of Conway, Hardin and Sloane: among `N ≥ 2` subspaces of dimension `n` in `ℝ ^ m` two have
`tr (P Q) ≥ n ^ 2 / m - n (m - n) / (m (N - 1))`, equivalently squared chordal distance at most
`n (m - n) / m * N / (N - 1)`. -/
theorem simplex_bound {m n : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] (P : ι → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, IsProj n (P i)) (hcard : 2 ≤ Fintype.card ι) :
    ∃ i j, i ≠ j ∧
      (n : ℝ) ^ 2 / m - (n : ℝ) * ((m : ℝ) - n) / ((m : ℝ) * ((Fintype.card ι : ℝ) - 1)) ≤
        (P i * P j).trace := by
  classical
  let v : ι → symmTraceZero m := fun i => (hP i).vec hm
  let s : symmTraceZero m := ∑ i, v i
  have hs : 0 ≤ traceInner m s s := by
    by_cases h0 : s = 0
    · simp [h0]
    · simpa [LinearMap.BilinMap.toQuadraticMap_apply] using (traceInner_posDef s h0).le
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hN1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hdiag : ∀ i, traceInner m (v i) (v i) = (n : ℝ) * ((m : ℝ) - n) / m := fun i => by
    rw [IsProj.traceInner_vec, (hP i).idem, (hP i).rank]
    field_simp
  by_contra! hlt
  have hoff : ∀ i j, i ≠ j →
      traceInner m (v i) (v j) < -((n : ℝ) * ((m : ℝ) - n) / ((m : ℝ) * ((Fintype.card ι : ℝ) - 1))) := by
    intro i j hij
    rw [IsProj.traceInner_vec]
    linarith [hlt i j hij]
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  have hrow : ∀ i : ι, ∑ j : ι, traceInner m (v i) (v j) < 0 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
    have herase_card : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have herase_ne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by omega)
    have hsum_lt : ∑ j ∈ Finset.univ.erase i, traceInner m (v i) (v j) <
        ∑ _j ∈ Finset.univ.erase i,
          -((n : ℝ) * ((m : ℝ) - n) / ((m : ℝ) * ((Fintype.card ι : ℝ) - 1))) :=
      Finset.sum_lt_sum_of_nonempty herase_ne fun j hj =>
        hoff i j (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_const, nsmul_eq_mul, herase_card, Nat.cast_sub (by omega), Nat.cast_one] at hsum_lt
    have hcancel :
        ((Fintype.card ι : ℝ) - 1) *
          -((n : ℝ) * ((m : ℝ) - n) / ((m : ℝ) * ((Fintype.card ι : ℝ) - 1))) =
        -((n : ℝ) * ((m : ℝ) - n) / m) := by
      field_simp
    linarith
  have htot : traceInner m s s = ∑ i : ι, ∑ j : ι, traceInner m (v i) (v j) := by
    simp only [s, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  have hneg : traceInner m s s < 0 := by
    rw [htot]
    calc ∑ i : ι, ∑ j : ι, traceInner m (v i) (v j)
        < ∑ _i : ι, (0 : ℝ) := Finset.sum_lt_sum_of_nonempty hne fun i _ => hrow i
      _ = 0 := by simp
  linarith

/-- If the groups given by `comp` have negative inner products inside, zero inner products between a non-extra member
of one group and any member of another, and enough members, then the extra members of different groups are orthogonal
as well. -/
theorem implied_equalities {m n : ℕ} (hm : 0 < m) {ι γ : Type*} [Fintype ι] [Fintype γ]
    (P : ι → Matrix (Fin m) (Fin m) ℝ) (hP : ∀ i, IsProj n (P i)) (comp : ι → γ) (extra : γ → ι)
    (hextra : ∀ c, comp (extra c) = c)
    (hin : ∀ i j, i ≠ j → comp i = comp j → (P i * P j).trace < (n : ℝ) ^ 2 / m)
    (hout : ∀ i j, comp i ≠ comp j → (i ≠ extra (comp i) ∨ j ≠ extra (comp j)) →
      (P i * P j).trace = (n : ℝ) ^ 2 / m)
    (hcard : dimS m + Fintype.card γ ≤ Fintype.card ι) :
    ∀ i j, comp i ≠ comp j → (P i * P j).trace = (n : ℝ) ^ 2 / m := by
  intro i j hij
  by_cases h : i ≠ extra (comp i) ∨ j ≠ extra (comp j)
  · exact hout i j hij h
  push Not at h
  have hdim := finrank_symmTraceZero_le hm
  have key := inner_extra_eq_zero traceInner_posDef (fun i => (hP i).vec hm) comp extra hextra
    (fun i j hne hc => by simpa [IsProj.traceInner_vec] using hin i j hne hc)
    (fun i j hne hc => by simpa [IsProj.traceInner_vec, sub_eq_zero] using hout i j hne hc) (by omega) hij
  rw [← h.1, ← h.2] at key
  simpa [IsProj.traceInner_vec, sub_eq_zero] using key

end Orthoplex
