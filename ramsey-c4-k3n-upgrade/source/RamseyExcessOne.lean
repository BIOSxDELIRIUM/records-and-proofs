import RamseyC4K3_Sharp
import RamseyC4K3_MooreHoffmanSingletonTheorem

/-!
# Excess one for diameter two

A regular graph of degree k ≥ 5 and girth at least five cannot have k²+2 vertices.
Its unique missing distance-two vertex in each row would give an involution P.
The two signs of P force the incompatible squares 4k+1 and 4k−7.
-/

namespace ExcessOne
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On the range of E the quadratic has two roots.  Taking the trace of
the projector onto the positive root forces an integral square whenever
the two roots cannot have equal multiplicities. -/
lemma trace_square {A E : Matrix V V ℝ} {d : ℝ} {D e f : ℤ}
    (hD : (D : ℝ) = 4*d+1) (hpos : 0 < 4*d+1)
    (hEE : E * E = E) (hEA : E * A = A * E)
    (hquad : A * A * E = d • E - A * E)
    (he : 2 * E.trace = (e : ℝ))
    (hf : 4 * (A * E).trace + (e : ℝ) = (f : ℝ))
    (hn : f ≠ 0) : ∃ a : ℕ, (a : ℤ)^2 = D := by
  obtain ⟨s,hs,hsq⟩ : ∃ s : ℝ, 0 < s ∧ s^2 = 4*d+1 :=
    ⟨_, Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩
  have hBE : (A * E) * E = A * E := by rw [Matrix.mul_assoc, hEE]
  have hEB : E * (A * E) = A * E := by rw [← Matrix.mul_assoc, hEA, hBE]
  have hBB : (A * E) * (A * E) = d • E - A * E := by
    rw [Matrix.mul_assoc, hEB, ← Matrix.mul_assoc, hquad]
  obtain ⟨B,hB⟩ : ∃ B : Matrix V V ℝ, B = A * E + ((1+s)/2) • E := ⟨_,rfl⟩
  have hprod : B * B = s • B := by
    rw [hB, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hBB, hBE, hEB, hEE]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-E i j / 4) * hsq
  have hidem : (s⁻¹ • B) * (s⁻¹ • B) = s⁻¹ • B := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hprod, inv_smul_smul₀ hs.ne']
  obtain ⟨m,hm⟩ := HoffmanSingleton.trace_idem _ hidem
  rw [Matrix.trace_smul, hB, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hm
  have hm' : (A * E).trace + (1+s)/2 * E.trace = s*m := by
    rw [← hm, mul_inv_cancel_left₀ hs.ne']
  have hlin : s * (4 * (m : ℝ) - e) = f := by
    linear_combination -4 * hm' + (1+s) * he + hf
  have heq : D * (4 * (m : ℤ) - e)^2 = f^2 := by
    have hreal : (D : ℝ) * (4 * (m : ℝ) - e)^2 = (f : ℝ)^2 := by
      rw [← hlin, mul_pow, hsq, hD]
    exact_mod_cast hreal
  have hne : 4 * (m : ℤ) - e ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at heq
    exact pow_ne_zero 2 hn heq.symm
  have hdiv : (4 * (m : ℤ) - e)^2 ∣ f^2 := ⟨D, by rw [← heq, mul_comm]⟩
  obtain ⟨u,hu⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdiv
  refine ⟨u.natAbs, ?_⟩
  rw [Int.natAbs_sq]
  apply mul_right_cancel₀ (pow_ne_zero 2 hne)
  rw [heq, hu]
  ring

lemma incompatible (k a b : ℕ) (hk : 5 ≤ k)
    (ha : (a : ℤ)^2 = 4*k+1) (hb : (b : ℤ)^2 = 4*k-7) : False := by
  have ha' : a^2 = 4*k+1 := by exact_mod_cast ha
  have hb' : b^2+7 = 4*k := by
    have : (b : ℤ)^2 + 7 = 4*k := by omega
    exact_mod_cast this
  have hbig : 4 ≤ b := by
    by_contra! hn
    have := Nat.pow_le_pow_left (show b ≤ 3 by omega) 2
    omega
  have hle : a ≤ b := by
    by_contra! hn
    have hm := Nat.pow_le_pow_left (show b+1 ≤ a by omega) 2
    rw [show (b+1)^2=b^2+2*b+1 by ring] at hm
    omega
  have := Nat.pow_le_pow_left hle 2
  omega

/-- Excess-one matrix obstruction. P swaps mutually far vertices. -/
lemma matrix_no_excess {A J P : Matrix V V ℝ} {k : ℕ} (hk : 5 ≤ k)
    (hV : (Fintype.card V : ℝ) = (k : ℝ)^2+2)
    (hAJ : A*J = (k : ℝ) • J) (hJA : J*A = (k : ℝ) • J)
    (hJJ : J*J = ((k : ℝ)^2+2) • J)
    (hPP : P*P = 1) (hPJ : P*J = J) (hJP : J*P = J)
    (hPA : P*A = A*P)
    (hAA : A*A = ((k : ℝ)-1) • (1 : Matrix V V ℝ) - A + J - P)
    (htA : A.trace = 0) (htJ : J.trace = (k : ℝ)^2+2)
    (htP : P.trace = 0) (htAP : (A*P).trace = 0) : False := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < (k : ℝ)^2 + 2 := by positivity
  obtain ⟨E,hE⟩ : ∃ E : Matrix V V ℝ, E = (1/2 : ℝ) • (1-P) := ⟨_,rfl⟩
  have hEA : E*A = A*E := by
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hPA]
  have hPE : P*E = -E := by
    rw [hE, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hPP, ← neg_sub,
      smul_neg]
  have hEE : E*E = E := by
    conv => lhs; lhs; rw [hE]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hPE, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hJE : J*E = 0 := by
    rw [hE, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hJP, sub_self, smul_zero]
  have hEJ : E*J = 0 := by
    rw [hE, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hPJ, sub_self, smul_zero]
  have hquadE : A*A*E = (k : ℝ) • E - A*E := by
    rw [hAA, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, hJE, hPE, add_zero, sub_smul, one_smul]
    abel
  have htraceE : 2 * E.trace = (((k : ℤ)^2 + 2 : ℤ) : ℝ) := by
    rw [hE, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, hV, htP, smul_eq_mul]
    push_cast
    ring
  have htAE : (A*E).trace = 0 := by
    rw [hE, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_sub, htA, htAP, sub_zero, smul_zero]
  obtain ⟨a,ha⟩ := trace_square (D:=4*(k:ℤ)+1) (f:=(k:ℤ)^2+2)
    (by push_cast; ring) (by linarith) hEE hEA hquadE htraceE
    (by rw [htAE]; ring) (by positivity)
  -- Remove the constant vector from the positive eigenspace.
  obtain ⟨T,hT⟩ : ∃ T : Matrix V V ℝ, T = ((k : ℝ)^2+2)⁻¹ • J := ⟨_,rfl⟩
  have hTT : T*T = T := by
    rw [hT, Matrix.smul_mul, Matrix.mul_smul, hJJ, inv_smul_smul₀ hnk.ne']
  have hJT : J*T = J := by
    rw [hT, Matrix.mul_smul, hJJ, inv_smul_smul₀ hnk.ne']
  have hPT : P*T = T := by rw [hT, Matrix.mul_smul, hPJ]
  have hTE : T*E = 0 := by rw [hT, Matrix.smul_mul, hJE, smul_zero]
  have hET : E*T = 0 := by rw [hT, Matrix.mul_smul, hEJ, smul_zero]
  have hTA : T*A = A*T := by rw [hT, Matrix.smul_mul, Matrix.mul_smul, hJA, hAJ]
  have htT : T.trace = 1 := by
    rw [hT, Matrix.trace_smul, htJ, smul_eq_mul, inv_mul_cancel₀ hnk.ne']
  have htAT : (A*T).trace = k := by
    rw [hT, Matrix.mul_smul, hAJ, Matrix.trace_smul, Matrix.trace_smul, htJ,
      smul_eq_mul, smul_eq_mul]
    field_simp
  obtain ⟨F,hF⟩ : ∃ F : Matrix V V ℝ, F = 1 - E - T := ⟨_,rfl⟩
  have hFA : F*A = A*F := by
    rw [hF, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hEA, hTA,
      Matrix.one_mul, Matrix.mul_one]
  have hFF : F*F = F := by
    rw [hF]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEE, hET, hTE, hTT]
    abel
  have hJF : J*F = 0 := by
    rw [hF, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, hJE, hJT, sub_zero, sub_self]
  have hPF : P*F = F := by
    rw [hF, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, hPE, hPT, hE]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hquadF : A*A*F = ((k : ℝ)-2) • F - A*F := by
    rw [hAA, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, hJF, hPF, add_zero, sub_smul, sub_smul, one_smul, two_smul]
    abel
  have htraceF : 2 * F.trace = (((k : ℤ)^2 : ℤ) : ℝ) := by
    rw [hF, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, hV, htT]
    push_cast at htraceE ⊢
    linarith
  have htAF : (A*F).trace = -(k : ℝ) := by
    rw [hF, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub,
      htA, htAE, htAT, sub_zero, zero_sub]
  have hne : (k : ℤ)^2 - 4*k ≠ 0 := by
    rw [sq, ← sub_mul, mul_ne_zero_iff]
    constructor <;> omega
  obtain ⟨b,hb⟩ := trace_square (D:=4*(k:ℤ)-7) (f:=(k:ℤ)^2-4*k)
    (by push_cast; ring) (by linarith) hFF hFA hquadF htraceF
    (by rw [htAF]; push_cast; ring) hne
  exact incompatible k a b hk ha hb

/-- A symmetric zero-one matrix with exactly one unit per row is an involution. -/
lemma involution {P : Matrix V V ℝ} (hs : ∀ i j, P i j = P j i)
    (hb : ∀ i j, P i j = 0 ∨ P i j = 1)
    (hrows : ∀ i, ∑ j, P i j = 1) : P*P = 1 := by
  classical
  have hex : ∀ i, ∃ x, ∀ j, P i j = if x = j then 1 else 0 := by
    intro i
    have hc : ((univ : Finset V).filter (fun j => P i j = 1)).card = 1 := by
      have hr : ∑ j, (if P i j = 1 then (1 : ℝ) else 0) = 1 := by
        refine Eq.trans ?_ (hrows i)
        apply sum_congr rfl
        intro j _
        rcases hb i j with h|h <;> simp [h]
      rw [sum_boole] at hr
      exact_mod_cast hr
    obtain ⟨x,hx⟩ := card_eq_one.mp hc
    refine ⟨x, fun j => ?_⟩
    have hiff : P i j = 1 ↔ j = x := by
      have hmem := congrArg (fun s : Finset V => j ∈ s) hx
      simpa using hmem
    by_cases h : x = j
    · rw [ite_eq_left h]; exact hiff.mpr h.symm
    · rw [ite_eq_right h]
      exact (hb i j).resolve_right (fun he => h (hiff.mp he).symm)
  choose f hf using hex
  have hinv (i : V) : f (f i) = i := by
    by_contra h
    have := hs (f i) i
    rw [hf, hf, ite_eq_right h, ite_eq_left rfl] at this
    exact zero_ne_one this
  ext i j
  rw [Matrix.mul_apply]
  simp only [hf i, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [hf, hinv, Matrix.one_apply]

end ExcessOne

open ExcessOne Finset in
/-- No k-regular graph of girth at least five has exactly k²+2 vertices for k ≥ 5. -/
theorem no_excess_one_of_five (k : ℕ) (hk : 5 ≤ k) : ¬ RegularGirth5 k (k*k+2) := by
  classical
  rintro ⟨G,hreg,htri,hC4⟩
  let V := Fin (k*k+2)
  have hV : (Fintype.card V : ℝ) = (k : ℝ)^2+2 := by simp [V,sq]
  have hdeg : ∀ i : V, (univ.filter (fun j => G.Adj i j)).card = k := by
    intro i
    exact (card_nb_eq_ncard G i).trans (hreg i)
  obtain ⟨A,hA⟩ : ∃ A : Matrix V V ℝ, ∀ i j, A i j = if G.Adj i j then 1 else 0 :=
    ⟨fun i j => if G.Adj i j then 1 else 0, fun _ _ => rfl⟩
  obtain ⟨J,hJ⟩ : ∃ J : Matrix V V ℝ, ∀ i j, J i j = 1 :=
    ⟨fun _ _ => 1, fun _ _ => rfl⟩
  have hAJ : A*J = (k : ℝ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hA, hJ, mul_one, sum_boole]
    rw [hdeg]
  have hJA : J*A = (k : ℝ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hA, hJ, one_mul, mul_one,
      G.adj_comm _ j, sum_boole]
    rw [hdeg]
  have hJJ : J*J = ((k : ℝ)^2+2) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hJ, mul_one, sum_const, card_univ,
      nsmul_eq_mul, hV]
  have hcn : ∀ i j, (A*A) i j = ((univ.filter (fun z => G.Adj i z ∧ G.Adj z j)).card : ℝ) := by
    intro i j
    rw [Matrix.mul_apply, ← sum_boole]
    refine sum_congr rfl fun z _ => ?_
    rw [hA, hA]
    by_cases h1 : G.Adj i z <;> by_cases h2 : G.Adj z j <;> simp [h1,h2]
  obtain ⟨P,hP⟩ : ∃ P : Matrix V V ℝ,
      P = ((k : ℝ)-1) • (1 : Matrix V V ℝ) - A + J - A*A := ⟨_,rfl⟩
  have hdiag : ∀ i, P i i = 0 := by
    intro i
    have h : (univ.filter (fun z => G.Adj i z ∧ G.Adj z i)) =
        univ.filter (fun z => G.Adj i z) := by
      ext z
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.1,fun h => ⟨h,h.symm⟩⟩
    rw [hP, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, hA, hJ, hcn, h, hdeg, ite_eq_right G.irrefl]
    ring
  have hedge : ∀ i j, G.Adj i j → P i j = 0 := by
    intro i j hij
    have h : (univ.filter (fun z => G.Adj i z ∧ G.Adj z j)) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro z - ⟨h1,h2⟩
      exact htri i z j h1 h2 hij.symm
    rw [hP, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_ne hij.ne, hA, hJ, hcn, h, card_empty, ite_eq_left hij]
    simp
  have hbool : ∀ i j, P i j = 0 ∨ P i j = 1 := by
    intro i j
    by_cases he : i = j
    · exact Or.inl (he ▸ hdiag i)
    by_cases hij : G.Adj i j
    · exact Or.inl (hedge _ _ hij)
    have h : (univ.filter (fun z => G.Adj i z ∧ G.Adj z j)).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      rw [mem_filter] at hx hy
      by_contra hn
      exact hC4 i x j y he hn hx.2.1 hx.2.2 hy.2.2.symm hy.2.1.symm
    rw [hP, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_ne he, hA, hJ, hcn, ite_eq_right hij]
    rcases Nat.eq_zero_or_pos (univ.filter (fun z => G.Adj i z ∧ G.Adj z j)).card with hz|hz
    · simp [hz]
    · have heq : (univ.filter (fun z => G.Adj i z ∧ G.Adj z j)).card = 1 := by omega
      simp [heq]
  have hsym : ∀ i j, P i j = P j i := by
    intro i j
    have hAs : ∀ i j, A i j = A j i := by
      intro i j
      rw [hA, hA, G.adj_comm]
    have hsq : (A*A) i j = (A*A) j i := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun z _ => ?_
      rw [hAs i z, hAs z j, mul_comm]
    simp only [hP, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hJ, smul_eq_mul,
      Matrix.one_apply, hsq, hAs i j, eq_comm (a := i) (b := j)]
  have hPJ : P*J = J := by
    rw [hP, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, hAJ, hJJ, Matrix.mul_smul, hAJ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hrows : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have h := congrFun (congrFun hPJ i) i
    simpa only [Matrix.mul_apply,hJ,mul_one] using h
  have hJP : J*P = J := by
    ext i j
    simp only [Matrix.mul_apply,hJ,one_mul]
    simp_rw [fun z => hsym z j]
    exact hrows j
  have hPA : P*A = A*P := by
    rw [hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hAJ, hJA, Matrix.mul_assoc]
  have hAA : A*A = ((k : ℝ)-1) • (1 : Matrix V V ℝ) - A + J - P := by
    rw [hP, sub_sub_cancel]
  have htA : A.trace = 0 := by
    rw [Matrix.trace]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, hA, ite_eq_right G.irrefl]
  have htJ : J.trace = (k : ℝ)^2 + 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, hJ, sum_const, card_univ, nsmul_eq_mul, mul_one, hV]
  have htP : P.trace = 0 := by
    rw [Matrix.trace]
    exact sum_eq_zero fun i _ => hdiag i
  have htAP : (A*P).trace = 0 := by
    rw [Matrix.trace]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply,Matrix.mul_apply]
    refine sum_eq_zero fun j _ => ?_
    by_cases hij : G.Adj i j
    · rw [hedge j i hij.symm, mul_zero]
    · rw [hA, ite_eq_right hij, zero_mul]
  exact matrix_no_excess hk hV hAJ hJA hJJ (involution hsym hbool hrows) hPJ hJP hPA hAA
    htA htJ htP htAP

theorem no_excess_one (k : ℕ) (hk : 7 ≤ k) : ¬ RegularGirth5 k (k*k+2) :=
  no_excess_one_of_five k (by omega)
