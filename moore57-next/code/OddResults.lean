import OddDescent
import MooreLower

open Finset LocalCount K4 Km SimpleGraph MooreBand
namespace OddStep

noncomputable def value (m n : ℕ) := graphRamsey (cycleGraph 4) (K m n)

theorem seven {N : ℕ} (lo : 3249 ≤ N) (hi : N ≤ 3251) {b : ℕ} (hb : b ≤ 1)
    (h : Forces (cycleGraph 4) (K 5 (2973+b)) N) :
    Forces (cycleGraph 4) (K 7 (2869+b)) N := by
  have p : Range 5 (2869+b) 52 5 := Or.inl (by omega)
  exact transfer p lo hi (by rwa [show 2869+b+2*52 = 2973+b by omega])

theorem nine {N : ℕ} (lo : 3249 ≤ N) (hi : N ≤ 3251) {b : ℕ} (hb : b ≤ 1)
    (h : Forces (cycleGraph 4) (K 5 (2973+b)) N) :
    Forces (cycleGraph 4) (K 9 (2769+b)) N := by
  have p : Range 7 (2769+b) 50 4 := Or.inr (by omega)
  apply transfer p lo hi
  rw [show 2769+b+2*50 = 2869+b by omega]
  exact seven lo hi hb h

lemma first_five (no : ¬MooreExists 57) : Forces (cycleGraph 4) (K 5 2973) 3249 := by
  have h3 : Arrows 3249 3081 :=
    Classical.byContradiction (fun h => no ((not_arrows_iff_moore 56 (by decide)).mp h))
  exact MooreBand.transfer (by decide) (by decide) (by decide) (by decide) h3

lemma second_five (no : ¬MooreExists 57) : Forces (cycleGraph 4) (K 5 2974) 3250 := by
  have h3 : Arrows 3250 3082 :=
    Classical.byContradiction (fun h => no (NearMoore.of_not_arrows 57 (by decide) h))
  exact MooreBand.transfer (by decide) (by decide) (by decide) (by decide) h3

theorem equivalence {m n N : ℕ} (nlo : N ≤ 3250)
    (valid : 2*(57^2+1)+m*m < 2*n+2*(m*57)+2*m)
    (hi : Forces (cycleGraph 4) (K m n) 3251)
    (other : ¬MooreExists 57 → Forces (cycleGraph 4) (K m n) N) :
    (value m n=3251 ↔ MooreExists 57) ∧ (¬MooreExists 57 → value m n ≤ N) := by
  have cap : ¬MooreExists 57 → value m n ≤ N :=
    fun h => Nat.sInf_le (s:={r | Forces (cycleGraph 4) (K m n) r}) (other h)
  refine ⟨⟨?_,?_⟩,cap⟩
  · intro e
    by_contra h
    have := cap h
    omega
  · intro h
    exact graphRamsey_eq_succ (N:=3250) hi (not_forces_of_moore h m n valid)

theorem seven0 :
    (value 7 2869=3251 ↔ MooreExists 57) ∧ (¬MooreExists 57 → value 7 2869 ≤ 3249) :=
  equivalence (by decide) (by decide)
    (seven (by decide) (by decide) (b:=0) (by decide) first_high)
    (fun h => seven (by decide) (by decide) (b:=0) (by decide) (first_five h))

theorem seven1 :
    (value 7 2870=3251 ↔ MooreExists 57) ∧ (¬MooreExists 57 → value 7 2870 ≤ 3250) :=
  equivalence (by decide) (by decide)
    (seven (by decide) (by decide) (b:=1) (by decide) second_high)
    (fun h => seven (by decide) (by decide) (b:=1) (by decide) (second_five h))

theorem nine0 :
    (value 9 2769=3251 ↔ MooreExists 57) ∧ (¬MooreExists 57 → value 9 2769 ≤ 3249) :=
  equivalence (by decide) (by decide)
    (nine (by decide) (by decide) (b:=0) (by decide) first_high)
    (fun h => nine (by decide) (by decide) (b:=0) (by decide) (first_five h))

theorem nine1 :
    (value 9 2770=3251 ↔ MooreExists 57) ∧ (¬MooreExists 57 → value 9 2770 ≤ 3250) :=
  equivalence (by decide) (by decide)
    (nine (by decide) (by decide) (b:=1) (by decide) second_high)
    (fun h => nine (by decide) (by decide) (b:=1) (by decide) (second_five h))

theorem strip {m n N u : ℕ} (hu : u ≤ 59) (hN : N = 3181+u)
    (cost : N+m.choose 2 < n+m*54)
    (hi : Forces (cycleGraph 4) (K m n) 3251) : N+1 ≤ value m n := by
  have h : ¬ Forces (cycleGraph 4) (K m n) N :=
    strip_any 59 53 u N m n (Nat.Prime.isPrimePow (by norm_num)) (by decide) hu hN cost
  have y : Forces (cycleGraph 4) (K m n) (value m n) :=
    Nat.sInf_mem (s:={M | Forces (cycleGraph 4) (K m n) M}) ⟨_,hi⟩
  by_contra! p
  exact h (y.mono (by omega))

theorem lower_strip :
    3226 ≤ value 7 2869 ∧ 3227 ≤ value 7 2870 ∧
    3219 ≤ value 9 2769 ∧ 3220 ≤ value 9 2770 := by
  exact ⟨strip (u:=44) (N:=3225) (by decide) rfl (by decide)
    (seven (by decide) (by decide) (b:=0) (by decide) first_high),
    strip (u:=45) (N:=3226) (by decide) rfl (by decide)
    (seven (by decide) (by decide) (b:=1) (by decide) second_high),
    strip (u:=37) (N:=3218) (by decide) rfl (by decide)
    (nine (by decide) (by decide) (b:=0) (by decide) first_high),
    strip (u:=38) (N:=3219) (by decide) rfl (by decide)
    (nine (by decide) (by decide) (b:=1) (by decide) second_high)⟩

theorem gaps : value 7 2869 ≠ 3250 ∧ value 9 2769 ≠ 3250 := by
  by_cases h : MooreExists 57
  · have a := seven0.1.mpr h
    have b := nine0.1.mpr h
    omega
  · have a := seven0.2 h
    have b := nine0.2 h
    omega

#print axioms seven0
#print axioms seven1
#print axioms nine0
#print axioms nine1
#print axioms lower_strip
#print axioms gaps
end OddStep
