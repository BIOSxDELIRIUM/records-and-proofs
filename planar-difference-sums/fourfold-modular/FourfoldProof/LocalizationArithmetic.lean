module
public import FourfoldProof.FivefoldArithmetic
@[expose] public section
namespace LocalizationArithmetic
open FivefoldArithmetic

/-- Rational lower and upper bounds certified by integer square comparisons. -/
theorem sqrt_k_lower_square (k : Int) (hk : 810 ≤ k) :
    1423*1423 < 50*50*k := by omega

theorem sqrt2_upper_square : (4*4*2 : Int)*1000*1000 < 5657*5657 := by decide

/-- Exact comparison at the rational endpoint. -/
theorem endpoint_fraction : (4: Int)*20490391817219 < 82006749100820 := by decide

theorem endpoint_identity :
    (5*50*50*1000*1423*1423+5657*50*(1423+100)*(1423+100)*(1423+100) : Int)
      = 50*20490391817219 ∧
    (1000*1423*1423*1423*1423 : Int)=50*82006749100820 := by decide

/-- For a nonnegative rational s/d whose square is at least k, k≥810
implies s/d > 1423/50. This is the scaled square comparison, not a
construction of a real square root. -/
theorem lower_from_square (k s d : Int) (hk : 810 ≤ k) (hs : 0 ≤ s)
    (hd : 0 < d) (hSq : k*d*d ≤ s*s) : 1423*d < 50*s := by
  by_cases h : 50*s ≤ 1423*d
  · have hss := mul_mono_nn (show 0 ≤ 50*s by omega) (show 0 ≤ 50*s by omega) h h
    have h1 := Int.mul_le_mul_of_nonneg_left hSq (show 0 ≤ (2500:Int) by decide)
    have h2 := Int.mul_lt_mul_of_pos_right (sqrt_k_lower_square k hk) hd
    have h3 := Int.mul_lt_mul_of_pos_right h2 hd
    have e1 : (50*s)*(50*s)=2500*(s*s) := by grind only []
    have e2 : (1423*d)*(1423*d)=(1423*1423)*d*d := by grind only []
    have e3 : 2500*(k*d*d)=(50*50*k)*d*d := by grind only []
    omega
  · omega

/-- If nonnegative rational u/e has square at most 32, it is strictly
smaller than the upper bound 5657/1000 for 4√2. -/
theorem upper_from_square (u e : Int) (hu : 0 ≤ u) (he : 0 < e)
    (hSq : u*u ≤ 32*e*e) : 1000*u < 5657*e := by
  by_cases h : 5657*e ≤ 1000*u
  · have hss := mul_mono_nn (show 0 ≤ 5657*e by omega) (show 0 ≤ 5657*e by omega) h h
    have h1 := Int.mul_le_mul_of_nonneg_left hSq (show 0 ≤ (1000000:Int) by decide)
    have h2 := Int.mul_lt_mul_of_pos_right sqrt2_upper_square he
    have h3 := Int.mul_lt_mul_of_pos_right h2 he
    have e1 : (1000*u)*(1000*u)=1000000*(u*u) := by grind only []
    have e2 : (5657*e)*(5657*e)=(5657*5657)*e*e := by grind only []
    have e3 : 1000000*(32*e*e)=(4*4*2*1000*1000)*e*e := by grind only []
    omega
  · omega

/-- Fully cleared rational monotonic bound:
if s/d≥1423/50, then 5/(s/d)^2+
(5657/1000)*(1+2/(s/d))^3/(s/d)<1/4.
The proof expands the difference in nonnegative x=50*s−1423*d and d,
with a strictly positive constant term. No analytic Fourier estimate
or complex character identity is assumed or proved here. -/
theorem localization_scaled (s d : Int) (hd : 0 < d) (hsd : 1423*d ≤ 50*s) :
    4*(5*1000*d*d*s*s+5657*d*(s+2*d)*(s+2*d)*(s+2*d)) <
       1000*s*s*s*s := by
  let x := 50*s-1423*d
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hd0 : 0 ≤ d := by omega
  have hd2 : 0 < d*d := Int.mul_pos hd hd
  have hd3 : 0 ≤ d*d*d := Int.mul_nonneg (by omega) hd0
  have hd4 : 0 < d*d*d*d := Int.mul_pos (Int.mul_pos hd2 hd) hd
  have p3 : 0 ≤ 4560600*d+1000*x := by omega
  have xp3 := Int.mul_nonneg hx p3
  have e2 : 0 ≤ 6930207400*(d*d) := Int.mul_nonneg (by decide) (by omega)
  have p2 : 0 ≤ 6930207400*(d*d)+x*(4560600*d+1000*x) := by omega
  have xp2 := Int.mul_nonneg hx p2
  have e1 : 0 ≤ 3510650536200*(d*d*d) := Int.mul_nonneg (by decide) hd3
  have p1 : 0 ≤ 3510650536200*(d*d*d)+x*(6930207400*(d*d)+x*(4560600*d+1000*x)) := by omega
  have xp1 := Int.mul_nonneg hx p1
  have pg : 0 < 2259091597200*(d*d*d*d)+x*(3510650536200*(d*d*d)+x*(6930207400*(d*d)+x*(4560600*d+1000*x))) := by
    have h := Int.mul_pos (show 0 < (2259091597200:Int) by decide) hd4
    omega
  have eq :
      6250000*(1000*s*s*s*s-4*(5*1000*d*d*s*s+5657*d*(s+2*d)*(s+2*d)*(s+2*d))) =
      2259091597200*(d*d*d*d)+x*(3510650536200*(d*d*d)+x*(6930207400*(d*d)+x*(4560600*d+1000*x))) := by
    dsimp [x]
    grind only []
  omega

/-- Variant with the actual coefficient bounded by a nonnegative rational
u/e ≤5657/1000. Both denominators positive. -/
theorem localization_scaled_general (s d u e : Int) (hd : 0 < d) (he : 0 < e)
    (hsd : 1423*d ≤ 50*s) (hu : 0 ≤ u) (hUE : 1000*u ≤ 5657*e) :
    4*(5*e*d*d*s*s+u*d*(s+2*d)*(s+2*d)*(s+2*d)) < e*s*s*s*s := by
  have hs : 0 < s := by omega
  have hsd0 : 0 ≤ s+2*d := by omega
  have hp : 0 ≤ d*(s+2*d)*(s+2*d)*(s+2*d) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hsd0) hsd0) hsd0
  have hcoef := Int.mul_le_mul_of_nonneg_right hUE hp
  have h := Int.mul_lt_mul_of_pos_left (localization_scaled s d hd hsd) he
  have eq1 : 1000*(4*(5*e*d*d*s*s+u*d*(s+2*d)*(s+2*d)*(s+2*d))) =
      e*(4*(5*1000*d*d*s*s))+
      4*((1000*u)*(d*(s+2*d)*(s+2*d)*(s+2*d))) := by grind only []
  have eq2 : e*(4*(5*1000*d*d*s*s+5657*d*(s+2*d)*(s+2*d)*(s+2*d))) =
      e*(4*(5*1000*d*d*s*s))+
      4*((5657*e)*(d*(s+2*d)*(s+2*d)*(s+2*d))) := by grind only []
  have eq3 : e*(1000*s*s*s*s)=1000*(e*s*s*s*s) := by grind only []
  omega

#print axioms sqrt_k_lower_square
#print axioms sqrt2_upper_square
#print axioms endpoint_fraction
#print axioms endpoint_identity
#print axioms lower_from_square
#print axioms upper_from_square
#print axioms localization_scaled
#print axioms localization_scaled_general
end LocalizationArithmetic
