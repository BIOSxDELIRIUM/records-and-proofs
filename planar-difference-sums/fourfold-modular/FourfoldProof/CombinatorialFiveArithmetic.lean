module
public import FourfoldProof.FivefoldArithmetic
@[expose] public section

namespace CombinatorialFiveArithmetic

/-- The quotient-free polynomial for the large m incidence inequality. -/
theorem large_margin_polynomial (m : Int) (hm : 9 ≤ m) :
    0 < m*m*m*m-6*m*m*m-19*m*m-8*m+12 := by
  let x := m-9
  have hx : 0 ≤ x := by dsimp [x]; omega
  have h3 : 0 ≤ 30+x := by omega
  have h2 : 0 ≤ 305+x*(30+x) := by
    have hh := Int.mul_nonneg hx h3
    omega
  have h1 : 0 ≤ 1108+x*(305+x*(30+x)) := by
    have hh := Int.mul_nonneg hx h2
    omega
  have h0 : 0 < 588+x*(1108+x*(305+x*(30+x))) := by
    have hh := Int.mul_nonneg hx h1
    omega
  have eq : m*m*m*m-6*m*m*m-19*m*m-8*m+12 =
      588+x*(1108+x*(305+x*(30+x))) := by
    dsimp [x]
    grind only []
  omega

/-- Exact incidence contradiction criterion for m≥9. The identity
2*a=m(m+1) is enough; no combinatorial incidence inequality is proved here. -/
theorem large_incidence_margin (m a : Int) (hm : 9 ≤ m)
    (ha : 2*a=m*(m+1)) :
    (m*m+3*m+3-a)*(a+m-1) < m*m*a := by
  let v := m*m+3*m+3
  have hC : 2*(v-a)=m*m+5*m+6 := by dsimp [v]; grind
  have hA : 2*(a+m-1)=m*m+3*m-2 := by grind
  have hprod : (2*(v-a))*(2*(a+m-1))=(m*m+5*m+6)*(m*m+3*m-2) := by rw [hC,hA]
  have hmain := congrArg (fun x : Int => 2*m*m*x) ha
  have e1 : (2*(v-a))*(2*(a+m-1))=4*((v-a)*(a+m-1)) := by grind only []
  have e2 : 2*m*m*(2*a)=4*(m*m*a) := by grind only []
  have e3 : 2*m*m*(m*(m+1))-(m*m+5*m+6)*(m*m+3*m-2)=
      m*m*m*m-6*m*m*m-19*m*m-8*m+12 := by grind only []
  have hpos := large_margin_polynomial m hm
  have hmargin : (v-a)*(a+m-1) < m*m*a := by omega
  simpa [v] using hmargin

/-- If an integer correlation count has four times its value at least 21,
then it is at least 6. This is the exact integer rounding needed at k=9. -/
theorem k9_correlation_rounding (c : Int) (hc : 21 ≤ 4*c) : 6 ≤ c := by omega

/-- Exact counts and margin at m=8, n=91; no Fourier or incidence claim. -/
theorem k9_counts :
    (2*56-91:Int)=21 ∧ (91-1-56:Int)=34 ∧ (8*36:Int)=288 ∧
    (91-36:Int)=55 ∧ (288+(36*36-36)-34*6:Int)=1344 ∧
    (55*1344:Int)<288*288 := by decide

/-- Arithmetic contradiction at m=8 from the assumed incidence upper and
Cauchy lower bounds on the same sum of squares. -/
theorem k9_incidence_impossible (ss : Int) (hUpper : ss ≤ 1344)
    (hCauchy : 288*288 ≤ 55*ss) : False := by omega

#print axioms large_margin_polynomial
#print axioms large_incidence_margin
#print axioms k9_correlation_rounding
#print axioms k9_counts
#print axioms k9_incidence_impossible
end CombinatorialFiveArithmetic
