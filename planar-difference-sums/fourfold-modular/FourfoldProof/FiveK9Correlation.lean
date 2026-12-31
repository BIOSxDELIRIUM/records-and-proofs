module
public import FourfoldProof.Closure
public import FourfoldProof.CombinatorialFiveArithmetic
@[expose] public section

namespace FiveK9Correlation
open HallNormalizedConv

def negI (q : Nat) [NeZero q] (f : Fin q → Int) : Fin q → Int := fun t => f (-t)

def corrI (q : Nat) [NeZero q] (f : Fin q → Int) (d : Fin q) : Int :=
  convI q f (negI q f) d

/-- Pointwise monotonicity for the explicit finite sum. -/
theorem totalI_le (xs : List α) (f g : α → Int) (h : ∀ x, f x ≤ g x) :
    totalI xs f ≤ totalI xs g := by
  induction xs with
  | nil => simp [totalI]
  | cons a xs ih =>
    simp only [totalI]
    have ha := h a
    omega

theorem convI_le (q : Nat) [NeZero q] (f g u v : Fin q → Int)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfu : ∀ x, f x ≤ u x) (hgv : ∀ x, g x ≤ v x) (d : Fin q) :
    convI q f g d ≤ convI q u v d := by
  unfold convI
  apply totalI_le
  intro x
  exact FivefoldArithmetic.mul_mono_nn (hf x) (hg (d-x)) (hfu x) (hgv (d-x))

/-- Negating all coordinates commutes with convolution. -/
theorem negI_conv (q : Nat) [NeZero q] (f g : Fin q → Int) :
    negI q (convI q f g)=convI q (negI q f) (negI q g) := by
  funext t
  unfold negI convI
  have e := totalIReindex (List.finRange q) (List.nodup_finRange _) (fun _=>by simp)
      (fun a : Fin q => -a) (fun a : Fin q => -a)
      (fun x => by grind only []) (fun x => by grind only [])
      (fun a : Fin q => f a*g (-t-a))
  calc
    totalI (List.finRange q) (fun a=>f a*g (-t-a)) =
        totalI (List.finRange q) (fun a=>f (-a)*g (-t-(-a))) := e.symm
    _ = _ := by
      apply totalICongr
      intro a
      rw [show -t-(-a)= -(t-a) by grind only []]

/-- Rearranging four convolution factors using associativity/commutativity. -/
theorem convolution_rearrangement (q : Nat) [NeZero q] (f g : Fin q → Int) :
    convI q (convI q f f) (convI q g g)=convI q (convI q f g) (convI q f g) := by
  calc
    _ = convI q f (convI q f (convI q g g)) := convIAssoc q f f (convI q g g)
    _ = convI q f (convI q (convI q f g) g) := congrArg (convI q f) (convIAssoc q f g g).symm
    _ = convI q (convI q f (convI q f g)) g := (convIAssoc q f (convI q f g) g).symm
    _ = convI q (convI q (convI q f g) f) g := by rw [convIComm q f (convI q f g)]
    _ = _ := convIAssoc q (convI q f g) f g

/-- Autocorrelation of the ordered-pair-sum function equals the square
of the difference-count convolution. -/
theorem corr_pair_sum (q : Nat) [NeZero q] (f : Fin q → Int) (d : Fin q) :
    corrI q (convI q f f) d=convI q (corrI q f) (corrI q f) d := by
  unfold corrI
  rw [negI_conv]
  exact congrFun (convolution_rearrangement q f (negI q f)) d

/-- A 56-element indicator in the 91-element group overlaps every reflected
translate in at least 21 elements. No combinatorial enumeration is needed. -/
theorem indicator_overlap91 (N : Fin 91 → Int)
    (hN : ∀ x, 0 ≤ N x ∧ N x ≤ 1)
    (hsize : totalI (List.finRange 91) N=56) (d : Fin 91) :
    21 ≤ convI 91 N N d := by
  have h := totalI_le (List.finRange 91)
    (fun a=>N a+N (d-a)-1) (fun a=>N a*N (d-a)) (by
      intro a
      have ha := hN a
      have hb := hN (d-a)
      have ea : N a=0 ∨ N a=1 := by omega
      have eb : N (d-a)=0 ∨ N (d-a)=1 := by omega
      rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;> decide)
  rw [totalISub,totalIAdd,totalIShift,hsize,totalIConst] at h
  have hc : Int.ofNat (List.finRange 91).length*(1:Int)=91 := by decide
  rw [hc] at h
  unfold convI
  omega

/-- Core conditional inequality for k=9, using pointwise bounds and explicit
size of the difference-support indicator. The input f is the E-indicator;
A is the 2E-indicator and N the nonzero E−E indicator. -/
theorem corrA_lower6 (f A N : Fin 91 → Int)
    (hf : ∀ x, 0 ≤ f x)
    (hA : ∀ x, 0 ≤ A x)
    (hrA : ∀ x, convI 91 f f x ≤ 2*A x)
    (hN : ∀ x, 0 ≤ N x ∧ N x ≤ 1)
    (hNsize : totalI (List.finRange 91) N=56)
    (hsN : ∀ x, N x ≤ corrI 91 f x)
    (d : Fin 91) : 6 ≤ corrI 91 A d := by
  let r := convI 91 f f
  have hr : ∀ x, 0 ≤ r x := by
    intro x
    unfold r convI
    have h := totalI_le (List.finRange 91) (fun _=>0) (fun a=>f a*f (x-a))
      (fun a=>Int.mul_nonneg (hf a) (hf (x-a)))
    rw [totalIZero] at h
    exact h
  have hlow := indicator_overlap91 N hN hNsize d
  have hmono := convI_le 91 N N (corrI 91 f) (corrI 91 f)
    (fun a=>(hN a).1) (fun a=>(hN a).1) hsN hsN d
  have hcorr : 21 ≤ corrI 91 r d := by
    change 21 ≤ corrI 91 (convI 91 f f) d
    rw [corr_pair_sum]
    omega
  have hup := totalI_le (List.finRange 91)
    (fun a=>r a*r (-(d-a))) (fun a=>4*(A a*A (-(d-a)))) (by
      intro a
      have H := FivefoldArithmetic.mul_mono_nn (hr a) (hr (-(d-a)))
        (hrA a) (hrA (-(d-a)))
      have he : (2*A a)*(2*A (-(d-a)))=4*(A a*A (-(d-a))) := by grind only []
      rwa [he] at H)
  rw [totalIMulLeft] at hup
  change corrI 91 r d ≤ 4*corrI 91 A d at hup
  apply CombinatorialFiveArithmetic.k9_correlation_rounding
  omega

#print axioms corr_pair_sum
#print axioms indicator_overlap91
#print axioms corrA_lower6
end FiveK9Correlation
