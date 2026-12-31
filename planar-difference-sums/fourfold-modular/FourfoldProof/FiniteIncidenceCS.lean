module
public import FourfoldProof.Closure
@[expose] public section
namespace FiniteIncidenceCS
open HallNormalizedConv

variable {α : Type}

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h:0≤x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- A finite sum of nonnegative integer weights is nonnegative. -/
theorem totalI_nonneg (xs : List α) (w : α→Int)
    (hw : ∀ x∈xs, 0 ≤ w x) : 0 ≤ totalI xs w := by
  induction xs with
  | nil => simp [totalI]
  | cons x xs ih =>
    have ha := hw x (by simp)
    have ht := ih (fun y hy => hw y (by simp [hy]))
    simp only [totalI]
    omega

/-- Sum-of-squares form of the shifted moment identity. -/
theorem shifted_square_sum (xs : List α) (w : α→Int) (c : Int) :
    totalI xs (fun x=>(w x-c)*(w x-c)) =
    totalI xs (fun x=>w x*w x)-2*c*totalI xs w+(xs.length:Int)*c*c := by
  induction xs with
  | nil => simp [totalI]
  | cons x xs ih =>
    simp only [totalI, List.length_cons, Int.natCast_succ, ih]
    grind only []

/-- Exact finite Cauchy–Schwarz, valid also for negative weights and
lists with repeated entries. No analytic norm or real-number library. -/
theorem cauchy_int (xs : List α) (w : α→Int) :
    totalI xs w*totalI xs w ≤ (xs.length:Int)*totalI xs (fun x=>w x*w x) := by
  induction xs with
  | nil => simp [totalI]
  | cons x xs ih =>
    have hsum : 0 ≤ totalI xs (fun y=>(w y-w x)*(w y-w x)) :=
      totalI_nonneg xs _ (fun y _ => square_nonneg _)
    have hShift := shifted_square_sum xs w (w x)
    have hMoment :
        0 ≤ totalI xs (fun y=>w y*w y)-2*w x*totalI xs w+(xs.length:Int)*w x*w x := by
      omega
    have eq :
        ((x::xs).length:Int)*totalI (x::xs) (fun y=>w y*w y)-
            totalI (x::xs) w*totalI (x::xs) w =
        ((xs.length:Int)*totalI xs (fun y=>w y*w y)-totalI xs w*totalI xs w)+
        (totalI xs (fun y=>w y*w y)-2*w x*totalI xs w+(xs.length:Int)*w x*w x) := by
      simp only [totalI, List.length_cons, Int.natCast_succ]
      grind only []
    omega

/-- Deleting entries whose weight is zero preserves the total. -/
theorem totalI_filter_support (xs : List α) (p : α→Bool) (w : α→Int)
    (hzero : ∀ x∈xs, p x=false→w x=0) :
    totalI (xs.filter p) w=totalI xs w := by
  induction xs with
  | nil => simp [totalI]
  | cons x xs ih =>
    have htail : ∀ y∈xs, p y=false→w y=0 := by
      intro y hy hp
      exact hzero y (by simp [hy]) hp
    have ht := ih htail
    cases h : p x
    · have hx := hzero x (by simp) h
      simp [List.filter, h, totalI, ht, hx]
    · simp [List.filter, h, totalI, ht]

/-- Cauchy–Schwarz with the number of eligible positions, not the number
of positions in the ambient list. -/
theorem cauchy_support_bound (xs : List α) (p : α→Bool) (w : α→Int) (c : Nat)
    (hzero : ∀ x∈xs, p x=false→w x=0)
    (hlen : (xs.filter p).length ≤ c) :
    totalI xs w*totalI xs w ≤ (c:Int)*totalI xs (fun x=>w x*w x) := by
  have h := cauchy_int (xs.filter p) w
  rw [totalI_filter_support xs p w hzero] at h
  have hzero2 : ∀ x∈xs, p x=false→w x*w x=0 := by
    intro x hx hp
    simp [hzero x hx hp]
  rw [totalI_filter_support xs p (fun x=>w x*w x) hzero2] at h
  have hsum := totalI_nonneg xs (fun x=>w x*w x) (fun x _=>square_nonneg _)
  have hl : ((xs.filter p).length:Int) ≤ (c:Int) := by omega
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right hl hsum)

/-- Incidence-form corollary: a total incidence mass m*a supported on at
most c positions, with sum of squared weights ≤u, implies (m*a)^2≤c*u.
No assumptions about how the counts were generated. -/
theorem incidence_Cauchy (xs : List α) (p : α→Bool) (w : α→Int)
    (m a u : Int) (c : Nat)
    (hzero : ∀ x∈xs, p x=false→w x=0)
    (hlen : (xs.filter p).length ≤ c)
    (htotal : totalI xs w=m*a)
    (hupper : totalI xs (fun x=>w x*w x) ≤ u) :
    (m*a)*(m*a) ≤ (c:Int)*u := by
  have h := cauchy_support_bound xs p w c hzero hlen
  rw [htotal] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left hupper (by omega))

#print axioms totalI_nonneg
#print axioms shifted_square_sum
#print axioms cauchy_int
#print axioms totalI_filter_support
#print axioms cauchy_support_bound
#print axioms incidence_Cauchy
end FiniteIncidenceCS
