import Moments

namespace BiRamsey.Adaptive

def feasible (N D R m l z : Nat) :=
  (z+z)*(D*m) + R*m + z*(z+1)*m ≤
  R*m*m + z*(z+1)*N + (z+z)*(l*m)




def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem readAll {n k : Nat} {f : Nat → Bool} (h : allBelow f n=true) (sm : k<n) :
    f k=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    by_cases e : k=n
    · rw [e];exact h.1
    exact ih h.2 (by omega)

structure Certificate where
  pos : Nat
  neg : Nat
  zpos : Nat
  zneg : Nat
  cutA : Nat
  cutC : Nat
  rootE : Nat

def signChoice (D s q : Int) : Int :=
  if (D+(s-1)*2-1+2*q+2)%8=0 then 1 else -1

def reach (f : Certificate) := f.pos+f.neg
def link (f : Certificate) := f.cutA+f.cutC

abbrev kernelMargin (N : Nat) (e : Int) (f : Certificate) :=
  reach f + (if e=1 then f.cutA else f.cutC) < N

abbrev between (x : Int) (r : Nat) :=
  (r:Int)*r < x ∧ x < ((r:Int)+1)*((r:Int)+1)

/-- Test simultaneously the class cardinality and the number of paths of
    that sign with an interior vertex. Each path spends two incidences. -/
abbrev localCost (N d R x p : Nat) :=
  let a := d*x-2*(x-p)
  let z := a/(N-x)
  (z+z)*a + R*x ≤ R*x*x + z*(z+1)*(N-x)

abbrev fits (N d R X K : Nat) :=
  3*X ≤ K ∨
  allBelow (fun x => allBelow (fun p => decide (localCost N d R x p → x+2*p≤K))
    (x+1)) (X+1) = true

theorem sharpBound {N d R X K x p : Nat} (test : fits N d R X K)
    (hx : x≤X) (hp : p≤x) (loc : localCost N d R x p) : x+2*p≤K := by
  rcases test with h|h
  · omega
  have h1 := readAll h (show x<X+1 by omega)
  have h2 := readAll h1 (show p<x+1 by omega)
  have h3 : localCost N d R x p → x+2*p≤K := of_decide_eq_true h2
  exact h3 loc

def narrow (t r : Nat) (f : Certificate) : Prop :=
  (link f ≤ 2*(r+t) ∧ reach f + 4 ≤ r+t) ∨
  (r*link f ≤ (r+t+1)*(t-2) ∧ r*(f.cutA+f.neg) ≤ (r+t)*(t-2) ∧
   r*reach f < (t-1)*(t-2))

abbrev passes (t r s : Nat) (f : Certificate) :=
  let N := 4*(r+t)+s+1
  let h := 2*r+t
  let q := 2*t+s
  let b := r+2*t+s
  let D := 4*((r:Int)+t)-3
  let E := 4*((r:Int)+t)+5
  let e := signChoice D s q
  (¬ feasible N (h+q+1) b (f.pos+1) 2 f.zpos) ∧
  (¬ feasible N (h+1) r (f.neg+1) 2 f.zneg) ∧
  fits N (h+q+1) b f.pos f.cutA ∧
  fits N (h+1) r f.neg f.cutC ∧
  (narrow t r f ∨ (link f ≤ 3*(r+t)+2 ∧
  (N%2=1 ∨ (kernelMargin N e f ∧ between E f.rootE))))

/-- The two caps and the host order are obtained from a factorization. -/
structure Param where
  t : Nat
  r : Nat
  s : Nat
  ht : 2 ≤ t
  hr : 5 ≤ r
  hs : 1 ≤ s
  prod : r*s=t*t+1
  f : Certificate
  ok : passes t r s f

def capR (u : Param) := u.r
def capB (u : Param) := u.r+2*u.t+u.s
def gap (u : Param) := 2*u.t+u.s
def centre (u : Param) := 2*u.r+u.t
def order (u : Param) := 4*(u.r+u.t)+u.s+1
def energy (u : Param) : Int := 4*((u.r:Int)+u.t)+5
def extra (u : Param) : Int := (u.s:Int)-1
def residual (u : Param) : Int := 4*((u.r:Int)+u.t)-3

theorem splitOrder (u : Param) : order u = 2*centre u + gap u + 1 := by
  unfold order centre gap; omega

theorem splitCap (u : Param) : capB u = capR u + gap u := by
  unfold capB capR gap;omega

theorem splitCentre (u : Param) :
    4*(centre u:Int)+2+extra u = order u + 4*(capR u:Int) := by
  unfold centre extra order capR;omega

theorem splitEnergy (u : Param) : energy u + extra u = (order u:Int)+3 := by
  unfold energy extra order;omega

theorem squareGap (u : Param) :
    energy u + extra u * order u = (gap u:Int)*gap u +8 := by
  have h : (u.r:Int)*u.s = (u.t:Int)*u.t+1 := by
    simpa using congrArg (fun t:Nat => (t:Int)) u.prod
  unfold energy extra order gap
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

theorem energyGap (u : Param) : energy u = residual u + 8 := by
  unfold energy residual;omega

theorem largeR (u : Param) : 1≤u.r := by
  have p := u.prod
  by_cases h : u.r=0
  · rw [h,Nat.zero_mul] at p;omega
  omega
def lowExcess (x y z v : Nat) :=
  74 + 2*x*x + 5*x*z + 25*x + y*z + y + 4*z*z + 36*z +
  v*(254+4*x*x+10*x*z+63*x+2*y*z+5*y+8*z*z+88*z + v*(22+3*x+y+4*z))

def highExcess (x z v : Nat) :=
  44+2*x*x+3*x*z+21*x+z*z+15*z+
  v*(179+4*x*x+6*x*z+55*x+2*z*z+40*z + v*(17+3*x+2*z))

theorem lowIdentity (u : Param) (v : Nat) :
    let x := capR u+u.t+v
    let m := centre u+gap u+2+v
    centre u*((x+2)*(x+1)) + m*((x+1)*x) + capR u*m =
      capR u*(m*m) + lowExcess (u.r-5) (u.s-1) (u.t-2) v + (v+2)*((x+2)*(x+1)) := by
  have h := u.prod
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le u.hr
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le u.hs
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le u.ht
  dsimp only [centre,gap,capR]
  rw [show u.r-5=a by omega,show u.s-1=b by omega,show u.t-2=c by omega]
  rw [ha,hb,hc] at h ⊢
  unfold lowExcess;grind

theorem highIdentity (u : Param) (v : Nat) :
    let x := capR u+u.t+v
    let d := centre u+2+v
    (centre u+gap u)*((x+2)*(x+1)) + d*((x+1)*x) + capB u*d =
      capB u*(d*d) + highExcess (u.r-5) (u.t-2) v + (v+2)*((x+2)*(x+1)) := by
  have h := u.prod
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le u.hr
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le u.ht
  dsimp only [centre,gap,capR,capB]
  rw [show u.r-5=a by omega,show u.t-2=c by omega]
  rw [ha,hc] at h ⊢
  unfold highExcess;grind


theorem window {u : Param} {d m : Nat} (sz : order u = 1+d+m)
    (conditions : ThreeCounts d m (capR u) (capB u)) :
    centre u ≤ d+1 ∧ d ≤ centre u+1 := by
  have size := splitOrder u
  have cp := splitCap u
  have cn : centre u = 2*capR u+u.t := rfl
  constructor
  · apply Nat.le_of_not_lt;intro h
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show d+2≤centre u by omega)
    have hd : centre u = d+(v+2) := by omega
    have hm : m = centre u+gap u+2+v := by omega
    let x := capR u+u.t+v
    have eq : x+1+1+capB u≤m := by unfold x;omega
    have hl := conditions.2.1 (x+1) eq
    rw [show fall (x+1)=(x+1)*x from rfl,show x+1+1=x+2 from rfl] at hl
    have id : centre u*((x+2)*(x+1)) + m*((x+1)*x) + capR u*m =
      capR u*(m*m) + lowExcess (u.r-5) (u.s-1) (u.t-2) v + (v+2)*((x+2)*(x+1)) := by
      unfold x;rw [hm];exact lowIdentity u v
    rw [hd,Nat.add_mul d] at id
    have hf := congrArg (fun t => capR u*t) (fall_identity m)
    change capR u*(fall m+m)=capR u*(m*m) at hf
    rw [Nat.mul_add] at hf
    have hp : 0<lowExcess (u.r-5) (u.s-1) (u.t-2) v := by unfold lowExcess;omega
    omega
  · apply Nat.le_of_not_lt;intro h
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show centre u+2≤d by omega)
    have hm : centre u+gap u = m+(v+2) := by omega
    let x := capR u+u.t+v
    have eq : x+1+1+capR u≤d := by unfold x;omega
    have hl := conditions.2.2 (x+1) eq
    rw [show fall (x+1)=(x+1)*x from rfl,show x+1+1=x+2 from rfl] at hl
    have id : (centre u+gap u)*((x+2)*(x+1)) + d*((x+1)*x) + capB u*d =
      capB u*(d*d) + highExcess (u.r-5) (u.t-2) v + (v+2)*((x+2)*(x+1)) := by
      unfold x;rw [hv];exact highIdentity u v
    rw [hm,Nat.add_mul m] at id
    have hf := congrArg (fun t => capB u*t) (fall_identity d)
    change capB u*(fall d+d)=capB u*(d*d) at hf
    rw [Nat.mul_add] at hf
    have hp : 0<highExcess (u.r-5) (u.t-2) v := by unfold highExcess;omega
    omega


theorem forbidPos (u : Param) :
    ¬feasible (order u) (centre u+gap u+1) (capB u) (u.f.pos+1) 2 u.f.zpos :=
  u.ok.1
theorem forbidNeg (u : Param) :
    ¬feasible (order u) (centre u+1) (capR u) (u.f.neg+1) 2 u.f.zneg :=
  u.ok.2.1
theorem gapBound (u : Param) (hn : ¬narrow u.t u.r u.f) :
    link u.f ≤ 3*(u.r+u.t)+2 :=
  (u.ok.2.2.2.2.resolve_left hn).1

end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.readAll
#print axioms BiRamsey.Adaptive.sharpBound
#print axioms BiRamsey.Adaptive.splitOrder
#print axioms BiRamsey.Adaptive.splitCap
#print axioms BiRamsey.Adaptive.splitCentre
#print axioms BiRamsey.Adaptive.splitEnergy
#print axioms BiRamsey.Adaptive.squareGap
#print axioms BiRamsey.Adaptive.energyGap
#print axioms BiRamsey.Adaptive.largeR
#print axioms BiRamsey.Adaptive.lowIdentity
#print axioms BiRamsey.Adaptive.highIdentity
#print axioms BiRamsey.Adaptive.window
#print axioms BiRamsey.Adaptive.forbidPos
#print axioms BiRamsey.Adaptive.forbidNeg
#print axioms BiRamsey.Adaptive.gapBound
