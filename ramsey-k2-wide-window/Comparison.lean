import Parameters

/- Comparison against the standard three local inequalities.
   At the proposed endpoint their common degree window is nonempty.
   One vertex later its intersection is empty. -/
namespace BiRamsey.Adaptive

theorem auxiliaryLow (u : Param) (x y z : Nat)
    (h : u.r+u.t=x+1) (hx : y+x=x*x)
    (hz : z+(centre u + gap u) = (centre u+gap u)*(centre u+gap u)) :
    centre u*((x+1)*x)+(centre u+gap u)*y+
      (6*u.r*u.r+15*u.r*u.t+3*u.s*u.t+12*u.t*u.t+2) =
        capR u*z+u.r+u.s+2*u.t := by
  have hp := u.prod
  unfold centre gap capR at *
  grind

theorem auxiliaryHigh (u : Param) (x y z : Nat)
    (h : u.r+u.t=x+1) (hx : y+x=x*x) (hz : z+centre u = centre u*centre u) :
    (centre u+gap u)*((x+1)*x) + centre u*y+
       (6*u.r*u.r+9*u.r*u.t+3*u.t*u.t)=capB u*z+u.r+1 := by
  have hp := u.prod
  unfold centre gap capB at *
  grind

theorem atCentre (u : Param) :
    LM (centre u) (centre u + gap u) (capR u) (capB u) := by
  let x := u.r+u.t-1
  have hr := largeR u
  have ht := u.ht
  have hs := u.hs
  have h0 : u.r+u.t=x+1 := by unfold x;omega
  have h1 : centre u + gap u - capB u=x+1 := by
    unfold centre gap capB;omega
  have h2 : centre u - capR u=x+1 := by unfold centre capR;omega
  have pc := u.prod
  have hf := fall_identity x
  unfold LM
  rw [h1,h2,show fall (x+1) = (x+1)*x from rfl,show x+1-1=x by omega]
  have hc : centre u * (centre u + gap u) + 1 =
      capB u * centre u + capR u * (centre u + gap u) := by
    unfold centre gap capR capB;grind
  refine ⟨by omega,?_,?_⟩
  · have fm := fall_identity (centre u + gap u)
    have id : centre u * ((x+1)*x) + (centre u + gap u)*fall x +
        (6*u.r*u.r + 15*u.r*u.t + 3*u.s*u.t + 12*u.t*u.t + 2) =
        capR u*fall (centre u+gap u) + u.r + u.s + 2*u.t := by
      exact auxiliaryLow u x _ _ h0 hf fm
    have h3 := Nat.mul_le_mul_left u.s (show 1≤u.t by omega)
    have h4 := Nat.mul_le_mul_left u.r hr
    have h5 := Nat.mul_le_mul_left u.t (show 1≤u.t by omega)
    rw [Nat.mul_one] at h3 h4 h5
    simp only [Nat.mul_assoc] at id
    omega
  · have fd := fall_identity (centre u)
    have id : (centre u+gap u)*((x+1)*x)+centre u * fall x +
        (6*u.r*u.r+9*u.r*u.t+3*u.t*u.t) =
        capB u * fall (centre u) + u.r+1 := by
      exact auxiliaryHigh u x _ _ h0 hf fd
    have h4 := Nat.mul_le_mul_left u.r hr
    rw [Nat.mul_one] at h4
    simp only [Nat.mul_assoc] at id
    omega

theorem nextLow {u : Param} {d m : Nat} (sz : order u=d+m)
    (lm : LM d m (capR u) (capB u)) : centre u ≤ d := by
  apply Nat.le_of_not_lt; intro h
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show d+1≤centre u by omega)
  have split := splitOrder u
  have hm : m=centre u+gap u+2+v := by omega
  let x := capR u+u.t+v
  have hx : m-capB u=x+2 := by unfold x;unfold centre gap capR capB at *;omega
  have h0 := lm.2.1
  rw [hx,show x+2-1=x+1 by omega,show fall (x+2)=(x+2)*(x+1) by rfl,
      show fall (x+1)=(x+1)*x by rfl] at h0
  let P := lowExcess (u.r-5) (u.s-1) (u.t-2) v
  have id : centre u*((x+2)*(x+1)) + m*((x+1)*x)+capR u*m =
      capR u*(m*m)+P+(v+2)*((x+2)*(x+1)) := by
    rw [hm];exact lowIdentity u v
  have hd := congrArg (fun y => y*((x+2)*(x+1)))
    (show centre u+1=d+(v+2) by omega)
  change (centre u+1)*((x+2)*(x+1))=(d+(v+2))*((x+2)*(x+1)) at hd
  rw [Nat.add_mul,Nat.add_mul d,Nat.one_mul] at hd
  have hf := congrArg (fun t => capR u*t) (fall_identity m)
  change capR u*(fall m+m)=capR u*(m*m) at hf
  rw [Nat.mul_add] at hf
  have hp : 0<P := by unfold P lowExcess;omega
  omega

theorem nextHigh {u : Param} {d m : Nat} (sz : order u=d+m)
    (lm : LM d m (capR u) (capB u)) : d≤centre u+1 := by
  apply Nat.le_of_not_lt; intro h
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show centre u+2≤d by omega)
  have split := splitOrder u
  let x := capR u+u.t+v
  have hx : d-capR u=x+2 := by unfold x;unfold centre capR at *;omega
  have h0 := lm.2.2
  rw [hx,show x+2-1=x+1 by omega,show fall (x+2)=(x+2)*(x+1) by rfl,
      show fall (x+1)=(x+1)*x by rfl] at h0
  let P := highExcess (u.r-5) (u.t-2) v
  have id : (centre u+gap u)*((x+2)*(x+1)) + d*((x+1)*x) + capB u*d =
      capB u*(d*d) + P + (v+2)*((x+2)*(x+1)) := by
    rw [hv];exact highIdentity u v
  have hd := congrArg (fun y => y*((x+2)*(x+1)))
    (show centre u+gap u+1=m+(v+2) by omega)
  change (centre u+gap u+1)*((x+2)*(x+1))=(m+(v+2))*((x+2)*(x+1)) at hd
  rw [Nat.add_mul (centre u+gap u),Nat.add_mul m,Nat.one_mul] at hd
  have hf := congrArg (fun t => capB u*t) (fall_identity d)
  change capB u*(fall d+d)=capB u*(d*d) at hf
  rw [Nat.mul_add] at hf
  have hp : 0<P := by unfold P highExcess;omega
  omega

theorem noNext (u : Param) (d m : Nat) (sz : order u=d+m) :
    ¬LM d m (capR u) (capB u) := by
  intro h
  have lo := nextLow sz h
  have hi := nextHigh sz h
  have n := splitOrder u
  have pc := u.prod
  have hh := h.1
  have reg := u.ht
  have id : d*m+1 = capB u*d + capR u*m + u.r+u.t := by
    rcases (show (d=centre u ∧ m=centre u+gap u+1) ∨
        (d=centre u+1 ∧ m=centre u+gap u) by omega) with ⟨e,f⟩|⟨e,f⟩ <;>
      rw [e,f] <;> unfold capB capR centre gap <;> grind
  omega

theorem comparison (u : Param) :
    2*(capR u+capB u)+1 = order u + u.s ∧
    (∃ d m : Nat, 1+d+m=order u ∧ LM d m (capR u) (capB u)) ∧
    (∀ d m : Nat, 1+d+m=order u+1 → ¬LM d m (capR u) (capB u)) := by
  constructor
  · unfold capR capB order;omega
  refine ⟨⟨centre u,centre u+gap u,by rw [splitOrder];omega,atCentre u⟩,?_⟩
  exact fun d m hm => noNext u d m (by omega)
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.auxiliaryLow
#print axioms BiRamsey.Adaptive.auxiliaryHigh
#print axioms BiRamsey.Adaptive.atCentre
#print axioms BiRamsey.Adaptive.nextLow
#print axioms BiRamsey.Adaptive.nextHigh
#print axioms BiRamsey.Adaptive.noNext
#print axioms BiRamsey.Adaptive.comparison
