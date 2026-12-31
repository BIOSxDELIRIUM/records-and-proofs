import Product

namespace BiRamsey
variable {d k r b m : Nat}

theorem lmThree (h : LM d k r b) : ThreeCounts d k r b := by
  refine ⟨h.1,?_,?_⟩
  · intro z hz
    have a := Nat.mul_le_mul_left d (fall_mono (show z+1≤k-b by omega))
    have c := Nat.mul_le_mul_left k (fall_mono (show z≤k-b-1 by omega))
    rw [show fall (z+1)=(z+1)*z by rfl] at a
    exact Nat.le_trans (Nat.add_le_add a c) h.2.1
  intro z hz
  have a := Nat.mul_le_mul_left k (fall_mono (show z+1≤d-r by omega))
  have c := Nat.mul_le_mul_left d (fall_mono (show z≤d-r-1 by omega))
  rw [show fall (z+1)=(z+1)*z by rfl] at a
  exact Nat.le_trans (Nat.add_le_add a c) h.2.2

theorem minusPair (prod : r*b=m*m+1) (hd : d+1=r+m) (hk : k=b+m+1) :
    d*fall (k-b)+k*fall (k-b-1)≤r*fall k := by
  rw [show k-b=m+1 by omega,show m+1-1=m by omega,show fall (m+1)=(m+1)*m by rfl]
  have e : r*fall k = d*((m+1)*m)+k*fall m + (b*m+b+m*m+4*m+1) := by
    have fm := fall_identity m
    have fk := fall_identity k
    grind
  omega

theorem plusPair (prod : r*b=m*m+1) (hm : 2≤m) (hd : d=r+m+1) (hk : k+1=b+m) :
    d*fall (k-b)+k*fall (k-b-1)≤r*fall k := by
  let z:=m-1
  let y:=z-1
  have ez : z+1=m := by unfold z;omega
  have ey : y+1=z := by unfold y;omega
  rw [show k-b=z by omega]
  change d*fall z+k*fall y≤r*fall k
  have e : r*fall k + 5*b + 8*m = d*fall z+k*fall y + 5*(b*m)+5*(m*m)+1 := by
    have fz := fall_identity z
    have fy := fall_identity y
    have fk := fall_identity k
    grind
  have p := Nat.mul_le_mul_left b (show 1≤m by omega)
  have q := Nat.mul_le_mul_right m hm
  rw [Nat.mul_one] at p
  omega

theorem sidePass (prod : r*b=m*m+1) (hm : 2≤m) (hd : d+1=r+m) (hk : k=b+m+1) :
    LM d k r b := by
  have cross : d*k+2=b*d+r*k := by grind
  have sq : b*r=m*m+1 := by rw [Nat.mul_comm b,prod]
  exact ⟨by omega,minusPair prod hd hk,plusPair sq hm hk hd⟩

/-- Exactly three degrees pass all three scalar tests at the upper endpoint. -/
theorem exactScalarWindow (lo : 3≤r) (ord : r≤b) (hp : r*b=m^2+1)
    (size : 1+d+k=r+b+2*m+1) : LM d k r b ↔ r+m≤d+1 ∧ d≤r+m+1 := by
  rw [Nat.pow_two] at hp
  have hr := noSmallDivisor r b m lo hp
  obtain ⟨t,s,mt,bs,ht,hs,prod⟩ := factors r b m lo ord hp
  obtain ⟨f,ok⟩ := universalCertificate t r s ht hr prod
  let u : Adaptive.Param := ⟨t,r,s,ht,hr,hs,prod,f,ok⟩
  have cu : Adaptive.centre u=r+m := by change 2*r+t=r+m;omega
  have bu : Adaptive.capB u=b := bs.symm
  have gu : Adaptive.centre u+Adaptive.gap u=b+m := by
    change 2*r+t+(2*t+s)=b+m;omega
  constructor
  · intro h
    have n : Adaptive.order u=1+d+k := by change 4*(r+t)+s+1=_;omega
    have cond : ThreeCounts d k (Adaptive.capR u) (Adaptive.capB u) := by
      rw [bu];exact lmThree h
    rw [←cu];exact Adaptive.window n cond
  intro h
  rcases (show d+1=r+m ∨ d=r+m ∨ d=r+m+1 by omega) with hd|hd|hd
  · exact sidePass hp (by omega) hd (by omega)
  · rw [show d=Adaptive.centre u by omega,show k=Adaptive.centre u+Adaptive.gap u by omega,
        ←bu]
    exact Adaptive.atCentre u
  have h' := sidePass (r:=b) (b:=r) (m:=m) (d:=k) (k:=d)
    (by rw [Nat.mul_comm b,hp]) (by omega) (by omega) hd
  exact ⟨by have := h'.1;rw [Nat.mul_comm k,Nat.add_comm] at this;exact this,h'.2.2,h'.2.1⟩

end BiRamsey

#print axioms BiRamsey.lmThree
#print axioms BiRamsey.minusPair
#print axioms BiRamsey.plusPair
#print axioms BiRamsey.sidePass
#print axioms BiRamsey.exactScalarWindow
