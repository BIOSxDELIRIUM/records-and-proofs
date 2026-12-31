import Parameters

namespace BiRamsey.Adaptive

/-- A single integer tangent suffices at every large parameter.
    No search for optimal coefficients is needed. -/
def cutoff (m p z : Nat) := z*(m+p)/p

def linearData (m r b z : Nat) : Certificate :=
    ⟨cutoff m b z,cutoff m r z,z,z,3*cutoff m b z,3*cutoff m r z,0⟩

theorem tangentFails (m p z N : Nat)
    (hp : 0<p) (hm : 0<m) (hz : 0<z) (hu : m+2*z+2≤z*z)
    (hn : p*N=(m+p)*(m+p)+p+1) :
    ¬feasible N (m+p+1) p (cutoff m p z+1) 2 z := by
  let x := cutoff m p z+1
  have hl : z*(m+p)<p*x := by
    unfold x cutoff
    exact Nat.lt_mul_div_succ _ hp
  have hq : p*x ≤ z*(m+p)+p := by
    unfold x cutoff;rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) p
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hl)
  have he :
      p*((z+z)*((m+p+1)*x)+p*x+z*(z+1)*x) +
        z*(m+p)*(m+z) + z*(z+1)*(p+1) + v*v + v*z =
      p*(p*x*x + z*(z+1)*N + (z+z)*(2*x)) +
        z*(m+p)*(z*z) + v*p + v*(z*z) := by grind
  have hi := Nat.mul_le_mul_left (z*(m+p)) hu
  have h0 : z*(m+p)*(m+2*z+2)=
      z*(m+p)*(m+z)+z*(z+1)*(m+p)+z*(m+p) := by grind
  have h1 := Nat.mul_le_mul_left (z*(z+1)) (show p+1≤m+p by omega)
  have h2 := Nat.mul_pos hz (show 0<m+p by omega)
  have h3 := Nat.mul_le_mul_left v (show v≤p by omega)
  have h4 := Nat.mul_le_mul_left v (show z≤z*z by omega)
  intro hf
  unfold feasible at hf
  have := Nat.mul_le_mul_left p hf
  unfold x at he
  omega

theorem cutoffBound (m p z : Nat) : p*cutoff m p z ≤ z*(m+p) :=
  Nat.mul_div_le _ _

theorem ratioBound (m r b z : Nat) (hb : 0<b) (hp : r*b=m*m+1) :
    m*r*reach (linearData m r b z) ≤ z*((m+r)*(m+r)) := by
  let a := cutoff m b z
  let c := cutoff m r z
  have h1 : m*a ≤ z*(m+r) := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have id : b*(z*(m+r))=m*(z*(m+b))+z := by grind
    rw [id,show b*(m*a)=m*(b*a) by grind]
    have hh := Nat.mul_le_mul_left m (cutoffBound m b z)
    unfold a;omega
  have h2 : r*c≤z*(m+r) := cutoffBound _ _ _
  have h3 := Nat.mul_le_mul_left r h1
  have h4 := Nat.mul_le_mul_left m h2
  change m*r*(a+c) ≤ _
  rw [show m*r*(a+c)=r*(m*a)+m*(r*c) by grind,
      show z*((m+r)*(m+r))=r*(z*(m+r))+m*(z*(m+r)) by grind]
  omega

theorem scaleLimit (m : Nat) (hm : 130≤m) :
    let z:=m/10
    0<z ∧ m+2*z+2≤z*z ∧ 10*z≤m := by
  let z :=m/10
  have h : 13≤z := by unfold z;omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h
  have e : z*z=169+26*w+w*w := by rw [hw];grind
  change 0<z ∧ m+2*z+2≤z*z ∧ 10*z≤m
  have : m≤10*z+9 ∧ 10*z≤m := by unfold z;omega
  omega


theorem moderate (m r z w : Nat) (hm : 130≤m) (hr : 0<r) (sm : r≤m)
    (hz : 10*z≤m) (cmp : m*r*w ≤ z*((m+r)*(m+r))) (hh : m≤4*r) :
    3*w ≤ 2*m ∧ w+4 ≤ m := by
  have h1 : 4*((m+r)*(m+r)) ≤ 25*(m*r) := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hh
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show r≤4*m by omega)
    have e : 4*((m+r)*(m+r)) + x*y = 25*(m*r) := by grind
    omega
  have h2 := Nat.mul_le_mul hz h1
  rw [show 10*z*(4*((m+r)*(m+r))) = 40*(z*((m+r)*(m+r))) by grind,
    show m*(25*(m*r)) = m*r*(25*m) by grind] at h2
  have h3 : m*r*(40*w) ≤ m*r*(25*m) := by
    rw [show m*r*(40*w) =40*(m*r*w) by grind];omega
  have := Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos (by omega) hr)
  omega

theorem unbalanced (m r z w t : Nat) (hm : 130≤m) (ht : m=r+t)
    (hz : 10*z≤m) (cmp : m*r*w ≤ z*((m+r)*(m+r))) (hh : 4*r≤m) :
    r*(3*w) < (t-1)*(t-2) := by
  have h0 : 4*(m+r) ≤ 5*m := by omega
  have h1 : 16*((m+r)*(m+r)) ≤ 25*(m*m) := by
    have := Nat.mul_le_mul h0 h0
    grind
  have h2 := Nat.mul_le_mul hz h1
  rw [show 10*z*(16*((m+r)*(m+r))) = 160*(z*((m+r)*(m+r))) by grind] at h2
  have h3 : m*(160*(r*w)) ≤ m*(25*(m*m)) := by
    rw [show m*(160*(r*w))=160*(m*r*w) by grind];omega
  have h4 := Nat.le_of_mul_le_mul_left h3 (show 0<m by omega)
  have h5 := Nat.mul_le_mul (show 7*m≤10*(t-1) by omega) (show 7*m≤10*(t-2) by omega)
  rw [show 7*m*(7*m)=49*(m*m) by grind,show 10*(t-1)*(10*(t-2))=100*((t-1)*(t-2)) by grind] at h5
  have h6 := Nat.mul_pos (show 0<m by omega) (show 0<m by omega)
  rw [show r*(3*w)=3*(r*w) by grind]
  omega

theorem linearPass (t r s : Nat) (hr : 5≤r) (hp : r*s=t*t+1) (hm : 130≤r+t) :
    passes t r s (linearData (r+t) r (r+2*t+s) ((r+t)/10)) := by
  let m := r+t
  let b := r+2*t+s
  let N := 4*(r+t)+s+1
  let z := (r+t)/10
  let f := linearData m r b z
  have h0 : r*b=m*m+1 := by unfold m b;grind
  have h1 : r*N=(m+r)*(m+r)+r+1 := by unfold m N;grind
  have h2 : b*N=(m+b)*(m+b)+b+1 := by unfold m b N;grind
  have ⟨hz,hz2,hz3⟩ := scaleLimit m hm
  have pr : 0<r := by omega
  have pb : 0<b := by unfold b;omega
  have pm : 0<m := by unfold m;omega
  have ha := tangentFails m b z N pb pm hz hz2 h2
  have hc := tangentFails m r z N pr pm hz hz2 h1
  rw [show m+b+1=2*r+t+(2*t+s)+1 by unfold m b;omega] at ha
  rw [show m+r+1=2*r+t+1 by unfold m;omega] at hc
  refine ⟨ha,hc,Or.inl (Nat.le_refl _),Or.inl (Nat.le_refl _),Or.inl ?_⟩
  have cmp := ratioBound m r b z pb h0
  have ef : link f=3*reach f := by unfold f link reach linearData;simp only;omega
  by_cases h : m≤4*r
  · have ⟨a,c⟩ := moderate m r z (reach f) hm pr (by unfold m;omega) hz3 cmp h
    exact Or.inl ⟨ef ▸ a,c⟩
  right
  have high := unbalanced m r z (reach f) t hm rfl hz3 cmp (by omega)
  have hL : r*link f ≤ r*(3*reach f) := by rw [ef];exact Nat.le_refl _
  have hW := Nat.mul_le_mul_left r (show reach f ≤ 3*reach f by omega)
  have hA := Nat.mul_le_mul_left r (show f.cutA+f.neg ≤ 3*reach f by
    unfold f reach linearData;simp only;omega)
  have hM := Nat.mul_le_mul_right (t-2) (show t-1≤r+t by omega)
  have hM' := Nat.mul_le_mul_right (t-2) (show t-1≤r+t+1 by omega)
  change r*link f ≤ (r+t+1)*(t-2) ∧ r*(f.cutA+f.neg) ≤ (r+t)*(t-2) ∧
    r*reach f < (t-1)*(t-2)
  omega

end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.tangentFails
#print axioms BiRamsey.Adaptive.cutoffBound
#print axioms BiRamsey.Adaptive.ratioBound
#print axioms BiRamsey.Adaptive.scaleLimit
#print axioms BiRamsey.Adaptive.moderate
#print axioms BiRamsey.Adaptive.unbalanced
#print axioms BiRamsey.Adaptive.linearPass
