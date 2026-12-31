import Early

namespace BiRamsey.Adaptive

def rowDecision (t r s : Nat) (f : Certificate) : Decidable (passes t r s f) := by
  unfold passes feasible narrow
  infer_instance

def checkRow (t r : Nat) : Bool :=
  if r<3 ∨ t<2 ∨ (t*t+1)%r≠0 then true
  else @decide _ (rowDecision t r ((t*t+1)/r) (early t r))

def across (lo : Nat) :=
  allBelow (fun i => allBelow (checkRow (lo+i)) (130-(lo+i))) 10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip0 : across 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip10 : across 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip20 : across 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip30 : across 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip40 : across 40 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip50 : across 50 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip60 : across 60 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip70 : across 70 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip80 : across 80 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip90 : across 90 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip100 : across 100 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip110 : across 110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip120 : across 120 = true := by decide +kernel

theorem unpack {lo t : Nat} (yes : across lo=true) (hl : lo≤t) (hu : t<lo+10) :
    allBelow (checkRow t) (130-t)=true := by
  have h := readAll (f:=fun i => allBelow (checkRow (lo+i)) (130-(lo+i)))
    (n:=10) yes (show t-lo<10 by omega)
  rw [show lo+(t-lo)=t by omega] at h
  exact h

theorem smallRows (t : Nat) (ht : t<130) :
    allBelow (checkRow t) (130-t)=true := by
  by_cases h0 : t<10
  · exact unpack strip0 (by omega) h0
  by_cases h10 : t<20
  · exact unpack strip10 (by omega) h10
  by_cases h20 : t<30
  · exact unpack strip20 (by omega) h20
  by_cases h30 : t<40
  · exact unpack strip30 (by omega) h30
  by_cases h40 : t<50
  · exact unpack strip40 (by omega) h40
  by_cases h50 : t<60
  · exact unpack strip50 (by omega) h50
  by_cases h60 : t<70
  · exact unpack strip60 (by omega) h60
  by_cases h70 : t<80
  · exact unpack strip70 (by omega) h70
  by_cases h80 : t<90
  · exact unpack strip80 (by omega) h80
  by_cases h90 : t<100
  · exact unpack strip90 (by omega) h90
  by_cases h100 : t<110
  · exact unpack strip100 (by omega) h100
  by_cases h110 : t<120
  · exact unpack strip110 (by omega) h110
  exact unpack strip120 (by omega) ht

theorem smallPass (t r s : Nat) (hr : 3≤r) (ht : 2≤t)
    (hp : r*s=t*t+1) (hm : r+t<130) :
    passes t r s (early t r) := by
  have h := readAll (smallRows t (by omega)) (show r<130-t by omega)
  have h0 : (t*t+1)%r=0 := by rw [←hp,Nat.mul_mod_right]
  have h1 : (t*t+1)/r=s := by rw [←hp,Nat.mul_div_cancel_left _ (show 0<r by omega)]
  unfold checkRow at h
  split at h
  · omega
  rw [h1] at h
  exact @of_decide_eq_true _ (rowDecision _ _ _ _) h

end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.strip0
#print axioms BiRamsey.Adaptive.strip10
#print axioms BiRamsey.Adaptive.strip20
#print axioms BiRamsey.Adaptive.strip30
#print axioms BiRamsey.Adaptive.strip40
#print axioms BiRamsey.Adaptive.strip50
#print axioms BiRamsey.Adaptive.strip60
#print axioms BiRamsey.Adaptive.strip70
#print axioms BiRamsey.Adaptive.strip80
#print axioms BiRamsey.Adaptive.strip90
#print axioms BiRamsey.Adaptive.strip100
#print axioms BiRamsey.Adaptive.strip110
#print axioms BiRamsey.Adaptive.strip120
#print axioms BiRamsey.Adaptive.unpack
#print axioms BiRamsey.Adaptive.smallRows
#print axioms BiRamsey.Adaptive.smallPass
