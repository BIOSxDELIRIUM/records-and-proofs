module
public import FourfoldProof.FiniteIncidenceCS
public import FourfoldProof.FiveIncidence
public import FourfoldProof.CombinatorialFiveArithmetic
@[expose] public section
namespace FiveLarge
open HallNormalizedConv
open FourfoldStructural
set_option maxHeartbeats 2000000

theorem weightTotal (H : List Nat) :
    totalI H (fun x=> (x:Int)) = (H.sum:Int) := by
  induction H with
  | nil => rfl
  | cons x xs ih =>
    simp only [totalI,List.sum_cons,ih]
    rfl

theorem weightSquare (H : List Nat) :
    totalI H (fun x=> (x:Int)*(x:Int)) = Int.ofNat ((H.map (fun (x:Nat)=>x*x)).sum) := by
  induction H with
  | nil => rfl
  | cons x xs ih =>
    simp only [totalI,List.map_cons,List.sum_cons,ih]
    change (x:Int)*(x:Int)+((xs.map (fun (y:Nat)=>y*y)).sum:Int) = ((x*x+(xs.map (fun (y:Nat)=>y*y)).sum : Nat):Int)
    rw [Int.natCast_add,Int.natCast_mul]

theorem largeIncidenceImpossible (m a v : Nat) (H:List Nat)
    (hm : 9≤m) (hv:v=m*m+3*m+3)
    (ha:2*a=m*(m+1))
    (hlen:H.length+a=v)
    (hs:H.sum=a*m)
    (hu:(H.map (fun x=>x*x)).sum≤a*m+a*(a-1)) : False := by
  have hapos : 0<a := by
    have he:=Nat.mul_pos (by omega:0<m) (by omega:0<m+1)
    omega
  have hmi:9≤(m:Int):=by omega
  have hai:2*(a:Int)=(m:Int)*((m:Int)+1):=by
    have h := congrArg (fun x:Nat => (x:Int)) ha
    simp only [Int.natCast_add,Int.natCast_mul] at h
    omega
  have hvi:(v:Int)=(m:Int)*(m:Int)+3*(m:Int)+3:=by
    have h := congrArg (fun x:Nat => (x:Int)) hv
    simp only [Int.natCast_add,Int.natCast_mul] at h
    omega
  have hli:(H.length:Int)+(a:Int)=(v:Int):=by simpa only [Int.natCast_add] using congrArg (fun x:Nat => (x:Int)) hlen
  have hsi:(H.sum:Int)=(a:Int)*(m:Int):=by simpa only [Int.natCast_mul] using congrArg (fun x:Nat => (x:Int)) hs
  have hui:Int.ofNat ((H.map (fun (x:Nat)=>x*x)).sum)≤(a:Int)*(m:Int)+(a:Int)*((a:Int)-1) := by
    have hsub : ((a-1:Nat):Int)=(a:Int)-1:=by omega
    have hup:=Int.ofNat_le.mpr hu
    change Int.ofNat ((H.map (fun (x:Nat)=>x*x)).sum)≤(a:Int)*(m:Int)+(a:Int)*((a-1:Nat):Int) at hup
    rwa [hsub] at hup
  have hcs:=FiniteIncidenceCS.cauchy_int H (fun x=> (x:Int))
  rw [weightTotal H,weightSquare H,hsi] at hcs
  have hmul:=Int.mul_le_mul_of_nonneg_left hui (show 0≤(H.length:Int) by omega)
  have hle:=Int.le_trans hcs hmul
  have hL : (H.length:Int)=(m:Int)*(m:Int)+3*(m:Int)+3-(a:Int):=by omega
  rw [hL] at hle
  have hmargin:=CombinatorialFiveArithmetic.large_incidence_margin (m:Int) (a:Int) hmi hai
  have hstrict:=Int.mul_lt_mul_of_pos_right hmargin (show 0<(a:Int) by omega)
  have eq1: ((a:Int)*(m:Int))*((a:Int)*(m:Int)) = ((m:Int)*(m:Int)*(a:Int))*(a:Int):=by grind only []
  have eq2: ((m:Int)*(m:Int)+3*(m:Int)+3-(a:Int))*((a:Int)*(m:Int)+(a:Int)*((a:Int)-1)) =
      (((m:Int)*(m:Int)+3*(m:Int)+3-(a:Int))*((a:Int)+(m:Int)-1))*(a:Int):=by grind only []
  rw [eq1,eq2] at hle
  omega

theorem fiveLargeCyclic (m:Nat) [NeZero (m*m+3*m+3)] (hm:9≤m)
    (E:List (Fin (m*m+3*m+3))) (hn:E.Nodup) (hlen:E.length=m)
    (hu:DifferenceUnique (fun x=>x∈E)) :
    ∀ t,KSevenEightFive.FiveSum (fun x=>x∈E) t := by
  intro t
  classical
  by_cases h:KSevenEightFive.FiveSum (fun x=>x∈E) t
  · exact h
  · exfalso
    obtain ⟨H,hl,hs,hup,ha⟩:=FiveIncidence.fiveHoleIncidence (m*m+3*m+3) E hn hu t h
    exact largeIncidenceImpossible m (FourfoldFixedness.pairSums E).length (m*m+3*m+3) H hm rfl
      (by simpa [hlen] using ha) hl (by simpa [hlen] using hs) (by simpa [hlen] using hup)

#print axioms largeIncidenceImpossible
#print axioms fiveLargeCyclic
end FiveLarge
