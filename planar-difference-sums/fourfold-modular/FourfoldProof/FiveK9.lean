module
public import FourfoldProof.FiveIncidenceFiltered
public import FourfoldProof.FiveK9Bridge
public import FourfoldProof.FiniteIncidenceCS
@[expose] public section
namespace FiveK9
open HallFirstMoment HallPairs HallCount HallFinite HallNormalizedConv
open FourfoldStructural FourfoldFixedness FiveIncidence FiveIncidenceFiltered
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

abbrev F := Fin 91

theorem negSub {R:Type} [Lean.Grind.CommRing R] (a b:R) : -(a-b)=b-a := by grind only []
theorem subSolution {R:Type} [Lean.Grind.CommRing R] (a b d:R) (h:a-b=d) : b=a-d := by grind only []
theorem subRestore {R:Type} [Lean.Grind.CommRing R] (a d:R) : a-(a-d)=d := by grind only []
theorem subNonfixed {R:Type} [Lean.Grind.CommRing R] (a d:R) (h:d≠0) : a≠a-d := by
  intro e
  apply h
  grind only []

theorem totalInd {α:Type} (L:List α) (P:α→Prop) [DecidablePred P] :
    totalI L (fun x=>if P x then 1 else 0)=((L.filter (fun x=>decide (P x))).length:Int) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h:P a <;> simp [totalI,List.filter,h,ih] <;> omega

def fibre (A:List F) (d:F) : List (F×F) :=
  (orderedPairs A).filter (fun p=>decide (p.1-p.2=d))

/-- The autocorrelation of the actual set indicator is the number of ordered
A-pairs of the specified nonzero difference. -/
theorem corrFibre (A:List F) (hA:A.Nodup) (d:F) (hd:d≠0) :
    FiveK9Correlation.corrI 91 (fun t=>if t∈A then 1 else 0) d = ((fibre A d).length:Int) := by
  let U := (List.finRange 91).filter (fun x:F=>decide (x∈A∧x-d∈A))
  let L := fibre A d
  have hL:L.Nodup:=List.Pairwise.filter _ (nodupOrderedPairs A hA)
  have hU:U.Nodup:=List.Pairwise.filter _ (List.nodup_finRange _)
  have hinj : ∀ x∈L,∀ y∈L,x.1=y.1→x=y := by
    rintro ⟨a,b⟩ hx ⟨c,e⟩ hy he
    have he':a=c:=he
    subst c
    have h1:a-b=d:=of_decide_eq_true (List.mem_filter.mp hx).2
    have h2:a-e=d:=of_decide_eq_true (List.mem_filter.mp hy).2
    have hb:=subSolution a b d h1
    have he:=subSolution a e d h2
    simp [hb,he]
  have hm : ∀x,x∈U↔∃p∈L,p.1=x := by
    intro x
    constructor
    · intro hx
      have hs : x∈A∧x-d∈A:=of_decide_eq_true (List.mem_filter.mp hx).2
      exact ⟨(x,x-d),List.mem_filter.mpr ⟨(memOrderedPairs hA).mpr ⟨hs.1,hs.2,subNonfixed x d hd⟩,
        decide_eq_true (subRestore x d)⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,hp,he⟩
      have e:a=x:=he
      subst a
      obtain ⟨ha,hb,hne⟩:=(memOrderedPairs hA).mp (List.mem_filter.mp hp).1
      have hd':x-b=d:=of_decide_eq_true (List.mem_filter.mp hp).2
      have hb':b=x-d:=subSolution x b d hd'
      exact List.mem_filter.mpr ⟨by simp,decide_eq_true ⟨ha,hb' ▸ hb⟩⟩
  have hlen:=HallCount.lengthOfBijection Prod.fst L U hL hU hinj hm
  have hcorr : FiveK9Correlation.corrI 91 (fun t=>if t∈A then 1 else 0) d =
      totalI (List.finRange 91) (fun x=>if x∈A∧x-d∈A then 1 else 0) := by
    unfold FiveK9Correlation.corrI convI FiveK9Correlation.negI
    apply totalICongr
    intro x
    rw [negSub d x]
    by_cases h:x∈A <;> by_cases h':x-d∈A <;> simp [h,h']
  rw [hcorr,totalInd]
  change (U.length:Int)=(L.length:Int)
  rw [hlen]

def missingKeys (E:List F) : List F :=
  (nonzeroList 91).filter (fun x=>decide (x∉diffSupport E))

theorem missingKeysLength (E:List F) (hn:E.Nodup) (hu:DifferenceUnique (fun x=>x∈E)) (hl:E.length=8) :
    (missingKeys E).length=34 := by
  let N:=diffSupport E
  let M:=missingKeys E
  have hN:N.Nodup:=diffSupportNodup E hn hu
  have hM:M.Nodup:=List.Pairwise.filter _ (nonzeroNodup 91)
  have hNZ : N⊆nonzeroList 91 := by
    intro x hx
    obtain ⟨a,b,ha,hb,hne,he⟩:=(diffSupportMem E hn x).mp hx
    apply (nonzeroMem 91 x).mpr
    intro h
    exact hne (subEqZero a b (he.trans h))
  have hMN:(M++N).Nodup:=List.nodup_append.mpr ⟨hM,hN,by
    intro a ha b hb he
    subst b
    exact (of_decide_eq_true (List.mem_filter.mp ha).2) hb⟩
  have hperm:=permFromNodupMem (M++N) (nonzeroList 91) hMN (nonzeroNodup 91) (by
    intro x
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hm|hn'
      · exact (List.mem_filter.mp hm).1
      · exact hNZ hn'
    · intro hx
      by_cases h:x∈N
      · exact List.mem_append.mpr (Or.inr h)
      · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)))
  have hlen:=hperm.length_eq
  rw [List.length_append,nonzeroLength] at hlen
  have hNlen:N.length=56:=by
    change (diffSupport E).length=56
    rw [diffSupportLength,hl] <;> decide
  change M.length=34
  omega

def omittedPairs (A E:List F) : List (F×F) :=
  (orderedPairs A).filter (fun p=>decide (p.1-p.2∉diffSupport E))

theorem splitFilterLen {α:Type} (P:α→Bool) (L:List α) :
    (L.filter P).length+(L.filter (fun x=> !(P x))).length=L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h:P a <;> simp [List.filter,h,ih] <;> omega

theorem partitionLength (A E:List F) :
    (retainedPairs A E).length+(omittedPairs A E).length=A.length*(A.length-1) := by
  have h:=splitFilterLen (fun p:F×F=>decide (p.1-p.2∈diffSupport E)) (orderedPairs A)
  rw [lengthOrderedPairs] at h
  have hf : (fun p:F×F=> !decide (p.1-p.2∈diffSupport E))=
      (fun p:F×F=>decide (p.1-p.2∉diffSupport E)) := by
    funext p
    by_cases h:p.1-p.2∈diffSupport E <;> simp [h]
  rw [hf] at h
  exact h

theorem tallyFilterLength {α K:Type} [DecidableEq K] (f:α→K) (d:K) (L:List α) :
    tallyKey f d L=(L.filter (fun x=>decide (f x=d))).length := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h:f a=d <;> simp [tallyKey,List.filter,h,ih] <;> omega

theorem omittedTally (A E:List F) (hA:A.Nodup) (d:F) (hd:d∉diffSupport E) :
    tallyKey (fun p:F×F=>p.1-p.2) d (omittedPairs A E)=(fibre A d).length := by
  rw [tallyFilterLength]
  let L := (omittedPairs A E).filter (fun p=>decide (p.1-p.2=d))
  let T := fibre A d
  have hnL:L.Nodup:=List.Pairwise.filter _ (List.Pairwise.filter _ (nodupOrderedPairs A hA))
  have hnT:T.Nodup:=List.Pairwise.filter _ (nodupOrderedPairs A hA)
  have hm : ∀p,p∈L↔p∈T := by
    intro p
    simp only [L,T,omittedPairs,fibre,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hp,_⟩,he⟩
      exact ⟨hp,he⟩
    · rintro ⟨hp,he⟩
      exact ⟨⟨hp,by rw [he]; exact hd⟩,he⟩
  exact (permFromNodupMem L T hnL hnT hm).length_eq

theorem keySumLower {α K:Type} [DecidableEq K] (f:α→K) (L:List α) (U:List K) (b:Nat)
    (h:∀ x∈U,b≤tallyKey f x L) : b*U.length≤keySum f L U := by
  induction U with
  | nil => simp [keySum]
  | cons a U ih =>
    have ha:=h a (by simp)
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [keySum,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem omittedLower204 (A E:List F) (hA:A.Nodup) (hE:E.Nodup)
    (hEL:E.length=8) (hu:DifferenceUnique (fun x=>x∈E))
    (hMem:∀t,t∈A↔∃x y,x∈E∧y∈E∧t=x+y) :
    204≤(omittedPairs A E).length := by
  let M:=missingKeys E
  let C:=omittedPairs A E
  let f:F×F→F:=fun p=>p.1-p.2
  have hM:M.Nodup:=List.Pairwise.filter _ (nonzeroNodup 91)
  have hcov:∀p,p∈C→f p∈M := by
    rintro ⟨a,b⟩ hp
    have hh:=List.mem_filter.mp hp
    obtain ⟨ha,hb,hne⟩:=(memOrderedPairs hA).mp hh.1
    have hd:a-b≠0:=fun e=>hne (subEqZero a b e)
    exact List.mem_filter.mpr ⟨(nonzeroMem 91 _).mpr hd,hh.2⟩
  have hlower : ∀ d∈M,6≤tallyKey f d C := by
    intro d hd
    have hh:=List.mem_filter.mp hd
    have hdn : d∉diffSupport E:=of_decide_eq_true hh.2
    have hdz:d≠0:=(nonzeroMem 91 d).mp hh.1
    have hcorr:=FiveK9Bridge.actualCorr_lower6 E A hE hEL hu hMem d
    rw [corrFibre A hA d hdz] at hcorr
    change 6≤tallyKey (fun p:F×F=>p.1-p.2) d (omittedPairs A E)
    rw [omittedTally A E hA d hdn]
    omega
  have h:=keySumLower f C M 6 hlower
  rw [firstMoment f C M hM hcov] at h
  have hlen:M.length=34:=missingKeysLength E hE hu hEL
  rw [hlen] at h
  exact h

theorem weightTotal (H:List Nat) : totalI H (fun x=>(x:Int))=(H.sum:Int) := by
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

/-- Every eight-element Sidon subset of Z91 has fivefold coverage. -/
theorem fiveK9Cyclic (E:List F) (hn:E.Nodup) (hl:E.length=8)
    (hu:DifferenceUnique (fun x=>x∈E)) :
    ∀ t,KSevenEightFive.FiveSum (fun x=>x∈E) t := by
  classical
  intro t
  by_cases h:KSevenEightFive.FiveSum (fun x=>x∈E) t
  · exact h
  · exfalso
    let A:=FourfoldFixedness.pairSums E
    have hA:A.Nodup:=pairSumsNodup (fun x=>x∈E) hu E hn (fun _ h=>h)
    have hMem : ∀t,t∈A↔∃x y,x∈E∧y∈E∧t=x+y := by
      intro x
      constructor
      · intro hx
        obtain ⟨a,b,ha,hb,he⟩:=(memPairSums E x).mp hx
        exact ⟨a,b,ha,hb,he.symm⟩
      · rintro ⟨a,b,ha,hb,he⟩
        exact (memPairSums E x).mpr ⟨a,b,ha,hb,he.symm⟩
    obtain ⟨H,hLen,hSum,hSq,hAL⟩:=fiveHoleIncidenceFiltered 91 E hn hu t h
    change 2*A.length=E.length*(E.length+1) at hAL
    have hAL':A.length=36:=by rw [hl] at hAL; omega
    change H.length+A.length=91 at hLen
    change H.sum=A.length*E.length at hSum
    change (H.map (fun x=>x*x)).sum=A.length*E.length+(retainedPairs A E).length at hSq
    have hO:=omittedLower204 A E hA hn hl hu hMem
    have hpart:=partitionLength A E
    rw [hAL'] at hpart
    rw [hAL'] at hLen hSum hSq
    rw [hl] at hSum hSq
    have hlen:H.length=55:=by omega
    have hsum:H.sum=288:=by omega
    have hsq:(H.map (fun x=>x*x)).sum≤1344:=by omega
    have hcs:=FiniteIncidenceCS.cauchy_int H (fun x=>(x:Int))
    rw [weightTotal H,weightSquare H,hsum,hlen] at hcs
    have hupp : Int.ofNat ((H.map (fun (x:Nat)=>x*x)).sum)≤1344 := Int.ofNat_le.mpr hsq
    exact CombinatorialFiveArithmetic.k9_incidence_impossible _ hupp hcs

#print axioms corrFibre
#print axioms omittedLower204
#print axioms fiveK9Cyclic
end FiveK9
