module
public import FourfoldProof.FiveK9Correlation
@[expose] public section
namespace FiveK9Bridge
open FourfoldStructural FourfoldSums HallFrob HallNormalizedConv HallPairs HallCount
open FiveK9Correlation

abbrev G := Fin 91

/-- List of all nonzero ordered differences, with their actual provenance. -/
def diffList (E : List G) : List G :=
  (orderedPairs E).map (fun p=>p.1-p.2)

theorem diffListNodup (E : List G) (hn : E.Nodup)
    (hu : DifferenceUnique (fun x=>x∈E)) : (diffList E).Nodup := by
  unfold diffList
  apply nodupMapOfInjOn _ _ (nodupOrderedPairs E hn)
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
  obtain ⟨ha,hb',hab⟩ := (memOrderedPairs hn).mp ha
  obtain ⟨hc,hd,hcd⟩ := (memOrderedPairs hn).mp hb
  obtain ⟨h1,h2⟩ := hu a b c d ha hb' hc hd hab hcd he
  simp [h1,h2]

/-- Integer convolution of actual list coefficients is the ordered sum count. -/
theorem cast_sum_count (E : List G) (d : G) :
    convI 91 (fun t=>Int.ofNat (coeff E t)) (fun t=>Int.ofNat (coeff E t)) d =
      Int.ofNat (ordCoeff E d) := by
  rw [convICastNat 91,convPair (List.finRange 91) E E (List.nodup_finRange _) (fun _=>by simp)]
  rfl

/-- Integer correlation of actual list coefficients is the ordered difference count. -/
theorem cast_diff_count (E : List G) (d : G) :
    corrI 91 (fun t=>Int.ofNat (coeff E t)) d=Int.ofNat (diffCoeff E d) := by
  unfold corrI negI
  rw [convICastNat 91]
  have he : (fun t : G=>coeff E (-t)) = coeff (E.map (fun t=>-t)) := by
    funext t
    exact (coeffNeg E t).symm
  rw [he, diffAsConv (List.finRange 91) E (List.nodup_finRange _) (fun _=>by simp)]

/-- Ordered sum representations are at most two times actual pair-sum support. -/
theorem actual_sum_bound (E A : List G) (hn : E.Nodup)
    (hu : DifferenceUnique (fun x=>x∈E))
    (hA : ∀ t:G, t∈A ↔ ∃ x y:G, x∈E∧y∈E∧t=x+y) (d : G) :
    convI 91 (fun t=>Int.ofNat (coeff E t)) (fun t=>Int.ofNat (coeff E t)) d ≤
      2*(if d∈A then 1 else 0 : Int) := by
  rw [cast_sum_count]
  have hU := usumsNodup (fun x:G=>x∈E) hu E hn (fun x hx=>hx)
  have he : d∈usums E ↔ d∈A := by
    constructor
    · intro h
      obtain ⟨x,y,hx,hy,hxy⟩ := usumsSound E d h
      exact (hA d).mpr ⟨x,y,hx,hy,hxy.symm⟩
    · intro h
      obtain ⟨x,y,hx,hy,hxy⟩ := (hA d).mp h
      rw [hxy]
      exact usumsComplete E x y hx hy
  have hp : ordCoeff E d + diagCoeff E d = 2*(if d∈A then 1 else 0) := by
    unfold ordCoeff diagCoeff
    rw [orderedDiag (fun t:G=>decide (t=d)) E, tallyNodupEq _ _ hU]
    by_cases h : d∈A
    · have hm : d∈usums E := he.mpr h
      simp [h,hm]
    · have hm : d∉usums E := fun hh=>h (he.mp hh)
      simp [h,hm]
  by_cases h : d∈A <;> simp [h] at hp ⊢ <;> omega

/-- Nonzero differences have coefficient one by the actual Sidon hypothesis. -/
theorem diff_support_le (E : List G) (hn : E.Nodup)
    (hu : DifferenceUnique (fun x=>x∈E)) (d : G) :
    Int.ofNat (coeff (diffList E) d) ≤ corrI 91 (fun t=>Int.ofNat (coeff E t)) d := by
  rw [cast_diff_count, coeffIndicator _ (diffListNodup E hn hu)]
  by_cases h : d∈diffList E
  · obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp h
    obtain ⟨ha,hb,hnab⟩ := (memOrderedPairs hn).mp hab
    have hne : d≠0 := by
      intro hd
      apply hnab
      change a-b=d at he
      grind only []
    have hd := diffCoeffOne (fun t:G=>t∈E) hu E hn (fun t ht=>ht) d a b hne ha hb he
    simp [h,hd]
  · simp [h]

/-- Fully connects the k=9 correlation bound to the same actual Sidon E
    and its 2E support list A. -/
theorem actualCorr_lower6 (E A:List G) (hEN:E.Nodup) (hEL:E.length=8)
    (hEU:DifferenceUnique (fun x=>x∈E))
    (hA:∀ t:G, t∈A ↔ ∃ x y:G, x∈E∧y∈E∧t=x+y) (d:G) :
    6 ≤ FiveK9Correlation.corrI 91 (fun t=>if t∈A then 1 else 0) d := by
  let f : G→Int := fun t=>Int.ofNat (coeff E t)
  let N : G→Int := fun t=>Int.ofNat (coeff (diffList E) t)
  have hDN := diffListNodup E hEN hEU
  have hN : ∀ t, 0 ≤ N t ∧ N t ≤ 1 := by
    intro t
    have hh := coeffLeOne (diffList E) hDN t
    dsimp [N]
    omega
  have hNsize : totalI (List.finRange 91) N=56 := by
    have hh : (diffList E).length=56 := by
      unfold diffList
      rw [List.length_map,lengthOrderedPairs,hEL] <;> decide
    calc
      totalI (List.finRange 91) N =
        Int.ofNat (HallFrob.total (List.finRange 91) (coeff (diffList E))) :=
          totalICastNat (List.finRange 91) (coeff (diffList E))
      _ = Int.ofNat (diffList E).length := congrArg Int.ofNat
          (coeffAug (List.finRange 91) (diffList E) (List.nodup_finRange _) (fun _=>by simp))
      _ = 56 := by rw [hh] <;> decide
  apply corrA_lower6 f (fun t=>if t∈A then 1 else 0) N
  · intro t; dsimp [f]; omega
  · intro t; split <;> omega
  · exact actual_sum_bound E A hEN hEU hA
  · exact hN
  · exact hNsize
  · exact diff_support_le E hEN hEU

#print axioms diffListNodup
#print axioms cast_sum_count
#print axioms cast_diff_count
#print axioms actual_sum_bound
#print axioms diff_support_le
#print axioms actualCorr_lower6
end FiveK9Bridge
