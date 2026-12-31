module
public import FourfoldProof.KSevenEightFullV2
@[expose] public section
namespace KSixImpossible
open HallK5 (allC allCIff)
open FourfoldStructural FourfoldOrbits FourfoldCentering FourfoldFixedness FourfoldIntegrated FourfoldConcrete
abbrev F6 := Fin 43

def orbIter6 (x:F6) : List F6 :=
  (List.range 14).map (fun j=>HallPeriod.iter (fun y:F6=>2*y) j x)
theorem orbNodup6 : allC (fun x:F6=>decide (x=0) || decide (orbIter6 x).Nodup) (List.finRange 43)=true := by decide

theorem centeredImpossible6 (L:List F6) (hn:L.Nodup) (hl:L.length=7)
    (hcl:∀ x∈L,(2:F6)*x∈L) : False := by
  have hx : ∃x,x∈L∧x≠0 := by
    classical
    by_cases h : ∃x,x∈L∧x≠0
    · exact h
    · exfalso
      have hsub : L⊆([0]:List F6) := by
        intro x hx
        by_cases hz:x=0
        · simp [hz]
        · exact False.elim (h ⟨x,hx,hz⟩)
      have hbound := hn.length_le_of_subset hsub
      simp [hl] at hbound
  obtain ⟨x,hx,hx0⟩ := hx
  have h := (allCIff _ _).mp orbNodup6 x (by simp)
  have ho : (orbIter6 x).Nodup := by simpa [hx0] using h
  have hsub : orbIter6 x⊆L := by
    intro y hy
    obtain ⟨j,hj,hjy⟩ := List.mem_map.mp hy
    exact hjy ▸ HallOrbitCount.iterClosed (fun y:F6=>2*y) L hcl x hx j
  have hb:=ho.length_le_of_subset hsub
  simp [orbIter6,hl] at hb

theorem full6Impossible (D:List F6) (dn:D.Nodup) (ds:D.length=7)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:F6,x≠0→∃ a b,a∈D∧b∈D∧x=a-b) : False := by
  let c:=canonicalCenter 6 D
  let E:=translatePred (fun x=>x∈D) c
  let L:=translateList D c
  have hm : ∀x,x∈L↔E x := translateListMem _ D c (fun _=>Iff.rfl)
  have hn : L.Nodup := translateListNodup D c dn
  have hl : L.length=7 := by rw [show L.length=D.length from translateListLength D c,ds]
  have huE : DifferenceUnique E := translateDifferenceUnique _ c hu
  have covE : ∀ x:F6,x≠0→∃ a b,E a∧E b∧x=a-b := translateCover _ c cover
  have huL : DifferenceUnique (fun x=>x∈L) := by
    intro a b d e ha hb hd he hab hde hdiff
    exact huE a b d e ((hm a).mp ha) ((hm b).mp hb) ((hm d).mp hd) ((hm e).mp he) hab hde hdiff
  have hcov : HallOverlap.DiffCover (fun x:F6=>x∈L) := by
    intro x hx
    obtain ⟨a,b,ha,hb,he⟩:=covE x hx
    exact ⟨a,b,(hm a).mpr ha,(hm b).mpr hb,he.symm⟩
  have hz:listTotal L=0 := centerSumZero 6 D ds
  have hc := HallCentered.centeredPrimeClosed 6 2 (by decide) (by decide) (by decide) KSevenEightFive.primeTwo L hn hl huL hcov ((totalsEq L).trans hz)
  exact centeredImpossible6 L hn hl hc
#print axioms full6Impossible
end KSixImpossible
