module
public import FourfoldProof.FiveIncidence
@[expose] public section
namespace FiveIncidenceFiltered
open FiveIncidence HallFirstMoment HallMoment HallFinite HallPairs HallCount
open FourfoldStructural FourfoldFixedness
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
section Ring
variable {R:Type} [Lean.Grind.CommRing R] [DecidableEq R]

/-- All nonzero differences from the actual retained Sidon set. -/
def diffSupport (E:List R) : List R :=
  (orderedPairs E).map (fun w=>w.1-w.2)

def retainedPairs (A E:List R) : List (R×R) :=
  (orderedPairs A).filter (fun w=>decide (w.1-w.2∈diffSupport E))

theorem diffSupportMem (E:List R) (hE:E.Nodup) (d:R) :
    d∈diffSupport E↔∃ a b,a∈E∧b∈E∧a≠b∧a-b=d := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩:=List.mem_map.mp h
    obtain ⟨ha,hb,hne⟩:=(memOrderedPairs hE).mp hab
    exact ⟨a,b,ha,hb,hne,he⟩
  · rintro ⟨a,b,ha,hb,hne,he⟩
    exact List.mem_map.mpr ⟨(a,b),(memOrderedPairs hE).mpr ⟨ha,hb,hne⟩,he⟩

theorem diffSupportNodup (E:List R) (hE:E.Nodup) (hu:DifferenceUnique (fun x=>x∈E)) :
    (diffSupport E).Nodup := by
  apply nodupMapOfInjOn _ _ (nodupOrderedPairs E hE)
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
  obtain ⟨ha',hb',hne⟩:=(memOrderedPairs hE).mp ha
  obtain ⟨hc',hd',hne'⟩:=(memOrderedPairs hE).mp hb
  obtain ⟨e1,e2⟩:=hu a b c d ha' hb' hc' hd' hne hne' he
  simp [e1,e2]

theorem diffSupportLength (E:List R) :
    (diffSupport E).length=E.length*(E.length-1) := by
  rw [diffSupport,List.length_map,lengthOrderedPairs]

theorem sumOfDiff (a b z e:R) (h:z-e=a-b) : a+e=b+z := by grind only []

/-- Exact collision cardinality: only actual retained E differences contribute;
    the same-key incidence pairs correspond bijectively to filtered ordered A pairs. -/
theorem filteredCollisionCount (A E:List R) (hA:A.Nodup) (hE:E.Nodup)
    (hu:DifferenceUnique (fun x=>x∈E)) :
    (sameKeyPairs (fun p:R×R=>p.1+p.2) (product A E)).length=(retainedPairs A E).length := by
  let P:=product A E
  let f:R×R→R:=fun p=>p.1+p.2
  let C:=sameKeyPairs f P
  let g:(R×R)×(R×R)→R×R:=fun w=>(w.1.1,w.2.1)
  have hP:P.Nodup:=nodupProduct A E hA hE
  have hC:C.Nodup:=nodupSameKey f P hP
  have hinj : ∀ x∈C,∀ y∈C,g x=g y→x=y := by
    rintro ⟨⟨a,e⟩,⟨a',e'⟩⟩ hx ⟨⟨b,z⟩,⟨b',z'⟩⟩ hy hg
    have h1 : a=b := congrArg Prod.fst hg
    have h2 : a'=b' := congrArg Prod.snd hg
    subst b
    subst b'
    obtain ⟨hpa,hpa',hn,hk⟩:=(sameKeyMem f P hP (a,e) (a',e')).mp hx
    obtain ⟨hpb,hpb',hn',hk'⟩:=(sameKeyMem f P hP (a,z) (a',z')).mp hy
    obtain ⟨ha,he⟩:=(memProduct a e A E).mp hpa
    obtain ⟨ha',he'⟩:=(memProduct a' e' A E).mp hpa'
    obtain ⟨_,hz⟩:=(memProduct a z A E).mp hpb
    obtain ⟨_,hz'⟩:=(memProduct a' z' A E).mp hpb'
    change a+e=a'+e' at hk
    change a+z=a'+z' at hk'
    have hdiff:=addDiff a a' e e' hk
    have hdiff':=addDiff a a' z z' hk'
    have hne:e'≠e := by
      intro heq
      have haa:a=a' := by grind only []
      exact hn (by simp [haa,heq])
    have hne':z'≠z := by
      intro heq
      have haa:a=a' := by grind only []
      exact hn' (by simp [haa,heq])
    obtain ⟨h1,h2⟩:=hu e' e z' z he' he hz' hz hne hne' (hdiff.trans hdiff'.symm)
    simp [h1,h2]
  have hR:(retainedPairs A E).Nodup := List.Pairwise.filter _ (nodupOrderedPairs A hA)
  have hmem : ∀w,w∈retainedPairs A E↔∃ x∈C,g x=w := by
    rintro ⟨a,b⟩
    constructor
    · intro hw
      have hh:=List.mem_filter.mp hw
      obtain ⟨ha,hb,hab⟩:=(memOrderedPairs hA).mp hh.1
      have hd:a-b∈diffSupport E:=of_decide_eq_true hh.2
      obtain ⟨z,e,hz,he,hze,hDiff⟩:=(diffSupportMem E hE (a-b)).mp hd
      have hk:=sumOfDiff a b z e hDiff
      have hne : (a,e)≠(b,z) := by
        intro h
        exact hab (congrArg Prod.fst h)
      refine ⟨((a,e),(b,z)),?_,rfl⟩
      exact (sameKeyMem f P hP (a,e) (b,z)).mpr
        ⟨(memProduct a e A E).mpr ⟨ha,he⟩,(memProduct b z A E).mpr ⟨hb,hz⟩,hne,hk⟩
    · rintro ⟨⟨⟨a',e⟩,⟨b',z⟩⟩,hc,heq⟩
      have ea:a'=a:=congrArg Prod.fst heq
      have eb:b'=b:=congrArg Prod.snd heq
      subst a'
      subst b'
      obtain ⟨hpa,hpb,hneq,hk⟩:=(sameKeyMem f P hP (a,e) (b,z)).mp hc
      obtain ⟨ha,he⟩:=(memProduct a e A E).mp hpa
      obtain ⟨hb,hz⟩:=(memProduct b z A E).mp hpb
      change a+e=b+z at hk
      have hab:a≠b:=by
        intro h
        subst b
        exact hneq (by rw [addRightCancel a e z hk])
      have hze:z≠e:=by
        intro h
        subst z
        have ee:a=b:=by grind only []
        exact hab ee
      exact List.mem_filter.mpr ⟨(memOrderedPairs hA).mpr ⟨ha,hb,hab⟩,
        decide_eq_true ((diffSupportMem E hE (a-b)).mpr ⟨z,e,hz,he,hze,addDiff a b e z hk⟩)⟩
  exact HallCount.lengthOfBijection g C (retainedPairs A E) hC hR hinj hmem

end Ring

section Finite
variable (v:Nat) [NeZero v]

theorem fiveHoleIncidenceFiltered (E:List (R v)) (hn:E.Nodup)
    (hu:DifferenceUnique (fun x=>x∈E)) (t:R v)
    (hole:¬KSevenEightFive.FiveSum (fun x=>x∈E) t) :
    let A:=FourfoldFixedness.pairSums E
    ∃ H:List Nat, H.length+A.length=v ∧
      H.sum=A.length*E.length ∧
      (H.map (fun x=>x*x)).sum=A.length*E.length+(retainedPairs A E).length ∧
      2*A.length=E.length*(E.length+1) := by
  let A:=FourfoldFixedness.pairSums E
  let P:=product A E
  let f:R v×R v→R v:=fun p=>p.1+p.2
  let U:=freeKeys v A t
  let H:=U.map (fun x=>freq x (P.map f))
  have hA:A.Nodup:=pairSumsNodup (fun x=>x∈E) hu E hn (fun _ h=>h)
  have hU:U.Nodup:=freeKeysNodup v A t
  have hP:P.Nodup:=nodupProduct A E hA hn
  have hcover : ∀p,p∈P→f p∈U := by
    rintro ⟨a,e⟩ hp
    obtain ⟨ha,he⟩:=(memProduct a e A E).mp hp
    apply (freeKeysMem v A t _).mpr
    intro hh
    obtain ⟨b,c,hb,hc,hbc⟩:=(memPairSums E a).mp ha
    obtain ⟨d,g,hd,hg,hdg⟩:=(memPairSums E (t-(a+e))).mp hh
    have hs:t-((b+c)+e)=d+g := by rw [hbc,hdg]
    exact hole ⟨b,c,d,g,e,hb,hc,hd,hg,he,fiveArrange b c d g e t hs⟩
  have hcoverMap : ∀x,x∈P.map f→x∈U := by
    intro x hx
    obtain ⟨p,hp,he⟩:=List.mem_map.mp hx
    exact he ▸ hcover p hp
  have hsum:H.sum=A.length*E.length := by
    change (U.map (fun x=>freq x (P.map f))).sum=_
    rw [sumFreqMap,firstMoment f P U hU hcover]
    exact productLength A E
  have hcoll := filteredCollisionCount A E hA hn hu
  have hm : moment U (P.map f)=(retainedPairs A E).length := by
    rw [orderedSecondMoment U (P.map f) hU hcoverMap,←sameKeyLength f P]
    exact hcoll
  refine ⟨H,?_,hsum,?_,pairSumsLength E⟩
  · change (U.map _).length+A.length=v
    rw [List.length_map]
    exact freeKeysLength v A hA t
  · change (H.map (fun x=>x*x)).sum=_
    unfold H
    rw [List.map_map]
    change (U.map (fun x=>freq x (P.map f)*freq x (P.map f))).sum=_
    rw [sumFreqSquare]
    change H.sum+moment U (P.map f)=_
    rw [hsum,hm]
end Finite
#print axioms diffSupportNodup
#print axioms filteredCollisionCount
#print axioms fiveHoleIncidenceFiltered
end FiveIncidenceFiltered
