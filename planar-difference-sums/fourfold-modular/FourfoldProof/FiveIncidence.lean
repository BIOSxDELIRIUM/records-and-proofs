module
public import FourfoldProof.Base
public import FourfoldProof.KSevenEightFive
@[expose] public section
namespace FiveIncidence
open HallFirstMoment HallMoment HallFinite HallPairs HallCount
open FourfoldStructural FourfoldFixedness
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

section Ring
variable {R:Type} [Lean.Grind.CommRing R] [DecidableEq R]
theorem addRightCancel (a x y:R) (h:a+x=a+y) : x=y := by grind only []
theorem subReflect (t a b:R) (h:t-a=t-b) : a=b := by grind only []
theorem addDiff (a b x y:R) (h:a+x=b+y) : y-x=a-b := by grind only []
theorem subEqZero (a b:R) (h:a-b=0) : a=b := by grind only []
theorem sumFromReflect (t x a:R) (h:t-x=a) : t-a=x := by grind only []
theorem reflectOfReflect (t x a:R) (h:t-a=x) : t-x=a := by grind only []
theorem fiveArrange (a b c d e t:R) (h:t-((a+b)+e)=c+d) : a+b+c+d+e=t := by grind only []

/-- Collision injection: each ordered distinct pair of A determines at most one
    ordered collision of incidences from A×E, since E has unique nonzero differences. -/
theorem collisionBound (A E:List R) (hA:A.Nodup) (hE:E.Nodup)
    (hu:DifferenceUnique (fun x=>x∈E)) :
    (sameKeyPairs (fun p:R×R=>p.1+p.2) (product A E)).length≤A.length*(A.length-1) := by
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
  have hmap : (C.map g).Nodup:=nodupMapOfInjOn g C hC hinj
  have hsub : C.map g⊆orderedPairs A := by
    intro w hw
    obtain ⟨⟨⟨a,e⟩,⟨b,z⟩⟩,hc,heq⟩:=List.mem_map.mp hw
    have heq':(a,b)=w:=heq
    obtain ⟨hpa,hpb,hneq,hk⟩:=(sameKeyMem f P hP (a,e) (b,z)).mp hc
    obtain ⟨ha,he⟩:=(memProduct a e A E).mp hpa
    obtain ⟨hb,hz⟩:=(memProduct b z A E).mp hpb
    change a+e=b+z at hk
    have hab:a≠b:=by
      intro h
      subst b
      exact hneq (by rw [addRightCancel a e z hk])
    rw [←heq']
    exact (memOrderedPairs hA).mpr ⟨ha,hb,hab⟩
  have hlen:=hmap.length_le_of_subset hsub
  rw [List.length_map,lengthOrderedPairs] at hlen
  exact hlen
end Ring

theorem sumFreqMap {α K:Type} [DecidableEq K] (f:α→K) (P:List α) (U:List K) :
    (U.map (fun x=>freq x (P.map f))).sum=keySum f P U := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    change freq x (P.map f)+(xs.map (fun x=>freq x (P.map f))).sum=tallyKey f x P+keySum f P xs
    rw [ih,HallMoment.freqTally]

theorem natSqSplit (x:Nat) : x*x=x+x*(x-1) := by
  cases x with
  | zero => rfl
  | succ x =>
    simp only [Nat.succ_eq_add_one,show x+1-1=x by omega,Nat.mul_add,Nat.mul_one]
    omega

theorem sumFreqSquare {K:Type} [DecidableEq K] (U X:List K) :
    (U.map (fun x=>freq x X * freq x X)).sum =
       (U.map (fun x=>freq x X)).sum + moment U X := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    simp only [List.map_cons,List.sum_cons,moment,ih]
    have h:=natSqSplit (freq x X)
    omega

section Finite
variable (v:Nat) [NeZero v]
abbrev R := Fin v

def freeKeys (A:List (R v)) (t:R v) : List (R v) :=
  (List.finRange v).filter (fun x=>decide (t-x∉A))

theorem freeKeysNodup (A:List (R v)) (t:R v) : (freeKeys v A t).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange _)

theorem freeKeysMem (A:List (R v)) (t x:R v) : x∈freeKeys v A t ↔ t-x∉A := by simp [freeKeys]

theorem freeKeysLength (A:List (R v)) (hA:A.Nodup) (t:R v) :
    (freeKeys v A t).length+A.length=v := by
  let U:=freeKeys v A t
  let B:=A.map (fun x=>t-x)
  have hB:B.Nodup := nodupMapOfInjOn _ A hA (fun x _ y _ h=>subReflect t x y h)
  have hm (x:R v) : x∈B↔t-x∈A := by
    constructor
    · intro hx
      obtain ⟨a,ha,he⟩:=List.mem_map.mp hx
      have ee:=reflectOfReflect t x a he
      rwa [ee]
    · intro hx
      exact List.mem_map.mpr ⟨t-x,hx,sumFromReflect t x (t-x) rfl⟩
  have hU:U.Nodup := freeKeysNodup v A t
  have hn:(U++B).Nodup:=List.nodup_append.mpr ⟨hU,hB,by
    intro a ha b hb he
    subst b
    exact (freeKeysMem v A t a).mp ha ((hm a).mp hb)⟩
  have hperm := permFromNodupMem (U++B) (List.finRange v) hn (List.nodup_finRange _) (by
    intro x
    constructor
    · intro _; simp
    · intro _
      by_cases hx:t-x∈A
      · exact List.mem_append.mpr (Or.inr ((hm x).mpr hx))
      · exact List.mem_append.mpr (Or.inl ((freeKeysMem v A t x).mpr hx)))
  have hl:=hperm.length_eq
  simpa [U,B] using hl

/-- Finite incidence list on the complement of t-A for a hole t in 5E.
    h(x) counts translates A+e, and each such incidence is indexed once. -/
theorem fiveHoleIncidence (E:List (R v)) (hn:E.Nodup)
    (hu:DifferenceUnique (fun x=>x∈E)) (t:R v)
    (hole:¬KSevenEightFive.FiveSum (fun x=>x∈E) t) :
    let A:=FourfoldFixedness.pairSums E
    ∃ H:List Nat, H.length+A.length=v ∧
      H.sum=A.length*E.length ∧
      (H.map (fun x=>x*x)).sum≤A.length*E.length+A.length*(A.length-1) ∧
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
  have hcoll := collisionBound A E hA hn hu
  have hm : moment U (P.map f)≤A.length*(A.length-1) := by
    rw [orderedSecondMoment U (P.map f) hU hcoverMap,←sameKeyLength f P]
    exact hcoll
  refine ⟨H,?_,hsum,?_,pairSumsLength E⟩
  · change (U.map _).length+A.length=v
    rw [List.length_map]
    exact freeKeysLength v A hA t
  · change (H.map (fun x=>x*x)).sum≤_
    unfold H
    rw [List.map_map]
    change (U.map (fun x=>freq x (P.map f)*freq x (P.map f))).sum≤_
    rw [sumFreqSquare]
    change H.sum+moment U (P.map f)≤A.length*E.length+A.length*(A.length-1)
    omega
end Finite

#print axioms collisionBound
#print axioms fiveHoleIncidence
end FiveIncidence
