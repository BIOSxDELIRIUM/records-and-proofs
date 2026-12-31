module
public import FourfoldProof.Base
@[expose] public section
namespace HallK5
open FourfoldStructural FourfoldBridge FourfoldOrbits FourfoldFixedness
open FourfoldCentering FourfoldConcrete FourfoldIntegrated

def SixSum (A : F → Prop) (t : F) : Prop :=
  ∃ a b c d e f : F, A a ∧ A b ∧ A c ∧ A d ∧ A e ∧ A f ∧ a+b+c+d+e+f=t
def DeletedTwo (D : F → Prop) (p q : F) : F → Prop :=
  fun x => D x ∧ x≠p ∧ x≠q

def threeSums (E : List F) : List F :=
  E.flatMap (fun a => (pairSums E).map (fun b=>a+b))
def threeSupport (E : List F) : List F :=
  (List.finRange 31).filter (fun t=>anyC (fun u=>decide (u=t)) (threeSums E))
def deletedPairList (D : List F) (p q : F) : List F :=
  D.filter (fun x=>decide (x≠p ∧ x≠q))
def threeLargeB (D : List F) : Bool :=
  allC (fun p=>allC (fun q=>decide (p=q) || decide (16≤(threeSupport (deletedPairList D p q)).length)) D) D

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem threeLarge01 : threeLargeB (pair 1 11)=true := by decide
theorem threeLarge02 : threeLargeB (pair 1 17)=true := by decide
theorem threeLarge03 : threeLargeB (pair 2 3)=true := by decide
theorem threeLarge04 : threeLargeB (pair 2 17)=true := by decide
theorem threeLarge05 : threeLargeB (pair 3 4)=true := by decide
theorem threeLarge06 : threeLargeB (pair 4 6)=true := by decide
theorem threeLarge07 : threeLargeB (pair 6 8)=true := by decide
theorem threeLarge08 : threeLargeB (pair 8 12)=true := by decide
theorem threeLarge09 : threeLargeB (pair 11 16)=true := by decide
theorem threeLarge10 : threeLargeB (pair 12 16)=true := by decide

theorem validThreeLarge (a b:F) (h:(a,b)∈goodPairs) : threeLargeB (pair a b)=true := by
  simp [goodPairs] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact threeLarge01
  · exact threeLarge02
  · exact threeLarge03
  · exact threeLarge04
  · exact threeLarge05
  · exact threeLarge06
  · exact threeLarge07
  · exact threeLarge08
  · exact threeLarge09
  · exact threeLarge10

theorem sortedPairThreeLarge (a b : F) (ha:a∈reps) (hb:b∈reps) (hlt:a.val<b.val) (hc:diffB (pair a b)=true) : threeLargeB (pair a b)=true := by
  have h := (allCIff _ _).mp ((allCIff _ _).mp validPairTable a ha) b hb
  have hg : (a,b)∈goodPairs := by
    simp [hlt,hc] at h
    exact h
  exact validThreeLarge a b hg

theorem supportThreeWitness (E : List F) (z:F) (hz:z∈threeSupport E) :
    ∃ a b c, a∈E ∧ b∈E ∧ c∈E ∧ a+b+c=z := by
  have hh := (List.mem_filter.mp hz).2
  rcases (anyCIff _ _).mp hh with ⟨w,hw,he⟩
  have he' : w=z := of_decide_eq_true he
  unfold threeSums at hw
  rcases List.mem_flatMap.mp hw with ⟨a,ha,hs⟩
  rcases List.mem_map.mp hs with ⟨s,hs,hsw⟩
  rcases pairSumsMem hs with ⟨b,c,hb,hc,hbc⟩
  exact ⟨a,b,c,ha,hb,hc,by grind only []⟩

theorem largePairCover (S:List F) (hn:S.Nodup) (hl:16≤S.length) (t:F) :
    ∃ a b, a∈S ∧ b∈S ∧ a+b=t := by
  classical
  by_cases h : ∃ a b, a∈S ∧ b∈S ∧ a+b=t
  · exact h
  · exfalso
    let R := S.map (fun x=>t-x)
    have hr : R.Nodup := nodupMapInjective' (fun x:F=>t-x) (by intro a b hh; grind only []) S hn
    have happ : (S++R).Nodup := List.nodup_append.mpr ⟨hn,hr,by
      intro a ha b hb hab
      obtain ⟨x,hx,hxb⟩ := List.mem_map.mp hb
      apply h
      exact ⟨a,x,ha,hx,by grind only []⟩⟩
    have hbound : (S++R).length≤(List.finRange 31).length :=
      happ.length_le_of_subset (by intro x hx; simp)
    simp [R] at hbound
    omega

theorem sixWitness (D:List F) (h:threeLargeB D=true) (p q t:F)
    (hp:p∈D) (hq:q∈D) (hne:p≠q) : SixSum (DeletedTwo (fun x=>x∈D) p q) t := by
  let E := deletedPairList D p q
  let S := threeSupport E
  have hL := (allCIff _ _).mp ((allCIff _ _).mp h p hp) q hq
  have hlen : 16≤S.length := by
    change (decide (p=q) || decide (16≤S.length))=true at hL
    simpa [hne] using hL
  have hn : S.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  obtain ⟨a,b,ha,hb,hab⟩ := largePairCover S hn hlen t
  obtain ⟨u,v,w,hu,hv,hw,huvw⟩ := supportThreeWitness E a ha
  obtain ⟨x,y,z,hx,hy,hz,hxyz⟩ := supportThreeWitness E b hb
  have liftE : ∀ m, m∈E → DeletedTwo (fun x=>x∈D) p q m := by
    intro m hm
    have hh := List.mem_filter.mp hm
    exact ⟨hh.1,(of_decide_eq_true hh.2).1,(of_decide_eq_true hh.2).2⟩
  exact ⟨u,v,w,x,y,z,liftE u hu,liftE v hv,liftE w hw,liftE x hx,liftE y hy,liftE z hz,by grind only []⟩

theorem pairSolveSix (D : F→Prop) (a b : F) (ha:a∈reps) (hb:b∈reps) (hlt:a.val<b.val)
    (hm : ∀ x, x∈pair a b ↔ D x)
    (cover : ∀ x : F, x≠0 → ∃ u v, D u ∧ D v ∧ x=u-v)
    (p q t : F) (hp:D p) (hq:D q) (hne:p≠q) : SixSum (DeletedTwo D p q) t := by
  have hc : diffB (pair a b)=true := diffBTrue _ (by
    intro x hx
    rcases cover x hx with ⟨u,v,hu,hv,he⟩
    exact ⟨u,v,(hm u).mpr hu,(hm v).mpr hv,he.symm⟩)
  have hf := sortedPairThreeLarge a b ha hb hlt hc
  obtain ⟨u,v,w,x,y,z,hu,hv,hw,hx,hy,hz,he⟩ := sixWitness (pair a b) hf p q t ((hm p).mpr hp) ((hm q).mpr hq) hne
  have tr : ∀ m, DeletedTwo (fun x=>x∈pair a b) p q m → DeletedTwo D p q m := by
    intro m h
    exact ⟨(hm m).mp h.1,h.2⟩
  exact ⟨u,v,w,x,y,z,tr u hu,tr v hv,tr w hw,tr x hx,tr y hy,tr z hz,he⟩

theorem centeredFromRepListSix (D : F→Prop) (R : List F)
    (hn : R.Nodup) (hl : R.length=2) (hr : ∀ a, a∈R→a∈reps)
    (hmem : ∀ x, D x ↔ ∃ a, a∈R ∧ x∈orb a)
    (cover : ∀ x : F, x≠0 → ∃ u v, D u ∧ D v ∧ x=u-v)
    (p q t : F) (hp:D p) (hq:D q) (hne:p≠q) : SixSum (DeletedTwo D p q) t := by
  obtain ⟨a,b,hR⟩ : ∃ a b : F, R=[a,b] := by
    cases R with
    | nil => simp at hl
    | cons a R =>
      cases R with
      | nil => simp at hl
      | cons b R =>
        cases R with
        | nil => exact ⟨a,b,rfl⟩
        | cons c R => simp at hl
  subst R
  have ha : a∈reps := hr a (by simp)
  have hb : b∈reps := hr b (by simp)
  have habne : a≠b := by simpa using hn
  have hm : ∀ x, x∈pair a b ↔ D x := by
    intro x
    rw [hmem x]
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ⟨a,by simp,hx⟩
      · exact ⟨b,by simp,hx⟩
    · rintro ⟨r,hr,hx⟩
      have hh : r=a ∨ r=b := by simpa using hr
      rcases hh with rfl|rfl
      · exact List.mem_append.mpr (Or.inl hx)
      · exact List.mem_append.mpr (Or.inr hx)
  by_cases hlt : a.val < b.val
  · exact pairSolveSix D a b ha hb hlt hm cover p q t hp hq hne
  · have hval : a.val≠b.val := by intro he; exact habne (Fin.ext he)
    have hgt : b.val<a.val := by omega
    have hm' : ∀ x, x∈pair b a ↔ D x := by
      intro x
      rw [←hm x]
      simp only [pair,List.mem_append]
      exact or_comm
    exact pairSolveSix D b a hb ha hgt hm' cover p q t hp hq hne

theorem centeredK5Six (D : F→Prop) (l : List F)
    (dn : l.Nodup) (ds : l.length=6) (hd : ∀ x, x∈l↔D x)
    (hD : ∀ x, x∈l→hallMulFin 5 x∈l)
    (cover : ∀ x : F, x≠0→∃ u v, D u∧D v∧x=u-v)
    (p q t : F) (hp : D p) (hq : D q) (hne:p≠q) : SixSum (DeletedTwo D p q) t := by
  let σ : F→F := hallMulFin 5
  let R := repList σ l
  have hc : ∀ x : F, σ (σ (σ x))=x := hallCycleFin 5
  have hcl : ∀ x, x∈l→σ x∈l := hD
  have hf0 : (fixedList σ l).length=0 := FourfoldConcrete.fixedFilterZeroOfKTwoFin 5 l dn ds (by decide) hcl
  have hf : fixedList σ l=[] := by
    cases h : fixedList σ l with
    | nil => rfl
    | cons a xs => rw [h,List.length_cons] at hf0; omega
  have hcnt := orbitCount σ hc l dn hcl
  have hlen : R.length=2 := by
    change l.length=(fixedList σ l).length+3*R.length at hcnt
    rw [hf,ds] at hcnt
    simp at hcnt
    omega
  have hn : R.Nodup := by
    unfold R repList
    exact List.Pairwise.filter _ dn
  have hr : ∀ a, a∈R→a∈reps := by
    intro a ha
    have hrep := ((memRepList σ l a).mp ha).2
    have hh := of_decide_eq_true ((allCIff _ _).mp repCheck a (by simp))
    apply hh.mpr
    exact hrep
  have hmem : ∀ x, D x ↔ ∃ r,r∈R∧x∈orb r := by
    intro x
    rw [←hd x, orbitListMem σ hc l hcl x]
    unfold orbitList
    rw [hf]
    change x∈([] : List F)++(R++(R.map σ++R.map (fun y=>σ (σ y)))) ↔ _
    simp only [List.nil_append,List.mem_append,List.mem_map]
    constructor
    · rintro (hx | ⟨r,hr,he⟩ | ⟨r,hr,he⟩)
      · exact ⟨x,hx,by simp [orb]⟩
      · exact ⟨r,hr,by simp [orb,←he,σ,hallMulFin]⟩
      · exact ⟨r,hr,by simp [orb,←he,σ,hallMulFin]⟩
    · rintro ⟨r,hr,hx⟩
      have hx' : x=r ∨ x=σ r ∨ x=σ (σ r) := by
        simpa [orb,σ,hallMulFin] using hx
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl hr
      · exact Or.inr (Or.inl ⟨r,hr,rfl⟩)
      · exact Or.inr (Or.inr ⟨r,hr,rfl⟩)
  exact centeredFromRepListSix D R hn hlen hr hmem cover p q t hp hq hne

theorem uncenteredK5Six (D : F→Prop) (l : List F)
    (dn : l.Nodup) (ds : l.length=6) (hd : ∀ x,x∈l↔D x)
    (hu : DifferenceUnique D)
    (cover : ∀ x : F,x≠0→∃ a b,D a∧D b∧x=a-b)
    (p q t : F) (hp:D p) (hq:D q) (hne:p≠q) : SixSum (DeletedTwo D p q) t := by
  classical
  let c := canonicalCenter 5 l
  let E := translatePred D c
  let L := translateList l c
  have hdE : ∀ x,x∈L↔E x := translateListMem D l c hd
  have dnE : L.Nodup := translateListNodup l c dn
  have dsE : L.length=6 := by
    change (translateList l c).length=6
    rw [translateListLength l c,ds]
  have huE : DifferenceUnique E := translateDifferenceUnique D c hu
  have coverE : ∀ x : F,x≠0→∃ a b,E a∧E b∧x=a-b := translateCover D c cover
  have huM : DifferenceUnique (fun x=>x∈L) := by
    intro a b d e ha hb hd he hab hde hdiff
    exact huE a b d e ((hdE a).mp ha) ((hdE b).mp hb) ((hdE d).mp hd) ((hdE e).mp he) hab hde hdiff
  have coverM : ∀ x : F,x≠0→∃ a b,a∈L∧b∈L∧x=a-b := by
    intro x hx
    rcases coverE x hx with ⟨a,b,ha,hb,he⟩
    exact ⟨a,b,(hdE a).mpr ha,(hdE b).mpr hb,he⟩
  have hz : listTotal L=0 := centerSumZero 5 l ds
  have hcl : ∀ x,x∈L→FourfoldFixedness.hallMulFin 5 x∈L :=
    (centeredClosedFin 5 L (by decide) dnE dsE huM coverM hz).1
  have hpE : E (p-c) := by
    unfold E translatePred
    rw [show p-c+c=p by grind only []]
    exact hp
  have hqE : E (q-c) := by
    unfold E translatePred
    rw [show q-c+c=q by grind only []]
    exact hq
  have hneE : p-c≠q-c := by
    intro he
    exact hne (by grind only [])
  obtain ⟨a,b,d,e,f,g,ha,hb,hd',he,hf,hg,hs⟩ :=
    centeredK5Six E L dnE dsE hdE hcl coverE (p-c) (q-c) (t-(c+c+c+c+c+c)) hpE hqE hneE
  have lift : ∀ x, DeletedTwo E (p-c) (q-c) x → DeletedTwo D p q (x+c) := by
    intro x hx
    exact ⟨hx.1,by intro h; apply hx.2.1; grind only [],by intro h; apply hx.2.2; grind only []⟩
  exact ⟨a+c,b+c,d+c,e+c,f+c,g+c,lift a ha,lift b hb,lift d hd',lift e he,lift f hf,lift g hg,by grind only []⟩

#print axioms largePairCover
#print axioms sixWitness
#print axioms centeredK5Six
#print axioms uncenteredK5Six
end HallK5
