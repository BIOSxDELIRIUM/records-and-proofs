module
public import FourfoldProof.KSevenEightFive
@[expose] public section
namespace KSevenEightFive
open HallK5 (allC anyC allCIff anyCIff)
open FourfoldStructural FourfoldOrbits FourfoldCentering FourfoldFixedness FourfoldIntegrated FourfoldConcrete
variable {n:Nat} [NeZero n]

theorem predFive (D E:Fin n→Prop) (hm:∀x,D x↔E x) (p q t:Fin n)
    (h:FiveSum (DeletedTwo D p q) t) : FiveSum (DeletedTwo E p q) t := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,hs⟩:=h
  have tr : ∀ x, DeletedTwo D p q x→DeletedTwo E p q x := by
    intro x hx
    exact ⟨(hm x).mp hx.1,hx.2⟩
  exact ⟨a,b,c,d,e,tr a ha,tr b hb,tr c hc,tr d hd,tr e he,hs⟩

def fixed7 : List F7 := [0,19,38]
theorem fixedCheck7 : allC (fun x:F7=>decide (x∈fixed7 ↔ (7:F7)*x=x)) (List.finRange 57)=true := by decide
theorem repCheck7 : allC (fun x:F7=>decide (x∈reps7 ↔ x.val<((7:F7)*x).val ∧ x.val<((7:F7)*((7:F7)*x)).val)) (List.finRange 57)=true := by decide
theorem fixedPairCheck7 : allC (fun f:F7=>allC (fun g=>decide (¬f.val<g.val) || decide ((f,g)∈fixedPairs7)) fixed7) fixed7=true := by decide

theorem twoSorted {m:Nat} (L:List (Fin m)) (hn:L.Nodup) (hl:L.length=2) :
    ∃ a b:Fin m,a.val<b.val∧∀x,x∈L↔x=a∨x=b := by
  obtain ⟨a,b,hL⟩ : ∃ a b:Fin m,L=[a,b] := by
    cases L with
    | nil => simp at hl
    | cons a L =>
      cases L with
      | nil => simp at hl
      | cons b L =>
        cases L with
        | nil => exact ⟨a,b,rfl⟩
        | cons c L => simp at hl
  subst L
  have hne : a≠b := by simpa using hn
  by_cases hlt:a.val<b.val
  · exact ⟨a,b,hlt,by intro x; simp⟩
  · have hval:a.val≠b.val:=by intro h; exact hne (Fin.ext h)
    exact ⟨b,a,by omega,by intro x; simp [or_comm]⟩

theorem centered7Five (L:List F7) (hn:L.Nodup) (hl:L.length=8)
    (hcl:∀ x∈L,(7:F7)*x∈L)
    (hcov:∀ t:F7,t≠0→∃ u v,u∈L∧v∈L∧u-v=t)
    (p q t:F7) (hp:p∈L) (hq:q∈L) (hne:p≠q) :
    FiveSum (DeletedTwo (fun x=>x∈L) p q) t := by
  let σ : F7→F7 := hallMulFin 7
  let F := fixedList σ L
  let R := repList σ L
  have hc : ∀ x:F7,σ (σ (σ x))=x := hallCycleFin 7
  have hcl' : ∀ x∈L,σ x∈L := hcl
  have hF : F.Nodup := List.Pairwise.filter _ hn
  have hR : R.Nodup := List.Pairwise.filter _ hn
  have hFs : F ⊆ fixed7 := by
    intro x hx
    have hf := ((memFixedList σ L x).mp hx).2
    exact (of_decide_eq_true ((allCIff _ _).mp fixedCheck7 x (by simp))).mpr hf
  have hRs : R ⊆ reps7 := by
    intro x hx
    have hr := ((memRepList σ L x).mp hx).2
    exact (of_decide_eq_true ((allCIff _ _).mp repCheck7 x (by simp))).mpr hr
  have hle : F.length≤3 := by simpa [fixed7] using hF.length_le_of_subset hFs
  have hcnt := orbitCount σ hc L hn hcl'
  change L.length=F.length+3*R.length at hcnt
  rw [hl] at hcnt
  have hfl : F.length=2 := by omega
  have hrl : R.length=2 := by omega
  obtain ⟨f,g,hfg,hFmem⟩ := twoSorted F hF hfl
  obtain ⟨a,b,hab,hRmem⟩ := twoSorted R hR hrl
  have hf : f∈fixed7 := hFs ((hFmem f).mpr (Or.inl rfl))
  have hg : g∈fixed7 := hFs ((hFmem g).mpr (Or.inr rfl))
  have ha : a∈reps7 := hRs ((hRmem a).mpr (Or.inl rfl))
  have hb : b∈reps7 := hRs ((hRmem b).mpr (Or.inr rfl))
  have hfp : (f,g)∈fixedPairs7 := by
    have h := (allCIff _ _).mp ((allCIff _ _).mp fixedPairCheck7 f hf) g hg
    simpa [hfg] using h
  have hm : ∀ x:F7,x∈L ↔ x∈candidate7 (f,g) a b := by
    intro x
    rw [orbitListMem σ hc L hcl' x]
    change x∈F++(R++(R.map σ++R.map (fun y=>σ (σ y)))) ↔ _
    have hcand : x∈candidate7 (f,g) a b ↔
        (x=f∨x=g) ∨ (x=a∨x=σ a∨x=σ (σ a)) ∨ (x=b∨x=σ b∨x=σ (σ b)) := by
      simp [candidate7,orbit7,σ,hallMulFin,or_assoc]
    rw [hcand]
    simp only [List.mem_append,List.mem_map,hFmem,hRmem]
    constructor
    · rintro (h|h|⟨r,hr,he⟩|⟨r,hr,he⟩)
      · exact Or.inl h
      · rcases h with rfl|rfl
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hr with rfl|rfl
        · exact Or.inr (Or.inl (Or.inr (Or.inl he.symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl he.symm)))
      · rcases hr with rfl|rfl
        · exact Or.inr (Or.inl (Or.inr (Or.inr he.symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr he.symm)))
    · rintro (h|(rfl|rfl|rfl)|(rfl|rfl|rfl))
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl ⟨a,Or.inl rfl,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a,Or.inl rfl,rfl⟩))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl ⟨b,Or.inr rfl,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨b,Or.inr rfl,rfl⟩))
  have cov' : ∀ x:F7,x≠0→∃ u v,u∈candidate7 (f,g) a b ∧ v∈candidate7 (f,g) a b ∧ u-v=x := by
    intro x hx
    obtain ⟨u,v,hu,hv,he⟩:=hcov x hx
    exact ⟨u,v,(hm u).mp hu,(hm v).mp hv,he⟩
  exact predFive _ _ (fun x=>(hm x).symm) p q t
    (candidate7Five (f,g) a b hfp ha hb hab cov' p q t ((hm p).mp hp) ((hm q).mp hq) hne)

def orbIter8 (x:F8) : List F8 :=
  (List.range 9).map (fun j=>HallPeriod.iter (fun y:F8=>2*y) j x)
theorem orbIterCheck8 : allC (fun x:F8=>allC (fun a=> !decide (x∈orbit8 a) || allC (fun z:F8=>decide (z∈orbit8 a→z∈orbIter8 x)) (List.finRange 73)) reps8) (List.finRange 73)=true := by decide
theorem repCover8 : allC (fun x:F8=>decide (x=0) || anyC (fun a=>decide (x∈orbit8 a)) reps8) (List.finRange 73)=true := by decide
theorem orbNodup8 : allC (fun a:F8=>decide (orbit8 a).Nodup) reps8=true := by decide

theorem centered8Five (L:List F8) (hn:L.Nodup) (hl:L.length=9)
    (hcl:∀ x∈L,(2:F8)*x∈L)
    (p q t:F8) (hp:p∈L) (hq:q∈L) (hne:p≠q) :
    FiveSum (DeletedTwo (fun x=>x∈L) p q) t := by
  have hx : ∃x,x∈L∧x≠0 := by
    classical
    by_cases h : ∃x,x∈L∧x≠0
    · exact h
    · exfalso
      have hsub : L⊆([0]:List F8) := by
        intro x hx
        by_cases hz:x=0
        · simp [hz]
        · exact False.elim (h ⟨x,hx,hz⟩)
      have hbound := hn.length_le_of_subset hsub
      simp [hl] at hbound
  obtain ⟨x,hx,hx0⟩ := hx
  have hr := (allCIff _ _).mp repCover8 x (by simp)
  have hh : anyC (fun a=>decide (x∈orbit8 a)) reps8=true := by simpa [hx0] using hr
  obtain ⟨a,ha,hxa⟩ := (anyCIff _ _).mp hh
  have hsub : orbit8 a⊆L := by
    intro y hy
    have h := (allCIff _ _).mp ((allCIff _ _).mp orbIterCheck8 x (by simp)) a ha
    have hit : ∀ z:F8,z∈orbit8 a→z∈orbIter8 x := by
      have he : x∈orbit8 a:=of_decide_eq_true hxa
      have h' : allC (fun z:F8=>decide (z∈orbit8 a→z∈orbIter8 x)) (List.finRange 73)=true := by simpa [he] using h
      intro z hz
      exact (of_decide_eq_true ((allCIff _ _).mp h' z (by simp))) hz
    obtain ⟨j,hj,hjy⟩ := List.mem_map.mp (hit y hy)
    exact hjy ▸ HallOrbitCount.iterClosed (fun y:F8=>2*y) L hcl x hx j
  have ho : (orbit8 a).Nodup := of_decide_eq_true ((allCIff _ _).mp orbNodup8 a ha)
  have hlen : (orbit8 a).length=L.length := by simp [orbit8,hl]
  have hrev : L⊆orbit8 a := by
    intro y hy
    by_cases hy':y∈orbit8 a
    · exact hy'
    · exfalso
      have hnew : (y::orbit8 a).Nodup := List.nodup_cons.mpr ⟨hy',ho⟩
      have hsub' : y::orbit8 a⊆L := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hy
        · exact hsub hz
      have hb := hnew.length_le_of_subset hsub'
      simp [hlen] at hb
      omega
  exact predFive _ _ (fun x=>⟨fun h=>hsub h,fun h=>hrev h⟩) p q t
    (candidate8Five a ha p q t (hrev hp) (hrev hq) hne)


theorem uncenteredFive (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hcenter:∀ L:List (Fin (k*k+k+1)), L.Nodup→L.length=k+1→
      DifferenceUnique (fun x=>x∈L)→
      (∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈L∧b∈L∧x=a-b)→
      listTotal L=0→∀ p q t:Fin (k*k+k+1),p∈L→q∈L→p≠q→
      FiveSum (DeletedTwo (fun x=>x∈L) p q) t)
    (p q t:Fin (k*k+k+1)) (hp:p∈D) (hq:q∈D) (hne:p≠q) :
    FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  let c:=canonicalCenter k D
  let E:=translatePred (fun x=>x∈D) c
  let L:=translateList D c
  have hm : ∀x,x∈L↔E x := translateListMem _ D c (fun _=>Iff.rfl)
  have hn : L.Nodup := translateListNodup D c dn
  have hl : L.length=k+1 := by rw [show L.length=D.length from translateListLength D c,ds]
  have huE : DifferenceUnique E := translateDifferenceUnique _ c hu
  have covE : ∀ x:Fin (k*k+k+1),x≠0→∃ a b,E a∧E b∧x=a-b := translateCover _ c cover
  have huL : DifferenceUnique (fun x=>x∈L) := by
    intro a b d e ha hb hd he hab hde hdiff
    exact huE a b d e ((hm a).mp ha) ((hm b).mp hb) ((hm d).mp hd) ((hm e).mp he) hab hde hdiff
  have covL : ∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈L∧b∈L∧x=a-b := by
    intro x hx
    obtain ⟨a,b,ha,hb,he⟩:=covE x hx
    exact ⟨a,b,(hm a).mpr ha,(hm b).mpr hb,he⟩
  have hpL : p-c∈L := (hm _).mpr (by change p-c+c∈D; rwa [show p-c+c=p by grind only []])
  have hqL : q-c∈L := (hm _).mpr (by change q-c+c∈D; rwa [show q-c+c=q by grind only []])
  have hpq : p-c≠q-c := by intro he; exact hne (by grind only [])
  obtain ⟨a,b,d,e,f,ha,hb,hd,he,hf,hs⟩ :=
    hcenter L hn hl huL covL (centerSumZero k D ds) (p-c) (q-c) (t-(c+c+c+c+c)) hpL hqL hpq
  have lift : ∀x,DeletedTwo (fun x=>x∈L) (p-c) (q-c) x→DeletedTwo (fun x=>x∈D) p q (x+c) := by
    intro x hx
    exact ⟨(hm x).mp hx.1,by intro h; apply hx.2.1; grind only [],by intro h; apply hx.2.2; grind only []⟩
  exact ⟨a+c,b+c,d+c,e+c,f+c,lift a ha,lift b hb,lift d hd,lift e he,lift f hf,by grind only []⟩

theorem primeTwo : ∀ d:Nat,d∣2→d=1∨d=2 := by
  intro d h
  have hle:=Nat.le_of_dvd (by decide : 0<2) h
  have hp : d≠0 := by intro hz; subst d; simp at h
  omega

theorem full7 (D:List F7) (dn:D.Nodup) (ds:D.length=8)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:F7,x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (p q t:F7) (hp:p∈D) (hq:q∈D) (hne:p≠q) :
    FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  apply uncenteredFive 7 D dn ds hu cover _ p q t hp hq hne
  intro L hn hl huL cov hz r s u hr hs hne'
  have hc:= (centeredClosedFin 7 L (by decide) hn hl huL cov hz).1
  exact centered7Five L hn hl hc (by intro x hx; obtain ⟨a,b,ha,hb,he⟩:=cov x hx; exact ⟨a,b,ha,hb,he.symm⟩) r s u hr hs hne'

theorem full8 (D:List F8) (dn:D.Nodup) (ds:D.length=9)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:F8,x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (p q t:F8) (hp:p∈D) (hq:q∈D) (hne:p≠q) :
    FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  apply uncenteredFive 8 D dn ds hu cover _ p q t hp hq hne
  intro L hn hl huL cov hz r s u hr hs hne'
  have hcov : HallOverlap.DiffCover (fun x=>x∈L) := by
    intro x hx
    obtain ⟨a,b,ha,hb,he⟩:=cov x hx
    exact ⟨a,b,ha,hb,he.symm⟩
  have hc := HallCentered.centeredPrimeClosed 8 2 (by decide) (by decide) (by decide) primeTwo L hn hl huL hcov ((totalsEq L).trans hz)
  exact centered8Five L hn hl hc r s u hr hs hne'

#print axioms full7
#print axioms full8
end KSevenEightFive
