module
public import FourfoldProof.Closure
public import FourfoldProof.EvenTwoDeletionV2
@[expose] public section
namespace OddTwoDeletion
open FourfoldStructural FourfoldBridge FourfoldOrbits FourfoldFixedness FourfoldIntegrated
open EvenTwoDeletion (DeletedTwo inversePreimage)
open scoped Fin.NatCast
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

section Ring
variable {R:Type} [Lean.Grind.CommRing R]

theorem tripleInFour (a b c d u v w:R) (hs:a+b+c+d=0) (ht:u+v+w=0)
    (huv:u≠v) (huw:u≠w) (hvw:v≠w)
    (hu:u=a∨u=b∨u=c∨u=d) (hv:v=a∨v=b∨v=c∨v=d) (hw:w=a∨w=b∨w=c∨w=d) :
    a=0∨b=0∨c=0∨d=0 := by
  rcases hu with h|h|h|h <;> rcases hv with i|i|i|i <;> rcases hw with j|j|j|j <;> grind only []

theorem mulFourZero (r a b c d:R) (h:a+b+c+d=0) : r*a+r*b+r*c+r*d=0 := by
  calc
    r*a+r*b+r*c+r*d=r*(a+b+c+d) := by grind only []
    _=0 := by rw [h]; grind only []

theorem diffRearrange (a b z:R) (h:a-b=z) : a-z=b := by grind only []
theorem sumRearrange (a b z:R) (h:a-b=z) : z+b=a := by grind only []
theorem diffNonzero (a b:R) (h:a-b≠0) : a≠b := by intro e; apply h; grind only []
theorem sumFirstTwo (D:R→Prop) (hu:DifferenceUnique D) (x y z w:R)
    (hx:D x) (hy:D y) (hz:D z) (hw:D w) (h:x+y=z+w) : x=z∨x=w := by
  by_cases he:x=z
  · exact Or.inl he
  · have hd : x-z=w-y := by grind only []
    have hn:w≠y := by intro e; apply he; grind only []
    exact Or.inr (hu x z w y hx hz hw hy he hn hd).1
theorem diffOrbitSum (a b z r:R) (h:a-b=z) (hp:1+r+r*r=0) :
    b+z+r*a+r*r*a=0 := by
  calc
    b+z+r*a+r*r*a = (1+r+r*r)*a := by grind only []
    _=0 := by rw [hp]; grind only []
end Ring

theorem centeredZeroDeletedNonfixed (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (hK:∀x∈D,hallMulFin k x∈D)
    (q:Fin (k*k+k+1)) (hq:hallMulFin k q≠q)
    (h:FourSum (Deleted (fun x=>x∈D) 0) 0) :
    FourSum (DeletedTwo (fun x=>x∈D) 0 q) 0 := by
  classical
  let R:=Fin (k*k+k+1)
  let σ:R→R := hallMulFin k
  let r:R := k
  have cyc:∀x:R,σ (σ (σ x))=x := hallCycleFin k
  have hz:σ 0=0 := by change r*0=0; exact Fin.mul_zero r
  have nz (x:R) (hx:x≠0) : σ x≠0 := by
    intro e
    apply hx
    exact cycleInjective σ cyc x 0 (e.trans hz.symm)
  have hmul (a b c d:R) (h:a+b+c+d=0) : σ a+σ b+σ c+σ d=0 :=
    mulFourZero r a b c d h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hs⟩:=h
  let L:List R := [a,b,c,d]
  by_cases hq0:q∈L
  · by_cases hq2:σ (σ q)∈L
    · by_cases hq1:σ q∈L
      · exfalso
        have hdist:=nonfixedDistinct σ cyc q hq
        have hzero:=hallZeroFin k q
        have hu : q=a∨q=b∨q=c∨q=d := by simpa [L] using hq0
        have hv : σ q=a∨σ q=b∨σ q=c∨σ q=d := by simpa [L] using hq1
        have hw : σ (σ q)=a∨σ (σ q)=b∨σ (σ q)=c∨σ (σ q)=d := by simpa [L] using hq2
        rcases tripleInFour a b c d q (σ q) (σ (σ q)) hs hzero hdist.1 hdist.2.1 hdist.2.2 hu hv hw with h|h|h|h
        · exact ha.2 h
        · exact hb.2 h
        · exact hc.2 h
        · exact hd.2 h
      · have lift (x:R) (hx:Deleted (fun z=>z∈D) 0 x) (hm:x∈L) :
            DeletedTwo (fun z=>z∈D) 0 q (σ (σ x)) := by
          refine ⟨hK _ (hK _ hx.1),nz _ (nz _ hx.2),?_⟩
          intro e
          have he : x=σ q := (cyc x).symm.trans (congrArg σ e)
          exact hq1 (he ▸ hm)
        exact ⟨σ (σ a),σ (σ b),σ (σ c),σ (σ d),
          lift a ha (by simp [L]),lift b hb (by simp [L]),lift c hc (by simp [L]),lift d hd (by simp [L]),
          hmul _ _ _ _ (hmul _ _ _ _ hs)⟩
    · have lift (x:R) (hx:Deleted (fun z=>z∈D) 0 x) (hm:x∈L) :
          DeletedTwo (fun z=>z∈D) 0 q (σ x) := by
        refine ⟨hK _ hx.1,nz _ hx.2,?_⟩
        intro e
        have he : x=σ (σ q) := (cyc x).symm.trans (congrArg (fun z=>σ (σ z)) e)
        exact hq2 (he ▸ hm)
      exact ⟨σ a,σ b,σ c,σ d,lift a ha (by simp [L]),lift b hb (by simp [L]),lift c hc (by simp [L]),lift d hd (by simp [L]),hmul _ _ _ _ hs⟩
  · have lift (x:R) (hx:Deleted (fun z=>z∈D) 0 x) (hm:x∈L) :
        DeletedTwo (fun z=>z∈D) 0 q x := ⟨hx.1,hx.2,by intro e; exact hq0 (e ▸ hm)⟩
    exact ⟨a,b,c,d,lift a ha (by simp [L]),lift b hb (by simp [L]),lift c hc (by simp [L]),lift d hd (by simp [L]),hs⟩

theorem centeredZeroDeletedNonfixedFromProof (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (hk:5≤k) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hz:listTotal D=0) (h0:(0:Fin (k*k+k+1))∈D)
    (q:Fin (k*k+k+1)) (hq:hallMulFin k q≠q) :
    FourSum (DeletedTwo (fun x=>x∈D) 0 q) 0 := by
  have hK := (centeredClosedFin k D (by omega) dn ds hu cover hz).1
  exact centeredZeroDeletedNonfixed k D hK q hq
    (FourfoldFinal.fourfoldPuncturedPerfectDifferenceSet k D 0 hk h0 dn ds hu cover 0)

theorem fiberBoundOne {R:Type} [DecidableEq R] (D:List R) (dn:D.Nodup)
    (f:R→R) (c:R) (h:∀x∈D,∀y∈D,f x=c→f y=c→x=y) :
    (D.filter (fun x=>decide (f x=c))).length≤1 := by
  let L:=D.filter (fun x=>decide (f x=c))
  have hn:L.Nodup := List.Pairwise.filter _ dn
  change L.length≤1
  cases he:L with
  | nil => simp
  | cons a T =>
    have ha:a∈L := by rw [he]; simp
    have had:=List.mem_filter.mp ha
    have hs:L⊆[a] := by
      intro x hx
      have hxd:=List.mem_filter.mp hx
      have e:=h x hxd.1 a had.1 (of_decide_eq_true hxd.2) (of_decide_eq_true had.2)
      simp [e]
    simpa [he] using hn.length_le_of_subset hs

theorem fiberBoundTwo {R:Type} [DecidableEq R] (D:List R) (dn:D.Nodup)
    (f g:R→R) (c:R) (h:∀x∈D,∀y∈D,f x=c→f y=c→x=y∨x=g y) :
    (D.filter (fun x=>decide (f x=c))).length≤2 := by
  let L:=D.filter (fun x=>decide (f x=c))
  have hn:L.Nodup := List.Pairwise.filter _ dn
  change L.length≤2
  cases he:L with
  | nil => simp
  | cons a T =>
    have ha:a∈L := by rw [he]; simp
    have had:=List.mem_filter.mp ha
    have hs:L⊆[a,g a] := by
      intro x hx
      have hxd:=List.mem_filter.mp hx
      have e:=h x hxd.1 a had.1 (of_decide_eq_true hxd.2) (of_decide_eq_true had.2)
      simpa using e
    simpa [he] using hn.length_le_of_subset hs

theorem centeredZeroWithoutZero (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (dn:D.Nodup) (hl:12<D.length)
    (h0:(0:Fin (k*k+k+1))∉D)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧a-b=x)
    (hK:∀x∈D,hallMulFin k x∈D)
    (p q:Fin (k*k+k+1)) :
    FourSum (DeletedTwo (fun x=>x∈D) p q) 0 := by
  classical
  let R:=Fin (k*k+k+1)
  let r:R:=k
  have hcube:r*r*r=1 := hallCubeFin k
  have hpoly:1+r+r*r=0 := hallPolyFin k
  have hrinv:r*(r*r)=1 := by rwa [←Fin.mul_assoc]
  obtain ⟨d0,hd0⟩ : ∃d0:R,d0∈D := by
    cases h:D with
    | nil => simp [h] at hl
    | cons a L => exact ⟨a,by simp [h]⟩
  have ex (z:R) : ∃ a b,a∈D∧b∈D∧a-b=z := by
    by_cases h:z=0
    · subst z
      exact ⟨d0,d0,hd0,hd0,Fin.sub_self⟩
    · exact cover z h
  let a:R→R:=fun z=>Classical.choose (ex z)
  let b:R→R:=fun z=>Classical.choose (Classical.choose_spec (ex z))
  have hspec (z:R) : a z∈D∧b z∈D∧a z-b z=z := Classical.choose_spec (Classical.choose_spec (ex z))
  have bn (z:R) : b z≠0 := by intro e; exact h0 (e ▸ (hspec z).2.1)
  have hbf (c:R) : (D.filter (fun z=>decide (b z=c))).length≤1 := by
    apply fiberBoundOne D dn b c
    intro x hx y hy hbx hby
    have hdx:=diffRearrange (a x) (b x) x (hspec x).2.2
    have hdy:=diffRearrange (a y) (b y) y (hspec y).2.2
    have hd : a x-x=a y-y:=(hdx.trans (hbx.trans hby.symm)).trans hdy.symm
    have hnx : a x≠x:=diffNonzero _ _ (by rw [hdx]; exact bn x)
    have hny : a y≠y:=diffNonzero _ _ (by rw [hdy]; exact bn y)
    exact (hu (a x) x (a y) y (hspec x).1 hx (hspec y).1 hy hnx hny hd).2
  have haf (c:R) : (D.filter (fun z=>decide (a z=c))).length≤2 := by
    apply fiberBoundTwo D dn a b c
    intro x hx y hy hax hay
    have hsx:=sumRearrange (a x) (b x) x (hspec x).2.2
    have hsy:=sumRearrange (a y) (b y) y (hspec y).2.2
    exact sumFirstTwo (fun z=>z∈D) hu x (b x) y (b y) hx (hspec x).2.1 hy (hspec y).2.1
      (hsx.trans ((hax.trans hay.symm).trans hsy.symm))
  let bad:List R := [p,q] ++
    D.filter (fun z=>decide (b z=p)) ++ D.filter (fun z=>decide (b z=q)) ++
    D.filter (fun z=>decide (a z=r*r*p)) ++ D.filter (fun z=>decide (a z=r*r*q)) ++
    D.filter (fun z=>decide (a z=r*p)) ++ D.filter (fun z=>decide (a z=r*q))
  have hbad : bad.length≤12 := by
    have h1:=hbf p
    have h2:=hbf q
    have h3:=haf (r*r*p)
    have h4:=haf (r*r*q)
    have h5:=haf (r*p)
    have h6:=haf (r*q)
    simp only [bad,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨z,hz,hzbad⟩ : ∃ z,z∈D∧z∉bad := by
    by_cases h:∃ z,z∈D∧z∉bad
    · exact h
    · exfalso
      have hsub:D⊆bad := by
        intro z hz
        by_cases hm:z∈bad
        · exact hm
        · exact False.elim (h ⟨z,hz,hm⟩)
      have hb:=dn.length_le_of_subset hsub
      omega
  have hz' : DeletedTwo (fun z=>z∈D) p q z := ⟨hz,by intro e; apply hzbad; simp [bad,e],by intro e; apply hzbad; simp [bad,e]⟩
  have hbz : DeletedTwo (fun z=>z∈D) p q (b z) := ⟨(hspec z).2.1,by intro e; apply hzbad; simp [bad,hz,e],by intro e; apply hzbad; simp [bad,hz,e]⟩
  have hka : DeletedTwo (fun z=>z∈D) p q (r*a z) := by
    refine ⟨hK _ (hspec z).1,?_,?_⟩
    · intro he
      have e:=inversePreimage r (r*r) (a z) p hrinv he
      exact hzbad (by simp [bad,hz,e])
    · intro he
      have e:=inversePreimage r (r*r) (a z) q hrinv he
      exact hzbad (by simp [bad,hz,e])
  have hkka : DeletedTwo (fun z=>z∈D) p q (r*r*a z) := by
    refine ⟨?_,?_,?_⟩
    · have hh:=hK _ (hK _ (hspec z).1)
      change r*(r*a z)∈D at hh
      rwa [Fin.mul_assoc]
    · intro he
      have e:=inversePreimage (r*r) r (a z) p hcube he
      exact hzbad (by simp [bad,hz,e])
    · intro he
      have e:=inversePreimage (r*r) r (a z) q hcube he
      exact hzbad (by simp [bad,hz,e])
  exact ⟨b z,z,r*a z,r*r*a z,hbz,hz',hka,hkka,diffOrbitSum (a z) (b z) z r (hspec z).2.2 hpoly⟩


theorem oddCenteredLocalizedPartial (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (hk:12≤k) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hz:listTotal D=0)
    (p q:Fin (k*k+k+1))
    (casesOK : (0:Fin (k*k+k+1))∉D ∨
       ((0:Fin (k*k+k+1))∈D ∧
        ((p≠0∧q≠0) ∨ (p=0∧hallMulFin k q≠q) ∨ (q=0∧hallMulFin k p≠p))))
    (loc:∀ t,¬FourSum (DeletedTwo (fun x=>x∈D) p q) t→t=0) :
    ∀ t,FourSum (DeletedTwo (fun x=>x∈D) p q) t := by
  classical
  have hK := (centeredClosedFin k D (by omega) dn ds hu cover hz).1
  have hzero : FourSum (DeletedTwo (fun x=>x∈D) p q) 0 := by
    rcases casesOK with h0|⟨h0,⟨hp,hq⟩|⟨hp,hq⟩|⟨hq,hp⟩⟩
    · exact centeredZeroWithoutZero k D dn (by omega) h0 hu
        (by intro x hx; obtain ⟨a,b,ha,hb,he⟩:=cover x hx; exact ⟨a,b,ha,hb,he.symm⟩) hK p q
    · exact EvenTwoDeletion.centeredOrbitZeroWithZero k D dn (by omega) hK p q h0 (Ne.symm hp) (Ne.symm hq)
    · subst p
      exact centeredZeroDeletedNonfixedFromProof k D (by omega) dn ds hu cover hz h0 q hq
    · subst q
      obtain ⟨a,b,c,d,ha,hb,hc,hd,hs⟩:=centeredZeroDeletedNonfixedFromProof k D (by omega) dn ds hu cover hz h0 p hp
      have tr : ∀x,DeletedTwo (fun z=>z∈D) 0 p x→DeletedTwo (fun z=>z∈D) p 0 x := by
        intro x h
        exact ⟨h.1,h.2.2,h.2.1⟩
      exact ⟨a,b,c,d,tr a ha,tr b hb,tr c hc,tr d hd,hs⟩
  intro t
  by_cases h:FourSum (DeletedTwo (fun x=>x∈D) p q) t
  · exact h
  · have ht:=loc t h
    subst t
    exact hzero

#print axioms oddCenteredLocalizedPartial
#print axioms centeredZeroDeletedNonfixedFromProof
#print axioms centeredZeroWithoutZero
end OddTwoDeletion
