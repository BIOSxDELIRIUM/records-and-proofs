module
public import FourfoldProof.Base
@[expose] public section
namespace KSevenEightFive
open HallK5 (allC anyC allCIff anyCIff)
open FourfoldStructural FourfoldOrbits FourfoldCentering FourfoldFixedness FourfoldIntegrated
variable {n:Nat} [NeZero n]
def FiveSum (A : Fin n → Prop) (t : Fin n) : Prop :=
  ∃ a b c d e : Fin n, A a ∧ A b ∧ A c ∧ A d ∧ A e ∧ a+b+c+d+e=t
def DeletedTwo (D : Fin n → Prop) (p q : Fin n) : Fin n → Prop :=
  fun x=>D x ∧ x≠p ∧ x≠q
def PairSums (E:List (Fin n)) := E.flatMap (fun a=>E.map (fun b=>a+b))
def ThreeSums (E:List (Fin n)) := E.flatMap (fun a=>(PairSums E).map (fun b=>a+b))
def supp (E:List (Fin n)) := (List.finRange n).filter (fun t=>anyC (fun u=>decide (u=t)) E)
def delList (D:List (Fin n)) (p q:Fin n) := D.filter (fun x=>decide (x≠p ∧ x≠q))
def cert (D:List (Fin n)) : Bool :=
  allC (fun p=>allC (fun q=>decide (p=q) ||
    let E:=delList D p q
    decide (n < (supp (PairSums E)).length+(supp (ThreeSums E)).length)) D) D
theorem suppMem {L:List (Fin n)} {x:Fin n} (h:x∈supp L) : x∈L := by
  obtain ⟨z,hz,he⟩ := (anyCIff _ _).mp (List.mem_filter.mp h).2
  have hze : z=x := of_decide_eq_true he
  simpa [hze] using hz
theorem pairMem {E:List (Fin n)} {t:Fin n} (h:t∈PairSums E) : ∃ a b, a∈E ∧ b∈E ∧ a+b=t := by
  obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hr
  exact ⟨a,b,ha,hb,he⟩
theorem threeMem {E:List (Fin n)} {t:Fin n} (h:t∈ThreeSums E) : ∃ a b c, a∈E ∧ b∈E ∧ c∈E ∧ a+b+c=t := by
  obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp h
  obtain ⟨s,hs,he⟩ := List.mem_map.mp hr
  obtain ⟨b,c,hb,hc,hbc⟩ := pairMem hs
  exact ⟨a,b,c,ha,hb,hc,by grind only []⟩
theorem largeCover (S T:List (Fin n)) (hs:S.Nodup) (ht:T.Nodup) (hl:n<S.length+T.length) (t:Fin n) :
    ∃ a b, a∈S ∧ b∈T ∧ a+b=t := by
  classical
  by_cases h : ∃ a b, a∈S ∧ b∈T ∧ a+b=t
  · exact h
  · exfalso
    let R := T.map (fun x=>t-x)
    have hr : R.Nodup := nodupMapInjective' (fun x:Fin n=>t-x) (by intro a b he; grind only []) T ht
    have happ : (S++R).Nodup := List.nodup_append.mpr ⟨hs,hr,by
      intro a ha b hb hab
      obtain ⟨x,hx,hxb⟩ := List.mem_map.mp hb
      exact h ⟨a,x,ha,hx,by grind only []⟩⟩
    have hbound : (S++R).length≤(List.finRange n).length :=
      happ.length_le_of_subset (by intro x hx; simp)
    simp [R] at hbound
    omega
theorem certSound (D:List (Fin n)) (h:cert D=true) (p q t:Fin n)
    (hp:p∈D) (hq:q∈D) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  let E:=delList D p q
  let S:=supp (PairSums E)
  let T:=supp (ThreeSums E)
  have hL := (allCIff _ _).mp ((allCIff _ _).mp h p hp) q hq
  have hlen : n<S.length+T.length := by
    change (decide (p=q) || decide (n<S.length+T.length))=true at hL
    simpa [hne] using hL
  have hs : S.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have ht : T.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  obtain ⟨a,b,ha,hb,hab⟩ := largeCover S T hs ht hlen t
  obtain ⟨u,v,hu,hv,huv⟩ := pairMem (suppMem ha)
  obtain ⟨x,y,z,hx,hy,hz,hxyz⟩ := threeMem (suppMem hb)
  have lift : ∀ m, m∈E → DeletedTwo (fun x=>x∈D) p q m := by
    intro m hm
    have hh := List.mem_filter.mp hm
    exact ⟨hh.1,(of_decide_eq_true hh.2).1,(of_decide_eq_true hh.2).2⟩
  exact ⟨u,v,x,y,z,lift u hu,lift v hv,lift x hx,lift y hy,lift z hz,by grind only []⟩
def affB (D E:List (Fin n)) (a b:Fin n) : Bool :=
  allC (fun x=>decide (x∈D ↔ x∈E.map (fun y=>a*y+b))) (List.finRange n)
theorem affFive (D E:List (Fin n)) (a b i:Fin n) (hi:i*a=1)
    (hm:affB D E a b=true) (hE:∀ p q t:Fin n,p∈E→q∈E→p≠q→FiveSum (DeletedTwo (fun x=>x∈E) p q) t)
    (p q t:Fin n) (hp:p∈D) (hq:q∈D) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  have mem (x:Fin n) : x∈D ↔ x∈E.map (fun y=>a*y+b) :=
    of_decide_eq_true ((allCIff _ _).mp hm x (by simp))
  obtain ⟨p',hp',hep⟩ := List.mem_map.mp ((mem p).mp hp)
  obtain ⟨q',hq',heq⟩ := List.mem_map.mp ((mem q).mp hq)
  have hpq : p'≠q' := by intro h; apply hne; grind only []
  obtain ⟨u,v,w,x,y,hu,hv,hw,hx,hy,hs⟩ := hE p' q' (i*(t-(b+b+b+b+b))) hp' hq' hpq
  have lift : ∀ m, DeletedTwo (fun x=>x∈E) p' q' m → DeletedTwo (fun x=>x∈D) p q (a*m+b) := by
    intro m h
    refine ⟨(mem _).mpr (List.mem_map.mpr ⟨m,h.1,rfl⟩),?_,?_⟩
    · intro he
      apply h.2.1
      have hh : i*(a*m+b-b)=i*(p-b) := by rw [he]
      grind only []
    · intro he
      apply h.2.2
      have hh : i*(a*m+b-b)=i*(q-b) := by rw [he]
      grind only []
  exact ⟨a*u+b,a*v+b,a*w+b,a*x+b,a*y+b,lift u hu,lift v hv,lift w hw,lift x hx,lift y hy,by grind only []⟩
def diffB (D:List (Fin n)) : Bool :=
  allC (fun t=>decide (t=0) || anyC (fun a=>anyC (fun b=>decide (a-b=t)) D) D) (List.finRange n)
theorem diffBTrue (D:List (Fin n))
    (h:∀ t:Fin n,t≠0→∃ a b,a∈D∧b∈D∧a-b=t) : diffB D=true := by
  unfold diffB
  apply (allCIff _ _).mpr
  intro t ht
  rw [Bool.or_eq_true]
  by_cases hz:t=0
  · exact Or.inl (by simp [hz])
  · obtain ⟨a,b,ha,hb,he⟩ := h t hz
    exact Or.inr ((anyCIff _ _).mpr ⟨a,ha,(anyCIff _ _).mpr ⟨b,hb,by simp [he]⟩⟩)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev F7 := Fin 57
def base7:List F7 := [0,19,1,7,49,23,47,44]
theorem base7row0 : allC (fun q:F7=>decide ((0:F7)=q) || let E:=delList base7 0 q; decide (57<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base7=true := by decide
theorem base7row1 : allC (fun q:F7=>decide ((19:F7)=q) || let E:=delList base7 19 q; decide (57<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base7=true := by decide
theorem base7row2 : allC (fun q:F7=>decide ((1:F7)=q) || let E:=delList base7 1 q; decide (57<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base7=true := by decide
theorem base7row3 : allC (fun q:F7=>decide ((7:F7)=q) || let E:=delList base7 7 q; decide (57<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base7=true := by decide
theorem base7row4 : allC (fun q:F7=>decide ((49:F7)=q) || let E:=delList base7 49 q; decide (57<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base7=true := by decide
theorem base7row5 : allC (fun q:F7=>decide ((23:F7)=q) || let E:=delList base7 23 q; decide (57<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base7=true := by decide
theorem base7row6 : allC (fun q:F7=>decide ((47:F7)=q) || let E:=delList base7 47 q; decide (57<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base7=true := by decide
theorem base7row7 : allC (fun q:F7=>decide ((44:F7)=q) || let E:=delList base7 44 q; decide (57<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base7=true := by decide
theorem base7Cert : cert base7=true := by
  apply (allCIff _ _).mpr
  intro p hp
  simp [base7] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact base7row0
  · exact base7row1
  · exact base7row2
  · exact base7row3
  · exact base7row4
  · exact base7row5
  · exact base7row6
  · exact base7row7
theorem base7Five (p q t:F7) (hp:p∈base7) (hq:q∈base7) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈base7) p q) t := certSound base7 base7Cert p q t hp hq hne
def good7_0:List F7 := [0,19,1,7,49,23,47,44]
theorem good7Five0 (p q t:F7) (hp:p∈good7_0) (hq:q∈good7_0) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_0) p q) t :=
  affFive good7_0 base7 1 0 1 (by decide) (by decide) base7Five p q t hp hq hne
def good7_1:List F7 := [0,19,2,14,41,10,13,34]
theorem good7Five1 (p q t:F7) (hp:p∈good7_1) (hq:q∈good7_1) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_1) p q) t :=
  affFive good7_1 base7 10 0 40 (by decide) (by decide) base7Five p q t hp hq hne
def good7_2:List F7 := [0,19,2,14,41,15,48,51]
theorem good7Five2 (p q t:F7) (hp:p∈good7_2) (hq:q∈good7_2) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_2) p q) t :=
  affFive good7_2 base7 29 19 2 (by decide) (by decide) base7Five p q t hp hq hne
def good7_3:List F7 := [0,19,3,21,33,8,56,50]
theorem good7Five3 (p q t:F7) (hp:p∈good7_3) (hq:q∈good7_3) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_3) p q) t :=
  affFive good7_3 base7 2 19 29 (by decide) (by decide) base7Five p q t hp hq hne
def good7_4:List F7 := [0,19,4,28,25,5,35,17]
theorem good7Five4 (p q t:F7) (hp:p∈good7_4) (hq:q∈good7_4) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_4) p q) t :=
  affFive good7_4 base7 4 0 43 (by decide) (by decide) base7Five p q t hp hq hne
def good7_5:List F7 := [0,19,5,35,17,6,42,9]
theorem good7Five5 (p q t:F7) (hp:p∈good7_5) (hq:q∈good7_5) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_5) p q) t :=
  affFive good7_5 base7 23 19 5 (by decide) (by decide) base7Five p q t hp hq hne
def good7_6:List F7 := [0,19,8,56,50,22,40,52]
theorem good7Five6 (p q t:F7) (hp:p∈good7_6) (hq:q∈good7_6) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_6) p q) t :=
  affFive good7_6 base7 22 0 13 (by decide) (by decide) base7Five p q t hp hq hne
def good7_7:List F7 := [0,19,11,20,26,16,55,43]
theorem good7Five7 (p q t:F7) (hp:p∈good7_7) (hq:q∈good7_7) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_7) p q) t :=
  affFive good7_7 base7 16 0 25 (by decide) (by decide) base7Five p q t hp hq hne
def good7_8:List F7 := [0,19,11,20,26,24,54,36]
theorem good7Five8 (p q t:F7) (hp:p∈good7_8) (hq:q∈good7_8) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_8) p q) t :=
  affFive good7_8 base7 5 19 23 (by decide) (by decide) base7Five p q t hp hq hne
def good7_9:List F7 := [0,19,12,27,18,29,32,53]
theorem good7Five9 (p q t:F7) (hp:p∈good7_9) (hq:q∈good7_9) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_9) p q) t :=
  affFive good7_9 base7 8 19 50 (by decide) (by decide) base7Five p q t hp hq hne
def good7_10:List F7 := [0,19,23,47,44,30,39,45]
theorem good7Five10 (p q t:F7) (hp:p∈good7_10) (hq:q∈good7_10) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_10) p q) t :=
  affFive good7_10 base7 11 19 26 (by decide) (by decide) base7Five p q t hp hq hne
def good7_11:List F7 := [0,19,29,32,53,31,46,37]
theorem good7Five11 (p q t:F7) (hp:p∈good7_11) (hq:q∈good7_11) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_11) p q) t :=
  affFive good7_11 base7 31 0 46 (by decide) (by decide) base7Five p q t hp hq hne
def good7_12:List F7 := [0,38,1,7,49,5,35,17]
theorem good7Five12 (p q t:F7) (hp:p∈good7_12) (hq:q∈good7_12) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_12) p q) t :=
  affFive good7_12 base7 5 0 23 (by decide) (by decide) base7Five p q t hp hq hne
def good7_13:List F7 := [0,38,1,7,49,24,54,36]
theorem good7Five13 (p q t:F7) (hp:p∈good7_13) (hq:q∈good7_13) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_13) p q) t :=
  affFive good7_13 base7 16 38 25 (by decide) (by decide) base7Five p q t hp hq hne
def good7_14:List F7 := [0,38,2,14,41,31,46,37]
theorem good7Five14 (p q t:F7) (hp:p∈good7_14) (hq:q∈good7_14) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_14) p q) t :=
  affFive good7_14 base7 2 0 29 (by decide) (by decide) base7Five p q t hp hq hne
def good7_15:List F7 := [0,38,3,21,33,31,46,37]
theorem good7Five15 (p q t:F7) (hp:p∈good7_15) (hq:q∈good7_15) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_15) p q) t :=
  affFive good7_15 base7 22 38 13 (by decide) (by decide) base7Five p q t hp hq hne
def good7_16:List F7 := [0,38,4,28,25,11,20,26]
theorem good7Five16 (p q t:F7) (hp:p∈good7_16) (hq:q∈good7_16) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_16) p q) t :=
  affFive good7_16 base7 11 0 26 (by decide) (by decide) base7Five p q t hp hq hne
def good7_17:List F7 := [0,38,4,28,25,30,39,45]
theorem good7Five17 (p q t:F7) (hp:p∈good7_17) (hq:q∈good7_17) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_17) p q) t :=
  affFive good7_17 base7 1 38 1 (by decide) (by decide) base7Five p q t hp hq hne
def good7_18:List F7 := [0,38,6,42,9,16,55,43]
theorem good7Five18 (p q t:F7) (hp:p∈good7_18) (hq:q∈good7_18) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_18) p q) t :=
  affFive good7_18 base7 4 38 43 (by decide) (by decide) base7Five p q t hp hq hne
def good7_19:List F7 := [0,38,8,56,50,10,13,34]
theorem good7Five19 (p q t:F7) (hp:p∈good7_19) (hq:q∈good7_19) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_19) p q) t :=
  affFive good7_19 base7 8 0 50 (by decide) (by decide) base7Five p q t hp hq hne
def good7_20:List F7 := [0,38,10,13,34,12,27,18]
theorem good7Five20 (p q t:F7) (hp:p∈good7_20) (hq:q∈good7_20) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_20) p q) t :=
  affFive good7_20 base7 31 38 46 (by decide) (by decide) base7Five p q t hp hq hne
def good7_21:List F7 := [0,38,15,48,51,22,40,52]
theorem good7Five21 (p q t:F7) (hp:p∈good7_21) (hq:q∈good7_21) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_21) p q) t :=
  affFive good7_21 base7 10 38 40 (by decide) (by decide) base7Five p q t hp hq hne
def good7_22:List F7 := [0,38,16,55,43,23,47,44]
theorem good7Five22 (p q t:F7) (hp:p∈good7_22) (hq:q∈good7_22) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_22) p q) t :=
  affFive good7_22 base7 23 0 5 (by decide) (by decide) base7Five p q t hp hq hne
def good7_23:List F7 := [0,38,22,40,52,29,32,53]
theorem good7Five23 (p q t:F7) (hp:p∈good7_23) (hq:q∈good7_23) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_23) p q) t :=
  affFive good7_23 base7 29 0 2 (by decide) (by decide) base7Five p q t hp hq hne
def good7_24:List F7 := [19,38,1,7,49,6,42,9]
theorem good7Five24 (p q t:F7) (hp:p∈good7_24) (hq:q∈good7_24) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_24) p q) t :=
  affFive good7_24 base7 11 38 26 (by decide) (by decide) base7Five p q t hp hq hne
def good7_25:List F7 := [19,38,2,14,41,12,27,18]
theorem good7Five25 (p q t:F7) (hp:p∈good7_25) (hq:q∈good7_25) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_25) p q) t :=
  affFive good7_25 base7 22 19 13 (by decide) (by decide) base7Five p q t hp hq hne
def good7_26:List F7 := [19,38,3,21,33,10,13,34]
theorem good7Five26 (p q t:F7) (hp:p∈good7_26) (hq:q∈good7_26) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_26) p q) t :=
  affFive good7_26 base7 29 38 2 (by decide) (by decide) base7Five p q t hp hq hne
def good7_27:List F7 := [19,38,3,21,33,29,32,53]
theorem good7Five27 (p q t:F7) (hp:p∈good7_27) (hq:q∈good7_27) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_27) p q) t :=
  affFive good7_27 base7 10 19 40 (by decide) (by decide) base7Five p q t hp hq hne
def good7_28:List F7 := [19,38,4,28,25,24,54,36]
theorem good7Five28 (p q t:F7) (hp:p∈good7_28) (hq:q∈good7_28) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_28) p q) t :=
  affFive good7_28 base7 23 38 5 (by decide) (by decide) base7Five p q t hp hq hne
def good7_29:List F7 := [19,38,5,35,17,30,39,45]
theorem good7Five29 (p q t:F7) (hp:p∈good7_29) (hq:q∈good7_29) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_29) p q) t :=
  affFive good7_29 base7 16 19 25 (by decide) (by decide) base7Five p q t hp hq hne
def good7_30:List F7 := [19,38,6,42,9,11,20,26]
theorem good7Five30 (p q t:F7) (hp:p∈good7_30) (hq:q∈good7_30) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_30) p q) t :=
  affFive good7_30 base7 1 19 1 (by decide) (by decide) base7Five p q t hp hq hne
def good7_31:List F7 := [19,38,8,56,50,15,48,51]
theorem good7Five31 (p q t:F7) (hp:p∈good7_31) (hq:q∈good7_31) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_31) p q) t :=
  affFive good7_31 base7 31 19 46 (by decide) (by decide) base7Five p q t hp hq hne
def good7_32:List F7 := [19,38,12,27,18,22,40,52]
theorem good7Five32 (p q t:F7) (hp:p∈good7_32) (hq:q∈good7_32) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_32) p q) t :=
  affFive good7_32 base7 2 38 29 (by decide) (by decide) base7Five p q t hp hq hne
def good7_33:List F7 := [19,38,15,48,51,31,46,37]
theorem good7Five33 (p q t:F7) (hp:p∈good7_33) (hq:q∈good7_33) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_33) p q) t :=
  affFive good7_33 base7 8 38 50 (by decide) (by decide) base7Five p q t hp hq hne
def good7_34:List F7 := [19,38,16,55,43,30,39,45]
theorem good7Five34 (p q t:F7) (hp:p∈good7_34) (hq:q∈good7_34) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_34) p q) t :=
  affFive good7_34 base7 5 38 23 (by decide) (by decide) base7Five p q t hp hq hne
def good7_35:List F7 := [19,38,23,47,44,24,54,36]
theorem good7Five35 (p q t:F7) (hp:p∈good7_35) (hq:q∈good7_35) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good7_35) p q) t :=
  affFive good7_35 base7 4 19 43 (by decide) (by decide) base7Five p q t hp hq hne
def good7Lists : List (List F7) := [good7_0,good7_1,good7_2,good7_3,good7_4,good7_5,good7_6,good7_7,good7_8,good7_9,good7_10,good7_11,good7_12,good7_13,good7_14,good7_15,good7_16,good7_17,good7_18,good7_19,good7_20,good7_21,good7_22,good7_23,good7_24,good7_25,good7_26,good7_27,good7_28,good7_29,good7_30,good7_31,good7_32,good7_33,good7_34,good7_35]
theorem good7Five (D:List F7) (hg:D∈good7Lists) (p q t:F7) (hp:p∈D) (hq:q∈D) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  simp only [good7Lists,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good7Five0 p q t hp hq hne
  · exact good7Five1 p q t hp hq hne
  · exact good7Five2 p q t hp hq hne
  · exact good7Five3 p q t hp hq hne
  · exact good7Five4 p q t hp hq hne
  · exact good7Five5 p q t hp hq hne
  · exact good7Five6 p q t hp hq hne
  · exact good7Five7 p q t hp hq hne
  · exact good7Five8 p q t hp hq hne
  · exact good7Five9 p q t hp hq hne
  · exact good7Five10 p q t hp hq hne
  · exact good7Five11 p q t hp hq hne
  · exact good7Five12 p q t hp hq hne
  · exact good7Five13 p q t hp hq hne
  · exact good7Five14 p q t hp hq hne
  · exact good7Five15 p q t hp hq hne
  · exact good7Five16 p q t hp hq hne
  · exact good7Five17 p q t hp hq hne
  · exact good7Five18 p q t hp hq hne
  · exact good7Five19 p q t hp hq hne
  · exact good7Five20 p q t hp hq hne
  · exact good7Five21 p q t hp hq hne
  · exact good7Five22 p q t hp hq hne
  · exact good7Five23 p q t hp hq hne
  · exact good7Five24 p q t hp hq hne
  · exact good7Five25 p q t hp hq hne
  · exact good7Five26 p q t hp hq hne
  · exact good7Five27 p q t hp hq hne
  · exact good7Five28 p q t hp hq hne
  · exact good7Five29 p q t hp hq hne
  · exact good7Five30 p q t hp hq hne
  · exact good7Five31 p q t hp hq hne
  · exact good7Five32 p q t hp hq hne
  · exact good7Five33 p q t hp hq hne
  · exact good7Five34 p q t hp hq hne
  · exact good7Five35 p q t hp hq hne
def reps7:List F7 := [1,2,3,4,5,6,8,10,11,12,15,16,22,23,24,29,30,31]
def fixedPairs7 : List (F7×F7) := [(0,19),(0,38),(19,38)]
def orbit7 (a:F7) : List F7 := [a,7*a,7*(7*a)]
def candidate7 (f: F7×F7) (a b:F7) : List F7 := [f.1,f.2]++orbit7 a++orbit7 b
theorem table7_0_0 : allC (fun b:F7=>decide (¬ (1:F7).val<b.val) || !diffB (candidate7 (0,19) 1 b) || decide (candidate7 (0,19) 1 b∈good7Lists)) reps7=true := by decide
theorem table7_0_1 : allC (fun b:F7=>decide (¬ (2:F7).val<b.val) || !diffB (candidate7 (0,19) 2 b) || decide (candidate7 (0,19) 2 b∈good7Lists)) reps7=true := by decide
theorem table7_0_2 : allC (fun b:F7=>decide (¬ (3:F7).val<b.val) || !diffB (candidate7 (0,19) 3 b) || decide (candidate7 (0,19) 3 b∈good7Lists)) reps7=true := by decide
theorem table7_0_3 : allC (fun b:F7=>decide (¬ (4:F7).val<b.val) || !diffB (candidate7 (0,19) 4 b) || decide (candidate7 (0,19) 4 b∈good7Lists)) reps7=true := by decide
theorem table7_0_4 : allC (fun b:F7=>decide (¬ (5:F7).val<b.val) || !diffB (candidate7 (0,19) 5 b) || decide (candidate7 (0,19) 5 b∈good7Lists)) reps7=true := by decide
theorem table7_0_5 : allC (fun b:F7=>decide (¬ (6:F7).val<b.val) || !diffB (candidate7 (0,19) 6 b) || decide (candidate7 (0,19) 6 b∈good7Lists)) reps7=true := by decide
theorem table7_0_6 : allC (fun b:F7=>decide (¬ (8:F7).val<b.val) || !diffB (candidate7 (0,19) 8 b) || decide (candidate7 (0,19) 8 b∈good7Lists)) reps7=true := by decide
theorem table7_0_7 : allC (fun b:F7=>decide (¬ (10:F7).val<b.val) || !diffB (candidate7 (0,19) 10 b) || decide (candidate7 (0,19) 10 b∈good7Lists)) reps7=true := by decide
theorem table7_0_8 : allC (fun b:F7=>decide (¬ (11:F7).val<b.val) || !diffB (candidate7 (0,19) 11 b) || decide (candidate7 (0,19) 11 b∈good7Lists)) reps7=true := by decide
theorem table7_0_9 : allC (fun b:F7=>decide (¬ (12:F7).val<b.val) || !diffB (candidate7 (0,19) 12 b) || decide (candidate7 (0,19) 12 b∈good7Lists)) reps7=true := by decide
theorem table7_0_10 : allC (fun b:F7=>decide (¬ (15:F7).val<b.val) || !diffB (candidate7 (0,19) 15 b) || decide (candidate7 (0,19) 15 b∈good7Lists)) reps7=true := by decide
theorem table7_0_11 : allC (fun b:F7=>decide (¬ (16:F7).val<b.val) || !diffB (candidate7 (0,19) 16 b) || decide (candidate7 (0,19) 16 b∈good7Lists)) reps7=true := by decide
theorem table7_0_12 : allC (fun b:F7=>decide (¬ (22:F7).val<b.val) || !diffB (candidate7 (0,19) 22 b) || decide (candidate7 (0,19) 22 b∈good7Lists)) reps7=true := by decide
theorem table7_0_13 : allC (fun b:F7=>decide (¬ (23:F7).val<b.val) || !diffB (candidate7 (0,19) 23 b) || decide (candidate7 (0,19) 23 b∈good7Lists)) reps7=true := by decide
theorem table7_0_14 : allC (fun b:F7=>decide (¬ (24:F7).val<b.val) || !diffB (candidate7 (0,19) 24 b) || decide (candidate7 (0,19) 24 b∈good7Lists)) reps7=true := by decide
theorem table7_0_15 : allC (fun b:F7=>decide (¬ (29:F7).val<b.val) || !diffB (candidate7 (0,19) 29 b) || decide (candidate7 (0,19) 29 b∈good7Lists)) reps7=true := by decide
theorem table7_0_16 : allC (fun b:F7=>decide (¬ (30:F7).val<b.val) || !diffB (candidate7 (0,19) 30 b) || decide (candidate7 (0,19) 30 b∈good7Lists)) reps7=true := by decide
theorem table7_0_17 : allC (fun b:F7=>decide (¬ (31:F7).val<b.val) || !diffB (candidate7 (0,19) 31 b) || decide (candidate7 (0,19) 31 b∈good7Lists)) reps7=true := by decide
theorem table7_1_0 : allC (fun b:F7=>decide (¬ (1:F7).val<b.val) || !diffB (candidate7 (0,38) 1 b) || decide (candidate7 (0,38) 1 b∈good7Lists)) reps7=true := by decide
theorem table7_1_1 : allC (fun b:F7=>decide (¬ (2:F7).val<b.val) || !diffB (candidate7 (0,38) 2 b) || decide (candidate7 (0,38) 2 b∈good7Lists)) reps7=true := by decide
theorem table7_1_2 : allC (fun b:F7=>decide (¬ (3:F7).val<b.val) || !diffB (candidate7 (0,38) 3 b) || decide (candidate7 (0,38) 3 b∈good7Lists)) reps7=true := by decide
theorem table7_1_3 : allC (fun b:F7=>decide (¬ (4:F7).val<b.val) || !diffB (candidate7 (0,38) 4 b) || decide (candidate7 (0,38) 4 b∈good7Lists)) reps7=true := by decide
theorem table7_1_4 : allC (fun b:F7=>decide (¬ (5:F7).val<b.val) || !diffB (candidate7 (0,38) 5 b) || decide (candidate7 (0,38) 5 b∈good7Lists)) reps7=true := by decide
theorem table7_1_5 : allC (fun b:F7=>decide (¬ (6:F7).val<b.val) || !diffB (candidate7 (0,38) 6 b) || decide (candidate7 (0,38) 6 b∈good7Lists)) reps7=true := by decide
theorem table7_1_6 : allC (fun b:F7=>decide (¬ (8:F7).val<b.val) || !diffB (candidate7 (0,38) 8 b) || decide (candidate7 (0,38) 8 b∈good7Lists)) reps7=true := by decide
theorem table7_1_7 : allC (fun b:F7=>decide (¬ (10:F7).val<b.val) || !diffB (candidate7 (0,38) 10 b) || decide (candidate7 (0,38) 10 b∈good7Lists)) reps7=true := by decide
theorem table7_1_8 : allC (fun b:F7=>decide (¬ (11:F7).val<b.val) || !diffB (candidate7 (0,38) 11 b) || decide (candidate7 (0,38) 11 b∈good7Lists)) reps7=true := by decide
theorem table7_1_9 : allC (fun b:F7=>decide (¬ (12:F7).val<b.val) || !diffB (candidate7 (0,38) 12 b) || decide (candidate7 (0,38) 12 b∈good7Lists)) reps7=true := by decide
theorem table7_1_10 : allC (fun b:F7=>decide (¬ (15:F7).val<b.val) || !diffB (candidate7 (0,38) 15 b) || decide (candidate7 (0,38) 15 b∈good7Lists)) reps7=true := by decide
theorem table7_1_11 : allC (fun b:F7=>decide (¬ (16:F7).val<b.val) || !diffB (candidate7 (0,38) 16 b) || decide (candidate7 (0,38) 16 b∈good7Lists)) reps7=true := by decide
theorem table7_1_12 : allC (fun b:F7=>decide (¬ (22:F7).val<b.val) || !diffB (candidate7 (0,38) 22 b) || decide (candidate7 (0,38) 22 b∈good7Lists)) reps7=true := by decide
theorem table7_1_13 : allC (fun b:F7=>decide (¬ (23:F7).val<b.val) || !diffB (candidate7 (0,38) 23 b) || decide (candidate7 (0,38) 23 b∈good7Lists)) reps7=true := by decide
theorem table7_1_14 : allC (fun b:F7=>decide (¬ (24:F7).val<b.val) || !diffB (candidate7 (0,38) 24 b) || decide (candidate7 (0,38) 24 b∈good7Lists)) reps7=true := by decide
theorem table7_1_15 : allC (fun b:F7=>decide (¬ (29:F7).val<b.val) || !diffB (candidate7 (0,38) 29 b) || decide (candidate7 (0,38) 29 b∈good7Lists)) reps7=true := by decide
theorem table7_1_16 : allC (fun b:F7=>decide (¬ (30:F7).val<b.val) || !diffB (candidate7 (0,38) 30 b) || decide (candidate7 (0,38) 30 b∈good7Lists)) reps7=true := by decide
theorem table7_1_17 : allC (fun b:F7=>decide (¬ (31:F7).val<b.val) || !diffB (candidate7 (0,38) 31 b) || decide (candidate7 (0,38) 31 b∈good7Lists)) reps7=true := by decide
theorem table7_2_0 : allC (fun b:F7=>decide (¬ (1:F7).val<b.val) || !diffB (candidate7 (19,38) 1 b) || decide (candidate7 (19,38) 1 b∈good7Lists)) reps7=true := by decide
theorem table7_2_1 : allC (fun b:F7=>decide (¬ (2:F7).val<b.val) || !diffB (candidate7 (19,38) 2 b) || decide (candidate7 (19,38) 2 b∈good7Lists)) reps7=true := by decide
theorem table7_2_2 : allC (fun b:F7=>decide (¬ (3:F7).val<b.val) || !diffB (candidate7 (19,38) 3 b) || decide (candidate7 (19,38) 3 b∈good7Lists)) reps7=true := by decide
theorem table7_2_3 : allC (fun b:F7=>decide (¬ (4:F7).val<b.val) || !diffB (candidate7 (19,38) 4 b) || decide (candidate7 (19,38) 4 b∈good7Lists)) reps7=true := by decide
theorem table7_2_4 : allC (fun b:F7=>decide (¬ (5:F7).val<b.val) || !diffB (candidate7 (19,38) 5 b) || decide (candidate7 (19,38) 5 b∈good7Lists)) reps7=true := by decide
theorem table7_2_5 : allC (fun b:F7=>decide (¬ (6:F7).val<b.val) || !diffB (candidate7 (19,38) 6 b) || decide (candidate7 (19,38) 6 b∈good7Lists)) reps7=true := by decide
theorem table7_2_6 : allC (fun b:F7=>decide (¬ (8:F7).val<b.val) || !diffB (candidate7 (19,38) 8 b) || decide (candidate7 (19,38) 8 b∈good7Lists)) reps7=true := by decide
theorem table7_2_7 : allC (fun b:F7=>decide (¬ (10:F7).val<b.val) || !diffB (candidate7 (19,38) 10 b) || decide (candidate7 (19,38) 10 b∈good7Lists)) reps7=true := by decide
theorem table7_2_8 : allC (fun b:F7=>decide (¬ (11:F7).val<b.val) || !diffB (candidate7 (19,38) 11 b) || decide (candidate7 (19,38) 11 b∈good7Lists)) reps7=true := by decide
theorem table7_2_9 : allC (fun b:F7=>decide (¬ (12:F7).val<b.val) || !diffB (candidate7 (19,38) 12 b) || decide (candidate7 (19,38) 12 b∈good7Lists)) reps7=true := by decide
theorem table7_2_10 : allC (fun b:F7=>decide (¬ (15:F7).val<b.val) || !diffB (candidate7 (19,38) 15 b) || decide (candidate7 (19,38) 15 b∈good7Lists)) reps7=true := by decide
theorem table7_2_11 : allC (fun b:F7=>decide (¬ (16:F7).val<b.val) || !diffB (candidate7 (19,38) 16 b) || decide (candidate7 (19,38) 16 b∈good7Lists)) reps7=true := by decide
theorem table7_2_12 : allC (fun b:F7=>decide (¬ (22:F7).val<b.val) || !diffB (candidate7 (19,38) 22 b) || decide (candidate7 (19,38) 22 b∈good7Lists)) reps7=true := by decide
theorem table7_2_13 : allC (fun b:F7=>decide (¬ (23:F7).val<b.val) || !diffB (candidate7 (19,38) 23 b) || decide (candidate7 (19,38) 23 b∈good7Lists)) reps7=true := by decide
theorem table7_2_14 : allC (fun b:F7=>decide (¬ (24:F7).val<b.val) || !diffB (candidate7 (19,38) 24 b) || decide (candidate7 (19,38) 24 b∈good7Lists)) reps7=true := by decide
theorem table7_2_15 : allC (fun b:F7=>decide (¬ (29:F7).val<b.val) || !diffB (candidate7 (19,38) 29 b) || decide (candidate7 (19,38) 29 b∈good7Lists)) reps7=true := by decide
theorem table7_2_16 : allC (fun b:F7=>decide (¬ (30:F7).val<b.val) || !diffB (candidate7 (19,38) 30 b) || decide (candidate7 (19,38) 30 b∈good7Lists)) reps7=true := by decide
theorem table7_2_17 : allC (fun b:F7=>decide (¬ (31:F7).val<b.val) || !diffB (candidate7 (19,38) 31 b) || decide (candidate7 (19,38) 31 b∈good7Lists)) reps7=true := by decide
theorem table7 (f:F7×F7) (a:F7) (hf:f∈fixedPairs7) (ha:a∈reps7) : allC (fun b:F7=>decide (¬ a.val<b.val) || !diffB (candidate7 f a b) || decide (candidate7 f a b∈good7Lists)) reps7=true := by
  simp [fixedPairs7] at hf
  simp [reps7] at ha
  rcases hf with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table7_0_0
  · exact table7_0_1
  · exact table7_0_2
  · exact table7_0_3
  · exact table7_0_4
  · exact table7_0_5
  · exact table7_0_6
  · exact table7_0_7
  · exact table7_0_8
  · exact table7_0_9
  · exact table7_0_10
  · exact table7_0_11
  · exact table7_0_12
  · exact table7_0_13
  · exact table7_0_14
  · exact table7_0_15
  · exact table7_0_16
  · exact table7_0_17
  · exact table7_1_0
  · exact table7_1_1
  · exact table7_1_2
  · exact table7_1_3
  · exact table7_1_4
  · exact table7_1_5
  · exact table7_1_6
  · exact table7_1_7
  · exact table7_1_8
  · exact table7_1_9
  · exact table7_1_10
  · exact table7_1_11
  · exact table7_1_12
  · exact table7_1_13
  · exact table7_1_14
  · exact table7_1_15
  · exact table7_1_16
  · exact table7_1_17
  · exact table7_2_0
  · exact table7_2_1
  · exact table7_2_2
  · exact table7_2_3
  · exact table7_2_4
  · exact table7_2_5
  · exact table7_2_6
  · exact table7_2_7
  · exact table7_2_8
  · exact table7_2_9
  · exact table7_2_10
  · exact table7_2_11
  · exact table7_2_12
  · exact table7_2_13
  · exact table7_2_14
  · exact table7_2_15
  · exact table7_2_16
  · exact table7_2_17
theorem candidate7Five (f:F7×F7) (a b:F7) (hf:f∈fixedPairs7) (ha:a∈reps7) (hb:b∈reps7) (hlt:a.val<b.val)
    (hcov:∀ x:F7,x≠0→∃ u v,u∈candidate7 f a b ∧ v∈candidate7 f a b ∧ u-v=x)
    (p q t:F7) (hp:p∈candidate7 f a b) (hq:q∈candidate7 f a b) (hne:p≠q) :
    FiveSum (DeletedTwo (fun x=>x∈candidate7 f a b) p q) t := by
  have h := (allCIff _ _).mp (table7 f a hf ha) b hb
  have hc := diffBTrue _ hcov
  have hg : candidate7 f a b∈good7Lists := by simpa [hlt,hc] using h
  exact good7Five _ hg p q t hp hq hne

abbrev F8 := Fin 73
def base8:List F8 := [1,2,4,8,16,32,64,55,37]
theorem base8row0 : allC (fun q:F8=>decide ((1:F8)=q) || let E:=delList base8 1 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8row1 : allC (fun q:F8=>decide ((2:F8)=q) || let E:=delList base8 2 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8row2 : allC (fun q:F8=>decide ((4:F8)=q) || let E:=delList base8 4 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8row3 : allC (fun q:F8=>decide ((8:F8)=q) || let E:=delList base8 8 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8row4 : allC (fun q:F8=>decide ((16:F8)=q) || let E:=delList base8 16 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8row5 : allC (fun q:F8=>decide ((32:F8)=q) || let E:=delList base8 32 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8row6 : allC (fun q:F8=>decide ((64:F8)=q) || let E:=delList base8 64 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8row7 : allC (fun q:F8=>decide ((55:F8)=q) || let E:=delList base8 55 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8row8 : allC (fun q:F8=>decide ((37:F8)=q) || let E:=delList base8 37 q; decide (73<(supp (PairSums E)).length+(supp (ThreeSums E)).length)) base8=true := by decide
theorem base8Cert : cert base8=true := by
  apply (allCIff _ _).mpr
  intro p hp
  simp [base8] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact base8row0
  · exact base8row1
  · exact base8row2
  · exact base8row3
  · exact base8row4
  · exact base8row5
  · exact base8row6
  · exact base8row7
  · exact base8row8
theorem base8Five (p q t:F8) (hp:p∈base8) (hq:q∈base8) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈base8) p q) t := certSound base8 base8Cert p q t hp hq hne
def good8_0:List F8 := [1,2,4,8,16,32,64,55,37]
theorem good8Five0 (p q t:F8) (hp:p∈good8_0) (hq:q∈good8_0) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good8_0) p q) t :=
  affFive good8_0 base8 1 0 1 (by decide) (by decide) base8Five p q t hp hq hne
def good8_1:List F8 := [3,6,12,24,48,23,46,19,38]
theorem good8Five1 (p q t:F8) (hp:p∈good8_1) (hq:q∈good8_1) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good8_1) p q) t :=
  affFive good8_1 base8 3 0 49 (by decide) (by decide) base8Five p q t hp hq hne
def good8_2:List F8 := [5,10,20,40,7,14,28,56,39]
theorem good8Five2 (p q t:F8) (hp:p∈good8_2) (hq:q∈good8_2) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good8_2) p q) t :=
  affFive good8_2 base8 5 0 44 (by decide) (by decide) base8Five p q t hp hq hne
def good8_3:List F8 := [9,18,36,72,71,69,65,57,41]
theorem good8Five3 (p q t:F8) (hp:p∈good8_3) (hq:q∈good8_3) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good8_3) p q) t :=
  affFive good8_3 base8 9 0 65 (by decide) (by decide) base8Five p q t hp hq hne
def good8_4:List F8 := [11,22,44,15,30,60,47,21,42]
theorem good8Five4 (p q t:F8) (hp:p∈good8_4) (hq:q∈good8_4) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good8_4) p q) t :=
  affFive good8_4 base8 11 0 20 (by decide) (by decide) base8Five p q t hp hq hne
def good8_5:List F8 := [13,26,52,31,62,51,29,58,43]
theorem good8Five5 (p q t:F8) (hp:p∈good8_5) (hq:q∈good8_5) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good8_5) p q) t :=
  affFive good8_5 base8 13 0 45 (by decide) (by decide) base8Five p q t hp hq hne
def good8_6:List F8 := [17,34,68,63,53,33,66,59,45]
theorem good8Five6 (p q t:F8) (hp:p∈good8_6) (hq:q∈good8_6) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good8_6) p q) t :=
  affFive good8_6 base8 17 0 43 (by decide) (by decide) base8Five p q t hp hq hne
def good8_7:List F8 := [25,50,27,54,35,70,67,61,49]
theorem good8Five7 (p q t:F8) (hp:p∈good8_7) (hq:q∈good8_7) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈good8_7) p q) t :=
  affFive good8_7 base8 25 0 38 (by decide) (by decide) base8Five p q t hp hq hne
def good8Lists : List (List F8) := [good8_0,good8_1,good8_2,good8_3,good8_4,good8_5,good8_6,good8_7]
theorem good8Five (D:List F8) (hg:D∈good8Lists) (p q t:F8) (hp:p∈D) (hq:q∈D) (hne:p≠q) : FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  simp only [good8Lists,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good8Five0 p q t hp hq hne
  · exact good8Five1 p q t hp hq hne
  · exact good8Five2 p q t hp hq hne
  · exact good8Five3 p q t hp hq hne
  · exact good8Five4 p q t hp hq hne
  · exact good8Five5 p q t hp hq hne
  · exact good8Five6 p q t hp hq hne
  · exact good8Five7 p q t hp hq hne
def reps8:List F8 := [1,3,5,9,11,13,17,25]
def orbit8 (a:F8) : List F8 := [a,2*a,4*a,8*a,16*a,32*a,64*a,55*a,37*a]
theorem table8 : allC (fun a:F8=>decide (orbit8 a∈good8Lists)) reps8=true := by decide
theorem candidate8Five (a:F8) (ha:a∈reps8) (p q t:F8) (hp:p∈orbit8 a) (hq:q∈orbit8 a) (hne:p≠q) :
    FiveSum (DeletedTwo (fun x=>x∈orbit8 a) p q) t := by
  have hg : orbit8 a∈good8Lists := of_decide_eq_true ((allCIff _ _).mp table8 a ha)
  exact good8Five _ hg p q t hp hq hne

#print axioms candidate7Five
#print axioms candidate8Five
end KSevenEightFive
