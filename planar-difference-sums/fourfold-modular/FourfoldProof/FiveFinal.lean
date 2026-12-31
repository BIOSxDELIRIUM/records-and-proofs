module
public import FourfoldProof.K6Impossible
public import FourfoldProof.K5Sixfold
public import FourfoldProof.FiveLarge
public import FourfoldProof.FiveK9
@[expose] public section
namespace FiveFinal
open FourfoldStructural KSevenEightFive

/-- Delete distinct specified points, retaining the Sidon condition. -/
theorem eraseTwoFacts {n:Nat} [NeZero n] (D:List (Fin n)) (dn:D.Nodup)
    (p q:Fin n) (hp:p∈D) (hq:q∈D) (hne:p≠q)
    (hu:DifferenceUnique (fun x=>x∈D)) :
    let E := (D.erase p).erase q
    E.Nodup ∧ E.length+2=D.length ∧
    (∀ x,x∈E↔DeletedTwo (fun x=>x∈D) p q x) ∧
    DifferenceUnique (fun x=>x∈E) := by
  let E := (D.erase p).erase q
  have hn1 : (D.erase p).Nodup := List.Nodup.erase p dn
  have hn2 : E.Nodup := List.Nodup.erase q hn1
  have hq1 : q∈D.erase p := (List.mem_erase_of_ne (Ne.symm hne)).mpr hq
  have hl1 := List.length_erase_of_mem hp
  have hl2 := List.length_erase_of_mem hq1
  have hl : E.length+2=D.length := by
    dsimp [E]
    have hp0 : 0<D.length := List.length_pos_of_mem hp
    have he0 : 0<(D.erase p).length := List.length_pos_of_mem hq1
    omega
  have hmem : ∀x,x∈E↔DeletedTwo (fun x=>x∈D) p q x := by
    intro x
    change x∈(D.erase p).erase q ↔ x∈D ∧ x≠p ∧ x≠q
    rw [List.Nodup.mem_erase_iff hn1,List.Nodup.mem_erase_iff dn]
    constructor
    · rintro ⟨hxq,hxp,hx⟩
      exact ⟨hx,hxp,hxq⟩
    · rintro ⟨hx,hxp,hxq⟩
      exact ⟨hxq,hxp,hx⟩
  have huE : DifferenceUnique (fun x=>x∈E) := by
    intro a b c d ha hb hc hd hab hcd he
    exact hu a b c d ((hmem a).mp ha).1 ((hmem b).mp hb).1
      ((hmem c).mp hc).1 ((hmem d).mp hd).1 hab hcd he
  exact ⟨hn2,hl,hmem,huE⟩

theorem fiveLargeEq (m v:Nat) [NeZero v] (hm:9≤m) (hv:v=m*m+3*m+3)
    (E:List (Fin v)) (hn:E.Nodup) (hl:E.length=m)
    (hu:DifferenceUnique (fun x=>x∈E)) :
    ∀t,FiveSum (fun x=>x∈E) t := by
  subst v
  exact FiveLarge.fiveLargeCyclic m hm E hn hl hu

theorem transferFive {n:Nat} [NeZero n] (D E:List (Fin n)) (p q t:Fin n)
    (hmem : ∀x,x∈E↔DeletedTwo (fun x=>x∈D) p q x)
    (h:FiveSum (fun x=>x∈E) t) :
    FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,hs⟩:=h
  exact ⟨a,b,c,d,e,(hmem a).mp ha,(hmem b).mp hb,(hmem c).mp hc,(hmem d).mp hd,(hmem e).mp he,hs⟩

/-- The finite order-nine endpoint remains explicit until its actual
module has been compiled; do not advertise this dispatch as unconditional. -/
def K9Endpoint : Prop :=
  ∀ (E:List (Fin 91)), E.Nodup→E.length=8→DifferenceUnique (fun x=>x∈E)→
    ∀ t,FiveSum (fun x=>x∈E) t

local instance nzFinal (k:Nat) : NeZero (k*k+k+1) := ⟨by omega⟩

/-- Fivefold coverage after deleting two points, all orders k≥6,
conditional ONLY on the explicitly stated order-nine endpoint.
Order six is impossible, orders 7 and 8 exact, large order analytic. -/
theorem fivefoldTwoDeletedConditional (h9:K9Endpoint)
    (k:Nat) (D:List (Fin (k*k+k+1))) (p q:Fin (k*k+k+1))
    (hk:6≤k) (hp:p∈D) (hq:q∈D) (hne:p≠q) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧x=a-b) :
    ∀ t,FiveSum (DeletedTwo (fun x=>x∈D) p q) t := by
  intro t
  by_cases h6:k=6
  · subst k
    exact False.elim (KSixImpossible.full6Impossible D dn ds hu cover)
  by_cases h7:k=7
  · subst k
    exact KSevenEightFive.full7 D dn ds hu cover p q t hp hq hne
  by_cases h8:k=8
  · subst k
    exact KSevenEightFive.full8 D dn ds hu cover p q t hp hq hne
  by_cases h9':k=9
  · subst k
    obtain ⟨hn,hl,hmem,huE⟩:=eraseTwoFacts D dn p q hp hq hne hu
    exact transferFive D ((D.erase p).erase q) p q t hmem
      (h9 ((D.erase p).erase q) hn (by omega) huE t)
  have hk10:10≤k:=by omega
  let m:=k-1
  have hm:9≤m:=by dsimp [m]; omega
  have hm1:m+1=k:=by dsimp [m]; omega
  have hv:k*k+k+1=m*m+3*m+3:=by
    calc
      _=(m+1)*(m+1)+(m+1)+1:=by rw [hm1]
      _=m*m+3*m+3:=by grind only []
  obtain ⟨hn,hl,hmem,huE⟩:=eraseTwoFacts D dn p q hp hq hne hu
  have hlen:((D.erase p).erase q).length=m:=by omega
  exact transferFive D ((D.erase p).erase q) p q t hmem
    (fiveLargeEq m (k*k+k+1) hm hv ((D.erase p).erase q) hn hlen huE t)

/-- The complete order-dispatch theorem after the checked k9 endpoint is imported. -/
theorem fivefoldTwoDeleted (k:Nat) (D:List (Fin (k*k+k+1))) (p q:Fin (k*k+k+1))
    (hk:6≤k) (hp:p∈D) (hq:q∈D) (hne:p≠q) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧x=a-b) :
    ∀ t,FiveSum (DeletedTwo (fun x=>x∈D) p q) t :=
  fivefoldTwoDeletedConditional FiveK9.fiveK9Cyclic k D p q hk hp hq hne dn ds hu cover

#print axioms eraseTwoFacts
#print axioms fiveLargeEq
#print axioms fivefoldTwoDeletedConditional
#print axioms fivefoldTwoDeleted
end FiveFinal
