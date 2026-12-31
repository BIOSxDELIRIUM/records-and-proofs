module
public import FourfoldProof.Base
@[expose] public section
namespace EvenTwoDeletion
open FourfoldStructural FourfoldBridge FourfoldConcrete FourfoldFixedness FourfoldIntegrated FourfoldOrbits
open scoped Fin.NatCast
set_option maxHeartbeats 2000000

def DeletedTwo {R:Type} (D:R→Prop) (p q:R) : R→Prop :=
  fun x=>D x∧x≠p∧x≠q

theorem avoidSix {R:Type} (D:List R) (hn:D.Nodup) (hl:6<D.length)
    (a b c d e f:R) : ∃ x,x∈D∧x∉[a,b,c,d,e,f] := by
  classical
  by_cases h:∃ x,x∈D∧x∉[a,b,c,d,e,f]
  · exact h
  · exfalso
    have hs:D⊆[a,b,c,d,e,f] := by
      intro x hx
      by_cases hm:x∈[a,b,c,d,e,f]
      · exact hm
      · exact False.elim (h ⟨x,hx,hm⟩)
    have hb:=hn.length_le_of_subset hs
    simp at hb
    omega

theorem primeTwo : ∀ d:Nat,d∣2→d=1∨d=2 := by
  intro d h
  have hle:=Nat.le_of_dvd (by decide : 0<2) h
  have hp : d≠0 := by intro hz; subst d; simp at h
  omega

section RingIdentities
variable {R:Type} [Lean.Grind.CommRing R]
theorem evInv1 (a b:R) (hb:2*b=1) (hc:a*a*a=1) :
    (2*a)*(b*(a*a))=1 := by
  calc
    (2*a)*(b*(a*a)) = (2*b)*(a*a*a) := by grind only []
    _ = 1 := by rw [hb,hc]; grind only []
theorem evInv2 (a b:R) (hb:2*b=1) (hc:a*a*a=1) :
    (2*(a*a))*(b*a)=1 := by
  calc
    (2*(a*a))*(b*a) = (2*b)*(a*a*a) := by grind only []
    _ = 1 := by rw [hb,hc]; grind only []
theorem inversePreimage (a i x p:R) (hai:a*i=1) (he:a*x=p) : x=i*p := by
  calc
    x = i*(a*x) := by grind only []
    _ = i*p := by rw [he]
theorem evZeroSum (a x:R) (hp:1+a+a*a=0) :
    x+x+(2*a)*x+(2*(a*a))*x=0 := by
  calc
    x+x+(2*a)*x+(2*(a*a))*x = (2*(1+a+a*a))*x := by grind only []
    _ = 0 := by rw [hp]; grind only []
theorem oddZeroSum (a x:R) (hp:1+a+a*a=0) :
    0+x+a*x+a*a*x=0 := by
  calc
    0+x+a*x+a*a*x = (1+a+a*a)*x := by grind only []
    _ = 0 := by rw [hp]; grind only []
end RingIdentities

theorem centeredEvenZeroOfClosure (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (hn:D.Nodup) (hl:6<D.length)
    (h2:2∣k)
    (hK:∀ x∈D,(k:Fin (k*k+k+1))*x∈D)
    (h2D:∀ x∈D,(2:Fin (k*k+k+1))*x∈D)
    (p q:Fin (k*k+k+1)) :
    FourSum (DeletedTwo (fun x=>x∈D) p q) 0 := by
  let R := Fin (k*k+k+1)
  let a:R := k
  obtain ⟨m,hm⟩:=h2
  let b:R := -(m:R)*(a+1)
  have hb : (2:R)*b=1 := HallScale.scaleInverse k 2 m hm
  have hc : a*a*a=1 := hallCubeFin k
  have hpoly : 1+a+a*a=0 := hallPolyFin k
  let A:R := 2*a
  let B:R := 2*(a*a)
  let I:R := b*(a*a)
  let J:R := b*a
  have hAI : A*I=1 := evInv1 a b hb hc
  have hBJ : B*J=1 := evInv2 a b hb hc
  obtain ⟨x,hx,havoid⟩ := avoidSix D hn hl p q (I*p) (I*q) (J*p) (J*q)
  have hxp : x≠p := by intro h; apply havoid; simp [h]
  have hxq : x≠q := by intro h; apply havoid; simp [h]
  have hAp : A*x≠p := by
    intro h
    have he : x=I*p := inversePreimage A I x p hAI h
    apply havoid
    simp [he]
  have hAq : A*x≠q := by
    intro h
    have he : x=I*q := inversePreimage A I x q hAI h
    apply havoid
    simp [he]
  have hBp : B*x≠p := by
    intro h
    have he : x=J*p := inversePreimage B J x p hBJ h
    apply havoid
    simp [he]
  have hBq : B*x≠q := by
    intro h
    have he : x=J*q := inversePreimage B J x q hBJ h
    apply havoid
    simp [he]
  have hAD : A*x∈D := by
    have h := h2D (a*x) (hK x hx)
    change (2:R)*(a*x)∈D at h
    change ((2:R)*a)*x∈D
    rwa [Fin.mul_assoc]
  have hBD : B*x∈D := by
    have h := h2D (a*(a*x)) (hK (a*x) (hK x hx))
    change (2:R)*(a*(a*x))∈D at h
    change ((2:R)*(a*a))*x∈D
    rwa [Fin.mul_assoc,Fin.mul_assoc]
  have hs : x+x+A*x+B*x=0 := evZeroSum a x hpoly
  exact ⟨x,x,A*x,B*x,⟨hx,hxp,hxq⟩,⟨hx,hxp,hxq⟩,⟨hAD,hAp,hAq⟩,⟨hBD,hBp,hBq⟩,hs⟩

theorem centeredEvenZero (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (hk:6≤k) (hk2:2∣k)
    (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hz:listTotal D=0) (p q:Fin (k*k+k+1)) :
    FourSum (DeletedTwo (fun x=>x∈D) p q) 0 := by
  have hK := (centeredClosedFin k D (by omega) dn ds hu cover hz).1
  have hcov : HallOverlap.DiffCover (fun x=>x∈D) := by
    intro x hx
    obtain ⟨a,b,ha,hb,he⟩:=cover x hx
    exact ⟨a,b,ha,hb,he.symm⟩
  have h2D := HallCentered.centeredPrimeClosed k 2 (by omega) (by decide) hk2 primeTwo D dn ds hu hcov ((totalsEq D).trans hz)
  exact centeredEvenZeroOfClosure k D dn (by omega) hk2 hK h2D p q

theorem evenCenteredLocalized (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (hk:6≤k) (hk2:2∣k)
    (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hz:listTotal D=0) (p q:Fin (k*k+k+1))
    (loc:∀ t,¬FourSum (DeletedTwo (fun x=>x∈D) p q) t→t=0) :
    ∀ t,FourSum (DeletedTwo (fun x=>x∈D) p q) t := by
  intro t
  classical
  by_cases h:FourSum (DeletedTwo (fun x=>x∈D) p q) t
  · exact h
  · have ht:=loc t h
    subst t
    exact centeredEvenZero k D hk hk2 dn ds hu cover hz p q

theorem centeredOrbitZeroWithZero (k:Nat) [NeZero (k*k+k+1)]
    (D:List (Fin (k*k+k+1))) (dn:D.Nodup) (hl:6<D.length)
    (hK:∀ x∈D,(k:Fin (k*k+k+1))*x∈D)
    (p q:Fin (k*k+k+1))
    (h0:(0:Fin (k*k+k+1))∈D) (hp:0≠p) (hq:0≠q) :
    FourSum (DeletedTwo (fun x=>x∈D) p q) 0 := by
  let R := Fin (k*k+k+1)
  let a:R := k
  have hc:a*a*a=1 := hallCubeFin k
  have hpoly:1+a+a*a=0 := hallPolyFin k
  obtain ⟨x,hx,havoid⟩ := avoidSix D dn hl p q (a*a*p) (a*a*q) (a*p) (a*q)
  have hx' : DeletedTwo (fun z=>z∈D) p q x := ⟨hx,by intro h; apply havoid; simp [h],by intro h; apply havoid; simp [h]⟩
  have hax : DeletedTwo (fun z=>z∈D) p q (a*x) := by
    refine ⟨hK x hx,?_,?_⟩
    · intro h
      have hi:a*(a*a)=1 := by rwa [←Fin.mul_assoc]
      have he:x=a*a*p:=inversePreimage a (a*a) x p hi h
      exact havoid (by simp [he])
    · intro h
      have hi:a*(a*a)=1 := by rwa [←Fin.mul_assoc]
      have he:x=a*a*q:=inversePreimage a (a*a) x q hi h
      exact havoid (by simp [he])
  have haax : DeletedTwo (fun z=>z∈D) p q (a*a*x) := by
    refine ⟨?_,?_,?_⟩
    · have h:=hK (a*x) (hK x hx)
      change a*(a*x)∈D at h
      rwa [Fin.mul_assoc]
    · intro h
      have he:x=a*p:=inversePreimage (a*a) a x p hc h
      exact havoid (by simp [he])
    · intro h
      have he:x=a*q:=inversePreimage (a*a) a x q hc h
      exact havoid (by simp [he])
  have hs:0+x+a*x+a*a*x=0 := oddZeroSum a x hpoly
  exact ⟨0,x,a*x,a*a*x,⟨h0,hp,hq⟩,hx',hax,haax,hs⟩

#print axioms avoidSix
#print axioms centeredEvenZeroOfClosure
#print axioms centeredEvenZero
#print axioms evenCenteredLocalized
#print axioms centeredOrbitZeroWithZero
end EvenTwoDeletion
