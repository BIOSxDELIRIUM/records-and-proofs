import FinalTrace
import Comparison
import Embedding

namespace BiRamsey
open Adaptive

/-- Two integer incidence tests, two coupled path bounds and a structural
    alternative suffice. All entries of the certificate are natural numbers. -/
theorem upperByCertificate (t r s : Nat) (ht : 2≤t) (hr : 5≤r) (hs : 1≤s)
    (prod : r*s=t*t+1) (cert : Certificate) (ok : passes t r s cert) :
    ∀ (V : Type) [DecidableEq V] (G : Colour V) (L : List V),
      L.Nodup → L.length = 4*(r+t)+s+1 →
      HasK2 G.a L (r+1) ∨ HasK2 G.b L (r+2*t+s+1) := by
  intro V inst G L nd n
  let u : Adaptive.Param := ⟨t,r,s,ht,hr,hs,prod,cert,ok⟩
  by_cases red : HasK2 G.a L (r+1)
  · exact Or.inl red
  refine Or.inr (Classical.byContradiction ?_)
  intro blue
  have h := (caps_iff G L nd r (r+2*t+s)).mpr ⟨red,blue⟩
  exact Adaptive.World.impossible ⟨u,G,L,n,h⟩

theorem certificateAndCounts (t r s : Nat) (ht : 2≤t) (hr : 5≤r) (hs : 1≤s)
    (prod : r*s=t*t+1) (cert : Certificate) (ok : passes t r s cert) :
    let N := 4*(r+t)+s+1
    let b := r+2*t+s
    (∀ (V : Type) [DecidableEq V] (G : Colour V) (L : List V),
      L.Nodup → L.length = N → HasK2 G.a L (r+1) ∨ HasK2 G.b L (b+1)) ∧
    2*(r+b)+1 = N+s ∧
    (∃ d m : Nat, 1+d+m=N ∧ LM d m r b) ∧
    (∀ d m : Nat, 1+d+m=N+1 → ¬ LM d m r b) :=
  ⟨upperByCertificate t r s ht hr hs prod cert ok,
    Adaptive.comparison ⟨t,r,s,ht,hr,hs,prod,cert,ok⟩⟩


end BiRamsey

#print axioms BiRamsey.upperByCertificate
#print axioms BiRamsey.certificateAndCounts
