import Upper
import Sweep

namespace BiRamsey
open Adaptive

/-- Recover the factorization from a product one above a square. -/
theorem factors (r b m : Nat) (lo : 3 ≤ r) (ord : r ≤ b)
    (prod : r*b=m*m+1) :
    ∃ t s : Nat, m = r+t ∧ b = r+2*t+s ∧ 2 ≤ t ∧ 1 ≤ s ∧ r*s=t*t+1 := by
  have base : r ≤ m := by
    have pos := Nat.mul_le_mul lo lo
    have less := Nat.mul_le_mul_left r ord
    apply Nat.le_of_not_lt; intro h
    have mp : 1 ≤ m := by
      by_cases a : m = 0
      · subst m; omega
      · omega
    have lower : m+1 ≤ r := by omega
    have more := Nat.mul_le_mul lower lower
    rw [Nat.add_mul,Nat.mul_add m,Nat.one_mul,Nat.mul_one] at more
    omega
  obtain ⟨t,mt⟩ := Nat.exists_eq_add_of_le base
  have h : r*b = r*(r+2*t) + (t*t+1) := by rw [prod,mt];grind
  have large : r+2*t < b := by
    apply Nat.lt_of_not_ge;intro small
    have x := Nat.mul_le_mul_left r small
    omega
  obtain ⟨s,bs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt large)
  have hs : 1 ≤ s := by omega
  have rs : r*s=t*t+1 := by
    rw [bs,Nat.mul_add] at h
    omega
  have ht : 2 ≤ t := by
    have e := Nat.mul_le_mul lo hs
    rw [rs] at e
    by_cases ex : t ≤ 1
    · have sub := Nat.mul_le_mul ex ex
      omega
    · omega
  exact ⟨t,s,mt,bs,ht,hs,rs⟩

theorem noSmallDivisor (r b m : Nat) (lo : 3≤r) (hp : r*b=m*m+1) : 5≤r := by
  by_cases safe : 5≤r
  · exact safe
  rcases (show r=3 ∨ r=4 by omega) with h|h
  · subst r
    have q : (m*m+1)%3=0 := by rw [←hp,Nat.mul_mod_right]
    rw [Nat.add_mod,Nat.mul_mod] at q
    rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with e|e|e <;>
      rw [e] at q <;> contradiction
  · subst r
    have q : (m*m+1)%4=0 := by rw [←hp,Nat.mul_mod_right]
    rw [Nat.add_mod,Nat.mul_mod] at q
    rcases (show m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 by omega) with e|e|e|e <;>
      rw [e] at q <;> contradiction

theorem universalCertificate (t r s : Nat) (ht : 2≤t) (hr : 5≤r)
    (prod : r*s=t*t+1) : ∃ f, passes t r s f := by
  by_cases small : r+t<130
  · exact ⟨_,smallPass t r s (by omega) ht prod small⟩
  exact ⟨_,linearPass t r s hr prod (by omega)⟩

/-- Ordinary two-colour Ramsey bound with its exact scalar comparison.
    The three local counts permit the claimed order and fail one step later. -/
theorem squarePlusCounts (r b m : Nat) (lo : 3≤r) (ord : r≤b)
    (hp : r*b=m^2+1) :
    let N := r+b+2*m+1
    (∀ (V : Type) [DecidableEq V] (G : Colour V) (L : List V),
      L.Nodup → L.length=N → HasK2 G.a L (r+1) ∨ HasK2 G.b L (b+1)) ∧
    2*(r+b)+1=N+(r+b-2*m) ∧
    (∃ d k : Nat, 1+d+k=N ∧ LM d k r b) ∧
    (∀ d k : Nat, 1+d+k=N+1 → ¬LM d k r b) := by
  rw [Nat.pow_two] at hp
  have hr := noSmallDivisor r b m lo hp
  obtain ⟨t,s,mt,bs,ht,hs,prod⟩ := factors r b m lo ord hp
  obtain ⟨f,ok⟩ := universalCertificate t r s ht hr prod
  have h := certificateAndCounts t r s ht hr hs prod f ok
  dsimp only
  rw [show r+b+2*m+1=4*(r+t)+s+1 by omega,show r+b-2*m=s by omega,bs]
  exact h

theorem squarePlusOne (r b m : Nat) (lo : 3≤r) (ord : r≤b)
    (hp : r*b=m^2+1) :
    ∀ (V : Type) [DecidableEq V] (G : Colour V) (L : List V),
      L.Nodup → L.length=r+b+2*m+1 → HasK2 G.a L (r+1) ∨ HasK2 G.b L (b+1) :=
  (squarePlusCounts r b m lo ord hp).1

end BiRamsey

#print axioms BiRamsey.factors
#print axioms BiRamsey.noSmallDivisor
#print axioms BiRamsey.universalCertificate
#print axioms BiRamsey.squarePlusCounts
#print axioms BiRamsey.squarePlusOne
