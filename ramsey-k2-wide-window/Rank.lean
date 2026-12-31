import Basis

/- The constant vector is a distinguished invariant line. Deleting that
   direction restores a scalar square on the quotient. -/
namespace BiRamsey.Adaptive
variable {V : Type} [DecidableEq V]

theorem quotientTrace {L : List V} (nd : L.Nodup) (nonempty : L ≠ [])
    (A : V → V → Int) (v : V → Int) (c d : Int)
    (sum : ∀ i ∈ L, Z L (A i) = d)
    (sq : ∀ i ∈ L, ∀ j ∈ L, mul L A A i j = c*I i j + v j)
    (hn : Nonsquare c) :
    Z L (fun i => A i i) = d := by
  obtain ⟨a,ha⟩ : ∃ a, a ∈ L := by
    cases L with
    | nil => contradiction
    | cons h _ => exact ⟨h, by simp⟩
  let B := fun i j => A i j - A a j
  let U := L.erase a
  have hp : L.Perm (a::U) := List.perm_cons_erase ha
  have nu := (List.nodup_cons.mp (hp.nodup nd)).2
  have sl : U ⊆ L := List.erase_subset
  have zero : ∀ j, B a j=0 := fun j => Int.sub_self _
  have bx : SquareOn U B c := by
    intro i hi j hj
    have h1 : mul L B B i j = mul U B B i j := by
      unfold mul;rw [zperm hp,zcons,zero,Int.mul_zero,Int.zero_add]
    rw [←h1]
    have h2 : mul L B B i j =
        Z L (fun z => (A i z*A z j - A a z*A z j) - (A i z-A a z)*A a j) := by
      apply zcongr;intro z _
      unfold B;grind
    rw [h2,zsub,zsub,zright,zsub,sum i (sl hi),sum a ha,Int.sub_self,Int.zero_mul,Int.sub_zero]
    change mul L A A i j - mul L A A a j = c*I i j
    have ne : a≠j := fun he => (List.nodup_cons.mp (hp.nodup nd)).1 (he.symm ▸ hj)
    rw [sq i (sl hi) j (sl hj),sq a ha j (sl hj),ine ne,Int.mul_zero];omega
  have h0 := zeroTrace nu bx hn
  have ht : Z L (fun z => B z z) = 0 := by rw [zperm hp,zcons,zero,h0];rfl
  unfold B at ht
  rw [zsub,sum a ha] at ht
  omega

namespace World
variable {W : World V} {b : Block V}

namespace Pack
variable {cs : List (Block V)} (p : W.Pack W.L cs)
include p

theorem shiftedTrace (hn : Nonsquare (residual W.u)) :
    Z cs (fun a => W.q a a) = -(gap W.u:Int) := by
  have h : cs ≠ [] := by
    intro e
    have h0 := p.total
    rw [e,nil] at h0
    unfold order at h0;omega
  exact quotientTrace p.nd h W.q (fun c => extra W.u*c.size) (residual W.u)
    (-(gap W.u:Int)) (fun _ ha => p.qsum ha) (fun _ ha _ hb => p.product ha hb) hn

end Pack
end World
end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.quotientTrace
#print axioms BiRamsey.Adaptive.World.Pack.shiftedTrace
