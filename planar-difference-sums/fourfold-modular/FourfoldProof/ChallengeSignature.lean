module
public import Lean
@[expose] public section

namespace FourfoldIndependentChallenge
variable {R : Type} [Lean.Grind.CommRing R]
def DifferenceUnique (D : R → Prop) : Prop :=
  ∀ a b c d : R, D a → D b → D c → D d →
    a ≠ b → c ≠ d → a-b=c-d → a=c ∧ b=d
def Deleted (D : R → Prop) (p : R) : R → Prop :=
  fun x => D x ∧ x ≠ p
def FourSum (A : R → Prop) (t : R) : Prop :=
  ∃ a b c d : R, A a ∧ A b ∧ A c ∧ A d ∧ a+b+c+d=t
local instance modulusNeZero (k : Nat) : NeZero (k*k+k+1) := ⟨by omega⟩
def Statement : Prop :=
  ∀ (k:Nat) (D:List (Fin (k*k+k+1))) (p:Fin (k*k+k+1)),
    5≤k → p∈D → D.Nodup → D.length=k+1 →
    DifferenceUnique (fun x=>x∈D) →
    (∀ x:Fin (k*k+k+1),x≠0→∃ a b,a∈D∧b∈D∧x=a-b) →
    ∀t, FourSum (Deleted (fun x=>x∈D) p) t
end FourfoldIndependentChallenge
