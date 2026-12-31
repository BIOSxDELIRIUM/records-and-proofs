module
public import FourfoldProof.ChallengeSignature
public import FourfoldProof.Closure
@[expose] public section

namespace FourfoldSignatureCheck
variable {R : Type} [Lean.Grind.CommRing R]
theorem differenceUniqueDef (D : R → Prop) :
    FourfoldIndependentChallenge.DifferenceUnique D = FourfoldStructural.DifferenceUnique D := rfl
theorem deletedDef (D : R → Prop) (p : R) :
    FourfoldIndependentChallenge.Deleted D p = FourfoldStructural.Deleted D p := rfl
theorem fourSumDef (A : R → Prop) (t : R) :
    FourfoldIndependentChallenge.FourSum A t = FourfoldBridge.FourSum A t := rfl
theorem exactChallenge : FourfoldIndependentChallenge.Statement := by
  unfold FourfoldIndependentChallenge.Statement
  exact FourfoldFinal.fourfoldPuncturedPerfectDifferenceSet
#print axioms differenceUniqueDef
#print axioms deletedDef
#print axioms fourSumDef
#print axioms exactChallenge
end FourfoldSignatureCheck
