import BaerExact
import BaerPair

open SimpleGraph
namespace Baer

/-- Two Ramsey numbers with the same answer and the same lower graph. -/
theorem simultaneous (r : ℕ) (hr : IsPrimePow r) :
    let q := r^2
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 2) (Fin (q^2-2*q+2-r))) = q^2-r+1 ∧
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 3) (Fin (q^2-3*q+4-r))) = q^2-r+1 :=
  ⟨graphRamsey_baer_pair r hr,graphRamsey_baer r hr⟩

#print axioms simultaneous
end Baer
