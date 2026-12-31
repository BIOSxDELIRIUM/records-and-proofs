import BaerLower
import BaerUpper
import RamseyC4K3_Graph

/-! Exact Ramsey numbers with q = r² from the exterior of the subplane of order r. -/

namespace Baer

theorem exact_family (r : ℕ) (hr : IsPrimePow r) :
    ramseyC4K3 ((r^2)^2 - 3*r^2 + 4 - r) = (r^2)^2 - r + 1 := by
  obtain ⟨p,a,hp,ha,hpa⟩ := (isPrimePow_nat_iff r).mp hr
  have hr2 : 2 ≤ r := by
    rw [← hpa]
    exact hp.two_le.trans (Nat.le_self_pow ha.ne' _)
  let q := r^2
  have hq : 4 ≤ q := by unfold q; nlinarith
  have hrq : r ≤ q := by unfold q; nlinarith
  have e : q*q = (r^2)^2 := (sq q).symm
  have hsq : 3*q + r ≤ q*q := by nlinarith
  apply ramseyC4K3_eq
  · apply short_upper _ _ q hq
    · omega
    · change q^2 - 3*q + 4 - r + 3*q = q^2 - r + 1 + 3
      rw [sq q]
      omega
  · refine below_of_subfield p a (a*2) hp ha.ne' (by omega) (dvd_mul_right _ _)
      hpa (show p^(a*2) = q by rw [pow_mul,hpa]) ?_ ?_
    · change q^2-r + r*(r+1) = q*(q+1)
      have : q^2-r+r=q^2 := Nat.sub_add_cancel (by rw [sq];omega)
      have : r*r = q := (sq r).symm
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, sq]
      omega
    · change q^2-r < q^2-3*q+4-r+3*(q-1)
      rw [sq]
      omega

open SimpleGraph
theorem graphRamsey_baer (r : ℕ) (hr : IsPrimePow r) :
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 3) (Fin ((r^2)^2-3*r^2+4-r))) =
        (r^2)^2-r+1 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact exact_family r hr

theorem r6 : ramseyC4K3 6 = 15 := exact_family 2 Nat.prime_two.isPrimePow
theorem r55 : ramseyC4K3 55 = 79 := exact_family 3 Nat.prime_three.isPrimePow
theorem r208 : ramseyC4K3 208 = 253 :=
  exact_family 4 (Nat.prime_two.isPrimePow.pow (k:=2) (by decide))
theorem r549 : ramseyC4K3 549 = 621 :=
  exact_family 5 (Nat.Prime.isPrimePow (by norm_num))
theorem r2251 : ramseyC4K3 2251 = 2395 :=
  exact_family 7 (Nat.Prime.isPrimePow (by norm_num))

#print axioms graphRamsey_baer
#print axioms r55
#print axioms r208
#print axioms r549
end Baer
