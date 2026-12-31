import SharpEnd

/-! Shift q to q+1 in the band theorem. For the projective-plane family this
replaces the old sufficient condition q ≥ 200 m³ by q ≥ 2 m² − 1. -/
open SimpleGraph
namespace Band

theorem plane_upper (m q n : ℕ) (hm : 2 ≤ m) (hq : 2*m^2 ≤ q+1)
    (hn : n+(m-1)*q = q^2+(m-1).choose 2+1) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) (q^2+q+2) := by
  refine band_upper m (q+1) q (q^2+q+2) n hm hq (by omega) (by omega) (by ring) ?_
  obtain ⟨s,rfl⟩ : ∃ s,m=s+1 := ⟨m-1, by omega⟩
  rw [Nat.add_sub_cancel] at hn
  have a : (s+1).choose 2 = s+s.choose 2 := by
    rw [Nat.choose_succ_succ' s 1,Nat.choose_one_right]
  have b : (s+1)*(q+1) = s*q+s+q+1 := by ring
  rw [a,b]
  omega

theorem plane_exact (m q n : ℕ) (hm : 2 ≤ m) (hp : IsPrimePow q) (hq : 2*m^2 ≤ q+1)
    (hn : n+(m-1)*q = q^2+(m-1).choose 2+1) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) = q^2+q+2 := by
  refine graphRamsey_eq_succ (plane_upper m q n hm hq hn) (not_forces_C4_Kmn q m n hp ?_)
  obtain ⟨s,rfl⟩ : ∃ s,m=s+1 := ⟨m-1, by omega⟩
  rw [Nat.add_sub_cancel] at hn
  have a : (s+1).choose 2 = s+s.choose 2 := by
    rw [Nat.choose_succ_succ' s 1,Nat.choose_one_right]
  have b : (s+1)*(q+1) = s*q+s+q+1 := by ring
  rw [a,b]
  omega

theorem plane_formula (m q : ℕ) (hm : 2 ≤ m) (hp : IsPrimePow q) (hq : 2*m^2 ≤ q+1) :
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin m) (Fin (q^2-(m-1)*q+(m-1).choose 2+1))) = q^2+q+2 := by
  apply plane_exact m q _ hm hp hq
  have : (m-1)*q ≤ q^2 := by
    rw [sq]
    have hmq : m ≤ q := by nlinarith
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem five211 :
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 5) (Fin 43684)) = 44734 :=
  plane_exact 5 211 43684 (by decide) (Nat.Prime.isPrimePow (by norm_num)) (by decide) (by decide)

theorem five256 :
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 5) (Fin 64519)) = 65794 :=
  plane_exact 5 256 64519 (by decide) (Nat.prime_two.isPrimePow.pow (k:=8) (by decide))
    (by decide) (by decide)

theorem five49 :
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 5) (Fin 2212)) = 2452 :=
  plane_exact 5 49 2212 (by decide)
    ((Nat.Prime.isPrimePow (by norm_num : Nat.Prime 7)).pow (k:=2) (by decide))
    (by decide) (by decide)

theorem five59 :
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 5) (Fin 3252)) = 3542 :=
  plane_exact 5 59 3252 (by decide) (Nat.Prime.isPrimePow (by norm_num))
    (by decide) (by decide)

#print axioms five49
#print axioms five59
#print axioms plane_formula
#print axioms five211
#print axioms five256
end Band
