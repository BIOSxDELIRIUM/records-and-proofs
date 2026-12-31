import RamseyNewFamily

/-! Deleting the point at the centre of the strip gives the neighbouring exact family. -/
open Finset SimpleGraph
namespace PolarStrip

namespace Strip
variable {F : Type*} [Field F] {t : ℕ} (S : Strip F t 0)

/-- Retain the t points at infinity. They each have a whole fibre of neighbours. -/
abbrev Slice (F : Type*) (t : ℕ) := Fin t × Option F

def raw (x : Slice F t) : Point F := some (S.column x.1,x.2)
def pick : Slice F t → Option (Fin t) → Slice F t
  | (i,none), none => (i,some S.outside)
  | (i,none), some j => (i,some (S.column j))
  | (i,some _), none => (i,none)
  | (i,some b), some j => (j,some (S.column i*S.column j-b))

omit [Field F] in
lemma raw_inj : Function.Injective S.raw := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  simp [raw] at h ⊢
  exact ⟨S.col_inj h.1,h.2⟩

lemma pick_inj (x : Slice F t) : Function.Injective (S.pick x) := by
  rcases x with ⟨i,_|b⟩ <;> rintro (_|u) (_|v) h <;> simp [pick] at h ⊢
  all_goals first | exact h.1 | exact S.col_inj h |
    exact (S.col_ne _ h).elim | exact (S.col_ne _ h.symm).elim

lemma pick_inc (x : Slice F t) (j : Option (Fin t)) :
    inc (S.raw x) (S.raw (S.pick x j)) := by
  rcases x with ⟨i,_|b⟩ <;> rcases j with _|j <;> simp [pick,raw,inc,add_sub_cancel]

include S in
theorem punctured [Fintype F] {N n : ℕ} (order : N = t*(Fintype.card F + 1))
    (hn : N < n+3*t) : ¬ Arrows N n := by
  classical
  let L := fun x => univ.map (⟨S.pick x,S.pick_inj x⟩ : Option (Fin t) ↪ Slice F t)
  have hL : ∀ x, (L x).card = t+1 := by
    intro x
    simp [L]
  have he : ∀ {x z}, z ∈ L x → inc (S.raw x) (S.raw z) := by
    intro x z hz
    obtain ⟨j,_,rfl⟩ := mem_map.mp hz
    exact S.pick_inc x j
  apply count S.raw S.raw_inj L hL _ (fun h => Or.inl (he h)) _ hn
  · intro x y h
    rw [card_le_one]
    intro u hu v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hu
    obtain ⟨h₃,h₄⟩ := mem_inter.mp hv
    exact S.raw_inj (meet (S.raw_inj.ne h) _ _ (he h₁) (he h₂) (he h₃) (he h₄))
  · simp [Slice,order]

end Strip

theorem lower_first (q : ℕ) (hq : 4 ≤ q) (hp : IsPrimePow q) :
    ¬ Arrows (q^2-1) (q^2-3*q+3) := by
  classical
  obtain ⟨p,j,hp,hj,e⟩ := (isPrimePow_nat_iff q).mp hp
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p j
  let _ : Fintype K := Fintype.ofFinite _
  have es : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p j hj.ne').trans e
  obtain ⟨S⟩ := strip_data K (q-1) 0 (by omega) (by omega)
  apply S.punctured
  · rw [es]
    have e₁ : (q-1)*(q+1)+1=q^2 := by nlinarith [show q-1+1=q by omega]
    omega
  · have : 3*q ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
    omega

end PolarStrip

/-- The first threshold for prime powers. -/
theorem graphRamsey_first_prime_power (k : ℕ) (hk : 4 ≤ k) (hq : IsPrimePow k) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin (k^2-3*k+3))) =
      if k = 7 then 51 else k^2 := by
  by_cases he : k=7
  · subst k
    rw [ite_eq_left (show (7:ℕ)=7 from rfl)]
    exact graphRamsey_C4_K3_31
  have ne : k ≠ 57 := by rintro rfl; exact fifty_seven_not_prime_power hq
  rw [ite_eq_right he,← ramseyC4K3_eq_graphRamsey]
  have lo := PolarStrip.lower_first k hk hq
  have hq2 : 3*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
  have hi : Arrows (k^2) (k^2-3*k+3) := by
    obtain ⟨p,rfl⟩ : ∃ p, k=p+1 := ⟨k-1,by omega⟩
    have q2 : (p+1)^2 = p^2+2*p+1 := by ring
    have q1 : p ≤ p^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
    rw [show (p+1)^2-3*(p+1)+3=p^2-p+1 by omega]
    exact arrows_sq p (by omega) (by omega) (by omega)
  have h := ramseyC4K3_eq (N:=k^2-1) (by rw [Nat.sub_add_cancel (by omega : 1≤k^2)]; exact hi) lo
  rwa [Nat.sub_add_cancel (by omega : 1≤k^2)] at h

/-- Two consecutive exact values, with one exceptional plateau. -/
theorem prime_power_neighbours (q : ℕ) (hq : 5 ≤ q) (hp : IsPrimePow q) :
    (ramseyC4K3 (q^2-3*q+3), ramseyC4K3 (q^2-3*q+4)) =
      if q = 7 then (51,51) else (q^2,q^2+1) := by
  rw [ramseyC4K3_eq_graphRamsey,ramseyC4K3_eq_graphRamsey,
      graphRamsey_first_prime_power q (by omega) hp,graphRamsey_second_prime_power q hq hp]
  split <;> rfl

#print axioms graphRamsey_first_prime_power
#print axioms prime_power_neighbours
