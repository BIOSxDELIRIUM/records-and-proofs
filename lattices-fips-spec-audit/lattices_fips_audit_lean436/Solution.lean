import LatticesAudit

open LatticesAudit

theorem mldsa_power2round_exact_range :
    ∀ t : Int,
      let r := power2Round13 t
      8192 * r.1 + r.2 = t ∧ -4096 < r.2 ∧ r.2 ≤ 4096 ∧ r.2.natAbs ≤ 4096 :=
  LatticesAudit.mldsa_power2round_exact_range

theorem mldsa_frozen_d13_noise_collapse :
    ((power2Round13 4096).2 = 4096 ∧
     4096 * 2048 > 8380417 ∧
     4096 * (1023 * 2 ^ 23 : Nat) > (4190000 : Nat) * 8380417 ∧
     (2 ^ 33 : Nat) * 4096 > 32736 * (2 ^ 30 : Nat)) ∧
    (∀ n q : Nat, 2 ^ 30 ≤ n → 32736 * n ≤ q → ∀ t : Int,
      (1023 * 2 ^ 23 : Nat) * (power2Round13 t).2.natAbs ≤ q ∧
      (2 ^ 32 : Nat) * (power2Round13 t).2.natAbs ≤ q) ∧
    (t0SqSum = 45812985856 ∧
     100499 * 11184815 < 100000 * 2 * 5620369 ∧
     100000 * 2 * 5620369 < 100501 * 11184815 ∧
     100499 * 33554473 < 100000 * 4 * 8430561 ∧
     100000 * 4 * 8430561 < 100501 * 33554473) ∧
    (9 * 11184815 * (8 * 256) > 2 * 110 ^ 2 * 8380417 ∧
     (9 * 8 * 256) ^ 8 * (2 ^ 4 * 11184815 ^ 4) * 10 ^ 16 > 2 ^ 4 * 27 ^ 16 * 8380417 ^ 8) ∧
    ((9 * 33554473 * (11 * 256)) ^ 11 > 6 ^ 11 * 63 ^ 22 * 8380417 ^ 12 ∧
     (9 * 11 * 256) ^ 11 * (20 ^ 5 * 33554473 ^ 6) * 10 ^ 22 > 3 ^ 5 * 6 ^ 6 * 28 ^ 22 * 8380417 ^ 12) ∧
    ((9 * 11184815 * (15 * 256)) ^ 15 > 2 ^ 15 * 89 ^ 30 * 8380417 ^ 16 ∧
     (9 * 15 * 256) ^ 15 * (2 ^ 7 * 11184815 ^ 8) * 10 ^ 30 > 2 ^ 8 * 27 ^ 30 * 8380417 ^ 16) :=
  LatticesAudit.mldsa_frozen_d13_noise_collapse

theorem mlkem_ubits_forced_growth :
    (∀ a q uBits : Nat, 13 * (2 ^ a) ≤ q →
      (2 ^ 10 * q ≤ 3329 * 2 ^ uBits → a + 2 ≤ uBits) ∧
      (2 ^ 11 * q ≤ 3329 * 2 ^ uBits → a + 3 ≤ uBits)) ∧
    (∀ n q uBits : Nat, 2 ^ 30 ≤ n → 13 * n ≤ q →
      (2 ^ 10 * q ≤ 3329 * 2 ^ uBits → 32 ≤ uBits) ∧
      (2 ^ 11 * q ≤ 3329 * 2 ^ uBits → 33 ≤ uBits)) ∧
    (∀ n uBits : Nat, 1 ≤ n →
      (2 ^ 10 * 2 ^ n ≤ 3329 * 2 ^ uBits → n - 1 ≤ uBits) ∧
      (2 ^ 11 * 2 ^ n ≤ 3329 * 2 ^ uBits → n ≤ uBits)) :=
  LatticesAudit.mlkem_ubits_forced_growth

theorem mlkem_fips203_exact_rounding_moments :
    (fips203ErrMax 10 = 2 ∧
     (∀ x : Nat, x < 3329 → (fipsRoundErr 3329 10 (x : Int)).natAbs ≤ 2) ∧
     fips203ErrSqSum 10 = 3076) ∧
    (fips203ErrMax 11 = 1 ∧
     (∀ x : Nat, x < 3329 → (fipsRoundErr 3329 11 (x : Int)).natAbs ≤ 1) ∧
     fips203ErrSqSum 11 = 1281) ∧
    (fipsDecompressBit 3329 false = 0 ∧ fipsDecompressBit 3329 true = 1665) :=
  LatticesAudit.mlkem_fips203_exact_rounding_moments

theorem schur_weyl_exponent_tightening :
    (∀ δ g : Nat, g ≤ δ → 4 * (g * (δ - g)) ≤ δ * δ) ∧
    (∀ t g : Nat, g ≤ 2 * t + 1 → 4 * (g * (2 * t + 1 - g)) + 1 ≤ (2 * t + 1) * (2 * t + 1)) ∧
    (∀ m δ g : Nat, g ≤ δ → ((m + 1) ^ (g * (δ - g))) ^ 4 ≤ (m + 1) ^ (δ * δ)) ∧
    (∀ δ : Nat, 2 ≤ δ → 2 * weylExp δ = δ * (δ - 1) ∧ 2 * weylExp δ < δ * δ) ∧
    (∀ s a : Nat, 2 ≤ s → 1 ≤ a →
      4 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < (s ^ 2 * a + s ^ 4) ^ 2) ∧
    (∀ s a : Nat, 2 ≤ s → 1 ≤ a → a ≤ s ^ 2 →
      64 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < 9 * (s ^ 2 * a + s ^ 4) ^ 2) ∧
    (∀ s a : Nat, 2 ≤ s → 1 ≤ a → 2 * a ≤ s ^ 2 →
      9 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < (s ^ 2 * a + s ^ 4) ^ 2) ∧
    (∀ s a : Nat, 1 ≤ s → 1 ≤ a →
      s ^ 2 * a + s ^ 4 ≤ 2 * s ^ 4 * a ∧ (s ^ 2 * a + s ^ 4) ^ 2 ≤ 4 * s ^ 8 * a ^ 2) :=
  LatticesAudit.schur_weyl_exponent_tightening

theorem negacyclic_ring_exact_laws :
    (∀ (n : Nat) (f g : Fin n → Int) (t : Fin n), negacyclic f g t = negacyclic g f t) ∧
    (∀ (n : Nat) (f1 f2 g : Fin n → Int) (t : Fin n),
      negacyclic (fun i => f1 i + f2 i) g t = negacyclic f1 g t + negacyclic f2 g t) ∧
    (∀ (n : Nat) (c : Int) (f g : Fin n → Int) (t : Fin n),
      negacyclic (fun i => c * f i) g t = c * negacyclic f g t) ∧
    (∀ (n : Nat) (hn : 0 < n) (f : Fin n → Int) (t : Fin n),
      negacyclic (monomial n ⟨0, hn⟩) f t = f t) ∧
    (∀ (n : Nat) (i j t : Fin n),
      negacyclic (monomial n i) (monomial n j) t =
        if i.val + j.val < n then
          (if t.val = i.val + j.val then 1 else 0)
        else
          (if t.val = i.val + j.val - n then -1 else 0)) ∧
    (negacyclic (monomial 4 ⟨3, by decide⟩) (monomial 4 ⟨2, by decide⟩) ⟨1, by decide⟩ = -1 ∧
     let a := vec4 1234567 2345678 3456789 4567890
     let s := vec4 1 (-2) 0 2
     let e := vec4 (-1) 2 (-2) 1
     ∀ t : Fin 4,
       let v := Int.emod (negacyclic a s t + e t) 8380417
       let pr := power2Round13 v
       8192 * pr.1 + pr.2 = v ∧ -4096 < pr.2 ∧ pr.2 ≤ 4096) :=
  LatticesAudit.negacyclic_ring_exact_laws
