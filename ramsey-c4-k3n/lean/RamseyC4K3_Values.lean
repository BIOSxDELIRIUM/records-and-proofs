import RamseyC4K3_Sharp
import RamseyC4K3_MooreUnconditional

/-!
# Exact values from Theorem A

Explicit regular graphs of girth 5 give the values at which the bound `n + 3p + 2` is attained:
`R(C₄, K_{3,3}) = 11` (Petersen), `R(C₄, K_{3,9}) = 20` (Robertson), `R(C₄, K_{3,24}) = 41`
(Hoffman–Singleton minus Petersen), `R(C₄, K_{3,31}) = 51` (Hoffman–Singleton).  By parity the bound is
not attained for `n = 32`, and `R(C₄, K_{3,32}) = 51`.  The values for `n = 3` and `n = 9` are known.
-/

/-- a regular graph of girth 5 given by a Boolean function; all conditions can be decided -/
theorem RegularGirth5.of_bool {d N : ℕ} (f : Fin N → Fin N → Bool)
    (h1 : ∀ x y, f x y = true → f y x = true) (h2 : ∀ x, ¬ f x x = true)
    (h3 : ∀ x, (Finset.univ.filter (fun y => f x y = true)).card = d)
    (h4 : ∀ a b, f a b = true → ∀ c, f b c = true → ¬ f c a = true)
    (h5 : ∀ a b, f a b = true → ∀ c, f b c = true → a ≠ c → ∀ e, f c e = true → b ≠ e →
      ¬ f e a = true) : RegularGirth5 d N := by
  refine ⟨{ Adj := fun x y => f x y = true, symm := ⟨h1⟩, loopless := ⟨h2⟩ }, fun v => ?_,
    fun a b c hab hbc => h4 a b hab c hbc,
    fun a b c e hac hbe hab hbc hce => h5 a b hab c hbc hac e hce hbe⟩
  rw [← h3 v, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborSet]

/-- neighbourhoods of Robertson's graph on 19 vertices, as bit masks -/
def robertsonMask (a : ℕ) : ℕ :=
  [30, 225, 1793, 14337, 114689, 204802, 267266, 18946, 409604, 69764, 41028, 295048, 131656, 17448,
    8592, 134160, 262704, 37152, 67904].getD a 0

theorem regularGirth5_robertson : RegularGirth5 4 19 :=
  .of_bool (fun x y => (robertsonMask x).testBit y) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the Hoffman–Singleton graph without the Petersen graph on `0, …, 4, 25, …, 29` -/
def hs40 (a b : ℕ) : Bool :=
  hsAdj (if a < 20 then a + 5 else a + 10) (if b < 20 then b + 5 else b + 10)

theorem regularGirth5_hs40 : RegularGirth5 6 40 :=
  .of_bool (fun x y => hs40 x y) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `R(C₄, K_{3,3}) = 11` (known). -/
theorem ramsey_3 : ramseyC4K3 3 = 11 :=
  (ramsey_eq_HM_iff 2 2 (by omega) (by omega) (by omega)).mpr mooreExists_three

/-- `R(C₄, K_{3,9}) = 20` (known: Lortz 2006). -/
theorem ramsey_9 : ramseyC4K3 9 = 20 :=
  ramseyC4K3_eq (N := 19) (arrows_HM 3 5 (by omega) (by omega))
    (not_arrows_of_regular regularGirth5_robertson (by omega))

/-- **`R(C₄, K_{3,24}) = 41`.** -/
theorem ramsey_24 : ramseyC4K3 24 = 41 :=
  (ramsey_eq_HM_iff 5 8 (by omega) (by omega) (by omega)).mpr regularGirth5_hs40

/-- **`R(C₄, K_{3,32}) = 51`.** -/
theorem ramsey_32 : ramseyC4K3 32 = 51 :=
  ramseyC4K3_eq (N := 50) (arrows_of_parity 6 7 (by omega) (by omega) (by omega) (by omega))
    (not_arrows_of_regular (p := 6) mooreExists_seven (by omega))
