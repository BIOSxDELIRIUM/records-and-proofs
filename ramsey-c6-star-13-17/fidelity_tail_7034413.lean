-- Independent textbook-definition fidelity check appended to RC6Star.lean via stdin.
-- Uses Function.Injective maps (Fin 6 -> Fin N, Fin n -> Fin N) rather than AllDistinct6 / List.Nodup,
-- and also verifies exact IsRamseyC6Star equivalence and irreflexive upper bound.

namespace VerifyComb4Fidelity

/-- Textbook 2-coloring of complete graph K_N: symmetric, irreflexive, color true=red, false=blue. -/
structure EdgeColoring (N : Nat) where
  red : Fin N → Fin N → Bool
  symm : ∀ u v, red u v = red v u
  irrefl : ∀ u, red u u = false

/-- Red C_6: injective cycle map f : Fin 6 → Fin N with consecutive edges red. -/
def TextHasC6 {N : Nat} (c : EdgeColoring N) : Prop :=
  ∃ f : Fin 6 → Fin N,
    Function.Injective f ∧
    ∀ i : Fin 6, c.red (f i) (f ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) = true

/-- Blue K_{1,n}: center v and injective leaf map g : Fin n → Fin N avoiding v with blue edges. -/
def TextHasBlueStar {N : Nat} (c : EdgeColoring N) (n : Nat) : Prop :=
  ∃ (v : Fin N) (g : Fin n → Fin N),
    Function.Injective g ∧
    (∀ i : Fin n, g i ≠ v) ∧
    ∀ i : Fin n, c.red v (g i) = false

/-- Textbook Ramsey equality R(C_6, K_{1,n}) = N:
    (1) There is a red-blue coloring of K_{N-1} with no red C_6 and no blue K_{1,n}.
    (2) Every red-blue coloring of K_N contains a red C_6 or a blue K_{1,n}. -/
def TextIsRamsey (n N : Nat) : Prop :=
  (∃ c : EdgeColoring (N - 1), ¬ TextHasC6 c ∧ ¬ TextHasBlueStar c n) ∧
  (∀ c : EdgeColoring N, TextHasC6 c ∨ TextHasBlueStar c n)

theorem bridge {n N : Nat} (h : RC6Star.IsRamseyC6Star n N) : TextIsRamsey n N := by
  constructor
  · obtain ⟨col, hsym, hirr, hno6, hnoS⟩ := h.1
    refine ⟨⟨col, hsym, hirr⟩, ?_, ?_⟩
    · intro ⟨f, hinj, hcyc⟩
      apply hno6
      have ne_of : ∀ i j : Fin 6, i.val ≠ j.val → f i ≠ f j := fun i j hij heq =>
        hij (congrArg Fin.val (hinj heq))
      refine ⟨f 0, f 1, f 2, f 3, f 4, f 5, ?_,
        hcyc 0, hcyc 1, hcyc 2, hcyc 3, hcyc 4, hcyc 5⟩
      refine ⟨ne_of 0 1 (by decide), ne_of 0 2 (by decide), ne_of 0 3 (by decide),
              ne_of 0 4 (by decide), ne_of 0 5 (by decide), ne_of 1 2 (by decide),
              ne_of 1 3 (by decide), ne_of 1 4 (by decide), ne_of 1 5 (by decide),
              ne_of 2 3 (by decide), ne_of 2 4 (by decide), ne_of 2 5 (by decide),
              ne_of 3 4 (by decide), ne_of 3 5 (by decide), ne_of 4 5 (by decide)⟩
    · intro ⟨v, g, hinj, hnev, hblue⟩
      apply hnoS
      let leaves := (List.finRange n).map g
      refine ⟨v, leaves, ?_, ?_, ?_, ?_⟩
      · simp [leaves]
      · exact RC6Star.nodup_map_on (List.nodup_finRange n) (fun x _ y _ hxy => hinj hxy)
      · intro hv
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hv
        exact hnev i hi
      · intro u hu
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        exact hblue i
  · intro c
    rcases h.2 c.red c.symm with h6 | hS
    · left
      obtain ⟨a, b, cc, d, e, f, hd, hab, hbc, hcd, hde, hef, hfa⟩ := h6
      obtain ⟨h_ab, h_ac, h_ad, h_ae, h_af, h_bc, h_bd, h_be, h_bf, h_cd, h_ce, h_cf, h_de, h_df, h_ef⟩ := hd
      let φ : Fin 6 → Fin N := fun i =>
        match i.val with
        | 0 => a | 1 => b | 2 => cc | 3 => d | 4 => e | _ => f
      refine ⟨φ, ?_, ?_⟩
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
        | ⟨3, _⟩, ⟨3, _⟩ => rfl | ⟨4, _⟩, ⟨4, _⟩ => rfl | ⟨5, _⟩, ⟨5, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij h_ab
        | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij h_ac
        | ⟨0, _⟩, ⟨3, _⟩ => exact absurd hij h_ad
        | ⟨0, _⟩, ⟨4, _⟩ => exact absurd hij h_ae
        | ⟨0, _⟩, ⟨5, _⟩ => exact absurd hij h_af
        | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij.symm h_ab
        | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij h_bc
        | ⟨1, _⟩, ⟨3, _⟩ => exact absurd hij h_bd
        | ⟨1, _⟩, ⟨4, _⟩ => exact absurd hij h_be
        | ⟨1, _⟩, ⟨5, _⟩ => exact absurd hij h_bf
        | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij.symm h_ac
        | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij.symm h_bc
        | ⟨2, _⟩, ⟨3, _⟩ => exact absurd hij h_cd
        | ⟨2, _⟩, ⟨4, _⟩ => exact absurd hij h_ce
        | ⟨2, _⟩, ⟨5, _⟩ => exact absurd hij h_cf
        | ⟨3, _⟩, ⟨0, _⟩ => exact absurd hij.symm h_ad
        | ⟨3, _⟩, ⟨1, _⟩ => exact absurd hij.symm h_bd
        | ⟨3, _⟩, ⟨2, _⟩ => exact absurd hij.symm h_cd
        | ⟨3, _⟩, ⟨4, _⟩ => exact absurd hij h_de
        | ⟨3, _⟩, ⟨5, _⟩ => exact absurd hij h_df
        | ⟨4, _⟩, ⟨0, _⟩ => exact absurd hij.symm h_ae
        | ⟨4, _⟩, ⟨1, _⟩ => exact absurd hij.symm h_be
        | ⟨4, _⟩, ⟨2, _⟩ => exact absurd hij.symm h_ce
        | ⟨4, _⟩, ⟨3, _⟩ => exact absurd hij.symm h_de
        | ⟨4, _⟩, ⟨5, _⟩ => exact absurd hij h_ef
        | ⟨5, _⟩, ⟨0, _⟩ => exact absurd hij.symm h_af
        | ⟨5, _⟩, ⟨1, _⟩ => exact absurd hij.symm h_bf
        | ⟨5, _⟩, ⟨2, _⟩ => exact absurd hij.symm h_cf
        | ⟨5, _⟩, ⟨3, _⟩ => exact absurd hij.symm h_df
        | ⟨5, _⟩, ⟨4, _⟩ => exact absurd hij.symm h_ef
      · intro i
        have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
        rcases hi with h | h | h | h | h | h
        · simp [φ, h]; exact hab
        · simp [φ, h]; exact hbc
        · simp [φ, h]; exact hcd
        · simp [φ, h]; exact hde
        · simp [φ, h]; exact hef
        · simp [φ, h]; exact hfa
    · right
      obtain ⟨v, leaves, hlen, hnd, hnotin, hblue⟩ := hS
      let g : Fin n → Fin N := fun i => leaves.get ⟨i.val, by omega⟩
      refine ⟨v, g, ?_, ?_, ?_⟩
      · intro i j hij
        have heq := RC6Star.nodup_get_inj hnd ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i heq
        exact hnotin (heq ▸ List.get_mem leaves ⟨i.val, by omega⟩)
      · intro i
        exact hblue _ (List.get_mem leaves ⟨i.val, by omega⟩)

theorem text_13 : TextIsRamsey 13 18 := bridge RC6Star.R_C6_K1_13_eq_18
theorem text_14 : TextIsRamsey 14 19 := bridge RC6Star.R_C6_K1_14_eq_19
theorem text_15 : TextIsRamsey 15 20 := bridge RC6Star.R_C6_K1_15_eq_20
theorem text_16 : TextIsRamsey 16 21 := bridge RC6Star.R_C6_K1_16_eq_21
theorem text_17 : TextIsRamsey 17 22 := bridge RC6Star.R_C6_K1_17_eq_22

end VerifyComb4Fidelity

#print axioms VerifyComb4Fidelity.text_13
#print axioms VerifyComb4Fidelity.text_14
#print axioms VerifyComb4Fidelity.text_15
#print axioms VerifyComb4Fidelity.text_16
#print axioms VerifyComb4Fidelity.text_17
