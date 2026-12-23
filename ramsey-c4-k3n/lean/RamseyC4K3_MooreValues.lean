import RamseyC4K3_MooreUnconditional

/-!
# `R(C₄, K_{3,7}) = 16` and `R(C₄, K_{3,13}) = 25`

The upper bounds are the cases `q = 3` and `q = 4` of `arrows_sq` (no computation is used there).
The lower bounds are explicit graphs on 15 and 24 vertices, checked by the kernel.
-/

/-- adjacency of the graph whose rows are given as bit masks -/
def rowAdj (rows : List ℕ) (i j : ℕ) : Bool := (rows.getD i 0).testBit j

/-- the vertices outside `{a, b, c}` that are adjacent to none of `a`, `b`, `c` -/
def rowFree (rows : List ℕ) (N : ℕ) (a b c : Fin N) (x : Fin N) : Bool :=
  x != a && x != b && x != c && !rowAdj rows a x && !rowAdj rows b x && !rowAdj rows c x

/-- a lower bound from an explicit graph -/
theorem not_arrows_of_rows {N n : ℕ} (rows : List ℕ)
    (h1 : ∀ x y : Fin N, rowAdj rows x y = true → rowAdj rows y x = true)
    (h2 : ∀ x : Fin N, ¬ rowAdj rows x x = true)
    (h3 : ∀ a b : Fin N, rowAdj rows a b = true → ∀ c : Fin N, rowAdj rows b c = true → a ≠ c →
      ∀ d : Fin N, rowAdj rows c d = true → b ≠ d → ¬ rowAdj rows d a = true)
    (h4 : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c →
      (List.finRange N).countP (rowFree rows N a b c) < n) : ¬ Arrows N n := by
  intro hA
  rcases hA (fun x y => rowAdj rows x y = true) h1 h2 with
    ⟨a, b, c, d, -, hac, -, -, hbd, -, hab, hbc, hcd, hda⟩ | ⟨a, b, c, hab, hac, hbc, S, hS, hS'⟩
  · exact h3 a b hab c hbc hac d hcd hbd hda
  · have h5 : S ⊆ Finset.univ.filter (fun x => rowFree rows N a b c x = true) := by
      intro x hx
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hS' x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp [rowFree, g1, g2, g3, g4, g5, g6]
    have h6 := Finset.card_le_card h5
    have h7 : (Finset.univ.filter (fun x => rowFree rows N a b c x = true)).card =
        (List.finRange N).countP (rowFree rows N a b c) := by
      rw [List.countP_eq_length_filter]
      rfl
    have h8 := h4 a b c hab hac hbc
    omega

/-- a graph on 15 vertices without `C₄` and without `K_{3,7}` in the complement -/
def rows15 : List ℕ := [1068, 2580, 4355, 1601, 3202, 24577, 10504, 21520, 16452, 16394, 153, 8274,
  8324, 6240, 928]

/-- a graph on 24 vertices without `C₄` and without `K_{3,13}` in the complement -/
def rows24 : List ℕ := [30, 481, 7681, 122881, 917505, 1057346, 148514, 297218, 2687106, 561188,
  198724, 4203652, 2376196, 2099240, 4460616, 8389256, 1574152, 10486864, 1069200, 4260624, 8716320,
  8532224, 8931328, 7503872]

theorem not_arrows_15_7 : ¬ Arrows 15 7 :=
  not_arrows_of_rows rows15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem not_arrows_24_13 : ¬ Arrows 24 13 :=
  not_arrows_of_rows rows24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **`R(C₄, K_{3,7}) = 16`.** -/
theorem ramsey_7 : ramseyC4K3 7 = 16 :=
  ramseyC4K3_eq (N := 15) (arrows_sq 3 (by omega) (by omega) (by omega)) not_arrows_15_7

/-- **`R(C₄, K_{3,13}) = 25`.** -/
theorem ramsey_13 : ramseyC4K3 13 = 25 :=
  ramseyC4K3_eq (N := 24) (arrows_sq 4 (by omega) (by omega) (by omega)) not_arrows_24_13
