import RamseyC4K3_MooreUnconditional
import Mathlib.Tactic.FinCases

set_option Elab.async false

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

private theorem certificate15_at_0 :
    ∀ b c : Fin 15, (0 : Fin 15) ≠ b → (0 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 0 b c) < 7 := by decide +kernel

private theorem certificate15_at_1 :
    ∀ b c : Fin 15, (1 : Fin 15) ≠ b → (1 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 1 b c) < 7 := by decide +kernel

private theorem certificate15_at_2 :
    ∀ b c : Fin 15, (2 : Fin 15) ≠ b → (2 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 2 b c) < 7 := by decide +kernel

private theorem certificate15_at_3 :
    ∀ b c : Fin 15, (3 : Fin 15) ≠ b → (3 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 3 b c) < 7 := by decide +kernel

private theorem certificate15_at_4 :
    ∀ b c : Fin 15, (4 : Fin 15) ≠ b → (4 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 4 b c) < 7 := by decide +kernel

private theorem certificate15_at_5 :
    ∀ b c : Fin 15, (5 : Fin 15) ≠ b → (5 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 5 b c) < 7 := by decide +kernel

private theorem certificate15_at_6 :
    ∀ b c : Fin 15, (6 : Fin 15) ≠ b → (6 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 6 b c) < 7 := by decide +kernel

private theorem certificate15_at_7 :
    ∀ b c : Fin 15, (7 : Fin 15) ≠ b → (7 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 7 b c) < 7 := by decide +kernel

private theorem certificate15_at_8 :
    ∀ b c : Fin 15, (8 : Fin 15) ≠ b → (8 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 8 b c) < 7 := by decide +kernel

private theorem certificate15_at_9 :
    ∀ b c : Fin 15, (9 : Fin 15) ≠ b → (9 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 9 b c) < 7 := by decide +kernel

private theorem certificate15_at_10 :
    ∀ b c : Fin 15, (10 : Fin 15) ≠ b → (10 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 10 b c) < 7 := by decide +kernel

private theorem certificate15_at_11 :
    ∀ b c : Fin 15, (11 : Fin 15) ≠ b → (11 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 11 b c) < 7 := by decide +kernel

private theorem certificate15_at_12 :
    ∀ b c : Fin 15, (12 : Fin 15) ≠ b → (12 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 12 b c) < 7 := by decide +kernel

private theorem certificate15_at_13 :
    ∀ b c : Fin 15, (13 : Fin 15) ≠ b → (13 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 13 b c) < 7 := by decide +kernel

private theorem certificate15_at_14 :
    ∀ b c : Fin 15, (14 : Fin 15) ≠ b → (14 : Fin 15) ≠ c → b ≠ c →
    (List.finRange 15).countP (rowFree rows15 15 14 b c) < 7 := by decide +kernel

theorem not_arrows_15_7 : ¬ Arrows 15 7 := by
  apply not_arrows_of_rows rows15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro a
  fin_cases a
  · exact certificate15_at_0
  · exact certificate15_at_1
  · exact certificate15_at_2
  · exact certificate15_at_3
  · exact certificate15_at_4
  · exact certificate15_at_5
  · exact certificate15_at_6
  · exact certificate15_at_7
  · exact certificate15_at_8
  · exact certificate15_at_9
  · exact certificate15_at_10
  · exact certificate15_at_11
  · exact certificate15_at_12
  · exact certificate15_at_13
  · exact certificate15_at_14

private theorem certificate24_at_0 :
    ∀ b c : Fin 24, (0 : Fin 24) ≠ b → (0 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 0 b c) < 13 := by decide +kernel

private theorem certificate24_at_1 :
    ∀ b c : Fin 24, (1 : Fin 24) ≠ b → (1 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 1 b c) < 13 := by decide +kernel

private theorem certificate24_at_2 :
    ∀ b c : Fin 24, (2 : Fin 24) ≠ b → (2 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 2 b c) < 13 := by decide +kernel

private theorem certificate24_at_3 :
    ∀ b c : Fin 24, (3 : Fin 24) ≠ b → (3 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 3 b c) < 13 := by decide +kernel

private theorem certificate24_at_4 :
    ∀ b c : Fin 24, (4 : Fin 24) ≠ b → (4 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 4 b c) < 13 := by decide +kernel

private theorem certificate24_at_5 :
    ∀ b c : Fin 24, (5 : Fin 24) ≠ b → (5 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 5 b c) < 13 := by decide +kernel

private theorem certificate24_at_6 :
    ∀ b c : Fin 24, (6 : Fin 24) ≠ b → (6 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 6 b c) < 13 := by decide +kernel

private theorem certificate24_at_7 :
    ∀ b c : Fin 24, (7 : Fin 24) ≠ b → (7 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 7 b c) < 13 := by decide +kernel

private theorem certificate24_at_8 :
    ∀ b c : Fin 24, (8 : Fin 24) ≠ b → (8 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 8 b c) < 13 := by decide +kernel

private theorem certificate24_at_9 :
    ∀ b c : Fin 24, (9 : Fin 24) ≠ b → (9 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 9 b c) < 13 := by decide +kernel

private theorem certificate24_at_10 :
    ∀ b c : Fin 24, (10 : Fin 24) ≠ b → (10 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 10 b c) < 13 := by decide +kernel

private theorem certificate24_at_11 :
    ∀ b c : Fin 24, (11 : Fin 24) ≠ b → (11 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 11 b c) < 13 := by decide +kernel

private theorem certificate24_at_12 :
    ∀ b c : Fin 24, (12 : Fin 24) ≠ b → (12 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 12 b c) < 13 := by decide +kernel

private theorem certificate24_at_13 :
    ∀ b c : Fin 24, (13 : Fin 24) ≠ b → (13 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 13 b c) < 13 := by decide +kernel

private theorem certificate24_at_14 :
    ∀ b c : Fin 24, (14 : Fin 24) ≠ b → (14 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 14 b c) < 13 := by decide +kernel

private theorem certificate24_at_15 :
    ∀ b c : Fin 24, (15 : Fin 24) ≠ b → (15 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 15 b c) < 13 := by decide +kernel

private theorem certificate24_at_16 :
    ∀ b c : Fin 24, (16 : Fin 24) ≠ b → (16 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 16 b c) < 13 := by decide +kernel

private theorem certificate24_at_17 :
    ∀ b c : Fin 24, (17 : Fin 24) ≠ b → (17 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 17 b c) < 13 := by decide +kernel

private theorem certificate24_at_18 :
    ∀ b c : Fin 24, (18 : Fin 24) ≠ b → (18 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 18 b c) < 13 := by decide +kernel

private theorem certificate24_at_19 :
    ∀ b c : Fin 24, (19 : Fin 24) ≠ b → (19 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 19 b c) < 13 := by decide +kernel

private theorem certificate24_at_20 :
    ∀ b c : Fin 24, (20 : Fin 24) ≠ b → (20 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 20 b c) < 13 := by decide +kernel

private theorem certificate24_at_21 :
    ∀ b c : Fin 24, (21 : Fin 24) ≠ b → (21 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 21 b c) < 13 := by decide +kernel

private theorem certificate24_at_22 :
    ∀ b c : Fin 24, (22 : Fin 24) ≠ b → (22 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 22 b c) < 13 := by decide +kernel

private theorem certificate24_at_23 :
    ∀ b c : Fin 24, (23 : Fin 24) ≠ b → (23 : Fin 24) ≠ c → b ≠ c →
    (List.finRange 24).countP (rowFree rows24 24 23 b c) < 13 := by decide +kernel

theorem not_arrows_24_13 : ¬ Arrows 24 13 := by
  apply not_arrows_of_rows rows24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro a
  fin_cases a
  · exact certificate24_at_0
  · exact certificate24_at_1
  · exact certificate24_at_2
  · exact certificate24_at_3
  · exact certificate24_at_4
  · exact certificate24_at_5
  · exact certificate24_at_6
  · exact certificate24_at_7
  · exact certificate24_at_8
  · exact certificate24_at_9
  · exact certificate24_at_10
  · exact certificate24_at_11
  · exact certificate24_at_12
  · exact certificate24_at_13
  · exact certificate24_at_14
  · exact certificate24_at_15
  · exact certificate24_at_16
  · exact certificate24_at_17
  · exact certificate24_at_18
  · exact certificate24_at_19
  · exact certificate24_at_20
  · exact certificate24_at_21
  · exact certificate24_at_22
  · exact certificate24_at_23

/-- **`R(C₄, K_{3,7}) = 16`.** -/
theorem ramsey_7 : ramseyC4K3 7 = 16 :=
  ramseyC4K3_eq (N := 15) (arrows_sq 3 (by omega) (by omega) (by omega)) not_arrows_15_7

/-- **`R(C₄, K_{3,13}) = 25`.** -/
theorem ramsey_13 : ramseyC4K3 13 = 25 :=
  ramseyC4K3_eq (N := 24) (arrows_sq 4 (by omega) (by omega) (by omega)) not_arrows_24_13
