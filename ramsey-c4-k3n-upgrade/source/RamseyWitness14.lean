import RamseyC4K3_MooreValues

/-! The 25-vertex lower witness from the published data, checked entirely in the kernel. -/

set_option Elab.async false

def rows25 : List ℕ := [30, 993, 31745, 1015809, 32505857, 1082434, 2164770, 4329730, 8659074, 17317890, 1576996, 8519748, 16843908, 2375940, 4235780, 8405032, 17043528, 4720776, 1122568, 2229768, 4457520, 532560, 1196176, 16812304, 8458768]

private theorem certificate25_at_0 :
    ∀ b c : Fin 25, (0 : Fin 25) ≠ b → (0 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 0 b c) < 14 := by decide +kernel

private theorem certificate25_at_1 :
    ∀ b c : Fin 25, (1 : Fin 25) ≠ b → (1 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 1 b c) < 14 := by decide +kernel

private theorem certificate25_at_2 :
    ∀ b c : Fin 25, (2 : Fin 25) ≠ b → (2 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 2 b c) < 14 := by decide +kernel

private theorem certificate25_at_3 :
    ∀ b c : Fin 25, (3 : Fin 25) ≠ b → (3 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 3 b c) < 14 := by decide +kernel

private theorem certificate25_at_4 :
    ∀ b c : Fin 25, (4 : Fin 25) ≠ b → (4 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 4 b c) < 14 := by decide +kernel

private theorem certificate25_at_5 :
    ∀ b c : Fin 25, (5 : Fin 25) ≠ b → (5 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 5 b c) < 14 := by decide +kernel

private theorem certificate25_at_6 :
    ∀ b c : Fin 25, (6 : Fin 25) ≠ b → (6 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 6 b c) < 14 := by decide +kernel

private theorem certificate25_at_7 :
    ∀ b c : Fin 25, (7 : Fin 25) ≠ b → (7 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 7 b c) < 14 := by decide +kernel

private theorem certificate25_at_8 :
    ∀ b c : Fin 25, (8 : Fin 25) ≠ b → (8 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 8 b c) < 14 := by decide +kernel

private theorem certificate25_at_9 :
    ∀ b c : Fin 25, (9 : Fin 25) ≠ b → (9 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 9 b c) < 14 := by decide +kernel

private theorem certificate25_at_10 :
    ∀ b c : Fin 25, (10 : Fin 25) ≠ b → (10 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 10 b c) < 14 := by decide +kernel

private theorem certificate25_at_11 :
    ∀ b c : Fin 25, (11 : Fin 25) ≠ b → (11 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 11 b c) < 14 := by decide +kernel

private theorem certificate25_at_12 :
    ∀ b c : Fin 25, (12 : Fin 25) ≠ b → (12 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 12 b c) < 14 := by decide +kernel

private theorem certificate25_at_13 :
    ∀ b c : Fin 25, (13 : Fin 25) ≠ b → (13 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 13 b c) < 14 := by decide +kernel

private theorem certificate25_at_14 :
    ∀ b c : Fin 25, (14 : Fin 25) ≠ b → (14 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 14 b c) < 14 := by decide +kernel

private theorem certificate25_at_15 :
    ∀ b c : Fin 25, (15 : Fin 25) ≠ b → (15 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 15 b c) < 14 := by decide +kernel

private theorem certificate25_at_16 :
    ∀ b c : Fin 25, (16 : Fin 25) ≠ b → (16 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 16 b c) < 14 := by decide +kernel

private theorem certificate25_at_17 :
    ∀ b c : Fin 25, (17 : Fin 25) ≠ b → (17 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 17 b c) < 14 := by decide +kernel

private theorem certificate25_at_18 :
    ∀ b c : Fin 25, (18 : Fin 25) ≠ b → (18 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 18 b c) < 14 := by decide +kernel

private theorem certificate25_at_19 :
    ∀ b c : Fin 25, (19 : Fin 25) ≠ b → (19 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 19 b c) < 14 := by decide +kernel

private theorem certificate25_at_20 :
    ∀ b c : Fin 25, (20 : Fin 25) ≠ b → (20 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 20 b c) < 14 := by decide +kernel

private theorem certificate25_at_21 :
    ∀ b c : Fin 25, (21 : Fin 25) ≠ b → (21 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 21 b c) < 14 := by decide +kernel

private theorem certificate25_at_22 :
    ∀ b c : Fin 25, (22 : Fin 25) ≠ b → (22 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 22 b c) < 14 := by decide +kernel

private theorem certificate25_at_23 :
    ∀ b c : Fin 25, (23 : Fin 25) ≠ b → (23 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 23 b c) < 14 := by decide +kernel

private theorem certificate25_at_24 :
    ∀ b c : Fin 25, (24 : Fin 25) ≠ b → (24 : Fin 25) ≠ c → b ≠ c →
    (List.finRange 25).countP (rowFree rows25 25 24 b c) < 14 := by decide +kernel

theorem not_arrows_25_14 : ¬ Arrows 25 14 := by
  apply not_arrows_of_rows rows25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro a
  fin_cases a
  · exact certificate25_at_0
  · exact certificate25_at_1
  · exact certificate25_at_2
  · exact certificate25_at_3
  · exact certificate25_at_4
  · exact certificate25_at_5
  · exact certificate25_at_6
  · exact certificate25_at_7
  · exact certificate25_at_8
  · exact certificate25_at_9
  · exact certificate25_at_10
  · exact certificate25_at_11
  · exact certificate25_at_12
  · exact certificate25_at_13
  · exact certificate25_at_14
  · exact certificate25_at_15
  · exact certificate25_at_16
  · exact certificate25_at_17
  · exact certificate25_at_18
  · exact certificate25_at_19
  · exact certificate25_at_20
  · exact certificate25_at_21
  · exact certificate25_at_22
  · exact certificate25_at_23
  · exact certificate25_at_24

#print axioms not_arrows_25_14
