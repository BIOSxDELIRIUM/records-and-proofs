module

public import ClosedCycles.Start
public import ClosedCycles.Part1
public import ClosedCycles.Part2
public import ClosedCycles.Part3
public import ClosedCycles.Part4
public import ClosedCycles.Part5
public import ClosedCycles.Part6
public import ClosedCycles.Part7
public import ClosedCycles.Part8

/-! The search, written by `tools/generate.py` -/

@[expose] public section

namespace ClosedCycles

theorem top_ok : go (known.take 12) 14 start 0x10000bf89ce02bed027ec023eb01fea01be9017e8013e700fe600be5007e40001f08861 ≠ 0 := by decide +kernel

theorem top_dead {G : Type*} [AddCommGroup G] {x : Fin 14 → G} (h : Closed x) : False := by
  have k0 : Known x (known.take 0) := Known.nil x
  have k1 : Known x (known.take 1) := k0.snoc rfl (go_sound h k0 dead0)
  have k2 : Known x (known.take 2) := k1.snoc rfl (go_sound h k1 dead1)
  have k3 : Known x (known.take 3) := k2.snoc rfl (go_sound h k2 dead2)
  have k4 : Known x (known.take 4) := k3.snoc rfl (go_sound h k3 dead3)
  have k5 : Known x (known.take 5) := k4.snoc rfl (go_sound h k4 dead4)
  have k6 : Known x (known.take 6) := k5.snoc rfl (go_sound h k5 dead5)
  have k7 : Known x (known.take 7) := k6.snoc rfl (go_sound h k6 dead6)
  have k8 : Known x (known.take 8) := k7.snoc rfl (go_sound h k7 dead7)
  have k9 : Known x (known.take 9) := k8.snoc rfl (go_sound h k8 dead8)
  have k10 : Known x (known.take 10) := k9.snoc rfl (go_sound h k9 dead9)
  have k11 : Known x (known.take 11) := k10.snoc rfl (go_sound h k10 dead10)
  have k12 : Known x (known.take 12) := k11.snoc rfl (go_sound h k11 dead11)
  exact go_sound h (K := known.take 12) k12 top_ok h.start_ok

end ClosedCycles
