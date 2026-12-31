import TakemuraThm3
open TakemuraThm3
def bad_1022639 : Thm3WitnessSpec :=
  { spec_p1022639_l13 with g1 := ⟨12, -1, 21306⟩ }
theorem poisoned_1022639_1bit_fails : Thm3WitnessValid bad_1022639 := ⟨by decide, by decide⟩
