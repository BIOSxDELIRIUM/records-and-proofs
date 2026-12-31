import TakemuraThm3
open TakemuraThm3
def bad_3299 : Thm3WitnessSpec :=
  { spec_p3299_l3 with g1 := ⟨11, -1, 76⟩ }
theorem poisoned_3299_1bit_fails : Thm3WitnessValid bad_3299 := ⟨by decide, by decide⟩
