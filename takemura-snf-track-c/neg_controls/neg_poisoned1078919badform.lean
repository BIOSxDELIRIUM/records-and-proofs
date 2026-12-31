import TakemuraThm3
open TakemuraThm3
def bad_1078919 : Thm3WitnessSpec :=
  { spec_p1078919_l19 with g1 := ⟨6, -5, 44957⟩ }
theorem poisoned_1078919_1bit_fails : Thm3WitnessValid bad_1078919 := ⟨by decide, by decide⟩
