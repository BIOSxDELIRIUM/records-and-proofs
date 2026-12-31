import TakemuraThm3
open TakemuraThm3
def bad_rank3_dup : Thm3Rank3WitnessSpec :=
  { spec_rank3_p4019207_l3 with g3 := spec_r3base_p4019207_l3.g1 }
theorem poisoned_rank3_dup_fails : Thm3Rank3WitnessValid bad_rank3_dup := ⟨by decide, by decide⟩
