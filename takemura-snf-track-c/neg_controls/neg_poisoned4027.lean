import TakemuraThm3
open TakemuraThm3
def bad_4027 : Thm3WitnessSpec :=
  { spec_p3299_l3 with p := 4027, m_facs := [(3, 1), (11, 1), (61, 1)],
    ord_specs := [(3, 1, []), (11, 5, [(5, 1)]), (61, 10, [(2, 1), (5, 1)])], d_expected := 1 }
theorem poisoned_4027_fails : Thm3WitnessValid bad_4027 := ⟨by decide, by decide⟩
