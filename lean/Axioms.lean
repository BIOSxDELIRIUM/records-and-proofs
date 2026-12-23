import OrthoplexPackings

/-! Prints the statements and the axioms behind them. Expected: `propext`, `Classical.choice`, `Quot.sound` and nothing else. -/

#check @Orthoplex.packing_half
#check @Orthoplex.optimal_half
#check @Orthoplex.packing_half_even
#check @Orthoplex.packing_half_hadamard
#check @Orthoplex.packing_R6
#check @Orthoplex.optimal_R6
#check @Orthoplex.packing_R9
#check @Orthoplex.optimal_R9
#check @Orthoplex.packing_R11
#check @Orthoplex.optimal_R11
#print axioms Orthoplex.packing_half
#print axioms Orthoplex.optimal_half
#print axioms Orthoplex.packing_half_even
#print axioms Orthoplex.packing_half_hadamard
#print axioms Orthoplex.packing_R6
#print axioms Orthoplex.optimal_R6
#print axioms Orthoplex.packing_R9
#print axioms Orthoplex.optimal_R9
#print axioms Orthoplex.packing_R11
#print axioms Orthoplex.optimal_R11
