import Results

-- A deliberately incorrect upper endpoint must not typecheck.
example : ramseyC4K3 55 = 80 := Baer.r55
-- Changing n must not typecheck either.
example : ramseyC4K3 54 = 79 := Baer.r55

-- Disturb either the 57-regular endpoint or the complete bipartite side.
example : MooreBand.R 2973 = 3250 ↔ MooreExists 57 := MooreBand.first_iff
example : MooreBand.R 2975 = 3251 ↔ MooreExists 57 := MooreBand.second_iff
-- Keep the left graph but alter the known exact result for m=5.
example : graphRamsey (SimpleGraph.cycleGraph 4)
    (completeBipartiteGraph (Fin 5) (Fin 2212)) = 2453 := Band.five49
example : OddStep.value 7 2869 = 3250 ↔ MooreExists 57 := OddStep.seven0.1
example : OddStep.value 7 2870 = 3250 ↔ MooreExists 57 := OddStep.seven1.1
example : OddStep.value 9 2769 = 3250 ↔ MooreExists 57 := OddStep.nine0.1
example : OddStep.value 9 2770 = 3250 ↔ MooreExists 57 := OddStep.nine1.1
example : OddStep.value 11 2673 = 3250 ↔ MooreExists 57 := OddStep.eleven0.1
example : OddStep.value 11 2674 = 3250 ↔ MooreExists 57 := OddStep.eleven1.1
example : OddStep.value 13 2581 = 3250 ↔ MooreExists 57 := OddStep.thirteen_iff.1
