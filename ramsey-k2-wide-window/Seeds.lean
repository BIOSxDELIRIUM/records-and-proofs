import Cyclic

namespace BiRamsey.SumColour

/- In both seeds bit zero corresponds to the residue zero. -/
def seed29 := 143892097
def seed34 := 9314770983

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem design29 : Design 29 seed29 12 5 := by decide +kernel
theorem design34 : Design 34 seed34 13 5 := by decide +kernel

theorem firstGraph : Caps (graph 29 seed29) (List.range 29) 5 10 :=
  sumGraph design29 (by decide)

theorem secondGraph : Caps (graph 34 seed34) (List.range 34) 5 13 :=
  sumGraph design34 (by decide)

end BiRamsey.SumColour

#print axioms BiRamsey.SumColour.design29
#print axioms BiRamsey.SumColour.design34
#print axioms BiRamsey.SumColour.firstGraph
#print axioms BiRamsey.SumColour.secondGraph
