module

public import Folkman.K5.Clauses

/-! `K_5 + C_5 + C_5 + C_5`: refutations, part 1 -/

public section

namespace Folkman.K5

-- the largest case has seven million hints
set_option maxHeartbeats 0 in
folkman_refute 3 5 5 3 "../data/K5" 1

end Folkman.K5
