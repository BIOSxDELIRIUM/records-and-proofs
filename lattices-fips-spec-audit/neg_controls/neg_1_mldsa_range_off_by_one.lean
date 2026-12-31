import LatticesAudit.Defs

open LatticesAudit

theorem neg_mldsa_off_by_one : (power2Round13 4096).2 ≤ 4095 := by decide
