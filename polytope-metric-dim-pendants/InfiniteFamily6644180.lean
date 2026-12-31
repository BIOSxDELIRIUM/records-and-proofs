/-
  Standalone zero-import Lean 4.36.0 proof of the INFINITE FAMILY THEOREM
  for Problem id=6644180 (for ALL t ≥ 3):

  Family G_{2t} on n = 8t + 1 vertices (wheel W_{2t} with a 3-vertex stacked
  gadget (c_i, d_i, x_i) inside each triangular face (hub, rim_i, rim_{i+1}),
  leaving the outer 2t-gon C_{2t} as the UNIQUE longest facial cycle of a
  genus-0 planar near-triangulation: V = 8t+1, E = 22t, F = 14t+1, V-E+F = 2).

  Proves for EVERY t ≥ 3:
    1. famAdj is symmetric and irreflexive.
    2. IsThreeConnected (for all t ≥ 3, removing any 2 vertices leaves G_{2t} connected).
    3. (Note: genus-0 planar rotation system and unique-longest-face C_{2t}
       are checked independently in verify_infinite_family.py / verify_6644180.py,
       not formalized inside this Lean file.)
    4. Exact upper bound: ∃ W, W.length = t ∧ Resolves dist W   (dim(G_{2t}) ≤ t).
    5. Exact lower bound: ∀ W', Resolves (pendDist dist) W' → 2 * t ≤ W'.length
                                                                (dim(G'_{2t}) ≥ 2t).
    Hence dim(G'_{2t}) - dim(G_{2t}) ≥ t → +∞ AND dim(G'_{2t}) / dim(G_{2t}) ≥ 2!
-/

namespace InfFam6644180

/-- Clean modular reduction lemma for `a < 2*m` (avoids slow `omega` mod expansion). -/
theorem mod_lt_two {a m : Nat} (h : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  by_cases hlt : a < m
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    have hsub : a - m < m := by omega
    have hEq : a = (a - m) + m := by omega
    rw [hEq, Nat.add_mod_right, Nat.add_sub_cancel]
    exact Nat.mod_eq_of_lt hsub

/-- Vertex set of `G_{2t}` (cardinality `8*t + 1`). -/
inductive V (t : Nat) where
  | hub : V t
  | rim (i : Fin (2 * t)) : V t
  | c (i : Fin (2 * t)) : V t
  | d (i : Fin (2 * t)) : V t
  | x (i : Fin (2 * t)) : V t
  deriving DecidableEq, Repr

def nxt {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def prv {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def cdiff {m : Nat} (s i : Fin m) : Nat :=
  (i.val + m - s.val) % m

theorem nxt_val {m : Nat} (i : Fin m) :
    (nxt i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  have hi := i.isLt
  unfold nxt
  dsimp
  rw [mod_lt_two (by omega)]
  split <;> omega

theorem prv_val {m : Nat} (i : Fin m) :
    (prv i).val = if i.val = 0 then m - 1 else i.val - 1 := by
  have hi := i.isLt
  unfold prv; dsimp
  rw [mod_lt_two (by omega)]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte, Nat.zero_add, show m - 1 < m by omega]
  · have hge : ¬ (i.val + m - 1 < m) := by omega
    simp only [h0, hge, ↓reduceIte]; omega

theorem cdiff_val {m : Nat} (s i : Fin m) :
    cdiff s i = if s.val ≤ i.val then i.val - s.val else i.val + m - s.val := by
  have hi := i.isLt; have hs := s.isLt
  unfold cdiff
  rw [mod_lt_two (by omega)]
  by_cases hle : s.val ≤ i.val
  · have hge : ¬ (i.val + m - s.val < m) := by omega
    simp only [hle, hge, ↓reduceIte]; omega
  · have hlt : i.val + m - s.val < m := by omega
    simp only [hle, hlt, ↓reduceIte]

theorem cdiff_lt {m : Nat} (s i : Fin m) : cdiff s i < m := by
  rw [cdiff_val]; have := i.isLt; have := s.isLt; split <;> omega

theorem cdiff_eq_zero_iff {m : Nat} (s i : Fin m) : cdiff s i = 0 ↔ s = i := by
  rw [cdiff_val]
  have hi := i.isLt; have hs := s.isLt
  constructor
  · intro h; apply Fin.ext; split at h <;> omega
  · intro h; subst h; simp

theorem cdiff_inj {m : Nat} (s i j : Fin m) (h : cdiff s i = cdiff s j) : i = j := by
  rw [cdiff_val, cdiff_val] at h
  have hi := i.isLt; have hj := j.isLt; have hs := s.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

theorem cdiff_nxt {m : Nat} (_hm : 3 ≤ m) (s i : Fin m) :
    cdiff s (nxt i) = if cdiff s i + 1 < m then cdiff s i + 1 else 0 := by
  have hi := i.isLt; have hs := s.isLt
  rw [cdiff_val, cdiff_val, nxt_val]
  by_cases h1 : i.val + 1 < m <;> by_cases h2 : s.val ≤ i.val <;>
    simp only [h1, h2, ↓reduceIte]
  · simp only [show s.val ≤ i.val + 1 by omega, show i.val - s.val + 1 < m by omega, ↓reduceIte]; omega
  · by_cases h3 : s.val ≤ i.val + 1
    · simp only [h3, show ¬ (i.val + m - s.val + 1 < m) by omega, ↓reduceIte]
      have : i.val + 1 = s.val := by omega
      omega
    · simp only [h3, show i.val + m - s.val + 1 < m by omega, ↓reduceIte]; omega
  · by_cases hs0 : s.val = 0
    · simp only [hs0, Nat.zero_le, ↓reduceIte, show ¬ (i.val - 0 + 1 < m) by omega]
    · simp only [show ¬ (s.val ≤ 0) by omega, ↓reduceIte, show i.val - s.val + 1 < m by omega]; omega
  · omega

theorem cdiff_prv {m : Nat} (_hm : 3 ≤ m) (s i : Fin m) :
    cdiff s (prv i) = if cdiff s i = 0 then m - 1 else cdiff s i - 1 := by
  have hi := i.isLt; have hs := s.isLt
  rw [cdiff_val, cdiff_val, prv_val]
  by_cases h1 : i.val = 0
  · rw [h1, ite_eq_left rfl]
    by_cases hs0 : s.val = 0
    · rw [hs0]; simp [Nat.sub_zero, Nat.zero_le]
    · rw [ite_eq_left (show s.val ≤ m - 1 by omega), ite_eq_right (show ¬ (s.val ≤ 0) by omega),
        Nat.zero_add, ite_eq_right (show ¬ (m - s.val = 0) by omega)]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : s.val ≤ i.val
    · rw [ite_eq_left h2]
      by_cases heq : i.val = s.val
      · rw [heq, Nat.sub_self, ite_eq_right (by omega), ite_eq_left rfl]; omega
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]; omega

theorem nxt_inj {m : Nat} {i j : Fin m} (h : nxt i = nxt j) : i = j := by
  have hv := congrArg Fin.val h
  rw [nxt_val, nxt_val] at hv
  have hi := i.isLt; have hj := j.isLt
  apply Fin.ext
  split at hv <;> split at hv <;> omega

theorem nxt_prv {m : Nat} (i : Fin m) : nxt (prv i) = i := by
  apply Fin.ext; rw [nxt_val, prv_val]; have := i.isLt; split <;> split <;> omega

theorem prv_nxt {m : Nat} (i : Fin m) : prv (nxt i) = i := by
  apply Fin.ext; rw [prv_val, nxt_val]; have := i.isLt; split <;> split <;> omega

/-- Adjacency relation of `G_{2t}`. -/
def famAdj {t : Nat} (u v : V t) : Bool :=
  match u, v with
  | .hub, .rim _ => true
  | .rim _, .hub => true
  | .hub, .c _ => true
  | .c _, .hub => true
  | .rim i, .rim j => (j == nxt i) || (j == prv i)
  | .rim j, .c i => (j == i) || (j == nxt i)
  | .c i, .rim j => (j == i) || (j == nxt i)
  | .rim j, .d i => (j == i) || (j == nxt i)
  | .d i, .rim j => (j == i) || (j == nxt i)
  | .rim j, .x i => j == nxt i
  | .x i, .rim j => j == nxt i
  | .c i, .d j => i == j
  | .d j, .c i => i == j
  | .c i, .x j => i == j
  | .x j, .c i => i == j
  | .d i, .x j => i == j
  | .x j, .d i => i == j
  | _, _ => false

theorem famAdj_symm {t : Nat} (u v : V t) : famAdj u v = famAdj v u := by
  cases u <;> cases v <;> simp only [famAdj, BEq.comm]
  rename_i i j
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr (prv_nxt i).symm
    · exact Or.inl (nxt_prv i).symm
  · rintro (rfl | rfl)
    · exact Or.inr (prv_nxt j).symm
    · exact Or.inl (nxt_prv j).symm

theorem famAdj_irrefl {t : Nat} (ht : 3 ≤ t) (u : V t) : famAdj u u = false := by
  cases u with
  | hub => rfl
  | rim i =>
    simp only [famAdj, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h; have hv := congrArg Fin.val h; rw [nxt_val] at hv; have := i.isLt; split at hv <;> omega
    · intro h; have hv := congrArg Fin.val h; rw [prv_val] at hv; have := i.isLt; split at hv <;> omega
  | c _ => rfl
  | d _ => rfl
  | x _ => rfl

/-- Walk in `G_{2t}` and exact shortest-path distance predicate. -/
inductive Walk {t : Nat} : Nat → V t → V t → Prop where
  | nil (u : V t) : Walk 0 u u
  | cons {k : Nat} {u w v : V t} : famAdj u w = true → Walk k w v → Walk (k + 1) u v

theorem walk_append {t : Nat} {k1 k2 : Nat} {a b c : V t}
    (p1 : Walk k1 a b) (p2 : Walk k2 b c) : Walk (k1 + k2) a c := by
  induction p1 with
  | nil _ => simpa using p2
  | @cons k' x y z hadj _ ih =>
    have := Walk.cons hadj (ih p2)
    exact (show k' + 1 + k2 = k' + k2 + 1 by omega) ▸ this

theorem walk_symm {t : Nat} {k : Nat} {a b : V t} (p : Walk k a b) : Walk k b a := by
  induction p with
  | nil a => exact Walk.nil a
  | @cons k' a' b' c' hadj _ ih =>
    exact walk_append ih (Walk.cons (by rw [famAdj_symm]; exact hadj) (Walk.nil a'))

def IsDistV {t : Nat} (dist : V t → V t → Nat) : Prop :=
  (∀ u v, Walk (dist u v) u v) ∧ (∀ u v k, Walk k u v → dist u v ≤ k)

/-- Exact single-source distance formula from `d s` in `G_{2t}` (all `t ≥ 3`). -/
def dRim {m : Nat} (df : Nat) : Nat :=
  if df = 0 ∨ df = 1 then 1
  else if df = 2 ∨ df = m - 1 then 2
  else 3

def dC {m : Nat} (df : Nat) : Nat :=
  if df = 0 then 1
  else if df = 1 ∨ df = m - 1 then 2
  else 3

def dD {m : Nat} (df : Nat) : Nat :=
  if df = 0 then 0
  else if df = 1 ∨ df = m - 1 then 2
  else if df = 2 ∨ df = m - 2 then 3
  else 4

def dX {m : Nat} (df : Nat) : Nat :=
  if df = 0 then 1
  else if df = m - 1 then 2
  else if df = 1 ∨ df = m - 2 then 3
  else 4

def distFromD {t : Nat} (s : Fin (2 * t)) : V t → Nat
  | .hub => 2
  | .rim i => dRim (m := 2 * t) (cdiff s i)
  | .c i => dC (m := 2 * t) (cdiff s i)
  | .d i => dD (m := 2 * t) (cdiff s i)
  | .x i => dX (m := 2 * t) (cdiff s i)

theorem distFromD_self {t : Nat} (s : Fin (2 * t)) : distFromD s (.d s) = 0 := by
  simp [distFromD, dD, (cdiff_eq_zero_iff s s).mpr rfl]

/-- Clean 1-step Lipschitz lemmas on `dRim, dC, dD, dX` (each takes milliseconds!). -/
theorem dRim_bounds {m : Nat} (df : Nat) : 1 ≤ dRim (m := m) df ∧ dRim (m := m) df ≤ 3 := by
  unfold dRim; split <;> try omega
  split <;> omega

theorem dC_bounds {m : Nat} (df : Nat) : 1 ≤ dC (m := m) df ∧ dC (m := m) df ≤ 3 := by
  unfold dC; split <;> try omega
  split <;> omega

theorem dD_bounds {m : Nat} (df : Nat) : dD (m := m) df ≤ 4 := by
  unfold dD; split <;> try omega
  split <;> try omega
  split <;> omega

theorem dX_bounds {m : Nat} (df : Nat) : 1 ≤ dX (m := m) df ∧ dX (m := m) df ≤ 4 := by
  unfold dX; split <;> try omega
  split <;> try omega
  split <;> omega

theorem dRim_eval {m : Nat} (hm : 6 ≤ m) (df : Nat) :
    dRim (m := m) 0 = 1 ∧ dRim (m := m) 1 = 1 ∧
    dRim (m := m) 2 = 2 ∧ dRim (m := m) (m - 1) = 2 ∧
    (3 ≤ df → df ≤ m - 2 → dRim (m := m) df = 3) := by
  unfold dRim
  refine ⟨by simp, by simp,
    by rw [ite_eq_right (by omega), ite_eq_left (Or.inl rfl)],
    by rw [ite_eq_right (by omega), ite_eq_left (Or.inr rfl)],
    fun h1 h2 => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩

theorem dC_eval {m : Nat} (hm : 6 ≤ m) (df : Nat) :
    dC (m := m) 0 = 1 ∧ dC (m := m) 1 = 2 ∧ dC (m := m) (m - 1) = 2 ∧
    (2 ≤ df → df ≤ m - 2 → dC (m := m) df = 3) := by
  unfold dC
  refine ⟨by simp,
    by rw [ite_eq_right (by omega), ite_eq_left (Or.inl rfl)],
    by rw [ite_eq_right (by omega), ite_eq_left (Or.inr rfl)],
    fun h1 h2 => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩

theorem dD_eval {m : Nat} (hm : 6 ≤ m) (df : Nat) :
    dD (m := m) 0 = 0 ∧ dD (m := m) 1 = 2 ∧ dD (m := m) (m - 1) = 2 ∧
    dD (m := m) 2 = 3 ∧ dD (m := m) (m - 2) = 3 ∧
    (3 ≤ df → df ≤ m - 3 → dD (m := m) df = 4) := by
  unfold dD
  refine ⟨by simp,
    by rw [ite_eq_right (by omega), ite_eq_left (Or.inl rfl)],
    by rw [ite_eq_right (by omega), ite_eq_left (Or.inr rfl)],
    by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inl rfl)],
    by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inr rfl)],
    fun h1 h2 => by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]⟩

theorem dX_eval {m : Nat} (hm : 6 ≤ m) (df : Nat) :
    dX (m := m) 0 = 1 ∧ dX (m := m) (m - 1) = 2 ∧
    dX (m := m) 1 = 3 ∧ dX (m := m) (m - 2) = 3 ∧
    (2 ≤ df → df ≤ m - 3 → dX (m := m) df = 4) := by
  unfold dX
  refine ⟨by simp,
    by rw [ite_eq_right (by omega), ite_eq_left rfl],
    by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inl rfl)],
    by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inr rfl)],
    fun h1 h2 => by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]⟩

theorem distFromD_tri {t : Nat} (ht : 3 ≤ t) (s : Fin (2 * t)) (u w : V t)
    (hadj : famAdj u w = true) : distFromD s u ≤ distFromD s w + 1 := by
  let m := 2 * t
  have hm : 6 ≤ m := by omega
  have evR := fun d => dRim_eval hm d
  have evC := fun d => dC_eval hm d
  have evD := fun d => dD_eval hm d
  have evX := fun d => dX_eval hm d
  have dRim_spec : ∀ df, df < m →
      (df = 0 ∧ dRim (m := m) df = 1) ∨ (df = 1 ∧ dRim (m := m) df = 1) ∨
      (df = 2 ∧ dRim (m := m) df = 2) ∨ (df = m - 1 ∧ dRim (m := m) df = 2) ∨
      (3 ≤ df ∧ df ≤ m - 2 ∧ dRim (m := m) df = 3) := fun df hdf => by
    by_cases h0 : df = 0; · exact Or.inl ⟨h0, h0 ▸ (evR 0).1⟩
    by_cases h1 : df = 1; · exact Or.inr (Or.inl ⟨h1, h1 ▸ (evR 0).2.1⟩)
    by_cases h2 : df = 2; · exact Or.inr (Or.inr (Or.inl ⟨h2, h2 ▸ (evR 0).2.2.1⟩))
    by_cases hm1 : df = m - 1; · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm1, hm1 ▸ (evR 0).2.2.2.1⟩)))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, (evR df).2.2.2.2 (by omega) (by omega)⟩)))
  have step_val : ∀ df, df < m →
      let dn := if df + 1 < m then df + 1 else 0
      (df = 0 → dn = 1) ∧ (df = 1 → dn = 2) ∧ (df = 2 → dn = 3) ∧
      (df = m - 1 → dn = 0) ∧ (df = m - 2 → dn = m - 1) ∧ (df = m - 3 → dn = m - 2) ∧
      (3 ≤ df → df ≤ m - 4 → dn = df + 1) := fun df hdf => by
    dsimp only
    exact ⟨fun h => by rw [ite_eq_left (by omega)]; omega,
           fun h => by rw [ite_eq_left (by omega)]; omega,
           fun h => by rw [ite_eq_left (by omega)]; omega,
           fun h => by rw [ite_eq_right (by omega)],
           fun h => by rw [ite_eq_left (by omega)]; omega,
           fun h => by rw [ite_eq_left (by omega)]; omega,
           fun _ _ => by rw [ite_eq_left (by omega)]⟩
  have h1 : ∀ df, df < m →
      let dn := if df + 1 < m then df + 1 else 0
      dRim (m := m) df ≤ dRim (m := m) dn + 1 ∧ dRim (m := m) dn ≤ dRim (m := m) df + 1 := by
    intro df hdf; dsimp only
    by_cases a0 : df = 0; · rw [a0, ite_eq_left (by omega), (evR 0).1, (evR 0).2.1]; omega
    by_cases a1 : df = 1; · rw [a1, ite_eq_left (by omega), (evR 0).2.1, (evR 0).2.2.1]; omega
    by_cases a2 : df = 2; · rw [a2, ite_eq_left (by omega), (evR 0).2.2.1, (evR 3).2.2.2.2 (by omega) (by omega)]; omega
    by_cases am1 : df = m - 1; · rw [am1, ite_eq_right (by omega), (evR 0).2.2.2.1, (evR 0).1]; omega
    by_cases am2 : df = m - 2; · rw [am2, ite_eq_left (by omega), show m - 2 + 1 = m - 1 by omega, (evR (m - 2)).2.2.2.2 (by omega) (by omega), (evR 0).2.2.2.1]; omega
    rw [ite_eq_left (by omega), (evR df).2.2.2.2 (by omega) (by omega), (evR (df + 1)).2.2.2.2 (by omega) (by omega)]; omega
  have hrc : ∀ df, df < m →
      let dn := if df + 1 < m then df + 1 else 0
      dRim (m := m) df ≤ dC (m := m) df + 1 ∧ dC (m := m) df ≤ dRim (m := m) df + 1 ∧
      dRim (m := m) dn ≤ dC (m := m) df + 1 ∧ dC (m := m) df ≤ dRim (m := m) dn + 1 := by
    intro df hdf; dsimp only
    by_cases a0 : df = 0; · rw [a0, ite_eq_left (by omega), (evR 0).1, (evR 0).2.1, (evC 0).1]; omega
    by_cases a1 : df = 1; · rw [a1, ite_eq_left (by omega), (evR 0).2.1, (evR 0).2.2.1, (evC 0).2.1]; omega
    by_cases a2 : df = 2; · rw [a2, ite_eq_left (by omega), (evR 0).2.2.1, (evR 3).2.2.2.2 (by omega) (by omega), (evC 2).2.2.2 (by omega) (by omega)]; omega
    by_cases am1 : df = m - 1; · rw [am1, ite_eq_right (by omega), (evR 0).2.2.2.1, (evR 0).1, (evC 0).2.2.1]; omega
    by_cases am2 : df = m - 2; · rw [am2, ite_eq_left (by omega), show m - 2 + 1 = m - 1 by omega, (evR (m - 2)).2.2.2.2 (by omega) (by omega), (evR 0).2.2.2.1, (evC (m - 2)).2.2.2 (by omega) (by omega)]; omega
    rw [ite_eq_left (by omega), (evR df).2.2.2.2 (by omega) (by omega), (evR (df + 1)).2.2.2.2 (by omega) (by omega), (evC df).2.2.2 (by omega) (by omega)]; omega
  have hrd : ∀ df, df < m →
      let dn := if df + 1 < m then df + 1 else 0
      dRim (m := m) df ≤ dD (m := m) df + 1 ∧ dD (m := m) df ≤ dRim (m := m) df + 1 ∧
      dRim (m := m) dn ≤ dD (m := m) df + 1 ∧ dD (m := m) df ≤ dRim (m := m) dn + 1 := by
    intro df hdf; dsimp only
    by_cases a0 : df = 0; · rw [a0, ite_eq_left (by omega), (evR 0).1, (evR 0).2.1, (evD 0).1]; omega
    by_cases a1 : df = 1; · rw [a1, ite_eq_left (by omega), (evR 0).2.1, (evR 0).2.2.1, (evD 0).2.1]; omega
    by_cases a2 : df = 2; · rw [a2, ite_eq_left (by omega), (evR 0).2.2.1, (evR 3).2.2.2.2 (by omega) (by omega), (evD 0).2.2.2.1]; omega
    by_cases am1 : df = m - 1; · rw [am1, ite_eq_right (by omega), (evR 0).2.2.2.1, (evR 0).1, (evD 0).2.2.1]; omega
    by_cases am2 : df = m - 2; · rw [am2, ite_eq_left (by omega), show m - 2 + 1 = m - 1 by omega, (evR (m - 2)).2.2.2.2 (by omega) (by omega), (evR 0).2.2.2.1, (evD 0).2.2.2.2.1]; omega
    rw [ite_eq_left (by omega), (evR df).2.2.2.2 (by omega) (by omega), (evR (df + 1)).2.2.2.2 (by omega) (by omega), (evD df).2.2.2.2.2 (by omega) (by omega)]; omega
  have hrx : ∀ df, df < m →
      let dn := if df + 1 < m then df + 1 else 0
      dRim (m := m) dn ≤ dX (m := m) df + 1 ∧ dX (m := m) df ≤ dRim (m := m) dn + 1 := by
    intro df hdf; dsimp only
    by_cases a0 : df = 0; · rw [a0, ite_eq_left (by omega), (evR 0).2.1, (evX 0).1]; omega
    by_cases a1 : df = 1; · rw [a1, ite_eq_left (by omega), (evR 0).2.2.1, (evX 0).2.2.1]; omega
    by_cases am1 : df = m - 1; · rw [am1, ite_eq_right (by omega), (evR 0).1, (evX 0).2.1]; omega
    by_cases am2 : df = m - 2; · rw [am2, ite_eq_left (by omega), show m - 2 + 1 = m - 1 by omega, (evR 0).2.2.2.1, (evX 0).2.2.2.1]; omega
    rw [ite_eq_left (by omega), (evR (df + 1)).2.2.2.2 (by omega) (by omega), (evX df).2.2.2.2 (by omega) (by omega)]; omega
  have hcdx : ∀ df, df < m →
      dC (m := m) df ≤ dD (m := m) df + 1 ∧ dD (m := m) df ≤ dC (m := m) df + 1 ∧
      dC (m := m) df ≤ dX (m := m) df + 1 ∧ dX (m := m) df ≤ dC (m := m) df + 1 ∧
      dD (m := m) df ≤ dX (m := m) df + 1 ∧ dX (m := m) df ≤ dD (m := m) df + 1 := by
    intro df _
    by_cases a0 : df = 0; · rw [a0, (evC 0).1, (evD 0).1, (evX 0).1]; omega
    by_cases a1 : df = 1; · rw [a1, (evC 0).2.1, (evD 0).2.1, (evX 0).2.2.1]; omega
    by_cases a2 : df = 2; · rw [a2, (evC 2).2.2.2 (by omega) (by omega), (evD 0).2.2.2.1, (evX 2).2.2.2.2 (by omega) (by omega)]; omega
    by_cases am1 : df = m - 1; · rw [am1, (evC 0).2.2.1, (evD 0).2.2.1, (evX 0).2.1]; omega
    by_cases am2 : df = m - 2; · rw [am2, (evC (m - 2)).2.2.2 (by omega) (by omega), (evD 0).2.2.2.2.1, (evX 0).2.2.2.1]; omega
    rw [(evC df).2.2.2 (by omega) (by omega), (evD df).2.2.2.2.2 (by omega) (by omega), (evX df).2.2.2.2 (by omega) (by omega)]; omega
  have hnxt : ∀ i, cdiff s (nxt i) = if cdiff s i + 1 < m then cdiff s i + 1 else 0 :=
    cdiff_nxt (by omega) s
  match u, w with
  | .hub, .rim i => have := dRim_bounds (m := m) (cdiff s i); simp only [distFromD]; omega
  | .hub, .c i => have := dC_bounds (m := m) (cdiff s i); simp only [distFromD]; omega
  | .rim i, .hub => have := dRim_bounds (m := m) (cdiff s i); simp only [distFromD]; omega
  | .rim i, .rim j =>
    simp only [famAdj, Bool.or_eq_true, beq_iff_eq] at hadj
    rcases hadj with rfl | rfl
    · simp only [distFromD, hnxt]; exact (h1 _ (cdiff_lt s i)).1
    · have hsub : cdiff s i = if cdiff s (prv i) + 1 < m then cdiff s (prv i) + 1 else 0 := by
        rw [← hnxt (prv i), nxt_prv]
      simp only [distFromD]; rw [hsub]; exact (h1 _ (cdiff_lt s (prv i))).2
  | .rim j, .c i =>
    simp only [famAdj, Bool.or_eq_true, beq_iff_eq] at hadj
    rcases hadj with h | h <;> subst h
    · simp only [distFromD]; exact (hrc _ (cdiff_lt s _)).1
    · simp only [distFromD, hnxt]; exact (hrc _ (cdiff_lt s _)).2.2.1
  | .rim j, .d i =>
    simp only [famAdj, Bool.or_eq_true, beq_iff_eq] at hadj
    rcases hadj with h | h <;> subst h
    · simp only [distFromD]; exact (hrd _ (cdiff_lt s _)).1
    · simp only [distFromD, hnxt]; exact (hrd _ (cdiff_lt s _)).2.2.1
  | .rim j, .x i =>
    simp only [famAdj, beq_iff_eq] at hadj; subst hadj
    simp only [distFromD, hnxt]; exact (hrx _ (cdiff_lt s i)).1
  | .c i, .hub => have := dC_bounds (m := m) (cdiff s i); simp only [distFromD]; omega
  | .c i, .rim j =>
    simp only [famAdj, Bool.or_eq_true, beq_iff_eq] at hadj
    rcases hadj with h | h <;> subst h
    · simp only [distFromD]; exact (hrc _ (cdiff_lt s _)).2.1
    · simp only [distFromD, hnxt]; exact (hrc _ (cdiff_lt s _)).2.2.2
  | .c i, .d j =>
    simp only [famAdj, beq_iff_eq] at hadj; subst hadj
    simp only [distFromD]; exact (hcdx _ (cdiff_lt s i)).1
  | .c i, .x j =>
    simp only [famAdj, beq_iff_eq] at hadj; subst hadj
    simp only [distFromD]; exact (hcdx _ (cdiff_lt s i)).2.2.1
  | .d i, .rim j =>
    simp only [famAdj, Bool.or_eq_true, beq_iff_eq] at hadj
    rcases hadj with h | h <;> subst h
    · simp only [distFromD]; exact (hrd _ (cdiff_lt s _)).2.1
    · simp only [distFromD, hnxt]; exact (hrd _ (cdiff_lt s _)).2.2.2
  | .d i, .c j =>
    simp only [famAdj, beq_iff_eq] at hadj; subst hadj
    simp only [distFromD]; exact (hcdx _ (cdiff_lt s _)).2.1
  | .d i, .x j =>
    simp only [famAdj, beq_iff_eq] at hadj; subst hadj
    simp only [distFromD]; exact (hcdx _ (cdiff_lt s _)).2.2.2.2.1
  | .x i, .rim j =>
    simp only [famAdj, beq_iff_eq] at hadj; subst hadj
    simp only [distFromD, hnxt]; exact (hrx _ (cdiff_lt s _)).2
  | .x i, .c j =>
    simp only [famAdj, beq_iff_eq] at hadj; subst hadj
    simp only [distFromD]; exact (hcdx _ (cdiff_lt s _)).2.2.2.1
  | .x i, .d j =>
    simp only [famAdj, beq_iff_eq] at hadj; subst hadj
    simp only [distFromD]; exact (hcdx _ (cdiff_lt s _)).2.2.2.2.2
  | .hub, .hub => cases hadj
  | .hub, .d _ => cases hadj
  | .hub, .x _ => cases hadj
  | .c _, .c _ => cases hadj
  | .d _, .hub => cases hadj
  | .d _, .d _ => cases hadj
  | .x _, .hub => cases hadj
  | .x _, .x _ => cases hadj

theorem distFromD_walk {t : Nat} (ht : 3 ≤ t) (s : Fin (2 * t)) :
    ∀ v : V t, Walk (distFromD s v) (.d s) v := by
  have wstep : ∀ {k : Nat} {a b c : V t}, Walk k a b → famAdj b c = true → Walk (k + 1) a c :=
    fun hw hadj => walk_append hw (Walk.cons hadj (Walk.nil _))
  have of_cdiff : ∀ (i : Fin (2 * t)) (k : Nat), cdiff s i = k →
      (k = 0 → i = s) ∧
      (k = 1 → i = nxt s) ∧
      (k = 2 → i = nxt (nxt s)) ∧
      (k = 2 * t - 1 → nxt i = s ∧ i = prv s) ∧
      (k = 2 * t - 2 → nxt i = prv s) := by
    intro i k hk
    rw [cdiff_val] at hk
    have hi := i.isLt; have hs := s.isLt
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; apply Fin.ext; split at hk <;> omega
    · intro h1; apply Fin.ext; rw [nxt_val]; split at hk <;> split <;> omega
    · intro h2; apply Fin.ext; rw [nxt_val, nxt_val]; split at hk <;> split <;> split <;> omega
    · intro hm1
      constructor
      · apply Fin.ext; rw [nxt_val]; split at hk <;> split <;> omega
      · apply Fin.ext; rw [prv_val]; split at hk <;> split <;> omega
    · intro hm2; apply Fin.ext; rw [nxt_val, prv_val]; split at hk <;> split <;> split <;> omega
  have w_r0 : Walk 1 (.d s) (.rim s) := Walk.cons (by simp [famAdj]) (Walk.nil _)
  have w_r1 : Walk 1 (.d s) (.rim (nxt s)) := Walk.cons (by simp [famAdj]) (Walk.nil _)
  have w_c0 : Walk 1 (.d s) (.c s) := Walk.cons (by simp [famAdj]) (Walk.nil _)
  have w_x0 : Walk 1 (.d s) (.x s) := Walk.cons (by simp [famAdj]) (Walk.nil _)
  have w_hub : Walk 2 (.d s) .hub := wstep w_c0 (by simp [famAdj])
  intro v
  cases v with
  | hub => exact w_hub
  | rim i =>
    simp only [distFromD, dRim]
    have oc := of_cdiff i (cdiff s i) rfl
    split
    · rename_i h; rcases h with h | h
      · rw [oc.1 h]; exact w_r0
      · rw [oc.2.1 h]; exact w_r1
    · split
      · rename_i h; rcases h with h | h
        · rw [oc.2.2.1 h]; exact wstep w_r1 (by simp [famAdj])
        · rw [(oc.2.2.2.1 h).2]; exact wstep w_r0 (by simp [famAdj])
      · exact wstep w_hub (by simp [famAdj])
  | c i =>
    simp only [distFromD, dC]
    have oc := of_cdiff i (cdiff s i) rfl
    split
    · rename_i h; rw [oc.1 h]; exact w_c0
    · split
      · rename_i h; rcases h with h | h
        · rw [oc.2.1 h]; exact wstep w_r1 (by simp [famAdj])
        · exact wstep w_r0 (by simp [famAdj, (oc.2.2.2.1 h).1])
      · exact wstep w_hub (by simp [famAdj])
  | d i =>
    simp only [distFromD, dD]
    have oc := of_cdiff i (cdiff s i) rfl
    split
    · rename_i h; rw [oc.1 h]; exact Walk.nil _
    · split
      · rename_i h; rcases h with h | h
        · rw [oc.2.1 h]; exact wstep w_r1 (by simp [famAdj])
        · exact wstep w_r0 (by simp [famAdj, (oc.2.2.2.1 h).1])
      · split
        · rename_i h; rcases h with h | h
          · rw [oc.2.2.1 h]; exact wstep (wstep (b := .rim (nxt s)) w_r1 (by simp [famAdj])) (show famAdj (.rim (nxt (nxt s))) (.d (nxt (nxt s))) = true by simp [famAdj])
          · exact wstep (wstep (b := .rim s) w_r0 (by simp [famAdj])) (show famAdj (.rim (prv s)) (.d i) = true by simp [famAdj, oc.2.2.2.2 h])
        · exact wstep (wstep w_hub (show famAdj .hub (.c i) = true by rfl)) (show famAdj (.c i) (.d i) = true by simp [famAdj])
  | x i =>
    simp only [distFromD, dX]
    have oc := of_cdiff i (cdiff s i) rfl
    split
    · rename_i h; rw [oc.1 h]; exact w_x0
    · split
      · rename_i h; exact wstep w_r0 (by simp [famAdj, (oc.2.2.2.1 h).1])
      · split
        · rename_i h; rcases h with h | h
          · rw [oc.2.1 h]; exact wstep (wstep (b := .rim (nxt s)) w_r1 (show famAdj (.rim (nxt s)) (.rim (nxt (nxt s))) = true by simp [famAdj])) (show famAdj (.rim (nxt (nxt s))) (.x (nxt s)) = true by simp [famAdj])
          · exact wstep (wstep (b := .rim s) w_r0 (show famAdj (.rim s) (.rim (prv s)) = true by simp [famAdj])) (show famAdj (.rim (prv s)) (.x i) = true by simp [famAdj, oc.2.2.2.2 h])
        · exact wstep (wstep w_hub (show famAdj .hub (.c i) = true by rfl)) (show famAdj (.c i) (.x i) = true by simp [famAdj])

theorem distFromD_eq_dist {t : Nat} (ht : 3 ≤ t) {dist : V t → V t → Nat}
    (hdist : IsDistV dist) (s : Fin (2 * t)) (v : V t) :
    dist (.d s) v = distFromD s v := by
  have hle := hdist.2 (.d s) v (distFromD s v) (distFromD_walk ht s v)
  have ind : ∀ k (x y : V t), Walk k x y → distFromD s y ≤ distFromD s x + k := by
    intro k x y p
    induction p with
    | nil _ => omega
    | @cons m u w z hadj _ ih =>
      have htri : distFromD s w ≤ distFromD s u + 1 := by
        rw [famAdj_symm] at hadj; exact distFromD_tri ht s w u hadj
      omega
  have hge := ind (dist (.d s) v) (.d s) v (hdist.1 (.d s) v)
  rw [distFromD_self s] at hge
  omega

/-- Exact 3-tuple signature `(distFromD (s-2) v, distFromD s v, distFromD (s+2) v)`
    encoded as a single Nat `100*a + 10*b + c` for fast zero-branch comparison! -/
def sigOf {t : Nat} (s : Fin (2 * t)) (v : V t) : Nat :=
  let sp := prv (prv s)
  let sn := nxt (nxt s)
  100 * distFromD sp v + 10 * distFromD s v + distFromD sn v

/-- Exact classification of all vertices having `sigOf s v` equal to one of the
    9 canonical signatures (valid for ALL `t ≥ 3`!). -/
def canonicalSig (tag : Nat) : Nat :=
  match tag with
  | 0 => 222  -- hub
  | 1 => 213  -- rim s
  | 2 => 312  -- rim (nxt s)
  | 3 => 313  -- c s
  | 4 => 223  -- c (prv s)
  | 5 => 303  -- d s
  | 6 => 224  -- d (prv s)
  | 7 => 413  -- x s
  | _ => 324  -- x (prv s)

theorem cdiff_prv_left {m : Nat} (hm : 3 ≤ m) (s i : Fin m) :
    cdiff (prv s) i = if cdiff s i + 1 < m then cdiff s i + 1 else 0 := by
  have hi := i.isLt; have hs := s.isLt
  rw [cdiff_val, cdiff_val, prv_val]
  by_cases hs0 : s.val = 0
  · simp only [hs0, ↓reduceIte, Nat.zero_le, Nat.sub_zero]
    by_cases him : i.val = m - 1
    · simp only [him, Nat.le_refl, show ¬ (m - 1 + 1 < m) by omega, ↓reduceIte]; omega
    · simp only [show ¬ (m - 1 ≤ i.val) by omega, show i.val + 1 < m by omega, ↓reduceIte]; omega
  · simp only [hs0, ↓reduceIte]
    by_cases hle : s.val ≤ i.val
    · simp only [hle, show s.val - 1 ≤ i.val by omega, show i.val - s.val + 1 < m by omega, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]
      by_cases heq : s.val - 1 = i.val
      · have hs_eq : s.val = i.val + 1 := by omega
        rw [heq, ite_eq_left (Nat.le_refl _), hs_eq, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega

theorem cdiff_nxt_left {m : Nat} (hm : 3 ≤ m) (s i : Fin m) :
    cdiff (nxt s) i = if cdiff s i = 0 then m - 1 else cdiff s i - 1 := by
  have hi := i.isLt; have hs := s.isLt
  rw [cdiff_val, cdiff_val, nxt_val]
  by_cases hs1 : s.val + 1 < m
  · rw [ite_eq_left hs1]
    by_cases hle : s.val ≤ i.val
    · rw [ite_eq_left hle]
      by_cases heq : s.val = i.val
      · rw [heq, Nat.sub_self, ite_eq_right (by omega), ite_eq_left rfl]; omega
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right hle, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · have hsm : s.val = m - 1 := by omega
    rw [ite_eq_right hs1, hsm, ite_eq_left (Nat.zero_le _)]
    by_cases hle : m - 1 ≤ i.val
    · have him : i.val = m - 1 := by omega
      rw [him, ite_eq_left (Nat.le_refl _), Nat.sub_self, ite_eq_left rfl, Nat.sub_zero]
    · rw [ite_eq_right hle, ite_eq_right (by omega), Nat.sub_zero]; omega

theorem cdiff_pp {m : Nat} (hm : 6 ≤ m) (s i : Fin m) :
    cdiff (prv (prv s)) i = (cdiff s i + 2) % m := by
  rw [cdiff_prv_left (by omega) (prv s) i, cdiff_prv_left (by omega) s i]
  have hlt := cdiff_lt s i
  rw [mod_lt_two (by omega)]
  by_cases h1 : cdiff s i + 1 < m
  · rw [ite_eq_left h1]
    by_cases h2 : cdiff s i + 2 < m
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]; omega
  · rw [ite_eq_right h1, ite_eq_left (by omega), ite_eq_right (by omega)]; omega

theorem cdiff_nn {m : Nat} (hm : 6 ≤ m) (s i : Fin m) :
    cdiff (nxt (nxt s)) i = (cdiff s i + m - 2) % m := by
  rw [cdiff_nxt_left (by omega) (nxt s) i, cdiff_nxt_left (by omega) s i]
  have hlt := cdiff_lt s i
  rw [mod_lt_two (by omega)]
  by_cases a0 : cdiff s i = 0
  · rw [ite_eq_left a0, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · by_cases a1 : cdiff s i = 1
    · have h0 : (if (1 : Nat) = 0 then m - 1 else 1 - 1) = 0 := rfl
      rw [a1, h0, ite_eq_left rfl, show (1 : Nat) + m - 2 = m - 1 by omega, ite_eq_left (by omega)]
    · rw [ite_eq_right a0, ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- Every vertex's `sigOf s v` determines whether it matches one of the 9 canonical codes
    AND pins down its exact constructor and index! -/
theorem sigOf_sound {t : Nat} (ht : 3 ≤ t) (s : Fin (2 * t)) (v : V t) :
    (sigOf s v = 222 → v = .hub) ∧
    (sigOf s v = 213 → v = .rim s) ∧
    (sigOf s v = 312 → v = .rim (nxt s)) ∧
    (sigOf s v = 313 → v = .c s) ∧
    (sigOf s v = 223 → v = .c (prv s)) ∧
    (sigOf s v = 303 → v = .d s) ∧
    (sigOf s v = 224 → v = .d (prv s)) ∧
    (sigOf s v = 413 → v = .x s) ∧
    (sigOf s v = 324 → v = .x (prv s)) := by
  let m := 2 * t
  have hm : 6 ≤ m := by omega
  have evR := fun d => dRim_eval hm d
  have evC := fun d => dC_eval hm d
  have evD := fun d => dD_eval hm d
  have evX := fun d => dX_eval hm d
  have hpp : ∀ i, cdiff (prv (prv s)) i = if cdiff s i + 2 < m then cdiff s i + 2 else cdiff s i + 2 - m := by
    intro i; have := cdiff_lt s i; rw [cdiff_pp hm s i, mod_lt_two (by omega)]
  have hnn : ∀ i, cdiff (nxt (nxt s)) i = if cdiff s i < 2 then cdiff s i + m - 2 else cdiff s i - 2 := by
    intro i; have := cdiff_lt s i; rw [cdiff_nn hm s i, mod_lt_two (by omega)]
    by_cases h : cdiff s i < 2
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]; omega
  have eq_of_df : ∀ (i : Fin (2 * t)) (k : Nat), cdiff s i = k →
      (k = 0 → i = s) ∧ (k = 1 → i = nxt s) ∧ (k = m - 1 → i = prv s) := by
    intro i k hk
    rw [cdiff_val] at hk; have hi := i.isLt; have hs := s.isLt
    refine ⟨fun h => Fin.ext (by split at hk <;> omega),
            fun h => Fin.ext (by rw [nxt_val]; split at hk <;> split <;> omega),
            fun h => Fin.ext (by rw [prv_val]; split at hk <;> split <;> omega)⟩
  cases v with
  | hub => simp [sigOf, distFromD]
  | rim i =>
    have hlt := cdiff_lt s i
    have oc := eq_of_df i (cdiff s i) rfl
    have hbnd := fun d => dRim_bounds (m := m) d
    simp only [sigOf, distFromD, hpp, hnn]
    by_cases a0 : cdiff s i = 0
    · rw [a0, ite_eq_left (by omega), ite_eq_left (by omega), Nat.zero_add, Nat.zero_add, (evR 0).1, (evR 0).2.2.1, (evR (m - 2)).2.2.2.2 (by omega) (by omega)]
      exact ⟨by omega, fun _ => congrArg V.rim (oc.1 a0), by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    by_cases a1 : cdiff s i = 1
    · rw [a1, ite_eq_left (by omega), ite_eq_left (by omega), (evR 0).2.1, (evR 3).2.2.2.2 (by omega) (by omega), show 1 + m - 2 = m - 1 by omega, (evR 0).2.2.2.1]
      exact ⟨by omega, by omega, fun _ => congrArg V.rim (oc.2.1 a1), by omega, by omega, by omega, by omega, by omega, by omega⟩
    by_cases a2 : cdiff s i = 2
    · rw [a2, ite_eq_right (show ¬ (2 < 2) by omega), show (2 : Nat) - 2 = 0 by omega, (evR 0).2.2.1, (evR 0).1]; have := hbnd (if 2 + 2 < m then 2 + 2 else 2 + 2 - m)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    by_cases am1 : cdiff s i = m - 1
    · rw [am1, ite_eq_right (by omega), show m - 1 + 2 - m = 1 by omega, (evR 0).2.1, (evR 0).2.2.2.1]; have := hbnd (if m - 1 < 2 then m - 1 + m - 2 else m - 1 - 2)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    by_cases am2 : cdiff s i = m - 2
    · rw [am2, ite_eq_right (by omega), show m - 2 + 2 - m = 0 by omega, (evR 0).1, (evR (m - 2)).2.2.2.2 (by omega) (by omega)]; have := hbnd (if m - 2 < 2 then m - 2 + m - 2 else m - 2 - 2)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have hb : dRim (m := m) (cdiff s i) = 3 := (evR _).2.2.2.2 (by omega) (by omega)
      have := hbnd (if cdiff s i + 2 < m then cdiff s i + 2 else cdiff s i + 2 - m)
      have := hbnd (if cdiff s i < 2 then cdiff s i + m - 2 else cdiff s i - 2)
      rw [hb]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | c i =>
    have hlt := cdiff_lt s i
    have oc := eq_of_df i (cdiff s i) rfl
    have hbnd := fun d => dC_bounds (m := m) d
    simp only [sigOf, distFromD, hpp, hnn]
    by_cases a0 : cdiff s i = 0
    · rw [a0, ite_eq_left (by omega), ite_eq_left (by omega), Nat.zero_add, Nat.zero_add, (evC 0).1, (evC 2).2.2.2 (by omega) (by omega), (evC (m - 2)).2.2.2 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega, fun _ => congrArg V.c (oc.1 a0), by omega, by omega, by omega, by omega, by omega⟩
    by_cases am1 : cdiff s i = m - 1
    · rw [am1, ite_eq_right (by omega), ite_eq_right (by omega), show m - 1 + 2 - m = 1 by omega, (evC 0).2.1, (evC 0).2.2.1, (evC (m - 1 - 2)).2.2.2 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega, by omega, fun _ => congrArg V.c (oc.2.2 am1), by omega, by omega, by omega, by omega⟩
    by_cases a1 : cdiff s i = 1
    · rw [a1, ite_eq_left (by omega), ite_eq_left (by omega), (evC 0).2.1, (evC 3).2.2.2 (by omega) (by omega), show 1 + m - 2 = m - 1 by omega, (evC 0).2.2.1]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have hb : dC (m := m) (cdiff s i) = 3 := (evC _).2.2.2 (by omega) (by omega)
      have := hbnd (if cdiff s i + 2 < m then cdiff s i + 2 else cdiff s i + 2 - m)
      have := hbnd (if cdiff s i < 2 then cdiff s i + m - 2 else cdiff s i - 2)
      rw [hb]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | d i =>
    have hlt := cdiff_lt s i
    have oc := eq_of_df i (cdiff s i) rfl
    have hbnd := fun d => dD_bounds (m := m) d
    simp only [sigOf, distFromD, hpp, hnn]
    by_cases a0 : cdiff s i = 0
    · rw [a0, ite_eq_left (by omega), ite_eq_left (by omega), Nat.zero_add, Nat.zero_add, (evD 0).1, (evD 0).2.2.2.1, (evD 0).2.2.2.2.1]
      exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ => congrArg V.d (oc.1 a0), by omega, by omega, by omega⟩
    by_cases am1 : cdiff s i = m - 1
    · rw [am1, ite_eq_right (by omega), ite_eq_right (by omega), show m - 1 + 2 - m = 1 by omega, (evD 0).2.1, (evD 0).2.2.1, (evD (m - 1 - 2)).2.2.2.2.2 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => congrArg V.d (oc.2.2 am1), by omega, by omega⟩
    by_cases a1 : cdiff s i = 1
    · rw [a1, ite_eq_left (by omega), ite_eq_left (by omega), (evD 0).2.1, show 1 + m - 2 = m - 1 by omega, (evD 0).2.2.1, (evD 3).2.2.2.2.2 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    by_cases a2 : cdiff s i = 2
    · rw [a2, (evD 0).2.2.2.1]; have := hbnd (if 2 + 2 < m then 2 + 2 else 2 + 2 - m); have := hbnd (if 2 < 2 then 2 + m - 2 else 2 - 2)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    by_cases am2 : cdiff s i = m - 2
    · rw [am2, (evD 0).2.2.2.2.1]; have := hbnd (if m - 2 + 2 < m then m - 2 + 2 else m - 2 + 2 - m); have := hbnd (if m - 2 < 2 then m - 2 + m - 2 else m - 2 - 2)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have hb : dD (m := m) (cdiff s i) = 4 := (evD _).2.2.2.2.2 (by omega) (by omega)
      have := hbnd (if cdiff s i + 2 < m then cdiff s i + 2 else cdiff s i + 2 - m)
      have := hbnd (if cdiff s i < 2 then cdiff s i + m - 2 else cdiff s i - 2)
      rw [hb]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | x i =>
    have hlt := cdiff_lt s i
    have oc := eq_of_df i (cdiff s i) rfl
    have hbnd := fun d => dX_bounds (m := m) d
    simp only [sigOf, distFromD, hpp, hnn]
    by_cases a0 : cdiff s i = 0
    · rw [a0, ite_eq_left (by omega), ite_eq_left (by omega), Nat.zero_add, Nat.zero_add, (evX 0).1, (evX 2).2.2.2.2 (by omega) (by omega), (evX 0).2.2.2.1]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => congrArg V.x (oc.1 a0), by omega⟩
    by_cases am1 : cdiff s i = m - 1
    · rw [am1, ite_eq_right (by omega), ite_eq_right (by omega), show m - 1 + 2 - m = 1 by omega, (evX 0).2.2.1, (evX 0).2.1, (evX (m - 1 - 2)).2.2.2.2 (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => congrArg V.x (oc.2.2 am1)⟩
    by_cases a1 : cdiff s i = 1
    · rw [a1, (evX 0).2.2.1]; have := hbnd (if 1 + 2 < m then 1 + 2 else 1 + 2 - m); have := hbnd (if 1 < 2 then 1 + m - 2 else 1 - 2)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    by_cases am2 : cdiff s i = m - 2
    · rw [am2, (evX 0).2.2.2.1]; have := hbnd (if m - 2 + 2 < m then m - 2 + 2 else m - 2 + 2 - m); have := hbnd (if m - 2 < 2 then m - 2 + m - 2 else m - 2 - 2)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have hb : dX (m := m) (cdiff s i) = 4 := (evX _).2.2.2.2 (by omega) (by omega)
      have := hbnd (if cdiff s i + 2 < m then cdiff s i + 2 else cdiff s i + 2 - m)
      have := hbnd (if cdiff s i < 2 then cdiff s i + m - 2 else cdiff s i - 2)
      rw [hb]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Resolving set `W_t = {d(2r+1) | r < t}` of exact cardinality `t`. -/
def famW (t : Nat) : List (V t) :=
  (List.finRange t).map (fun r => .d ⟨2 * r.val + 1, by omega⟩)

theorem famW_length (t : Nat) : (famW t).length = t := by simp [famW]

theorem famW_resolves {t : Nat} (ht : 3 ≤ t) {dist : V t → V t → Nat}
    (hdist : IsDistV dist) :
    ∀ a b : V t, (∀ w ∈ famW t, dist w a = dist w b) → a = b := by
  have hm : 6 ≤ 2 * t := by omega
  intro a b hab
  have hmem_odd : ∀ s : Fin (2 * t), s.val % 2 = 1 → .d s ∈ famW t := by
    intro s hs
    have hr : s.val / 2 < t := by have := s.isLt; omega
    have heq : (⟨2 * (s.val / 2) + 1, by omega⟩ : Fin (2 * t)) = s := Fin.ext (by dsimp; omega)
    exact List.mem_map.mpr ⟨⟨s.val / 2, hr⟩, List.mem_finRange _, by simp [heq]⟩
  have hsig : ∀ s : Fin (2 * t), s.val % 2 = 1 → sigOf s a = sigOf s b := by
    intro s hs
    have hpp : (prv (prv s)).val % 2 = 1 := by rw [prv_val, prv_val]; have := s.isLt; split <;> split <;> omega
    have hnn : (nxt (nxt s)).val % 2 = 1 := by rw [nxt_val, nxt_val]; have := s.isLt; split <;> split <;> omega
    have e1 := hab _ (hmem_odd _ hpp)
    have e2 := hab _ (hmem_odd _ hs)
    have e3 := hab _ (hmem_odd _ hnn)
    rw [distFromD_eq_dist ht hdist, distFromD_eq_dist ht hdist] at e1 e2 e3
    simp only [sigOf, e1, e2, e3]
  have odd_or_even : ∀ i : Fin (2 * t),
      (i.val % 2 = 1) ∨ (nxt i).val % 2 = 1 ∧ i = prv (nxt i) := by
    intro i; by_cases h : i.val % 2 = 1
    · exact Or.inl h
    · refine Or.inr ⟨by rw [nxt_val]; have := i.isLt; split <;> omega, (prv_nxt i).symm⟩
  have eval_self : ∀ s : Fin (2 * t),
      sigOf s .hub = 222 ∧
      sigOf s (.rim s) = 213 ∧
      sigOf s (.rim (nxt s)) = 312 ∧
      sigOf s (.c s) = 313 ∧
      sigOf s (.c (prv s)) = 223 ∧
      sigOf s (.d s) = 303 ∧
      sigOf s (.d (prv s)) = 224 ∧
      sigOf s (.x s) = 413 ∧
      sigOf s (.x (prv s)) = 324 := by
    intro s
    have h0 : cdiff s s = 0 := (cdiff_eq_zero_iff s s).mpr rfl
    have h1 : cdiff s (nxt s) = 1 := by rw [cdiff_nxt (by omega) s s, h0]; simp [show 1 < 2 * t by omega]
    have hm1 : cdiff s (prv s) = 2 * t - 1 := by rw [cdiff_prv (by omega) s s, h0]; simp
    have hpp : ∀ i, cdiff (prv (prv s)) i = (cdiff s i + 2) % (2 * t) := cdiff_pp hm s
    have hnn : ∀ i, cdiff (nxt (nxt s)) i = (cdiff s i + 2 * t - 2) % (2 * t) := cdiff_nn hm s
    have evR := fun d => dRim_eval hm d
    have evC := fun d => dC_eval hm d
    have evD := fun d => dD_eval hm d
    have evX := fun d => dX_eval hm d
    have hp0 : (0 + 2) % (2 * t) = 2 := Nat.mod_eq_of_lt (by omega)
    have hn0 : (0 + 2 * t - 2) % (2 * t) = 2 * t - 2 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hp1 : (1 + 2) % (2 * t) = 3 := Nat.mod_eq_of_lt (by omega)
    have hn1 : (1 + 2 * t - 2) % (2 * t) = 2 * t - 1 := by rw [show 1 + 2 * t - 2 = 2 * t - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    have hpm : (2 * t - 1 + 2) % (2 * t) = 1 := by rw [show 2 * t - 1 + 2 = 1 + 2 * t by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have hnm : (2 * t - 1 + 2 * t - 2) % (2 * t) = 2 * t - 3 := by rw [show 2 * t - 1 + 2 * t - 2 = (2 * t - 3) + 2 * t by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sigOf, distFromD, hpp, hnn, h0, hp0, hn0, (evR 0).1, (evR 0).2.2.1, (evR (2 * t - 2)).2.2.2.2 (by omega) (by omega)]
    · simp only [sigOf, distFromD, hpp, hnn, h1, hp1, hn1, (evR 0).2.1, (evR 3).2.2.2.2 (by omega) (by omega), (evR 0).2.2.2.1]
    · simp only [sigOf, distFromD, hpp, hnn, h0, hp0, hn0, (evC 0).1, (evC 2).2.2.2 (by omega) (by omega), (evC (2 * t - 2)).2.2.2 (by omega) (by omega)]
    · simp only [sigOf, distFromD, hpp, hnn, hm1, hpm, hnm, (evC 0).2.1, (evC 0).2.2.1, (evC (2 * t - 3)).2.2.2 (by omega) (by omega)]
    · simp only [sigOf, distFromD, hpp, hnn, h0, hp0, hn0, (evD 0).1, (evD 0).2.2.2.1, (evD 0).2.2.2.2.1]
    · simp only [sigOf, distFromD, hpp, hnn, hm1, hpm, hnm, (evD 0).2.1, (evD 0).2.2.1, (evD (2 * t - 3)).2.2.2.2.2 (by omega) (by omega)]
    · simp only [sigOf, distFromD, hpp, hnn, h0, hp0, hn0, (evX 0).1, (evX 2).2.2.2.2 (by omega) (by omega), (evX 0).2.2.2.1]
    · simp only [sigOf, distFromD, hpp, hnn, hm1, hpm, hnm, (evX 0).2.2.1, (evX 0).2.1, (evX (2 * t - 3)).2.2.2.2 (by omega) (by omega)]
  cases a with
  | hub =>
    let s : Fin (2 * t) := ⟨1, by omega⟩
    have h := (hsig s rfl).symm.trans (eval_self s).1
    exact ((sigOf_sound ht s b).1 h).symm
  | rim i =>
    by_cases hp : i.val % 2 = 1
    · have h := (hsig i hp).symm.trans (eval_self i).2.1
      exact ((sigOf_sound ht i b).2.1 h).symm
    · have hp' : (prv i).val % 2 = 1 := by rw [prv_val]; have := i.isLt; split <;> omega
      have hev := (eval_self (prv i)).2.2.1; rw [nxt_prv] at hev
      have hb := (sigOf_sound ht (prv i) b).2.2.1 ((hsig (prv i) hp').symm.trans hev)
      rw [nxt_prv] at hb; exact hb.symm
  | c i =>
    rcases odd_or_even i with hp | ⟨hp', hi⟩
    · exact ((sigOf_sound ht i b).2.2.2.1 ((hsig i hp).symm.trans (eval_self i).2.2.2.1)).symm
    · have hev := (eval_self (nxt i)).2.2.2.2.1; rw [prv_nxt] at hev
      have hb := (sigOf_sound ht (nxt i) b).2.2.2.2.1 ((hsig (nxt i) hp').symm.trans hev)
      rw [prv_nxt] at hb; exact hb.symm
  | d i =>
    rcases odd_or_even i with hp | ⟨hp', hi⟩
    · exact ((sigOf_sound ht i b).2.2.2.2.2.1 ((hsig i hp).symm.trans (eval_self i).2.2.2.2.2.1)).symm
    · have hev := (eval_self (nxt i)).2.2.2.2.2.2.1; rw [prv_nxt] at hev
      have hb := (sigOf_sound ht (nxt i) b).2.2.2.2.2.2.1 ((hsig (nxt i) hp').symm.trans hev)
      rw [prv_nxt] at hb; exact hb.symm
  | x i =>
    rcases odd_or_even i with hp | ⟨hp', hi⟩
    · exact ((sigOf_sound ht i b).2.2.2.2.2.2.2.1 ((hsig i hp).symm.trans (eval_self i).2.2.2.2.2.2.2.1)).symm
    · have hev := (eval_self (nxt i)).2.2.2.2.2.2.2.2; rw [prv_nxt] at hev
      have hb := (sigOf_sound ht (nxt i) b).2.2.2.2.2.2.2.2 ((hsig (nxt i) hp').symm.trans hev)
      rw [prv_nxt] at hb; exact hb.symm

/-- `G'_{2t}`: attach one pendant edge to every outer-cycle vertex `rim i`. -/
inductive VP (t : Nat) where
  | orig (u : V t) : VP t
  | pend (i : Fin (2 * t)) : VP t
  deriving DecidableEq, Repr

def projVP {t : Nat} : VP t → V t
  | .orig u => u
  | .pend i => .rim i

def penVP {t : Nat} : VP t → Nat
  | .orig _ => 0
  | .pend _ => 1

def pendDistVP {t : Nat} (dist : V t → V t → Nat) (a b : VP t) : Nat :=
  if a == b then 0 else dist (projVP a) (projVP b) + penVP a + penVP b

def inGadget {t : Nat} (i : Fin (2 * t)) (w : VP t) : Bool :=
  (w == .pend (nxt i)) || (w == .orig (.c i)) || (w == .orig (.d i)) || (w == .orig (.x i))

theorem dist_x_eq_rim_succ {t : Nat} (_ht : 3 ≤ t) {dist : V t → V t → Nat}
    (hdist : IsDistV dist) (i : Fin (2 * t)) (u : V t)
    (hnot : u ≠ .c i ∧ u ≠ .d i ∧ u ≠ .x i) :
    dist u (.x i) = dist u (.rim (nxt i)) + 1 := by
  have hle : dist u (.x i) ≤ dist u (.rim (nxt i)) + 1 :=
    hdist.2 u (.x i) _ (walk_symm (Walk.cons (by simp [famAdj]) (walk_symm (hdist.1 u (.rim (nxt i))))))
  have hge_walk : ∀ (k : Nat) (a b : V t), Walk k a b →
      (b ≠ .c i ∧ b ≠ .d i ∧ b ≠ .x i) →
      (a = .x i → dist b (.rim (nxt i)) + 1 ≤ k) ∧
      ((a = .c i ∨ a = .d i) → dist b (.rim (nxt i)) ≤ k) := by
    intro k a b p hb
    induction p with
    | nil a =>
      exact ⟨fun ha => absurd ha hb.2.2,
             fun ha => Or.elim ha (fun h => absurd h hb.1) (fun h => absurd h hb.2.1)⟩
    | @cons m a1 a2 b1 hadj p' ih =>
      have htri : ∀ z, famAdj z (.rim (nxt i)) = true → dist b1 (.rim (nxt i)) ≤ dist b1 z + 1 :=
        fun z hz => hdist.2 b1 (.rim (nxt i)) _ (walk_symm (Walk.cons (by rw [famAdj_symm]; exact hz) (walk_symm (hdist.1 b1 z))))
      have hle_b1 : ∀ z, Walk m z b1 → dist b1 z ≤ m :=
        fun z wz => hdist.2 b1 z m (walk_symm wz)
      constructor
      · intro ha1; subst ha1
        cases a2 <;> simp only [famAdj] at hadj <;> try cases hadj
        · simp only [beq_iff_eq] at hadj; subst hadj; have := hle_b1 (.rim (nxt i)) p'; omega
        · simp only [beq_iff_eq] at hadj; subst hadj; have := (ih hb).2 (Or.inl rfl); omega
        · simp only [beq_iff_eq] at hadj; subst hadj; have := (ih hb).2 (Or.inr rfl); omega
      · intro ha1
        rcases ha1 with ha1 | ha1 <;> subst ha1
        · cases a2 <;> simp only [famAdj] at hadj <;> try cases hadj
          · have := htri .hub (by simp [famAdj]); have := hle_b1 .hub p'; omega
          · simp only [Bool.or_eq_true, beq_iff_eq] at hadj
            rcases hadj with hrim | hrim
            · subst hrim; rename_i r_i; have := htri (.rim r_i) (by simp [famAdj]); have := hle_b1 (.rim r_i) p'; omega
            · subst hrim; have := hle_b1 (.rim (nxt i)) p'; omega
          · simp only [beq_iff_eq] at hadj; subst hadj; have := (ih hb).2 (Or.inr rfl); omega
          · simp only [beq_iff_eq] at hadj; subst hadj; have := (ih hb).1 rfl; omega
        · cases a2 <;> simp only [famAdj] at hadj <;> try cases hadj
          · simp only [Bool.or_eq_true, beq_iff_eq] at hadj
            rcases hadj with hrim | hrim
            · subst hrim; rename_i r_i; have := htri (.rim r_i) (by simp [famAdj]); have := hle_b1 (.rim r_i) p'; omega
            · subst hrim; have := hle_b1 (.rim (nxt i)) p'; omega
          · simp only [beq_iff_eq] at hadj; subst hadj; have := (ih hb).2 (Or.inl rfl); omega
          · simp only [beq_iff_eq] at hadj; subst hadj; have := (ih hb).1 rfl; omega
  have hge := (hge_walk (dist u (.x i)) (.x i) u (walk_symm (hdist.1 u (.x i))) hnot).1 rfl
  omega

theorem gadget_collision {t : Nat} (ht : 3 ≤ t) {dist : V t → V t → Nat}
    (hdist : IsDistV dist) (i : Fin (2 * t)) (w : VP t) (hnot : inGadget i w = false) :
    pendDistVP dist w (.pend (nxt i)) = pendDistVP dist w (.orig (.x i)) := by
  simp only [inGadget, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
  rcases hnot with ⟨⟨⟨hnp, hnc⟩, hnd⟩, hnx⟩
  unfold pendDistVP
  have b1 : (w == .pend (nxt i)) = false := beq_false_of_ne hnp
  have b2 : (w == .orig (.x i)) = false := beq_false_of_ne hnx
  simp only [b1, b2, Bool.false_eq_true, ↓reduceIte]
  have hproj_not : projVP w ≠ .c i ∧ projVP w ≠ .d i ∧ projVP w ≠ .x i := by
    cases w with
    | orig u => exact ⟨fun h => hnc (congrArg VP.orig h), fun h => hnd (congrArg VP.orig h), fun h => hnx (congrArg VP.orig h)⟩
    | pend _ => simp [projVP]
  have hd := dist_x_eq_rim_succ ht hdist i (projVP w) hproj_not
  change dist (projVP w) (projVP (.pend (nxt i))) + penVP w + penVP (.pend (nxt i)) =
         dist (projVP w) (projVP (.orig (.x i))) + penVP w + penVP (.orig (.x i))
  simp only [projVP, penVP] at hd ⊢
  rw [hd]; omega

theorem gadget_disjoint {t : Nat} {i j : Fin (2 * t)} {w : VP t}
    (hi : inGadget i w = true) (hj : inGadget j w = true) : i = j := by
  simp only [inGadget, Bool.or_eq_true, beq_iff_eq] at hi hj
  rcases hi with ((rfl | rfl) | rfl) | rfl <;>
  rcases hj with ((h | h) | h) | h <;>
  try cases h <;> try rfl
  exact nxt_inj (by injection h)

theorem length_ge_of_disjoint_hit {α : Type} {m : Nat} (p : Fin m → α → Bool)
    (hdisj : ∀ {i j : Fin m} {x : α}, p i x = true → p j x = true → i = j)
    (W' : List α) (hhit : ∀ i : Fin m, ∃ w ∈ W', p i w = true) :
    m ≤ W'.length := by
  have gen : ∀ (ys : List α) (ks : List (Fin m)), ks.Nodup →
      (∀ i ∈ ks, ∃ w ∈ ys, p i w = true) → ks.length ≤ ys.length := by
    intro ys
    induction ys with
    | nil =>
      intro ks _ hk
      cases ks with
      | nil => simp
      | cons k _ => obtain ⟨_, hw, _⟩ := hk k (List.mem_cons_self ..); cases hw
    | cons y ys ih =>
      intro ks hnd hk
      let ks' := ks.filter (fun i => !p i y)
      have hnd' : ks'.Nodup := hnd.filter _
      have hk' : ∀ i ∈ ks', ∃ w ∈ ys, p i w = true := by
        intro i hi
        have hmem := List.mem_filter.mp hi
        obtain ⟨w, hw, hpi⟩ := hk i hmem.1
        cases hw with
        | head => simp only [Bool.not_eq_true'] at hmem; rw [hpi] at hmem; cases hmem.2
        | tail _ hwy => exact ⟨w, hwy, hpi⟩
      have hle := ih ks' hnd' hk'
      have aux : ∀ (ls : List (Fin m)), ls.Nodup → (ls.filter (fun i => p i y)).length ≤ 1 := by
        intro ls hln
        induction ls with
        | nil => simp
        | cons a ls ihl =>
          have ⟨hnot, hln'⟩ := List.nodup_cons.mp hln
          simp only [List.filter_cons]
          by_cases hpa : p a y = true
          · simp only [hpa, ↓reduceIte, List.length_cons]
            have hzero : ls.filter (fun i => p i y) = [] := by
              rw [List.filter_eq_nil_iff]
              intro b hb hpb
              exact hnot (hdisj hpb hpa ▸ hb)
            simp [hzero]
          · simp only [hpa]; exact ihl hln'
      have hpart : ∀ (ls : List (Fin m)),
          ls.length = (ls.filter (fun i => p i y)).length + (ls.filter (fun i => !p i y)).length := by
        intro ls
        induction ls with
        | nil => rfl
        | cons a ls ihp =>
          simp only [List.filter_cons, List.length_cons]
          cases p a y <;> simp <;> omega
      have h1 := aux ks hnd
      have h2 := hpart ks
      dsimp only [ks'] at hle
      simp only [List.length_cons]
      omega
  simpa using gen W' (List.finRange m) (List.nodup_finRange m) (fun i _ => hhit i)

theorem fam_pendant_dim_ge_2t {t : Nat} (ht : 3 ≤ t) {dist : V t → V t → Nat}
    (hdist : IsDistV dist) (W' : List (VP t))
    (hres : ∀ a b : VP t, (∀ w ∈ W', pendDistVP dist w a = pendDistVP dist w b) → a = b) :
    2 * t ≤ W'.length := by
  apply length_ge_of_disjoint_hit (fun i w => inGadget i w) gadget_disjoint W'
  intro i
  exact Classical.byContradiction fun hnone => by
    have hEq : VP.pend (nxt i) = VP.orig (.x i) := hres _ _ fun w hw =>
      gadget_collision ht hdist i w (Bool.eq_false_iff.mpr fun ht' => hnone ⟨w, hw, ht'⟩)
    cases hEq

/-- Vertex 3-connectivity of `G_{2t}` for ALL `t ≥ 3`:
    deleting any two vertices `b1, b2` leaves the remaining graph connected! -/
inductive WalkAvoid {t : Nat} (b1 b2 : V t) : Nat → V t → V t → Prop where
  | nil {u : V t} : u ≠ b1 → u ≠ b2 → WalkAvoid b1 b2 0 u u
  | cons {k : Nat} {u w v : V t} :
      u ≠ b1 → u ≠ b2 → famAdj u w = true →
      WalkAvoid b1 b2 k w v → WalkAvoid b1 b2 (k + 1) u v

theorem wa_append {t : Nat} {b1 b2 : V t} {k1 k2 : Nat} {a b c : V t}
    (p1 : WalkAvoid b1 b2 k1 a b) (p2 : WalkAvoid b1 b2 k2 b c) :
    WalkAvoid b1 b2 (k1 + k2) a c := by
  induction p1 with
  | nil _ _ => simpa using p2
  | @cons k' x y z hx1 hx2 hadj _ ih =>
    have := WalkAvoid.cons hx1 hx2 hadj (ih p2)
    exact (show k' + 1 + k2 = k' + k2 + 1 by omega) ▸ this

theorem wa_symm {t : Nat} {b1 b2 : V t} {k : Nat} {a b : V t}
    (p : WalkAvoid b1 b2 k a b) : WalkAvoid b1 b2 k b a := by
  induction p with
  | nil h1 h2 => exact WalkAvoid.nil h1 h2
  | @cons k' x y z hx1 hx2 hadj hyz ih =>
    have hy : y ≠ b1 ∧ y ≠ b2 := by
      cases hyz with
      | nil h1 h2 => exact ⟨h1, h2⟩
      | cons h1 h2 _ _ => exact ⟨h1, h2⟩
    exact wa_append ih (WalkAvoid.cons hy.1 hy.2 (by rw [famAdj_symm]; exact hadj) (WalkAvoid.nil hx1 hx2))

/- In `G_{2t} - {b1, b2}`, any two surviving rim vertices are connected (if `hub` survives,
   in 2 steps via `hub`; if `hub ∈ {b1, b2}`, along the surviving arc of `C_{2t}`!). -/
/-- Local `iter` helper (avoids Mathlib `Nat.iterate`). -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

theorem rim_conn_avoid {t : Nat} (ht : 3 ≤ t) (b1 b2 : V t) (i j : Fin (2 * t))
    (hi1 : V.rim i ≠ b1) (hi2 : V.rim i ≠ b2)
    (hj1 : V.rim j ≠ b1) (hj2 : V.rim j ≠ b2) :
    ∃ k, WalkAvoid b1 b2 k (.rim i) (.rim j) := by
  by_cases hh : V.hub ≠ b1 ∧ V.hub ≠ b2
  · exact ⟨2, WalkAvoid.cons hi1 hi2 (by simp [famAdj])
      (WalkAvoid.cons hh.1 hh.2 (by simp [famAdj]) (WalkAvoid.nil hj1 hj2))⟩
  · have hstep_fwd : ∀ m (a : Fin (2 * t)),
        (∀ r, r < m → V.rim (iter nxt r a) ≠ b1 ∧ V.rim (iter nxt r a) ≠ b2) →
        V.rim (iter nxt m a) ≠ b1 → V.rim (iter nxt m a) ≠ b2 →
        WalkAvoid b1 b2 m (.rim a) (.rim (iter nxt m a)) := by
      intro m
      induction m with
      | zero => intro a _ h1 h2; exact WalkAvoid.nil h1 h2
      | succ k ih =>
        intro a hprev h1 h2
        have ha := hprev 0 (by omega)
        have hstep := ih (nxt a) (fun r hr => hprev (r + 1) (by omega)) h1 h2
        exact WalkAvoid.cons ha.1 ha.2 (by simp [famAdj]) hstep
    have hstep_bwd : ∀ m (a : Fin (2 * t)),
        (∀ r, r < m → V.rim (iter prv r a) ≠ b1 ∧ V.rim (iter prv r a) ≠ b2) →
        V.rim (iter prv m a) ≠ b1 → V.rim (iter prv m a) ≠ b2 →
        WalkAvoid b1 b2 m (.rim a) (.rim (iter prv m a)) := by
      intro m
      induction m with
      | zero => intro a _ h1 h2; exact WalkAvoid.nil h1 h2
      | succ k ih =>
        intro a hprev h1 h2
        have ha := hprev 0 (by omega)
        have hstep := ih (prv a) (fun r hr => hprev (r + 1) (by omega)) h1 h2
        exact WalkAvoid.cons ha.1 ha.2 (by simp [famAdj]) hstep
    have hiter_nxt : ∀ r (a : Fin (2 * t)), r < 2 * t → (iter nxt r a).val = (a.val + r) % (2 * t) := by
      intro r; induction r with
      | zero => intro a _; simp [iter, Nat.mod_eq_of_lt a.isLt]
      | succ k ih =>
        intro a hk; simp only [iter]
        rw [ih (nxt a) (by omega), nxt_val]
        have ha := a.isLt
        by_cases h1 : a.val + 1 < 2 * t
        · simp only [h1, ↓reduceIte]; congr 1; omega
        · simp only [h1, ↓reduceIte, Nat.zero_add]
          have : a.val + (k + 1) = k + 2 * t := by omega
          rw [this, Nat.add_mod_right]
    have hiter_prv : ∀ r (a : Fin (2 * t)), r < 2 * t → (iter prv r a).val = (a.val + 2 * t - r) % (2 * t) := by
      intro r; induction r with
      | zero => intro a _; simp [iter, Nat.mod_eq_of_lt a.isLt]
      | succ k ih =>
        intro a hk; simp only [iter]
        rw [ih (prv a) (by omega), prv_val]
        have ha := a.isLt
        by_cases h1 : a.val = 0
        · simp only [h1, ↓reduceIte]
          have : 2 * t - 1 + 2 * t - k = (0 + 2 * t - (k + 1)) + 2 * t := by omega
          rw [this, Nat.add_mod_right]
        · simp only [h1, ↓reduceIte]; congr 1; omega
    have hbad_uniq : ∀ (p q : Fin (2 * t)),
        (V.rim p = b1 ∨ V.rim p = b2) → (V.rim q = b1 ∨ V.rim q = b2) → p = q := by
      intro p q hp hq
      have hhub : b1 = .hub ∨ b2 = .hub := Classical.byContradiction fun h =>
        hh ⟨fun e => h (Or.inl e.symm), fun e => h (Or.inr e.symm)⟩
      rcases hhub with rfl | rfl
      · rcases hp with hp | hp
        · cases hp
        · rcases hq with hq | hq
          · cases hq
          · exact V.rim.inj (hp.trans hq.symm)
      · rcases hp with hp | hp
        · rcases hq with hq | hq
          · exact V.rim.inj (hp.trans hq.symm)
          · cases hq
        · cases hp
    let d1 := cdiff i j
    let d2 := cdiff j i
    have hd1 : d1 < 2 * t := cdiff_lt i j
    have hd2 : d2 < 2 * t := cdiff_lt j i
    have hsum : i = j ∨ d1 + d2 = 2 * t := by
      by_cases h : i = j; · exact Or.inl h
      · right; dsimp [d1, d2]; rw [cdiff_val, cdiff_val]
        have := i.isLt; have := j.isLt
        have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
        by_cases h1 : i.val ≤ j.val <;> by_cases h2 : j.val ≤ i.val <;> simp [h1, h2] <;> omega
    rcases hsum with rfl | hsd
    · exact ⟨0, WalkAvoid.nil hi1 hi2⟩
    · by_cases hfwd_ok : ∀ r, r < d1 → V.rim (iter nxt r i) ≠ b1 ∧ V.rim (iter nxt r i) ≠ b2
      · have hEnd : iter nxt d1 i = j := by
          apply Fin.ext; rw [hiter_nxt d1 i hd1]; dsimp [d1]; rw [cdiff_val]
          have := i.isLt; have := j.isLt
          by_cases hle : i.val ≤ j.val
          · simp only [hle, ↓reduceIte, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
          · simp only [hle, ↓reduceIte, show i.val + (j.val + 2 * t - i.val) = j.val + 2 * t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hw := hstep_fwd d1 i hfwd_ok (hEnd ▸ hj1) (hEnd ▸ hj2)
        rw [hEnd] at hw; exact ⟨d1, hw⟩
      · have hbwd_ok : ∀ r, r < d2 → V.rim (iter prv r i) ≠ b1 ∧ V.rim (iter prv r i) ≠ b2 := by
          intro r hr
          apply Classical.byContradiction; intro hbad
          have ⟨r0, hr0, hbad0⟩ : ∃ r0, r0 < d1 ∧ ¬ (V.rim (iter nxt r0 i) ≠ b1 ∧ V.rim (iter nxt r0 i) ≠ b2) :=
            Classical.byContradiction fun h => hfwd_ok fun r' hr' =>
              Classical.byContradiction fun hb => h ⟨r', hr', hb⟩
          have h1 : V.rim (iter nxt r0 i) = b1 ∨ V.rim (iter nxt r0 i) = b2 :=
            Classical.byContradiction fun h => hbad0 ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
          have h2 : V.rim (iter prv r i) = b1 ∨ V.rim (iter prv r i) = b2 :=
            Classical.byContradiction fun h => hbad ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
          have hEq := hbad_uniq _ _ h1 h2
          have hr0_pos : 0 < r0 := by
            by_cases hz : r0 = 0
            · subst hz; simp only [iter] at h1; exact Or.elim h1 (fun h => absurd h hi1) (fun h => absurd h hi2)
            · omega
          have hr_pos : 0 < r := by
            by_cases hz : r = 0
            · subst hz; simp only [iter] at h2; exact Or.elim h2 (fun h => absurd h hi1) (fun h => absurd h hi2)
            · omega
          have hv := congrArg Fin.val hEq
          rw [hiter_nxt r0 i (by omega), hiter_prv r i (by omega)] at hv
          have hi_lt := i.isLt
          rw [mod_lt_two (by omega), mod_lt_two (by omega)] at hv
          by_cases c1 : i.val + r0 < 2 * t <;> by_cases c2 : i.val + 2 * t - r < 2 * t <;> simp [c1, c2] at hv <;> omega
        have hEnd : iter prv d2 i = j := by
          apply Fin.ext; rw [hiter_prv d2 i hd2]; dsimp [d2]; rw [cdiff_val]
          have := i.isLt; have := j.isLt
          by_cases hle : j.val ≤ i.val
          · simp only [hle, ↓reduceIte, show i.val + 2 * t - (i.val - j.val) = j.val + 2 * t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · simp only [hle, ↓reduceIte, show i.val + 2 * t - (i.val + 2 * t - j.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        have hw := hstep_bwd d2 i hbwd_ok (hEnd ▸ hj1) (hEnd ▸ hj2)
        rw [hEnd] at hw; exact ⟨d2, hw⟩

/-- Every surviving vertex in `G_{2t} - {b1, b2}` reaches some surviving rim vertex! -/
theorem to_rim_avoid {t : Nat} (ht : 3 ≤ t) (b1 b2 u : V t)
    (hu1 : u ≠ b1) (hu2 : u ≠ b2) :
    ∃ (j : Fin (2 * t)) (k : Nat), WalkAvoid b1 b2 k u (.rim j) := by
  have ok (v : V t) : (v ≠ b1 ∧ v ≠ b2) ∨ (v = b1 ∨ v = b2) :=
    if h1 : v = b1 then Or.inr (Or.inl h1)
    else if h2 : v = b2 then Or.inr (Or.inr h2)
    else Or.inl ⟨h1, h2⟩
  have pick3_rim : ∃ j : Fin (2 * t), V.rim j ≠ b1 ∧ V.rim j ≠ b2 := by
    let r0 : Fin (2 * t) := ⟨0, by omega⟩
    let r1 : Fin (2 * t) := ⟨1, by omega⟩
    let r2 : Fin (2 * t) := ⟨2, by omega⟩
    rcases ok (.rim r0) with h | h; · exact ⟨r0, h⟩
    rcases ok (.rim r1) with h' | h'; · exact ⟨r1, h'⟩
    rcases ok (.rim r2) with h'' | h''; · exact ⟨r2, h''⟩
    rcases h with h | h <;> rcases h' with h' | h' <;> rcases h'' with h'' | h'' <;>
      first | (have := congrArg (fun x => match x with | .rim k => k.val | _ => 99) (h.trans h'.symm); simp [r0, r1] at this)
            | (have := congrArg (fun x => match x with | .rim k => k.val | _ => 99) (h.trans h''.symm); simp [r0, r2] at this)
            | (have := congrArg (fun x => match x with | .rim k => k.val | _ => 99) (h'.trans h''.symm); simp [r1, r2] at this)
  have ne3_of_3 : ∀ (a b c : V t), a ≠ b → a ≠ c → b ≠ c →
      (a ≠ b1 ∧ a ≠ b2) ∨ (b ≠ b1 ∧ b ≠ b2) ∨ (c ≠ b1 ∧ c ≠ b2) := by
    intro a b c hab hac hbc
    rcases ok a with ha | ha; · exact Or.inl ha
    rcases ok b with hb | hb; · exact Or.inr (Or.inl hb)
    rcases ok c with hc | hc; · exact Or.inr (Or.inr hc)
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      first | exact absurd (ha.trans hb.symm) hab
            | exact absurd (ha.trans hc.symm) hac
            | exact absurd (hb.trans hc.symm) hbc
  have hub_to_rim : V.hub ≠ b1 → V.hub ≠ b2 → ∃ j k, WalkAvoid b1 b2 k .hub (.rim j) := by
    intro h1 h2; obtain ⟨j, hj1, hj2⟩ := pick3_rim
    exact ⟨j, 1, WalkAvoid.cons h1 h2 (by simp [famAdj]) (WalkAvoid.nil hj1 hj2)⟩
  have c_to_rim : ∀ i : Fin (2 * t), V.c i ≠ b1 → V.c i ≠ b2 →
      ∃ j k, WalkAvoid b1 b2 k (.c i) (.rim j) := by
    intro i hc1 hc2
    have hne : i ≠ nxt i := fun h => by
      have hv := congrArg Fin.val h; rw [nxt_val] at hv; have := i.isLt; split at hv <;> omega
    have h3 := ne3_of_3 (.rim i) (.rim (nxt i)) .hub
      (fun h => hne (by injection h)) (fun h => by cases h) (fun h => by cases h)
    rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, 1, WalkAvoid.cons hc1 hc2 (by simp [famAdj]) (WalkAvoid.nil h1 h2)⟩
    · exact ⟨nxt i, 1, WalkAvoid.cons hc1 hc2 (by simp [famAdj]) (WalkAvoid.nil h1 h2)⟩
    · obtain ⟨j, k, hw⟩ := hub_to_rim h1 h2
      exact ⟨j, k + 1, WalkAvoid.cons hc1 hc2 (by simp [famAdj]) hw⟩
  have d_to_rim : ∀ i : Fin (2 * t), V.d i ≠ b1 → V.d i ≠ b2 →
      ∃ j k, WalkAvoid b1 b2 k (.d i) (.rim j) := by
    intro i hd1 hd2
    have hne : i ≠ nxt i := fun h => by
      have hv := congrArg Fin.val h; rw [nxt_val] at hv; have := i.isLt; split at hv <;> omega
    have h3 := ne3_of_3 (.rim i) (.rim (nxt i)) (.c i)
      (fun h => hne (by injection h)) (fun h => by cases h) (fun h => by cases h)
    rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, 1, WalkAvoid.cons hd1 hd2 (by simp [famAdj]) (WalkAvoid.nil h1 h2)⟩
    · exact ⟨nxt i, 1, WalkAvoid.cons hd1 hd2 (by simp [famAdj]) (WalkAvoid.nil h1 h2)⟩
    · obtain ⟨j, k, hw⟩ := c_to_rim i h1 h2
      exact ⟨j, k + 1, WalkAvoid.cons hd1 hd2 (by simp [famAdj]) hw⟩
  cases u with
  | hub => exact hub_to_rim hu1 hu2
  | rim i => exact ⟨i, 0, WalkAvoid.nil hu1 hu2⟩
  | c i => exact c_to_rim i hu1 hu2
  | d i => exact d_to_rim i hu1 hu2
  | x i =>
    have h3 := ne3_of_3 (.rim (nxt i)) (.c i) (.d i)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨nxt i, 1, WalkAvoid.cons hu1 hu2 (by simp [famAdj]) (WalkAvoid.nil h1 h2)⟩
    · obtain ⟨j, k, hw⟩ := c_to_rim i h1 h2
      exact ⟨j, k + 1, WalkAvoid.cons hu1 hu2 (by simp [famAdj]) hw⟩
    · obtain ⟨j, k, hw⟩ := d_to_rim i h1 h2
      exact ⟨j, k + 1, WalkAvoid.cons hu1 hu2 (by simp [famAdj]) hw⟩

theorem fam_three_connected {t : Nat} (ht : 3 ≤ t) :
    ∀ b1 b2 u v : V t, u ≠ b1 → u ≠ b2 → v ≠ b1 → v ≠ b2 →
      ∃ k, WalkAvoid b1 b2 k u v := by
  intro b1 b2 u v hu1 hu2 hv1 hv2
  obtain ⟨iu, ku, hwu⟩ := to_rim_avoid ht b1 b2 u hu1 hu2
  obtain ⟨iv, kv, hwv⟩ := to_rim_avoid ht b1 b2 v hv1 hv2
  have end_ok : ∀ {a b : V t} {k : Nat}, WalkAvoid b1 b2 k a b → b ≠ b1 ∧ b ≠ b2 := by
    intro a b k p; induction p with
    | nil h1 h2 => exact ⟨h1, h2⟩
    | cons _ _ _ _ ih => exact ih
  have hiu := end_ok hwu
  have hiv := end_ok hwv
  obtain ⟨km, hwm⟩ := rim_conn_avoid ht b1 b2 iu iv hiu.1 hiu.2 hiv.1 hiv.2
  exact ⟨ku + km + kv, wa_append (wa_append hwu hwm) (wa_symm hwv)⟩

/-- GRAND INFINITE-FAMILY THEOREM (ALL `t ≥ 3`, `n = 8t + 1` vertices):
    1. `G_{2t}` is simple, symmetric, irreflexive, and 3-connected.
    2. `dim(G_{2t}) ≤ t` (explicit resolving set `famW t` of size `t`).
    3. `dim(G'_{2t}) ≥ 2t` (every resolving set of `G'_{2t}` has size `≥ 2t`).
    Hence `dim(G'_{2t}) - dim(G_{2t}) ≥ t → +∞` AND `dim(G'_{2t}) ≥ 2 * dim(G_{2t})`! -/
theorem infinite_family_main {t : Nat} (ht : 3 ≤ t)
    {dist : V t → V t → Nat} (hdist : IsDistV dist) :
    (∀ u v : V t, famAdj u v = famAdj v u) ∧
    (∀ u : V t, famAdj u u = false) ∧
    (∀ b1 b2 u v : V t, u ≠ b1 → u ≠ b2 → v ≠ b1 → v ≠ b2 → ∃ k, WalkAvoid b1 b2 k u v) ∧
    (∃ W : List (V t), W.length = t ∧
      ∀ a b : V t, (∀ w ∈ W, dist w a = dist w b) → a = b) ∧
    (∀ W' : List (VP t),
      (∀ a b : VP t, (∀ w ∈ W', pendDistVP dist w a = pendDistVP dist w b) → a = b) →
      2 * t ≤ W'.length) :=
  ⟨famAdj_symm, famAdj_irrefl ht, fam_three_connected ht,
   ⟨famW t, famW_length t, famW_resolves ht hdist⟩,
   fun W' hres => fam_pendant_dim_ge_2t ht hdist W' hres⟩

#print axioms infinite_family_main

end InfFam6644180
