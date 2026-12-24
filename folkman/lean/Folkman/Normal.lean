module

public import Folkman.Check

/-!
# The conditions of a normalised colouring as clauses

The graph is `K_m + C_5 + ... + C_5` with `k` pentagons. Its vertices are here the numbers below
`n = m + 5 * k`: first `K_m`, then the pentagons. A colouring is a function `e u w` for `u < w`;
`true` is red.
-/

@[expose] public section

namespace Folkman

/-- The numbers of the problem: `K_m` and `k` pentagons, no red `K_a`, no blue `K_b`. -/
structure Par where
  /-- order of the red clique -/
  a : Nat
  /-- order of the blue clique -/
  b : Nat
  /-- order of the complete part -/
  m : Nat
  /-- number of pentagons -/
  k : Nat

/-- Number of vertices. -/
def Par.n (P : Par) : Nat := P.m + 5 * P.k

/-- The number of the variable for the pair `u < w`. -/
def idx (u w : Nat) : Nat := w * (w - 1) / 2 + u

/-- Adjacency of `u < w`. -/
def adjB (m u w : Nat) : Bool :=
  Nat.blt u m || !(Nat.beq ((u - m) / 5) ((w - m) / 5)) || Nat.beq (w - u) 1 || Nat.beq (w - u) 4

/-- All pairs of members of a list. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | u :: l => l.map (fun w => (u, w)) ++ pairs l

/-- The list is an increasing list of vertices which are adjacent to each other. -/
def okClique (n m : Nat) : List Nat → Bool
  | [] => true
  | u :: l => Nat.blt u n && l.all (fun w => Nat.blt u w && adjB m u w) && okClique n m l

/-- The class of vertex `v` of `K_m` when the classes have the sizes `t`. Class `2 * p` is "red to
pentagon `p`", class `2 * p + 1` is "blue to pentagon `p`". -/
def cls : List Nat → Nat → Nat
  | [], _ => 0
  | x :: t, v => if v < x then 0 else cls t (v - x) + 1

/-- The last vertex of class `J`. -/
def lastOf (t : List Nat) (J : Nat) : Nat := (t.take (J + 1)).sum - 1

/-- The class that is used to turn pentagon `p`: the first non-empty one of the two classes of the
pentagon before `p`. -/
def turner (k : Nat) (t : List Nat) (p : Nat) : Option Nat :=
  if 0 < t.getD (2 * ((p + k - 1) % k)) 0 then some (2 * ((p + k - 1) % k))
  else if 0 < t.getD (2 * ((p + k - 1) % k) + 1) 0 then some (2 * ((p + k - 1) % k) + 1)
  else none

/-- The number with the binary digits `f 0`, ..., `f (L - 1)`, the first one the greatest. -/
def keyv : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | L + 1, f => 2 * keyv L f + (f L).toNat

/-- The ten symmetries of the pentagon. -/
def dih (g j : Nat) : Nat := if g < 5 then (g + j) % 5 else (g + 4 * j) % 5

/-- The vertices with which the vertices of class `q` are compared: the other pentagons in order. -/
def colv (P : Par) (q i : Nat) : Nat := P.m + 5 * ((q / 2 + 1 + i / 5) % P.k) + i % 5

/-- No red `K_a` and no blue `K_b`. -/
structure Good (P : Par) (e : Nat → Nat → Bool) : Prop where
  red : ∀ vs, vs.length = P.a → okClique P.n P.m vs = true → ∃ q ∈ pairs vs, e q.1 q.2 = false
  blue : ∀ vs, vs.length = P.b → okClique P.n P.m vs = true → ∃ q ∈ pairs vs, e q.1 q.2 = true

/-- A good colouring in normal form with class sizes `t`. -/
structure NF (P : Par) (t : List Nat) (e : Nat → Nat → Bool) : Prop extends Good P e where
  unit : ∀ v < P.m, ∀ j < 5, e v (P.m + 5 * (cls t v / 2) + j) = Nat.beq (cls t v % 2) 0
  lex : ∀ x, x + 1 < P.m → cls t (x + 1) = cls t x →
    keyv (5 * (P.k - 1)) (fun i => e x (colv P (cls t x) i)) ≤
      keyv (5 * (P.k - 1)) (fun i => e (x + 1) (colv P (cls t x) i))
  can : ∀ p < P.k, ∀ J, turner P.k t p = some J → ∀ g < 10,
    keyv 5 (fun j => e (lastOf t J) (P.m + 5 * p + dih g j)) ≤
      keyv 5 (fun j => e (lastOf t J) (P.m + 5 * p + j))

/-- Names for the clauses of the normal form. -/
inductive D where
  /-- a clause that is always true -/
  | pad
  /-- the colour from `v` to vertex `j` of its pentagon -/
  | unit (v j : Nat)
  /-- if the rows of `x` and `x + 1` begin with the same `i` colours `pat`, the next colour does
  not go down -/
  | lex (x i pat : Nat)
  /-- the row of the last vertex of the turning class to pentagon `p` is not `pat` -/
  | can (p pat : Nat)

/-- A clause that is always true. -/
def taut : List (Nat × Bool) := [(0, true), (0, false)]

/-- The row `pat` is not the greatest among its ten images. -/
def noncan (pat : Nat) : Bool :=
  (List.range 10).any fun g => Nat.blt (keyv 5 pat.testBit) (keyv 5 fun j => pat.testBit (dih g j))

/-- The literals of a clause "no red `K_a`" (`c = true`) or "no blue `K_b`" (`c = false`). -/
def cliqueLits (P : Par) (c : Bool) (vs : List Nat) : List (Nat × Bool) :=
  if Nat.beq vs.length (if c then P.a else P.b) && okClique P.n P.m vs then
    (pairs vs).map fun q => (idx q.1 q.2, !c)
  else taut

/-- The literals of a clause of the normal form. -/
def lits (P : Par) (t : List Nat) : D → List (Nat × Bool)
  | .pad => taut
  | .unit v j =>
    if Nat.blt v P.m && Nat.blt j 5 then
      [(idx v (P.m + 5 * (cls t v / 2) + j), Nat.beq (cls t v % 2) 0)] else taut
  | .lex x i pat =>
    if Nat.blt (x + 1) P.m && Nat.beq (cls t (x + 1)) (cls t x) && Nat.blt i (5 * (P.k - 1)) then
      (idx x (colv P (cls t x) i), false) :: (idx (x + 1) (colv P (cls t x) i), true) ::
        (List.range i).flatMap fun q =>
          [(idx x (colv P (cls t x) q), !pat.testBit q),
           (idx (x + 1) (colv P (cls t x) q), !pat.testBit q)]
    else taut
  | .can p pat =>
    if Nat.blt p P.k && noncan pat then
      match turner P.k t p with
      | none => taut
      | some J => (List.range 5).map fun j =>
          (idx (lastOf t J) (P.m + 5 * p + j), !pat.testBit j)
    else taut

/-- The clause as a number. -/
def mk (V : Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | (i, c) :: l => Nat.lor (Nat.shiftLeft 1 (if c then i else V + i)) (mk V l)

/-- The clauses from number `i` to number `e - 1` of the tree are the given ones. -/
def init (V W F : Nat) (t : T) (e : Nat) : List (List (Nat × Bool)) → Nat → Prop
  | [], i => i = e
  | l :: ls, i => (l.all fun q => Nat.blt q.1 V) = true ∧
      Nat.land F (fetch W F t i) = mk V l ∧ init V W F t e ls (i + 1)

/-- `init` for the kernel. -/
noncomputable def initB (V W F : Nat) (t : T) (e : Nat) : List (List (Nat × Bool)) → Nat → Bool
  | [], i => Nat.beq i e
  | l :: ls, i => (l.all fun q => Nat.blt q.1 V) &&
      Nat.beq (Nat.land F (fetch W F t i)) (mk V l) && initB V W F t e ls (Nat.succ i)

/-! ### Correctness -/

theorem idx_inj {u w u' w' : Nat} (h : u < w) (h' : u' < w') (e : idx u w = idx u' w') :
    u = u' ∧ w = w' := by
  have key : ∀ {u w u' w' : Nat}, u < w → w < w' → idx u w < idx u' w' := by
    intro u w u' w' h1 h2
    unfold idx
    have h3 : w * (w - 1) / 2 + w = (w + 1) * w / 2 := by
      obtain ⟨x, rfl⟩ : ∃ x, w = x + 1 := ⟨w - 1, by omega⟩
      have : (x + 1 + 1) * (x + 1) = (x + 1) * (x + 1 - 1) + 2 * (x + 1) := by
        simp only [Nat.add_sub_cancel]; ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    have h4 : (w + 1) * w ≤ w' * (w' - 1) := Nat.mul_le_mul h2 (by omega)
    have := Nat.div_le_div_right (c := 2) h4
    omega
  rcases lt_trichotomy w w' with hw | hw | hw
  · exact absurd e (key h hw).ne
  · subst hw; unfold idx at e; exact ⟨by omega, rfl⟩
  · exact absurd e (key h' hw).ne'

open Classical in
/-- The assignment that belongs to a colouring. -/
noncomputable def sig (e : Nat → Nat → Bool) (i : Nat) : Bool :=
  decide (∃ u w, u < w ∧ idx u w = i ∧ e u w = true)

open Classical in
theorem sig_idx (e : Nat → Nat → Bool) {u w : Nat} (h : u < w) : sig e (idx u w) = e u w := by
  unfold sig
  by_cases he : e u w = true
  · rw [he, decide_eq_true_iff]; exact ⟨u, w, h, rfl, he⟩
  · have : ¬ ∃ u' w', u' < w' ∧ idx u' w' = idx u w ∧ e u' w' = true := by
      rintro ⟨u', w', h1, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := idx_inj h1 h h2
      exact he h3
    simp [this, he]

theorem mk_sat {V : Nat} {σ : Nat → Bool} {l : List (Nat × Bool)}
    (h1 : (l.all fun q => Nat.blt q.1 V) = true) (h2 : ∃ q ∈ l, σ q.1 = q.2) : Sat V σ (mk V l) := by
  induction l with
  | nil => simp at h2
  | cons q l ih =>
    obtain ⟨i, c⟩ := q
    rw [List.all_cons, Bool.and_eq_true] at h1
    have hi : i < V := by simpa [Nat.blt_eq] using h1.1
    change Sat V σ ((1 <<< (if c then i else V + i)) ||| mk V l)
    simp only [List.mem_cons, exists_eq_or_imp] at h2
    rcases h2 with h2 | h2
    · refine ⟨if c then i else V + i, ?_, ?_⟩
      · cases c <;> simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self]
      · cases c
        · right; simp at h2 ⊢; exact ⟨by omega, h2⟩
        · left; simp at h2 ⊢; exact ⟨hi, h2⟩
    · obtain ⟨x, h3, h4⟩ := ih h1.2 h2
      exact ⟨x, by simp [Nat.testBit_or, h3], h4⟩

theorem init_of_initB {V W F : Nat} {t : T} {e : Nat} {ls : List (List (Nat × Bool))} :
    ∀ {i}, initB V W F t e ls i = true → init V W F t e ls i := by
  induction ls with
  | nil => intro i h; exact Nat.eq_of_beq_eq_true h
  | cons l ls ih =>
    intro i h
    simp only [initB, Bool.and_eq_true] at h
    exact ⟨h.1.1, Nat.eq_of_beq_eq_true h.1.2, ih h.2⟩

theorem sat_land {V : Nat} {σ : Nat → Bool} {c : Nat}
    (h : Sat V σ (Nat.land (2 ^ (2 * V) - 1) c)) : Sat V σ c := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l, ?_, h2⟩
  have : ((2 ^ (2 * V) - 1) &&& c).testBit l = true := h1
  rw [Nat.testBit_and, Bool.and_eq_true] at this
  exact this.2

theorem init_sat {V : Nat} {t : T} {e : Nat} {σ : Nat → Bool} {ls : List (List (Nat × Bool))}
    (hls : ∀ l ∈ ls, ∃ q ∈ l, σ q.1 = q.2) :
    ∀ {i}, init V (2 * V) (2 ^ (2 * V) - 1) t e ls i →
      ∀ j, i ≤ j → j < e → Sat V σ (fetch (2 * V) (2 ^ (2 * V) - 1) t j) := by
  induction ls with
  | nil => intro i h j h1 h2; simp only [init] at h; omega
  | cons l ls ih =>
    intro i h j h1 h2
    obtain ⟨h3, h4, h5⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · apply sat_land
      rw [h4]
      exact mk_sat h3 (hls l (by simp))
    · exact ih (fun l hl => hls l (by simp [hl])) h5 j h1 h2

theorem taut_sat (σ : Nat → Bool) : ∃ q ∈ taut, σ q.1 = q.2 := by
  cases h : σ 0
  · exact ⟨(0, false), by simp [taut], h⟩
  · exact ⟨(0, true), by simp [taut], h⟩

theorem lt_of_mem_pairs {n m : Nat} {vs : List Nat} (h : okClique n m vs = true) {q : Nat × Nat}
    (hq : q ∈ pairs vs) : q.1 < q.2 := by
  induction vs with
  | nil => simp [pairs] at hq
  | cons u l ih =>
    simp only [okClique, Bool.and_eq_true, List.all_eq_true] at h
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨w, hw, rfl⟩ | hq
    · simpa [Nat.blt_eq] using (h.1.2 w hw).1
    · exact ih h.2 hq

theorem cliqueLits_sat {P : Par} {e : Nat → Nat → Bool} (h : Good P e) (c : Bool) (vs : List Nat) :
    ∃ q ∈ cliqueLits P c vs, sig e q.1 = q.2 := by
  cases c
  · change ∃ q ∈ (if (Nat.beq vs.length P.b && okClique P.n P.m vs) = true then _ else taut), _
    split_ifs with h1
    · rw [Bool.and_eq_true] at h1
      obtain ⟨q, h3, h4⟩ := h.blue vs (Nat.eq_of_beq_eq_true h1.1) h1.2
      exact ⟨_, List.mem_map.2 ⟨q, h3, rfl⟩, by simp [sig_idx e (lt_of_mem_pairs h1.2 h3), h4]⟩
    · exact taut_sat _
  · change ∃ q ∈ (if (Nat.beq vs.length P.a && okClique P.n P.m vs) = true then _ else taut), _
    split_ifs with h1
    · rw [Bool.and_eq_true] at h1
      obtain ⟨q, h3, h4⟩ := h.red vs (Nat.eq_of_beq_eq_true h1.1) h1.2
      exact ⟨_, List.mem_map.2 ⟨q, h3, rfl⟩, by simp [sig_idx e (lt_of_mem_pairs h1.2 h3), h4]⟩
    · exact taut_sat _

theorem keyv_congr {L : Nat} {f g : Nat → Bool} (h : ∀ q < L, f q = g q) : keyv L f = keyv L g := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [keyv]; rw [ih fun q hq => h q (by omega), h L (by omega)]

theorem keyv_lt {L i : Nat} {f g : Nat → Bool} (hi : i < L) (h : ∀ q < i, f q = g q)
    (hf : f i = false) (hg : g i = true) : keyv L f < keyv L g := by
  induction L with
  | zero => omega
  | succ L ih =>
    simp only [keyv]
    rcases Nat.lt_or_ge i L with h1 | h1
    · have := ih h1
      have := Bool.toNat_lt (f L)
      omega
    · obtain rfl : i = L := by omega
      rw [keyv_congr h, hf, hg]; simp

theorem lt_colv {P : Par} {x q i : Nat} (hx : x < P.m) : x < colv P q i := by
  unfold colv; omega

theorem cls_sum (t : List Nat) (J : Nat) (h : 0 < t.getD J 0) : 0 < (t.take (J + 1)).sum := by
  induction t generalizing J with
  | nil => simp at h
  | cons x t ih =>
    cases J with
    | zero => simpa using h
    | succ J =>
      have := ih J (by simpa using h)
      simp only [List.take_succ_cons, List.sum_cons]; omega

theorem lits_sat {P : Par} {t : List Nat} {e : Nat → Nat → Bool} (h : NF P t e)
    (ht : t.sum = P.m) (hm : 0 < P.m) (d : D) : ∃ q ∈ lits P t d, sig e q.1 = q.2 := by
  cases d with
  | pad => exact taut_sat _
  | unit v j =>
    simp only [lits]
    split_ifs with h1
    · simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [sig_idx e (by omega)]
      exact h.unit v h1.1 j h1.2
    · exact taut_sat _
  | lex x i pat =>
    simp only [lits]
    split_ifs with h1
    · simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      obtain ⟨⟨h1, h2⟩, h3⟩ := h1
      have h2 := Nat.eq_of_beq_eq_true h2
      by_contra hc
      simp only [List.mem_cons, List.mem_flatMap, List.mem_range, not_exists, not_and] at hc
      have hs1 : ∀ i, sig e (idx x (colv P (cls t x) i)) = e x (colv P (cls t x) i) :=
        fun i => sig_idx e (lt_colv (by omega))
      have hs2 : ∀ i, sig e (idx (x + 1) (colv P (cls t x) i)) = e (x + 1) (colv P (cls t x) i) :=
        fun i => sig_idx e (lt_colv (by omega))
      have c1 := hc _ (Or.inl rfl)
      have c2 := hc _ (Or.inr (Or.inl rfl))
      simp only [hs1] at c1
      simp only [hs2] at c2
      refine absurd (h.lex x h1 h2) (not_le.2 (keyv_lt h3 ?_ (by simpa using c2) (by simpa using c1)))
      intro q hq
      have c3 := hc (idx x (colv P (cls t x) q), !pat.testBit q) (Or.inr (Or.inr ⟨q, hq, by simp⟩))
      have c4 := hc (idx (x + 1) (colv P (cls t x) q), !pat.testBit q)
        (Or.inr (Or.inr ⟨q, hq, by simp⟩))
      simp only [hs1] at c3
      simp only [hs2] at c4
      rw [Bool.eq_not_of_ne c3, Bool.eq_not_of_ne c4]
    · exact taut_sat _
  | can p pat =>
    simp only [lits]
    split_ifs with h1
    · simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      rcases hJ : turner P.k t p with _ | J
      · exact taut_sat _
      · by_contra hc
        simp only [List.mem_map, List.mem_range, not_exists, not_and] at hc
        have hL : lastOf t J < P.m := by
          have : (t.take (J + 1)).sum ≤ t.sum := by
            conv_rhs => rw [← List.take_append_drop (J + 1) t]
            rw [List.sum_append]; omega
          unfold lastOf; omega
        have hrow : ∀ j < 5, e (lastOf t J) (P.m + 5 * p + j) = pat.testBit j := by
          intro j hj
          have := hc _ ⟨j, hj, rfl⟩
          rw [sig_idx e (by omega)] at this
          simpa using this
        obtain ⟨g, hg, hlt⟩ := List.any_eq_true.1 h1.2
        have h5 := h.can p h1.1 J hJ g (List.mem_range.1 hg)
        have hd : ∀ j, dih g j < 5 := by intro j; unfold dih; split_ifs <;> omega
        rw [keyv_congr (g := pat.testBit) (fun j hj => hrow j hj),
          keyv_congr (g := fun j => pat.testBit (dih g j)) (fun j _ => hrow _ (hd j))] at h5
        rw [Nat.blt_eq] at hlt
        omega
    · exact taut_sat _

theorem fetch_node_lt {W F G j : Nat} {g l : T} (h : j < 64 * (G + 1)) :
    fetch W F (.node G g l) j = fetch W F g j := by
  unfold fetch
  have h1 : Nat.shiftRight j 6 = j / 64 := Nat.shiftRight_eq_div_pow j 6
  rcases hb : Nat.shiftRight j 6 with _ | b
  · rfl
  · have : Nat.ble G b = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    change Nat.shiftRight (Bool.rec (motive := fun _ => Nat) (g.get b) (l.get b) (Nat.ble G b)) _ = _
    rw [this]

theorem sat_full {V : Nat} (hV : 0 < V) (σ : Nat → Bool) : Sat V σ (2 ^ (2 * V) - 1) := by
  cases h : σ 0
  · exact ⟨V, by rw [Nat.testBit_two_pow_sub_one]; simp; omega, Or.inr ⟨le_rfl, by omega, by simpa⟩⟩
  · exact ⟨0, by rw [Nat.testBit_two_pow_sub_one]; simp; omega, Or.inl ⟨hV, h⟩⟩

/-- The clauses that do not depend on the class sizes. -/
theorem glob_sat {P : Par} {V W F E : Nat} (hV : 0 < V) (hW : W = 2 * V) (hF : F = 2 ^ (2 * V) - 1)
    {g : T} {ds : List (Bool × List Nat)}
    (h : initB V W F g E (ds.map fun d => cliqueLits P d.1 d.2) 64 = true)
    {e : Nat → Nat → Bool} (he : Good P e) : ∀ j < E, Sat V (sig e) (fetch W F g j) := by
  subst hW hF
  intro j hj
  rcases Nat.lt_or_ge j 64 with h1 | h1
  · have : fetch (2 * V) (2 ^ (2 * V) - 1) g j = 2 ^ (2 * V) - 1 := by
      have h2 : Nat.shiftRight j 6 = 0 := by
        have : Nat.shiftRight j 6 = j / 64 := Nat.shiftRight_eq_div_pow j 6
        omega
      unfold fetch; rw [h2]; rfl
    rw [this]; exact sat_full hV _
  · refine init_sat ?_ (init_of_initB h) j h1 hj
    intro l hl
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hl
    exact cliqueLits_sat he _ _

/-- One choice of the class sizes. -/
theorem refute {P : Par} {t : List Nat} {V W F G i₀ E : Nat} (hW : W = 2 * V)
    (hF : F = 2 ^ (2 * V) - 1) (ht : t.sum = P.m) (hm : 0 < P.m) {g l : T} {ds : List D}
    (hg : ∀ e, Good P e → ∀ j < 64 * (G + 1), Sat V (sig e) (fetch W F g j))
    (hl : initB V W F (.node G g l) (i₀ + 1) (ds.map (lits P t)) (64 * (G + 1)) = true)
    (hs : Gives V (.node G g l) i₀ E)
    (hE : Nat.beq (Nat.land F (fetch W F (.node G g l) E)) 0 = true) (e : Nat → Nat → Bool) :
    ¬ NF P t e := by
  subst hW hF
  intro h
  refine not_sat_of_land hE (hs (sig e) ?_ E le_rfl)
  intro j hj
  rcases Nat.lt_or_ge j (64 * (G + 1)) with h1 | h1
  · rw [fetch_node_lt h1]; exact hg e h.toGood j h1
  · refine init_sat ?_ (init_of_initB hl) j h1 (by omega)
    intro l hl
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hl
    exact lits_sat h ht hm d

end Folkman
