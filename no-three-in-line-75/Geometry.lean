/- Coordinate geometry and the exact row upper bound. Lean 4.36, core only. -/
namespace Grid
abbrev P := Nat × Nat

def left (p q r : P) := p.1*q.2 + q.1*r.2 + r.1*p.2
def right (p q r : P) := p.1*r.2 + r.1*q.2 + q.1*p.2
-- Equality of these two natural numbers means that the 3x3 determinant is zero.
def Indep (p q r : P) : Prop := left p q r ≠ right p q r

def Free (L : List P) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → Indep a b c

def Fits (n : Nat) (L : List P) : Prop :=
  L.Nodup ∧ (∀ p ∈ L, p.1 < n ∧ p.2 < n) ∧ Free L

def stripe (p : P) : List P → Bool
  | [] => true
  | q :: qs => qs.all (fun r => left p q r != right p q r) && stripe p qs

theorem swap {p q r : P} (h : Indep p q r) : Indep p r q := by
  exact Ne.symm h

theorem cycle {p q r : P} (h : Indep p q r) : Indep r p q := by
  unfold Indep left right at *
  omega

theorem stripe_valid (p : P) (L : List P) (h : stripe p L = true) :
    ∀ b ∈ L, ∀ c ∈ L, b ≠ c → Indep p b c := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    simp only [stripe, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    intro b hb c hc hbc
    rcases List.mem_cons.mp hb with eq | b'
    · subst b
      rcases List.mem_cons.mp hc with eq | c'
      · exact (hbc eq.symm).elim
      · exact h.1 c c'
    · rcases List.mem_cons.mp hc with eq | c'
      · subst c
        exact swap (show Indep p a b from h.1 b b')
      · exact ih h.2 b b' c c' hbc

theorem prepend {p : P} {L : List P} (h : stripe p L = true) (hL : Free L) :
    Free (p :: L) := by
  have ok := stripe_valid p L h
  intro a ha b hb c hc hab hac hbc
  rcases List.mem_cons.mp ha with eq | ha'
  · subst a
    have hb' := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
    have hc' := (List.mem_cons.mp hc).resolve_left (Ne.symm hac)
    exact ok b hb' c hc' hbc
  rcases List.mem_cons.mp hb with eq | hb'
  · subst b
    have hc' := (List.mem_cons.mp hc).resolve_left (Ne.symm hbc)
    exact cycle (ok c hc' a ha' (Ne.symm hac))
  rcases List.mem_cons.mp hc with eq | hc'
  · subst c
    exact cycle (cycle (ok a ha' b hb' hab))
  exact hL _ ha' _ hb' _ hc' hab hac hbc

theorem select_free (L : List P) (f : P → Bool) (h : Free L) : Free (L.filter f) := by
  intro a ha b hb c hc
  exact h a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 c (List.mem_filter.mp hc).1

theorem row_capacity (L : List P) (t : Nat) (short : L.Nodup) (h : Free L) :
    L.countP (fun p => p.1 == t) ≤ 2 := by
  rw [List.countP_eq_length_filter]
  let f := fun p : P => p.1 == t
  have h1 : (L.filter f).Nodup := List.Pairwise.filter f short
  have h2 := select_free L f h
  have h3 : ∀ p ∈ L.filter f, p.1 = t := fun p hp => beq_iff_eq.mp (List.mem_filter.mp hp).2
  change (L.filter f).length ≤ 2
  generalize L.filter f = M at *
  match M with
  | [] | [_] | [_,_] => simp
  | a::b::c::tl =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp h1
    obtain ⟨hb, _⟩ := List.nodup_cons.mp hr
    simp only [List.mem_cons, not_or] at ha hb
    have bad := h2 a (by simp) b (by simp) c (by simp) ha.1 ha.2.1 hb.1
    have ea := h3 a (by simp)
    have eb := h3 b (by simp)
    have ec := h3 c (by simp)
    unfold Indep left right at bad
    rw [ea, eb, ec] at bad
    omega

theorem step_count (L : List P) (t : Nat) :
    L.countP (fun p => decide (p.1 < t+1)) =
    L.countP (fun p => decide (p.1 < t)) + L.countP (fun p => p.1 == t) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.countP_cons, decide_eq_true_eq, beq_iff_eq, ih]
    split <;> split <;> split <;> omega

theorem upper (n : Nat) (L : List P) (fit : Fits n L) : L.length ≤ 2*n := by
  have h : ∀ t, L.countP (fun p => decide (p.1 < t)) ≤ 2*t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [step_count]
      have hl := row_capacity L t fit.1 fit.2.2
      omega
  have every : L.countP (fun p => decide (p.1 < n)) = L.length := by
    apply List.countP_eq_length.mpr
    intro p hp
    exact decide_eq_true (fit.2.1 p hp).1
  exact every ▸ h n
end Grid

namespace Grid
theorem addpoint {n : Nat} {p : P} {L : List P} (ok : stripe p L = true)
    (inGrid : p.1 < n ∧ p.2 < n) (fresh : L.contains p = false)
    (prior : Fits n L) : Fits n (p::L) := by
  have distinct : p ∉ L := by
    intro h
    have on : L.contains p = true := List.contains_iff_mem.mpr h
    rw [fresh] at on
    contradiction
  refine ⟨List.nodup_cons.mpr ⟨distinct, prior.1⟩, ?_, prepend ok prior.2.2⟩
  intro z hz
  rcases List.mem_cons.mp hz with eq | tail
  · exact eq.symm ▸ inGrid
  · exact prior.2.1 z tail
end Grid
