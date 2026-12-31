import Bounds

/- Ordered incidences. These proofs implement both colour directions of the
   Lortz–Mengersen counts described in ramsey-cells, k211k25-n28/counting.
   Each definition below accepts zero caps as well as positive caps. -/
namespace BiRamsey
variable {V : Type} [DecidableEq V]

/-- Number of ordered distinct pairs of a set of size n. -/
def fall : Nat → Nat
  | 0 => 0
  | n+1 => (n+1)*n

theorem fall_identity (n : Nat) : fall n + n = n*n := by
  cases n with
  | zero => rfl
  | succ n => rw [fall,Nat.mul_succ (n+1) n]

theorem fall_mono {a b : Nat} (h : a ≤ b) : fall a ≤ fall b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a =>
    cases b with
    | zero => omega
    | succ b => exact Nat.mul_le_mul h (Nat.le_of_succ_le_succ h)

structure Caps (G : Colour V) (l : List V) (r b : Nat) : Prop where
  nd : l.Nodup
  red : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → pair G.a l i j ≤ r
  blue : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → pair G.b l i j ≤ b

def Colour.flip (G : Colour V) : Colour V where
  a := G.b
  b := G.a
  sym := by
    intro i j
    have h := G.split i j
    have k := G.split j i
    have o : one i j = one j i := by
      by_cases he : i = j
      · subst j; rfl
      · simp [one,he,Ne.symm he]
    have t := G.sym i j
    omega
  split := by
    intro i j
    rw [Nat.add_comm (G.b i j) (G.a i j)]
    exact G.split i j

theorem Caps.flip {G : Colour V} {l : List V} {r b : Nat} (g : Caps G l r b) :
    Caps G.flip l b r := ⟨g.nd,g.blue,g.red⟩

theorem fall_count (G : Colour V) {U W : List V} {r : Nat} (nd : U.Nodup)
    (hp : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → pair G.a W i j ≤ r) :
    S W (fun z => fall (degree G.a U z)) ≤ r * fall U.length := by
  have h := (counts G nd hp).1
  unfold Q T at h
  rw [sum_degree G U W] at h
  have eq := congr (l:=W) (fun z _ => fall_identity (degree G.a U z))
  rw [add] at eq
  have hmul := congrArg (fun n => r*n) (fall_identity U.length)
  change r * (fall U.length + U.length) = r * (U.length * U.length) at hmul
  rw [Nat.mul_add,← Nat.mul_assoc] at hmul
  omega

namespace Caps
variable {G : Colour V} {l : List V} {x : V} {r b : Nat} (g : Caps G l r b) (hx : x ∈ l)
include g hx

theorem redCross {i : V} (hi : i ∈ X G l x) :
    (Y G l x).length ≤ degree G.a (Y G l x) i + b := by
  have ⟨hil,_,ne⟩ := memX G hi
  have hb := g.blue x hx i hil (Ne.symm ne)
  rw [blueAt] at hb
  have h := rowSum G (Y G l x) i
  rw [noneHere (outside G hi)] at h
  omega

theorem redInside {i : V} (hi : i ∈ Y G l x) :
    (Y G l x).length ≤ degree G.a (Y G l x) i + b + 1 := by
  have ⟨hil,_,ne⟩ := memY G hi
  have hb := g.blue x hx i hil (Ne.symm ne)
  rw [blueAt] at hb
  have h := rowSum G (Y G l x) i
  have nd : (Y G l x).Nodup := unique l _ g.nd
  rw [lone nd hi] at h
  omega

theorem crossing :
    (X G l x).length * (Y G l x).length ≤
      b * (X G l x).length + T G (X G l x) (Y G l x) ∧
    T G (X G l x) (Y G l x) ≤ r * (Y G l x).length := by
  constructor
  · have hl := lower (l:=X G l x) (fun i hi => g.redCross hx hi)
    rw [add,const,Nat.mul_comm] at hl
    unfold T; omega
  · unfold T; rw [sum_degree]; apply upper
    intro i hi
    have ⟨hil,_,ne⟩ := memY G hi
    rw [← redAt]; exact g.red x hx i hil (Ne.symm ne)

theorem pairBudget {p q : Nat}
    (ha : p + b ≤ (Y G l x).length ∨ p = 0)
    (hb : q + b + 1 ≤ (Y G l x).length ∨ q = 0) :
    (X G l x).length * fall p + (Y G l x).length * fall q ≤
      r * fall (Y G l x).length := by
  have nd : (Y G l x).Nodup := unique l _ g.nd
  have h := fall_count G (W:=l) (r:=r) nd
      (fun i hi j hj ne => g.red i (memY G hi).1 j (memY G hj).1 ne)
  rw [partition G g.nd hx] at h
  have h1 : fall p * (X G l x).length ≤
      S (X G l x) (fun i => fall (degree G.a (Y G l x) i)) := by
    apply lower
    intro i hi
    have hi' := g.redCross hx hi
    exact fall_mono (by omega)
  have h2 : fall q * (Y G l x).length ≤
      S (Y G l x) (fun i => fall (degree G.a (Y G l x) i)) := by
    apply lower
    intro i hi
    have hi' := g.redInside hx hi
    exact fall_mono (by omega)
  rw [Nat.mul_comm] at h1 h2
  omega

end Caps


/-- The source version has no arithmetic truncation or division. -/
def ThreeCounts (d m r b : Nat) : Prop :=
  d * m ≤ b*d + r*m ∧
  (∀ k : Nat, k + 1 + b ≤ m → d * ((k+1)*k) + m * fall k ≤ r * fall m) ∧
  (∀ k : Nat, k + 1 + r ≤ d → m * ((k+1)*k) + d * fall k ≤ b * fall d)

/-- Executable version extends both pair tests by trivial bounds below threshold. -/
abbrev LM (d m r b : Nat) :=
  d*m ≤ b*d + r*m ∧
  d * fall (m-b) + m * fall (m-b-1) ≤ r * fall m ∧
  m * fall (d-r) + d * fall (d-r-1) ≤ b * fall d

theorem Caps.three {G : Colour V} {l : List V} {x : V} {r b : Nat} (g : Caps G l r b)
    (hx : x ∈ l) : ThreeCounts (X G l x).length (Y G l x).length r b := by
  have h := g.crossing hx
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk
    exact g.pairBudget hx (p:=k+1) (q:=k) (Or.inl hk) (Or.inl (by omega))
  · intro k hk
    have he : k + 1 + r ≤ (Y G.flip l x).length := hk
    exact g.flip.pairBudget hx (p:=k+1) (q:=k) (Or.inl he) (Or.inl (by omega))

theorem ThreeCounts.lm {d m r b : Nat} (h : ThreeCounts d m r b) : LM d m r b := by
  refine ⟨h.1, ?_, ?_⟩
  · by_cases he : m ≤ b
    · rw [Nat.sub_eq_zero_of_le he]; simp [fall]
    · have eq : m-b = m-b-1+1 := by omega
      have t := h.2.1 (m-b-1) (by omega)
      rw [← eq] at t
      have ff : fall (m-b) = (m-b) * (m-b-1) := by
        conv => lhs; rw [eq,fall]
        rw [← eq]
      rw [ff]; exact t
  · by_cases he : d ≤ r
    · rw [Nat.sub_eq_zero_of_le he]; simp [fall]
    · have eq : d-r = d-r-1+1 := by omega
      have t := h.2.2 (d-r-1) (by omega)
      rw [← eq] at t
      have ff : fall (d-r) = (d-r) * (d-r-1) := by
        conv => lhs; rw [eq,fall]
        rw [← eq]
      rw [ff]; exact t

theorem Caps.lm {G : Colour V} {l : List V} {x : V} {r b : Nat} (g : Caps G l r b)
    (hx : x ∈ l) : LM (X G l x).length (Y G l x).length r b := (g.three hx).lm

end BiRamsey

#print axioms BiRamsey.fall_identity
#print axioms BiRamsey.fall_mono
#print axioms BiRamsey.Caps.flip
#print axioms BiRamsey.fall_count
#print axioms BiRamsey.Caps.redCross
#print axioms BiRamsey.Caps.redInside
#print axioms BiRamsey.Caps.crossing
#print axioms BiRamsey.Caps.pairBudget
#print axioms BiRamsey.Caps.three
#print axioms BiRamsey.ThreeCounts.lm
#print axioms BiRamsey.Caps.lm
