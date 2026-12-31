import Completion

/- A colour table indexed by a commutative Latin square. No associativity
   is needed. The cancellation field identifies the entries on the diagonal. -/
namespace BiRamsey.Completion
variable {V : Type} [DecidableEq V]

structure Table (L : List V) where
  o : V
  origin : o ∈ L
  op : V → V → V
  comm : ∀ x ∈ L, ∀ y ∈ L, op x y = op y x
  perm : ∀ x ∈ L, (L.map (op x)).Perm L
  axis : ∀ x ∈ L, ∀ y ∈ L, op x y=x ↔ y=o

variable {L : List V} {M : V → V → Nat} {r b m : Nat}
def Table.Pattern (t : Table L) (M : V → V → Nat) :=
  ∀ x ∈ L, ∀ y ∈ L, M (t.op x y) x = M t.o y

omit [DecidableEq V] in
theorem reflection (L : List V) (F : V → V → Nat)
    (sym : ∀ x ∈ L, ∀ y ∈ L, F x y=F y x) :
    ∃ h : Nat, S L (fun x => S L (F x)) = S L (fun x => F x x) + 2*h := by
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons i L ih =>
    obtain ⟨k,h⟩ := ih (fun x hx y hy => sym x (by simp [hx]) y (by simp [hy]))
    refine ⟨k+S L (F i),?_⟩
    have a : S L (fun x => F x i) = S L (F i) :=
      congr (fun x hx => sym x (by simp [hx]) i (by simp))
    simp only [cons,add,h];omega

namespace Table
variable (t : Table L)
omit [DecidableEq V] in
theorem closed {x y : V} (hx : x ∈ L) (hy : y ∈ L) : t.op x y ∈ L :=
  (t.perm x hx).mem_iff.mp (List.mem_map.mpr ⟨y,hy,rfl⟩)

omit [DecidableEq V] in
theorem mapTotal {x : V} (hx : x ∈ L) (f : V → Nat) :
    S L (fun y => f (t.op x y)) = S L f := by
  have h := ((t.perm x hx).map f).sum_nat
  rw [List.map_map] at h;exact h

def contribution (M : V → V → Nat) (d x y : V) :=
  M t.o x * M t.o y * one (t.op x y) d

def diagonal (M : V → V → Nat) (d : V) :=
  S L (fun x => t.contribution M d x x)

theorem convolution (h : t.Pattern M) (nd : L.Nodup) {d : V} (hd : d ∈ L) :
    S L (fun x => S L (t.contribution M d x)) = pair M L t.o d := by
  apply congr;intro x hx
  have he (y : V) (hy : y ∈ L) : t.contribution M d x y =
      (M t.o x * M d x)*one d (t.op x y) := by
    by_cases eq : t.op x y=d
    · subst d;simp [contribution,one,h x hx y hy]
    simp [contribution,one,eq,Ne.symm eq]
  rw [congr he,times,t.mapTotal hx (one d),lone nd hd,Nat.mul_one]

theorem overlapParity (h : t.Pattern M) (nd : L.Nodup) {d : V} (hd : d ∈ L) :
    ∃ k : Nat, pair M L t.o d = t.diagonal M d + 2*k := by
  have sym (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) :
      t.contribution M d x y = t.contribution M d y x := by
    unfold contribution;rw [t.comm _ hx _ hy,Nat.mul_comm (M t.o x)]
  rw [←t.convolution h nd hd]
  exact reflection L _ sym

theorem totalDiagonal {k : Nat} (p : Packing M L k r) :
    S L (t.diagonal M) = k := by
  unfold diagonal
  rw [swap]
  have h (x : V) (hx : x ∈ L) :
      S L (fun d => t.contribution M d x x) = M t.o x := by
    unfold contribution
    rw [times,lone p.nd (t.closed hx hx),Nat.mul_one]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (p.binary t.o x) with e|e <;> rw [e] <;> decide
  rw [congr h];exact p.rows _ t.origin

/-- One unit per nonidentity row must be paid by a diagonal contribution
    or by an overlap deficit when the cap is odd. -/
theorem impossibleOdd (size : L.length=r+b+2*m) (prod : r*b=m^2+1)
    (big : 3≤b) (odd : r%2=1) (p : Packing M L (r+m) r)
    (h : t.Pattern M) : False := by
  have pay (d : V) (hd : d ∈ L) :
      1 ≤ defect M L r t.o d + t.diagonal M d + one t.o d := by
    by_cases eq : d=t.o
    · subst d;simp [one]
    obtain ⟨k,hk⟩ := t.overlapParity h p.nd hd
    have cap := p.cols _ t.origin d hd (Ne.symm eq)
    simp only [defect,one,eq,ite_false]
    omega
  have hi := mono pay
  rw [const,Nat.one_mul,add,add,lone p.nd t.origin,p.defectTotal size prod t.origin,
    t.totalDiagonal p] at hi
  omega

end Table
end BiRamsey.Completion

#print axioms BiRamsey.Completion.reflection
#print axioms BiRamsey.Completion.Table.closed
#print axioms BiRamsey.Completion.Table.mapTotal
#print axioms BiRamsey.Completion.Table.convolution
#print axioms BiRamsey.Completion.Table.overlapParity
#print axioms BiRamsey.Completion.Table.totalDiagonal
#print axioms BiRamsey.Completion.Table.impossibleOdd
