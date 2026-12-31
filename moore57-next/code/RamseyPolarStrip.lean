import RamseyC4K3_Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-! Partial fibres of a polarity over an arbitrary finite field.
Every vertex has a certified set of t+1 covered vertices. Two such sets meet at most once. -/
namespace PolarStrip
open Finset

variable {F : Type*} [Field F]
abbrev Point (F : Type*) := Option (F × Option F)
abbrev infP (x : F) : Point F := some (x,none)
abbrev pt (x y : F) : Point F := some (x,some y)

def inc : Point F → Point F → Prop
  | none, none => True
  | none, some (_,none) => True
  | some (_,none), none => True
  | some (x,none), some (y,some _) => x = y
  | some (y,some _), some (x,none) => x = y
  | some (x,some y), some (a,some b) => x*a = y+b
  | _, _ => False

lemma swap {x y : Point F} : inc x y → inc y x := by
  rcases x with _|⟨x,_|a⟩ <;> rcases y with _|⟨y,_|b⟩ <;> simp [inc, mul_comm,add_comm]

def Meet (p q : Point F) := ∀ x y, inc p x → inc q x → inc p y → inc q y → x=y
lemma Meet.symm {p q : Point F} (h : Meet p q) : Meet q p :=
  fun x y a b c d => h x y b a d c
lemma fixed {p q z : Point F} (h : ∀ x, inc p x → inc q x → x = z) : Meet p q :=
  fun x y a b c d => (h x a b).trans (h y c d).symm

lemma origin {q : Point F} (hn : none ≠ q) : Meet none q := by
  rcases q with _|⟨a,_|b⟩
  · exact (hn rfl).elim
  · apply fixed (z:=none)
    rintro (_|⟨i,_|j⟩) <;> simp [inc]
  · apply fixed (z:=infP a)
    rintro (_|⟨i,_|j⟩) <;> simp [inc,infP]

lemma far_line {a b : F} (hne : infP a ≠ infP b) : Meet (infP a) (infP b) := by
  apply fixed (z:=none)
  rintro (_|⟨i,_|j⟩) h₁ h₂
  · rfl
  · exact (show False from h₁).elim
  · have e : a=b := (show a=i from h₁).trans (show b=i from h₂).symm
    exact (hne (congrArg infP e)).elim

lemma line_point (a b c : F) : Meet (infP a) (pt b c) := by
  apply fixed (z:=pt a (b*a-c))
  rintro (_|⟨i,_|j⟩) h₁ h₂
  · exact (show False from h₂).elim
  · exact (show False from h₁).elim
  · change a=i at h₁
    subst i
    change b*a=c+j at h₂
    rw [h₂,add_sub_cancel_left]

lemma affine {a b c d : F} (h : pt a b ≠ pt c d) : Meet (pt a b) (pt c d) := by
  by_cases he : a = c
  · subst c
    apply fixed (z:=infP a)
    rintro (_|⟨i,_|j⟩) h₁ h₂
    · exact (show False from h₁).elim
    · exact congrArg infP (show i=a from h₁)
    · change a*i=b+j at h₁
      change a*i=d+j at h₂
      have e := add_right_cancel (h₁.symm.trans h₂)
      exact (h (congrArg (pt a) e)).elim
  · let t := (b-d)/(a-c)
    apply fixed (z:=pt t (a*t-b))
    rintro (_|⟨i,_|j⟩) h₁ h₂
    · exact (show False from h₁).elim
    · exact (he ((show i=a from h₁).symm.trans (show i=c from h₂))).elim
    · change a*i=b+j at h₁
      change c*i=d+j at h₂
      have hi : i=t := by
        apply (eq_div_iff (sub_ne_zero.mpr he)).mpr
        rw [mul_comm,sub_mul,h₁,h₂]
        ring
      rw [← hi,h₁,add_sub_cancel_left]

lemma meet {a b : Point F} (h : a ≠ b) : Meet a b := by
  rcases a with _|⟨a,_|x⟩ <;> rcases b with _|⟨b,_|y⟩
  · exact (h rfl).elim
  · exact origin h
  · exact origin h
  · exact (origin h.symm).symm
  · exact far_line h
  · exact line_point _ _ _
  · exact (origin h.symm).symm
  · exact (line_point _ _ _).symm
  · exact affine h

abbrev Core (F : Type*) (t : ℕ) := Option (Fin t × Option F)
abbrev Vertex (F : Type*) (t r : ℕ) := Core F t ⊕ Fin r

/-- t complete columns and r points on a separate column. -/
structure Strip (F : Type*) (t r : ℕ) where
  column : Fin t → F
  outside : F
  height : Fin r → F
  col_inj : Function.Injective column
  col_ne : ∀ i, column i ≠ outside
  height_inj : Function.Injective height

namespace Strip
variable {t r : ℕ} (S : Strip F t r)

def val : Vertex F t r → Point F
  | .inl none => none
  | .inl (some (i,u)) => some (S.column i,u)
  | .inr j => pt S.outside (S.height j)

omit [Field F] in
lemma injective : Function.Injective S.val := by
  rintro (_|i) (_|j) h
  · rename_i x y
    rcases x with _|⟨i,u⟩ <;> rcases y with _|⟨j,v⟩ <;> simp [val] at h ⊢
    exact ⟨S.col_inj h.1,h.2⟩
  · rename_i x
    rcases x with _|⟨a,u⟩ <;> simp [val,pt,S.col_ne] at h
  · rename_i x
    rcases x with _|⟨a,u⟩ <;> simp [val,pt,Ne.symm (S.col_ne _)] at h
  · simp [val,pt] at h
    exact congrArg Sum.inr (S.height_inj h)

def row : Vertex F t r → Option (Fin t) → Vertex F t r
  | .inl none, none => .inl none
  | .inl none, some j => .inl (some (j,none))
  | .inl (some (_,none)), none => .inl none
  | .inl (some (i,none)), some j => .inl (some (i,some (S.column j)))
  | .inl (some (i,some _)), none => .inl (some (i,none))
  | .inl (some (i,some b)), some j => .inl (some (j,some (S.column i*S.column j-b)))
  | .inr z, none => .inr z
  | .inr z, some j => .inl (some (j,some (S.outside*S.column j-S.height z)))

lemma row_inj (x : Vertex F t r) : Function.Injective (S.row x) := by
  rcases x with (_|⟨i,_|b⟩)|z <;> rintro (_|s) (_|u) h <;> simp [row] at h ⊢
  all_goals first | exact h | exact h.1 | exact S.col_inj h

lemma incidence (x : Vertex F t r) (i : Option (Fin t)) :
    inc (S.val x) (S.val (S.row x i)) ∨ S.row x i = x := by
  rcases x with (_|⟨a,_|b⟩)|z <;> rcases i with _|j <;> simp [row,val,pt,inc,add_sub_cancel]

lemma core_row (x : Vertex F t r) (i : Option (Fin t)) (y : Vertex F t r) (j : Option (Fin t))
    (hn : x ≠ y) (e : S.row x i = S.row y j) : inc (S.val x) (S.val (S.row x i)) := by
  rcases x with (_|⟨a,_|b⟩)|z <;> rcases i with _|u <;> simp [row,val,pt,inc,add_sub_cancel]
  rcases y with (_|⟨c,_|d⟩)|v <;> rcases j with _|w <;> simp [row] at e
  exact (hn (congrArg Sum.inr e)).elim

def covered (x : Vertex F t r) := Finset.univ.map (⟨S.row x,S.row_inj x⟩ : Option (Fin t) ↪ Vertex F t r)

lemma card_covered (x : Vertex F t r) : (S.covered x).card = t+1 := by
  rw [covered,card_map,card_univ,Fintype.card_option,Fintype.card_fin]

lemma covered_mem {x u : Vertex F t r} (h : u ∈ S.covered x) :
    inc (S.val x) (S.val u) ∨ u = x := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  exact S.incidence x i

lemma covered_both {x y u : Vertex F t r} (hn : x ≠ y) (h : u ∈ S.covered x)
    (h' : u ∈ S.covered y) : inc (S.val x) (S.val u) := by
  obtain ⟨i,_,e⟩ := mem_map.mp h
  obtain ⟨j,_,e'⟩ := mem_map.mp h'
  change S.row x i = u at e
  rw [← e]
  exact S.core_row x i y j hn (e.trans e'.symm)

lemma overlap [DecidableEq F] {x y : Vertex F t r} (hn : x ≠ y) :
    (S.covered x ∩ S.covered y).card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  obtain ⟨ux,uy⟩ := mem_inter.mp hu
  obtain ⟨vx,vy⟩ := mem_inter.mp hv
  exact S.injective (meet (S.injective.ne hn) _ _ (S.covered_both hn ux uy)
    (S.covered_both hn.symm uy ux) (S.covered_both hn vx vy) (S.covered_both hn.symm vy vx))

/-- A common argument for both the full and the punctured strip. -/
theorem count {U : Type*} [Fintype U] [DecidableEq U] {N n t : ℕ}
    (embed : U → Point F) (inj : Function.Injective embed) (L : U → Finset U)
    (cardL : ∀ x, (L x).card = t+1)
    (small : ∀ {x y}, x ≠ y → (L x ∩ L y).card ≤ 1)
    (mem : ∀ {x u}, u ∈ L x → inc (embed x) (embed u) ∨ u = x)
    (order : Fintype.card U = N) (hn : N < n+3*t) : ¬Arrows N n := by
  intro ha
  rcases ha.transfer order.ge (fun x y => x ≠ y ∧ inc (embed x) (embed y))
      (fun x y h => ⟨h.1.symm,swap h.2⟩) (fun _ h => h.1 rfl) with
    ⟨a,b,c,d,-,hac,-,-,hbd,-,e₁,e₂,e₃,e₄⟩|⟨a,b,c,hab,hac,hbc,T,ht,he⟩
  · exact hbd (inj (meet (inj.ne hac) _ _ e₁.2 (swap e₂.2) (swap e₄.2) e₃.2))
  · let A := L a
    let B := L b
    let C := L c
    have h₁ := small hab
    have h₂ := small hac
    have h₃ := small hbc
    have eq : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := union_inter_distrib_right A B C
    have h₄ := card_union_le (A ∩ C) (B ∩ C)
    rw [← eq] at h₄
    have h₅ := card_union_add_card_inter A B
    have h₆ := card_union_add_card_inter (A ∪ B) C
    have big : 3*t ≤ (A ∪ B ∪ C).card := by
      have ea : A.card = t+1 := cardL _
      have eb : B.card = t+1 := cardL _
      have ec : C.card = t+1 := cardL _
      unfold A B C at *
      omega
    have dis : Disjoint T (A ∪ B ∪ C) := by
      rw [Finset.disjoint_left]
      intro u hu h
      obtain ⟨u₁,u₂,u₃,n₁,n₂,n₃⟩ := he u hu
      rw [mem_union,mem_union] at h
      rcases h with (h|h)|h
      · exact n₁ ⟨u₁.symm,(mem h).resolve_right u₁⟩
      · exact n₂ ⟨u₂.symm,(mem h).resolve_right u₂⟩
      · exact n₃ ⟨u₃.symm,(mem h).resolve_right u₃⟩
    have cap := card_le_univ (T ∪ (A ∪ B ∪ C))
    rw [card_union_of_disjoint dis,order] at cap
    omega

include S in
/-- Avoidance on t(q+1)+1+r vertices. -/
theorem avoid [Fintype F] {N n : ℕ}
    (hN : N = t*(Fintype.card F+1)+1+r) (hn : N < n+3*t) : ¬ Arrows N n := by
  classical
  have order : Fintype.card (Vertex F t r) = N := by
    rw [hN]
    simp only [Vertex,Core,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  exact count S.val S.injective S.covered S.card_covered S.overlap S.covered_mem order hn

end Strip
end PolarStrip

namespace PolarStrip

/-- One can always choose t complete fibres and r points of a different fibre. -/
theorem strip_data (F : Type*) [Fintype F] (t r : ℕ)
    (ht : t < Fintype.card F) (hr : r ≤ Fintype.card F) :
    Nonempty (Strip F t r) := by
  let e := (Fintype.equivFin F).symm
  exact ⟨{
    column := fun i => e (Fin.castLE ht.le i)
    outside := e ⟨t,ht⟩
    height := fun j => e (Fin.castLE hr j)
    col_inj := by
      intro x y h
      exact Fin.ext (congrArg (fun z : Fin (Fintype.card F) => z.val) (e.injective h))
    col_ne := by
      intro x h
      have h' : x.val = t := congrArg (fun z : Fin (Fintype.card F) => z.val) (e.injective h)
      exact x.isLt.ne h'
    height_inj := by
      intro x y h
      exact Fin.ext (congrArg (fun z : Fin (Fintype.card F) => z.val) (e.injective h)) }⟩

theorem not_arrows (q t r N n : ℕ) (hq : IsPrimePow q) (ht : t < q) (hr : r ≤ q)
    (ho : N = t*(q+1)+1+r) (hn : N < n+3*t) : ¬ Arrows N n := by
  classical
  obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p j
  let _ : Fintype K := Fintype.ofFinite _
  have es : Fintype.card K = p^j := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p j hj.ne'
  obtain ⟨S⟩ := strip_data K t r (by omega) (by omega)
  exact S.avoid (by rwa [es]) hn

theorem lower_next (k : ℕ) (hk : 5 ≤ k) (hq : IsPrimePow k) :
    ¬ Arrows (k*k) (k*k-3*k+4) := by
  apply not_arrows k (k-1) 0 _ _ hq (by omega) (by omega)
  · obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  · have : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
    omega

theorem strip59 (r : ℕ) (hr : r ≤ 59) :
    ¬ Arrows (3241+r) (3080+r) :=
  not_arrows 59 54 r _ _ (Nat.Prime.isPrimePow (by norm_num)) (by decide) hr
    (by norm_num) (by omega)

#print axioms lower_next
#print axioms strip59

end PolarStrip
