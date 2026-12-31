import TenTests
open Finset LocalCount K4 Km SimpleGraph MooreBand
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g]

lemma externalBound (H : C4Free g) (U : Finset V) (x : V) :
    (∑ y ∈ nb g x, degIn g U y) ≤ U.card + (nb g x).card := by
  have e := turn H (nb g x) U
  rw [e]
  have b : ∑ z ∈ U, degIn g (nb g x) z ≤
      ∑ z ∈ U, (1 + if z=x then (nb g x).card else 0) := by
    apply sum_le_sum
    intro z _
    by_cases eq : z=x
    · subst z;simp [degIn]
    · simpa [eq,degIn] using (oneCommon H eq)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq'] at b
  split at b <;> omega

def Outside (g : V → V → Prop) [DecidableRel g] (S : Finset V) (x : V) :=
  cl g x ∩ (cov g S)ᶜ

variable {n : ℕ}

lemma outside_pair (A : Wide g 13 n) (S : Finset V) (cs : S.card=11)
    {x y : V} (nx : x ∉ S) (ny : y ∉ S) (ne : x ≠ y) :
    (cov g S)ᶜ.card + 1 ≤ n + (Outside g S x ∪ Outside g S y).card := by
  have ct : (insert x (insert y S)).card=13 := by
    rw [card_insert_of_notMem (by simp [ne,nx] : x ∉ insert y S),card_insert_of_notMem ny,cs]
  have big := A _ ct
  have sub : cov g (insert x (insert y S)) ⊆ cov g S ∪ (Outside g S x ∪ Outside g S y) := by
    rw [cov_insert,cov_insert]
    intro z hz
    by_cases t : z ∈ cov g S
    · exact mem_union_left _ t
    have hu := mem_compl.mpr t
    apply mem_union_right
    rcases mem_union.mp hz with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hu⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_union.mp h).resolve_right t,hu⟩)
  have low := card_le_card sub
  have p := card_union_le (cov g S) (Outside g S x ∪ Outside g S y)
  have v := card_compl_add_card (cov g S)
  omega

lemma limited (H : C4Free g) (A : Wide g 13 n) (S : Finset V) (cs : S.card=11)
    (large : n+93 ≤ (cov g S)ᶜ.card) (top : (cov g S)ᶜ.card ≤ 2697) :
    ((cov g S \ S).filter (fun x => degIn g (cov g S)ᶜ x ≤ 47)).card ≤ 57 := by
  let U := (cov g S)ᶜ
  let T := cov g S \ S
  let D := T.filter (fun x => degIn g U x ≤ 47)
  change D.card ≤ 57
  by_contra! bad
  have w : ∀ x ∈ D, (Outside g S x).card ≤ 47 := by
    intro x hx
    have e := (mem_sdiff.mp (mem_filter.mp hx).1).1
    rw [Outside,clr H _ x,ite_eq_right (notMem_compl.mpr e),add_zero]
    exact (mem_filter.mp hx).2
  have sat : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 94 ≤ (Outside g S x ∪ Outside g S y).card := by
    intro x hx y hy ne
    have z := outside_pair A S cs (mem_sdiff.mp (mem_filter.mp hx).1).2
      (mem_sdiff.mp (mem_filter.mp hy).1).2 ne
    omega
  have dis : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (Outside g S x) (Outside g S y) := by
    intro x hx y hy ne
    have := card_union_add_card_inter (Outside g S x) (Outside g S y)
    have := sat x hx y hy ne
    have := w x hx
    have := w y hy
    rw [disjoint_iff_inter_eq_empty,←card_eq_zero] ; omega
  have eq : ∀ x ∈ D, 47 ≤ (Outside g S x).card := by
    intro x hx
    have pos : 0 < (D.erase x).card := by rw [card_erase_of_mem hx];omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    have := sat y h x hx ne
    have := w y h
    have := card_union_le (Outside g S y) (Outside g S x)
    omega
  have h := le_card_biUnion (Outside g S) 47 D dis eq
  have sub : D.biUnion (Outside g S) ⊆ (cov g S)ᶜ := by
    intro z hz
    obtain ⟨_,_,e⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp e).2
  have := card_le_card sub
  omega

lemma cap11 (H : C4Free g) (A : Wide g 13 n) (S : Finset V) (cs : S.card=11)
    (large : n+93 ≤ (cov g S)ᶜ.card) (top : (cov g S)ᶜ.card ≤ 2697) (hn : n ≤ 2582)
    {x : V} (hx : x ∈ (cov g S)ᶜ) (ha : 46 ≤ degIn g (cov g S)ᶜ x) :
    degIn g (cov g S \ S) x ≤ 10 := by
  have p := boundary H S (show x ∉ S from fun h => mem_compl.mp hx (subset_cov _ h))
  by_contra! fail
  have eq : degIn g (cov g S \ S) x = 11 := by omega
  have dj := degree_split H S hx
  let U := (cov g S)ᶜ
  have ns : ∀ y ∈ nb g x, y ∉ S := fun y hy h =>
    mem_compl.mp hx (mem_biUnion.mpr ⟨y,h,mem_cl.mpr (Or.inr (H.symm _ _ (mem_nb.mp hy)))⟩)
  have pair : ∀ y ∈ nb g x, ∀ z ∈ nb g x, y ≠ z →
      2*46 ≤ degIn g U y+degIn g U z+1 := by
    intro y hy z hz ne
    have h := add_pair (s:=11) H A S cs (ns y hy) (ns z hz) ne
    dsimp only at h
    unfold U
    split_ifs at h <;> omega
  have many := pair_total _ _ _ (show 2 ≤ (nb g x).card by omega) pair
  have cap := externalBound H U x
  have b := star (s:=11) H A S cs hx
  dsimp only at b
  rw [dj,eq] at b
  unfold U at many cap
  have endp : degIn g (cov g S)ᶜ x ≤ 48 := by omega
  generalize degIn g (cov g S)ᶜ x = z at ha endp b
  generalize (cov g S)ᶜ.card=L at large b
  have e : z*z+46*48 ≤ (46+48)*z := by nlinarith only [ha,endp]
  have c := Nat.mul_le_mul_left (z+10) large
  nlinarith only [b,c,ha,hn,e]

end OddStep
