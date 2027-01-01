import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Maximum number of quads

The public results are `conjecture6`, `maximum_eq`, `recursion`, and `best_unique`.

* `Q n` counts quads in a binary initial segment. Zero padding shows that
  the count is independent of the board. Its ordered energy is `H n`.
* The fourth moment gives the change in energy under complementation.
  Flipping every bit identifies the complement of an initial segment with
  another initial segment. Applying this twice yields `H_rec`.
* `upper` proves optimality by induction on size. In the minimum dimension
  the complement has fewer cards. In higher dimension, `high_full` uses
  either the moment bound or a cut with a large level. Both give the
  predecessor bound, and both exclude equality with the current maximum.
* `classify` uses the same decrease in size under complementation to
  construct the affine equivalence, extending it to the ambient board.
-/

set_option maxHeartbeats 1200000
open Finset Module
noncomputable section
namespace EvenQuads
abbrev K := ZMod 2
abbrev Board (d : ℕ) := Fin d → K
open scoped Classical
variable {E : Type} [AddCommGroup E]

/-- Four distinct cards with zero sum, counted without order. -/
def quads (S : Finset E) : ℕ :=
  ((S.powersetCard 4).filter fun T => ∑ x ∈ T, x = 0).card

/-- The largest number of quads on n cards in dimension d. -/
def q (d n : ℕ) : ℕ :=
  (univ.powersetCard n : Finset (Finset (Board d))).sup quads

def M (A B C D : Finset E) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, ∑ w ∈ D, if x+y+z+w = 0 then 1 else 0

def energy (A : Finset E) := M A A A A

variable [Module K E]

lemma twice (x : E) : x + x = 0 := by
  have h : (1 + 1 : K) • x = 0 := by rw [show (1 + 1 : K) = 0 by decide, zero_smul]
  simpa only [add_smul, one_smul] using h

lemma cancel2 (x y : E) : x + y = 0 ↔ x = y := by
  rw [← twice y, add_left_inj]

lemma M_triple (A B C D : Finset E) : M A B C D =
    ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, if x+y+z ∈ D then (1 : ℤ) else 0 := by
  simp only [M,cancel2,sum_ite_eq]

lemma unique_quad {l : Finset E} {x y z : E} (hl : l.card = 4)
    (hs : ∑ w ∈ l, w = 0) (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : l = {x,y,z,x+y+z} := by
  have hy' := mem_erase.mpr ⟨xy.symm,hy⟩
  have hz' := mem_erase.mpr ⟨Ne.symm yz,mem_erase.mpr ⟨Ne.symm xz,hz⟩⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (((l.erase x).erase y).erase z).card = 1 by
    rw [card_erase_of_mem hz',card_erase_of_mem hy',card_erase_of_mem hx,hl])
  have eq := l.sum_erase_add id hx
  rw [← sum_erase_add _ id hy', ← sum_erase_add _ id hz', hw, sum_singleton] at eq
  simp only [id_eq,hs] at eq
  have ew := (cancel2 (x+y+z) w).mp ((show x+y+z+w = w+z+y+x by abel).trans eq)
  rw [ew,← hw,insert_erase hz',insert_erase hy',insert_erase hx]

/-- Each quad contributes 24 orderings. The remaining tuples are accounted
for by first fixing the ordered pair of their first two entries. -/
lemma energy_count (S : Finset E) :
    energy S = 24 * (quads S : ℤ) + 3 * (S.card : ℤ)^2 - 2 * S.card := by
  let P := (S.powersetCard 4).filter fun l => ∑ x ∈ l, x = 0
  have aux (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) :
      (∑ z ∈ S, if x+y+z ∈ S then (1:ℤ) else 0) =
      (if x = y then (S.card:ℤ) - 2 else 0) + 2 +
        ∑ l ∈ P, if (x,y) ∈ l.offDiag then (2:ℤ) else 0 := by
    by_cases xy : x = y
    · subst y
      simp [twice]
    have point (z : E) (hz : z ∈ S) :
        (if x+y+z ∈ S then (1:ℤ) else 0) =
        (if x = z then 1 else 0) + (if y = z then 1 else 0) +
        ∑ l ∈ P, if (x,y) ∈ l.offDiag ∧ z ∈ (l.erase x).erase y then 1 else 0 := by
      by_cases xz : x = z
      · subst z
        rw [show x+y+x = x+x+y by abel,twice,zero_add]
        simp [hy,Ne.symm xy]
      by_cases yz : y = z
      · subst z
        rw [add_assoc,twice,add_zero]
        simp [hx,xy]
      rw [ite_eq_right xz,ite_eq_right yz,zero_add,zero_add]
      have uniq (l) (hl : l ∈ P) (hp : (x,y) ∈ l.offDiag ∧ z ∈ (l.erase x).erase y) :
          l = {x,y,z,x+y+z} := by
        obtain ⟨hl,hs⟩ := mem_filter.mp hl
        obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hp.1
        exact unique_quad (mem_powersetCard.mp hl).2 hs h₁ h₂
          (mem_of_mem_erase (mem_of_mem_erase hp.2)) xy xz yz
      by_cases hw : x+y+z ∈ S
      · have xw : x ≠ x+y+z := by
          rw [add_assoc,ne_eq,eq_comm,add_eq_left,cancel2]; exact yz
        have yw : y ≠ x+y+z := by
          rw [add_comm x y,add_assoc,ne_eq,eq_comm,add_eq_left,cancel2]; exact xz
        have zw : z ≠ x+y+z := by
          rw [ne_eq,eq_comm,add_eq_right,cancel2]; exact xy
        have hm : {x,y,z,x+y+z} ∈ P := by
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
          · exact insert_subset hx (insert_subset hy (insert_subset hz (singleton_subset_iff.mpr hw)))
          · exact card_eq_four.mpr ⟨_,_,_,_,xy,xz,xw,yz,yw,zw,rfl⟩
          · rw [sum_insert (by simp [xy,xz,xw]),sum_insert (by simp [yz,yw]),
                sum_insert (by simp [zw]),sum_singleton,← add_assoc,← add_assoc,twice]
        rw [sum_eq_single_of_mem _ hm, ite_eq_left hw, ite_eq_left (by simp [xy,Ne.symm xz,Ne.symm yz])]
        exact fun l hl hne => ite_eq_right fun hp => hne (uniq l hl hp)
      · rw [ite_eq_right hw]
        symm
        refine sum_eq_zero fun l hl => ite_eq_right fun hp => hw ?_
        have sub := (mem_powersetCard.mp (mem_filter.mp hl).1).1
        rw [uniq l hl hp] at sub
        exact sub (by simp)
    rw [sum_congr rfl point,sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,
        ite_eq_left hx,ite_eq_left hy,ite_eq_right xy,zero_add,sum_comm (s := S) (t := P)]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    by_cases h : (x,y) ∈ l.offDiag
    · obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp h
      obtain ⟨sub,hc⟩ := mem_powersetCard.mp (mem_filter.mp hl).1
      have e : S.filter (· ∈ (l.erase x).erase y) = (l.erase x).erase y := by
        ext a
        simp only [mem_filter,and_iff_right_iff_imp]
        exact fun ha => sub (mem_of_mem_erase (mem_of_mem_erase ha))
      simp only [h,true_and,ite_true,sum_boole,e,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,h₂⟩),
        card_erase_of_mem h₁,hc]
      norm_num
    · simp [h]
  have per (l : Finset E) (hl : l ∈ P) :
      (∑ xy ∈ S ×ˢ S, if xy ∈ l.offDiag then (2:ℤ) else 0) = 24 := by
    have t := mem_powersetCard.mp (mem_filter.mp hl).1
    have e : ((S ×ˢ S).filter (· ∈ l.offDiag)) = l.offDiag := by
      ext p
      simp only [mem_filter,mem_product,mem_offDiag,and_iff_right_iff_imp]
      exact fun h => ⟨t.1 h.1, t.1 h.2.1⟩
    rw [← sum_filter,e,sum_const,offDiag_card,t.2]; norm_num
  rw [energy,M_triple]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, ((if x = y then (S.card:ℤ) - 2 else 0) + 2 +
          ∑ l ∈ P, if (x,y) ∈ l.offDiag then (2:ℤ) else 0) :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => aux x hx y hy
    _ = (S.card : ℤ) * (S.card - 2 : ℤ) + (S.card:ℤ) * (S.card * 2) +
        ∑ xy ∈ S ×ˢ S, ∑ l ∈ P, if xy ∈ l.offDiag then (2:ℤ) else 0 := by
      simp only [sum_product,sum_add_distrib,sum_ite_eq]
      simp; ring
    _ = _ := by
      rw [sum_comm,sum_congr rfl per]
      change _ = 24 * (P.card : ℤ) + _ - _
      simp only [sum_const,nsmul_eq_mul]; ring

@[simp] lemma dim_board (d : ℕ) : finrank K (Board d) = d := by
  simp [Board]

@[simp] lemma card_board (d : ℕ) : Fintype.card (Board d) = 2^d := by
  rw [Module.card_eq_pow_finrank (K := K),dim_board,ZMod.card]

variable {W : Type} [AddCommGroup W] [Module K W]

lemma energy_image [DecidableEq W] (S : Finset E) (g : E →ₗ[K] W)
    (hg : Function.Injective g) (p : W) :
    energy (S.image fun x => g x + p) = energy S := by
  have inj : Function.Injective (fun x => g x + p) := fun _ _ e => hg (add_right_cancel e)
  have aux (x y z w : E) :
      g x+p+(g y+p)+(g z+p)+(g w+p) = 0 ↔ x+y+z+w = 0 := by
    rw [show g x+p+(g y+p)+(g z+p)+(g w+p) = g (x+y+z+w) + (p+p+(p+p)) by
          simp only [map_add]; abel,twice,add_zero,← map_zero g,hg.eq_iff]
  simp only [energy,M,sum_image inj.injOn,aux]

lemma quads_image [DecidableEq W] (S : Finset E) (g : E →ₗ[K] W)
    (hg : Function.Injective g) (p : W) :
    quads (S.image fun x => g x + p) = quads S := by
  have inj : Function.Injective (fun x => g x + p) := fun _ _ e => hg (add_right_cancel e)
  have e := energy_image S g hg p
  rw [energy_count,energy_count,card_image_of_injective S inj] at e
  omega

lemma affine_formula (e : E ≃ᵃ[K] W) (x : E) : e x = e.linear x + e 0 := by
  have h := e.map_vadd (0 : E) x
  change e (x+0) = e.linear x + e 0 at h
  rwa [add_zero] at h

lemma quads_affine [DecidableEq W] (S : Finset E) (e : E ≃ᵃ[K] W) :
    quads (S.image e) = quads S := by
  rw [show (e : E → W) = fun x => e.linear x + e 0 from funext (affine_formula e)]
  exact quads_image S e.linear.toLinearMap e.linear.injective _

/-! Binary initial segments. Padding with zeros and flipping all bits. -/
/-- Binary value, with coordinate zero the least significant bit. -/
def number {d : ℕ} (x : Board d) : ℕ := ∑ i, (x i).val * 2^(i : ℕ)

/-- All cards of binary value strictly below n. -/
def initial (d n : ℕ) : Finset (Board d) := univ.filter fun x => number x < n

@[simp] lemma mem_initial {d n : ℕ} {x : Board d} : x ∈ initial d n ↔ number x < n := by
  simp [initial]

def pad (d : ℕ) : Board d →ₗ[K] Board (d+1) where
  toFun x := Fin.snoc (α := fun _ => K) x 0
  map_add' x y := by
    funext i; cases i using Fin.lastCases <;> simp
  map_smul' a x := by
    funext i; cases i using Fin.lastCases <;> simp

lemma pad_inj (d : ℕ) : Function.Injective (pad d) := by
  intro x y h
  funext i
  simpa [pad] using congrFun h i.castSucc

lemma number_succ {d : ℕ} (x : Board (d+1)) :
    number x = number (d := d) (fun i => x i.castSucc) + (x (Fin.last d)).val * 2^d := by
  simp [number,Fin.sum_univ_castSucc]

lemma initial_pad {d n : ℕ} (hn : n ≤ 2^d) :
    (initial d n).image (pad d) = initial (d+1) n := by
  ext x
  rw [mem_image,mem_initial,number_succ]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [pad] using mem_initial.mp hy
  · intro h
    have hx : x (Fin.last d) = 0 := by
      by_contra ne
      have hp : 1 ≤ (x (Fin.last d)).val := Nat.one_le_iff_ne_zero.mpr (by simpa using ne)
      have := Nat.mul_le_mul_right (2^d) hp
      omega
    refine ⟨fun i => x i.castSucc,mem_initial.mpr (by omega),?_⟩
    funext i; cases i using Fin.lastCases <;> simp [pad,hx]

lemma flip_number {d : ℕ} (x : Board d) :
    number x + number (x + fun _ => 1) + 1 = 2^d := by
  induction d with
  | zero => simp [number]
  | succ d ih =>
    rw [number_succ, number_succ (x + fun _ => 1),pow_succ]
    have bits : ∀ a : K, a.val + (a+1).val = 1 := by decide
    have e := congrArg (· * 2^d) (bits (x (Fin.last d)))
    rw [add_mul,one_mul] at e
    specialize ih (fun i => x i.castSucc)
    simp only [Pi.add_apply] at *
    change number (d := d) (fun i => x i.castSucc) + number (d := d) (fun i => x i.castSucc + 1) + 1 = 2^d at ih
    omega

def flipBits (d : ℕ) : Board d ≃ᵃ[K] Board d :=
  AffineEquiv.vaddConst K (fun _ => 1 : Board d)

lemma flip_initial {d n m : ℕ} (h : n+m = 2^d) :
    (initial d m).image (flipBits d) = (initial d n)ᶜ := by
  ext x
  have e : flipBits d (x + fun _ => 1) = x := by
    change x + (fun _ => 1 : Board d) + (fun _ => 1 : Board d) = x
    rw [add_assoc,twice,add_zero]
  have iff1 : x ∈ (initial d m).image (flipBits d) ↔ x + (fun _ => 1 : Board d) ∈ initial d m := by
    conv => lhs; rw [← e]
    simp only [mem_image,(flipBits d).injective.eq_iff,exists_eq_right]
  rw [iff1,mem_compl,mem_initial,mem_initial]
  have := flip_number x
  omega

lemma card_initial {d n : ℕ} (hn : n ≤ 2^d) : (initial d n).card = n := by
  induction d generalizing n with
  | zero =>
    have h : n = 0 ∨ n = 1 := by rw [pow_zero] at hn; omega
    rcases h with rfl|rfl <;> simp [initial,number]
  | succ d ih =>
    by_cases h : n ≤ 2^d
    · rw [← initial_pad h,card_image_of_injective _ (pad_inj d),ih h]
    let m := 2^(d+1)-n
    have e : n+m = 2^(d+1) := by unfold m; omega
    have hm : m ≤ 2^d := by rw [pow_succ] at e; omega
    have hc := congrArg card (flip_initial e)
    rw [card_image_of_injective _ (flipBits _).injective,← initial_pad hm,
        card_image_of_injective _ (pad_inj d),ih hm,card_compl,card_board] at hc
    have bound := card_le_univ (initial (d+1) n)
    rw [card_board] at bound
    omega

lemma initial_embed {k d n : ℕ} (hk : k ≤ d) (hn : n ≤ 2^k) :
    ∃ g : Board k →ₗ[K] Board d, Function.Injective g ∧
      (initial k n).image g = initial d n := by
  induction d, hk using Nat.le_induction with
  | base => exact ⟨LinearMap.id,Function.injective_id,by simp⟩
  | succ d hd ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨(pad d).comp g,(pad_inj d).comp hg,?_⟩
    rw [LinearMap.coe_comp,← image_image,e,initial_pad (hn.trans (Nat.pow_le_pow_right (by decide) hd))]

def Q (n : ℕ) := quads (initial n n)
def H (n : ℕ) : ℤ := 24 * (Q n : ℤ) + 3 * (n:ℤ)^2 - 2 * n

lemma Q_eq {d n : ℕ} (hn : n ≤ 2^d) : quads (initial d n) = Q n := by
  have step {k j : ℕ} (hk : k ≤ j) (h : n ≤ 2^k) :
      quads (initial j n) = quads (initial k n) := by
    obtain ⟨g,hg,e⟩ := initial_embed hk h
    simpa [e] using quads_image (initial k n) g hg 0
  rcases le_total n d with h|h
  · exact step h (Nat.lt_two_pow_self.le)
  · exact (step h hn).symm

lemma H_eq {d n : ℕ} (hn : n ≤ 2^d) : energy (initial d n) = H n := by
  rw [energy_count,Q_eq hn,card_initial hn,H]

/-! The two even moments on the dual space. -/
def wt (i : K) : ℤ := if i = 0 then 1 else -1
lemma wt_mul : ∀ a b : K, wt a * wt b = wt (a+b) := by decide

def Z (S : Finset E) (g : Dual K E) : ℤ := ∑ x ∈ S, wt (g x)

section
variable [Fintype E]

local instance dualFintype : Fintype (Dual K E) :=
  Fintype.ofInjective (fun g : Dual K E => (g : E → K)) (fun _ _ h => DFunLike.ext' h)

lemma orth (x : E) : (∑ g : Dual K E, wt (g x)) =
    (Fintype.card E : ℤ) * (if x = 0 then 1 else 0) := by
  by_cases hx : x = 0
  · have e : Fintype.card (Dual K E) = Fintype.card E := by
      rw [Module.card_eq_pow_finrank (K := K), Subspace.dual_finrank_eq,
        Module.card_eq_pow_finrank (K := K) (V := E)]
    simp [hx,wt,e]
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hx
  have shift : (∑ g : Dual K E, wt (g x + f x)) = ∑ g : Dual K E, wt (g x) :=
    Equiv.sum_comp (Equiv.addRight f) (fun g => wt (g x))
  have hh : ∀ i : K, wt (i+1) = -wt i := by decide
  simp only [hf,hh,sum_neg_distrib] at shift
  rw [ite_eq_right hx]; linarith

lemma moment₂ (S : Finset E) :
    (∑ g ∈ univ.erase (0 : Dual K E), (Z S g)^2) =
      (Fintype.card E : ℤ) * S.card - (S.card:ℤ)^2 := by
  have aux (g : Dual K E) : Z S g ^ 2 = ∑ x ∈ S, ∑ y ∈ S, wt (g (x+y)) := by
    simp only [sq,Z,sum_mul]
    simp only [mul_sum,wt_mul,map_add]
  have h : (∑ g : Dual K E, Z S g ^ 2) = ∑ x ∈ S, ∑ y ∈ S, ∑ g : Dual K E, wt (g (x+y)) := by
    simp_rw [aux]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  rw [sum_erase_eq_sub (mem_univ _),h]
  simp only [orth,cancel2,← mul_sum,sum_ite_eq]
  simp [Z,wt]

lemma moment₄ (S : Finset E) :
    (∑ g ∈ univ.erase (0 : Dual K E), (Z S g)^4) =
      (Fintype.card E : ℤ) * energy S - (S.card:ℤ)^4 := by
  have aux (g : Dual K E) : Z S g ^ 4 =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ w ∈ S, wt (g (x+y+z+w)) := by
    rw [show Z S g ^ 4 = Z S g * Z S g * Z S g * Z S g by ring]
    simp only [Z,map_add,← wt_mul,← mul_sum,← sum_mul]
  have h : (∑ g : Dual K E, Z S g ^ 4) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ w ∈ S, ∑ g : Dual K E, wt (g (x+y+z+w)) := by
    simp_rw [aux]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  rw [sum_erase_eq_sub (mem_univ _),h]
  simp only [orth,← mul_sum,energy,M]
  simp [Z,wt]

lemma complement [DecidableEq E] (A : Finset E) :
    energy A = energy Aᶜ + ((A.card:ℤ) - Aᶜ.card) * ((A.card:ℤ)^2 + (Aᶜ.card:ℤ)^2) := by
  have eq : (∑ g ∈ univ.erase (0 : Dual K E), Z A g ^ 4) =
      ∑ g ∈ univ.erase (0 : Dual K E), Z Aᶜ g ^ 4 := by
    refine sum_congr rfl fun g hg => ?_
    have ne := (mem_erase.mp hg).1
    obtain ⟨x,hx⟩ : ∃ x, g x ≠ 0 := by
      by_contra! hn
      exact ne (LinearMap.ext hn)
    have shift : (∑ y : E, wt (g (y+x))) = ∑ y : E, wt (g y) :=
      Equiv.sum_comp (Equiv.addRight x) (fun y => wt (g y))
    simp only [map_add,← wt_mul,← sum_mul,show wt (g x) = -1 by simp [wt,hx]] at shift
    have e : Z A g + Z Aᶜ g = 0 := by
      rw [Z,Z,← sum_union disjoint_compl_right,union_compl]
      linarith
    rw [eq_neg_of_add_eq_zero_left e]; ring
  rw [moment₄,moment₄] at eq
  have hc : (Fintype.card E:ℤ) = A.card + (Aᶜ.card:ℤ) := by
    exact_mod_cast (show Fintype.card E = A.card + Aᶜ.card by
      rw [← card_union_of_disjoint disjoint_compl_right,union_compl,card_univ])
  apply mul_left_cancel₀ (show (Fintype.card E:ℤ) ≠ 0 by positivity)
  rw [hc] at eq ⊢
  linarith
end

lemma H_compl {d n m : ℕ} (h : n+m = 2^d) :
    H n = H m + ((n:ℤ) - m) * ((n:ℤ)^2 + (m:ℤ)^2) := by
  have hn : n ≤ 2^d := by omega
  have hm : m ≤ 2^d := by omega
  have eq := complement (initial d n)
  have e := quads_affine (initial d m) (flipBits d)
  rw [flip_initial h,Q_eq hm] at e
  have ec : (initial d n)ᶜ.card = m := by
    rw [card_compl,card_board,card_initial hn]; omega
  rw [H_eq hn,card_initial hn,energy_count,ec,e] at eq
  exact eq

lemma H_rec {j h t : ℕ} (hj : h = 2^j) (ht : t ≤ h) :
    H (h+t) = (h:ℤ)^3 + 6*h*(t:ℤ)^2 + H t := by
  have e := H_compl (d := j+1) (n := h+t) (m := h-t) (by rw [pow_succ]; omega)
  have f := H_compl (d := j) (n := t) (m := h-t) (by omega)
  rw [Nat.cast_add,Nat.cast_sub ht] at e
  rw [Nat.cast_sub ht] at f
  linarith

/-! Cuts and their mixed term. -/
omit [Module K E] in
lemma energy_union [DecidableEq E] {A B : Finset E} (h : Disjoint A B) :
    energy (A ∪ B) = energy A + energy B + 4*M A A A B + 4*M B B B A + 6*M B B A A := by
  have sw (U V X Y : Finset E) : M U V X Y = M V U X Y := by
    unfold M; rw [sum_comm]; simp only [add_comm]
  have sw₂ (U V X Y : Finset E) : M U V X Y = M U X V Y := by
    unfold M
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    rw [add_right_comm x y z]
  have sw₃ (U V X Y : Finset E) : M U V X Y = M U V Y X := by
    unfold M
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
    rw [add_right_comm (x+y) z w]
  have expand (C D F : Finset E) :
      M (A ∪ B) C D F = M A C D F + M B C D F ∧
      M C (A ∪ B) D F = M C A D F + M C B D F ∧
      M C D (A ∪ B) F = M C D A F + M C D B F ∧
      M C D F (A ∪ B) = M C D F A + M C D F B := by
    simp only [M,sum_union h,sum_add_distrib,and_self]
  simp only [energy,fun C D F => (expand C D F).1,fun C D F => (expand C D F).2.1,
    fun C D F => (expand C D F).2.2.1,fun C D F => (expand C D F).2.2.2]
  simp only [sw A B,sw₂ _ A B,sw₃ _ _ A B]
  ring

def level (S : Finset E) (g : Dual K E) (v : K) := S.filter (fun x => g x = v)

lemma cut (S : Finset E) (g : Dual K E) (v : K) :
    let A := level S g v
    let B := level S g (v+1)
    S.card = A.card + B.card ∧ energy S = energy A + energy B + 6*M B B A A ∧
    Z S g = wt v * ((A.card:ℤ) - B.card) := by
  intro A B
  have ha : ∀ x ∈ A, g x = v := fun _ hx => (mem_filter.mp hx).2
  have hb : ∀ x ∈ B, g x = v+1 := fun _ hx => (mem_filter.mp hx).2
  have ne : v ≠ v+1 := (by decide : ∀ i : K, i ≠ i+1) v
  have e : S = A ∪ B := by
    ext x
    have vals : ∀ i j : K, i = j ∨ i = j+1 := by decide
    simp only [A,B,level,mem_union,mem_filter,← and_or_left,vals,and_true]
  have dis := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ A → x ∈ B → False from
    fun x hx hy => ne ((ha x hx).symm.trans (hb x hy)))
  have diff {C D : Finset E} {i j : K} (hc : ∀ x ∈ C, g x = i)
      (hd : ∀ x ∈ D, g x = j) (h : i ≠ j) : M C C C D = 0 := by
    rw [M_triple]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => sum_eq_zero fun z hz =>
      ite_eq_right fun hm => h ?_
    have he := hd _ hm
    rwa [map_add,map_add,hc x hx,hc y hy,hc z hz,twice,zero_add] at he
  rw [e,card_union_of_disjoint dis,energy_union dis,diff ha hb ne,diff hb ha ne.symm]
  refine ⟨rfl,by ring,?_⟩
  have hh : ∀ i : K, wt (i+1) = -wt i := by decide
  rw [Z,sum_union dis,sum_congr rfl (fun x hx => congrArg wt (ha x hx)),
    sum_congr (s₁ := B) rfl (fun x hx => congrArg wt (hb x hx)),hh,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  ring

/-- For a nonzero difference, at most h + 2(s - 1) ordered pairs in A
realize it. When s = 1, translation by that difference cannot preserve A,
since the sum of an odd number of vectors would change. -/
lemma mixed_bound {A B : Finset E} {h s : ℕ} (hc : A.card = h+s)
    (he : ∃ u, h = u+u) (hs : 1 ≤ s) :
    M B B A A ≤ (A.card:ℤ)*B.card + (h + 2*((s:ℤ)-1)) * B.card * ((B.card:ℤ)-1) := by
  let m : ℤ := h + 2*((s:ℤ)-1)
  have aux (x y : E) : (∑ z ∈ A, if x+y+z ∈ A then (1:ℤ) else 0) ≤
      m + (if x = y then (A.card:ℤ)-m else 0) := by
    by_cases e : x = y
    · subst y; simp [twice]
    rw [ite_eq_right e,add_zero,sum_boole]
    have hle := card_filter_le A (fun z => x+y+z ∈ A)
    by_cases one : s = 1
    · have lt : (A.filter fun z => x+y+z ∈ A).card < A.card := by
        by_contra! hn
        have eq := eq_of_subset_of_card_le (filter_subset (fun z => x+y+z ∈ A) A) hn
        have sub : A.image (fun z => x+y+z) ⊆ A := by
          intro z hz
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
          exact (mem_filter.mp (show w ∈ A.filter (fun z => x+y+z ∈ A) by rwa [eq])).2
        have hi : Function.Injective (fun z : E => x+y+z) := fun _ _ h => add_left_cancel h
        have eq' := eq_of_subset_of_card_le sub (card_image_of_injective A hi).ge
        have u := sum_image (s := A) (f := id) hi.injOn
        rw [eq'] at u
        obtain ⟨k,hk⟩ := he
        change (∑ z ∈ A, z) = ∑ z ∈ A, (x+y+z) at u
        rw [sum_add_distrib,sum_const,hc,hk,one,add_smul,add_smul,one_smul,twice,zero_add] at u
        exact e ((cancel2 _ _).mp (by exact (add_right_cancel (u.symm.trans (zero_add _).symm))))
      unfold m; omega
    · unfold m; omega
  rw [M_triple]
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => aux x y) ?_
  simp only [sum_add_distrib,sum_ite_eq]
  simp [m]; linarith

def dim (S : Finset E) : ℕ := finrank K (vectorSpan K (S : Set E))

lemma dim_le {S : Finset E} {p : E} (hp : p ∈ S) {U : Submodule K E} [FiniteDimensional K E]
    (h : ∀ x ∈ S, x - p ∈ U) : dim S ≤ finrank K U := by
  apply Submodule.finrank_mono
  rw [vectorSpan_eq_span_vsub_set_right K (show p ∈ (S : Set E) from hp)]
  exact Submodule.span_le.mpr fun _ ⟨x,hx,e⟩ => e ▸ h x hx

lemma pullback [Fintype E] [DecidableEq E] {S : Finset E} {p : E} (hp : p ∈ S)
    (U : Submodule K E) (h : ∀ x ∈ S, x - p ∈ U) :
    ∃ A : Finset (Board (finrank K U)), A.card = S.card ∧ energy A = energy S ∧ dim S ≤ dim A ∧
      ∃ (g : Board (finrank K U) →ₗ[K] E) (p : E), Function.Injective g ∧ A.image (fun x => g x+p) = S := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (dim_board (finrank K U) : finrank K (Board (finrank K U)) = finrank K U)
  let g := U.subtype.comp e.toLinearMap
  have hg : Function.Injective g := U.subtype_injective.comp e.injective
  let A := univ.filter (fun x => g x + p ∈ S)
  have he : A.image (fun x => g x + p) = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y-p,h y hy⟩
      have eq : g x + p = y := by
        change (e x : E) + p = y
        rw [hx]; exact sub_add_cancel y p
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hy⟩,eq⟩
  have hi : Function.Injective (fun x => g x + p) := fun _ _ h => hg (add_right_cancel h)
  refine ⟨A, (card_image_of_injective A hi).symm.trans (congrArg card he),
    (energy_image A g hg p).symm.trans (congrArg energy he), ?_,g,p,hg,he⟩
  let D := vectorSpan K (A : Set (Board (finrank K U)))
  have le : dim S ≤ finrank K (D.map g) := by
    apply dim_le hp
    intro x hx
    rw [← he] at hp hx
    obtain ⟨a,ha,ea⟩ := mem_image.mp hx
    obtain ⟨b,hb,eb⟩ := mem_image.mp hp
    refine ⟨a-b, vsub_mem_vectorSpan K (s := (A : Set (Board (finrank K U)))) ha hb, ?_⟩
    rw [← eb,← ea,map_sub]; abel
  exact le.trans (Submodule.finrank_map_le _ _)

lemma realize [Fintype E] [DecidableEq E] {S : Finset E} (hs : S.Nonempty) :
    ∃ A : Finset (Board (dim S)), A.card = S.card ∧ energy A = energy S ∧ dim S ≤ dim A ∧
      ∃ (g : Board (dim S) →ₗ[K] E) (p : E), Function.Injective g ∧ A.image (fun x => g x+p) = S := by
  obtain ⟨p,hp⟩ := hs
  exact pullback hp _ fun _ hx => vsub_mem_vectorSpan K (s := (S : Set E)) hx hp

lemma dim_level [Fintype E] {j : ℕ} (d : finrank K E = j+1)
    (g : Dual K E) (hg : g ≠ 0) (v : K) (S : Finset E)
    (h : ∀ x ∈ S, g x = v) : dim S ≤ j := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [dim,coe_empty,vectorSpan_empty,finrank_bot]; exact Nat.zero_le _
  obtain ⟨p,hp⟩ := hs
  have he := Dual.finrank_ker_add_one_of_ne_zero hg
  have : finrank K g.ker = j := by omega
  rw [← this]
  apply dim_le hp
  intro x hx
  rw [LinearMap.mem_ker, map_sub, h x hx, h p hp, sub_self]

attribute [local instance] dualFintype

lemma balanced [Fintype E] (S : Finset E) {h t : ℕ} (hn : S.card = h+t)
    (_ht : t ≤ h) (hv : 4*h ≤ Fintype.card E)
    (hb : ∀ (g : Dual K E), g ≠ 0 → ∀ i, (level S g i).card ≤ h) :
    energy S ≤ (h:ℤ)^3 + h*(t:ℤ)^2 + 2*(t:ℤ)^3 := by
  have e : (∑ g ∈ univ.erase (0 : Dual K E), Z S g ^ 4) ≤
      ((h:ℤ)-t)^2 * ∑ g ∈ univ.erase (0 : Dual K E), Z S g ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    have hne := (mem_erase.mp hg).1
    obtain ⟨hc,_,hz⟩ := cut S g 0
    have hi := hb g hne 0
    have hj := hb g hne (0+1)
    rw [show wt 0 = 1 by decide,one_mul] at hz
    have l : -((h:ℤ)-t) ≤ Z S g := by omega
    have r : Z S g ≤ (h:ℤ)-t := by omega
    have le : Z S g ^ 2 ≤ ((h:ℤ)-t)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ (h:ℤ)-t + Z S g by omega)]
    linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg (Z S g))]
  rw [moment₄,moment₂,hn,Nat.cast_add] at e
  have v : 4*(h:ℤ) ≤ Fintype.card E := by exact_mod_cast hv
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card E:ℤ) by positivity)
  linarith only [e,mul_le_mul_of_nonneg_right v (show 0 ≤ (t:ℤ)*(h+(t:ℤ))^2 by positivity)]

lemma Q_diff {j h t : ℕ} (hj : h = 2^j) (ht : t ≤ h) :
    24*(Q (h+t):ℤ) = (h:ℤ)*(h-1:ℤ)*(h-2:ℤ) + 6*h*t*(t-1:ℤ) + 24*(Q t:ℤ) := by
  have e := H_rec hj ht
  unfold H at e
  rw [Nat.cast_add] at e
  linarith

omit [Module K E] in
lemma good_subset {A B : Finset E} (h : A ⊆ B) :
    ((A.powersetCard 4).filter fun l => ∑ x ∈ l, x = 0) ⊆
      ((B.powersetCard 4).filter fun l => ∑ x ∈ l, x = 0) := by
  intro l hl
  obtain ⟨hm,e⟩ := mem_filter.mp hl
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans h,hc⟩,e⟩

lemma Q_mono {a b : ℕ} (h : a ≤ b) : Q a ≤ Q b := by
  have hb : b ≤ 2^b := Nat.lt_two_pow_self.le
  rw [← Q_eq (h.trans hb),← Q_eq hb]
  exact card_le_card (good_subset fun _ hx => mem_initial.mpr ((mem_initial.mp hx).trans_le h))

lemma loss_balanced {j h t : ℕ} (hj : h = 2^j) (ht : t ≤ h) (hp : 1 ≤ t)
    (S : Finset E) (hc : S.card = h+t)
    (he : energy S ≤ (h:ℤ)^3 + h*(t:ℤ)^2 + 2*(t:ℤ)^3) :
    quads S < Q (h+t-1) := by
  have hi := H_rec (t := t-1) hj (by omega)
  have nn : 0 ≤ H (t-1) := by
    rw [← H_eq (d := j) (show t-1 ≤ 2^j by omega)]
    unfold energy M
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split <;> decide
  rw [Nat.cast_sub hp,Nat.cast_one] at hi
  rw [energy_count,hc,Nat.cast_add] at he
  rw [show h+t-1 = h+(t-1) by omega]
  unfold H at hi
  rw [Nat.cast_add,Nat.cast_sub hp,Nat.cast_one] at hi
  have ht' : (t:ℤ) ≤ h := by exact_mod_cast ht
  have hp' : (1:ℤ) ≤ t := by exact_mod_cast hp
  have a := mul_le_mul_of_nonneg_right ht' (sq_nonneg (t:ℤ))
  have b := mul_nonneg (Int.natCast_nonneg h) (sq_nonneg ((t:ℤ)-2))
  have : (quads S:ℤ) < Q (h+(t-1)) := by
    unfold H at nn
    rw [Nat.cast_sub hp,Nat.cast_one] at nn
    linarith only [hi,nn,he,hp',a,b]
  exact_mod_cast this

def Upper (n : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Board d)), A.card = n → quads A ≤ Q n

def quadSets (U : Finset E) := (U.powersetCard 4).filter fun l => ∑ x ∈ l, x = 0

omit [Module K E] in
lemma quadSets_spec {A l : Finset E} (h : l ∈ quadSets A) : l ⊆ A ∧ l.card = 4 :=
  mem_powersetCard.mp (mem_filter.mp h).1

omit [Module K E] in
lemma join_ineq [DecidableEq E] {A B : Finset E} (he : A ∩ B = {0}) :
    quads A + quads B ≤ quads (A ∪ B) := by
  let P := @quadSets E _
  have hd : Disjoint (P A) (P B) := by
    refine disjoint_left.mpr fun l hl hr => ?_
    obtain ⟨sa,ca⟩ := quadSets_spec hl
    have sb := (quadSets_spec hr).1
    have h := card_le_card (subset_inter sa sb)
    rw [he,card_singleton,ca] at h
    omega
  rw [show quads A + quads B = (P A ∪ P B).card from (card_union_of_disjoint hd).symm]
  exact card_le_card (union_subset (good_subset subset_union_left) (good_subset subset_union_right))

/-- Put two initial segments on the axes of a product so that they share
exactly the origin. Only the induction bound at size s + b - 1 is used. -/
lemma join_Q {s b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) (ih : Upper (s+b-1)) :
    Q s + Q b ≤ Q (s+b-1) := by
  let X := Board s × Board b
  let f := LinearMap.inl K (Board s) (Board b)
  let g := LinearMap.inr K (Board s) (Board b)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have hg : Function.Injective g := fun _ _ e => congrArg Prod.snd e
  let A := (initial s s).image f
  let B := (initial b b).image g
  have hA : A.card = s := (card_image_of_injective _ hf).trans (card_initial Nat.lt_two_pow_self.le)
  have hB : B.card = b := (card_image_of_injective _ hg).trans (card_initial Nat.lt_two_pow_self.le)
  have qa : quads A = Q s := by simpa [A,Q] using quads_image (initial s s) f hf 0
  have qb : quads B = Q b := by simpa [B,Q] using quads_image (initial b b) g hg 0
  have he : A ∩ B = {0} := by
    ext x
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨ha,hb'⟩
      obtain ⟨y,_,rfl⟩ := mem_image.mp ha
      obtain ⟨z,_,e⟩ := mem_image.mp hb'
      have h := congrArg Prod.fst e.symm
      exact Prod.ext h rfl
    · rintro rfl
      exact ⟨mem_image.mpr ⟨0,by simp [number]; omega,map_zero f⟩,
        mem_image.mpr ⟨0,by simp [number]; omega,map_zero g⟩⟩
  have hc : (A ∪ B).card = s+b-1 := by
    have h := card_union_add_card_inter A B
    rw [he,card_singleton,hA,hB] at h
    omega
  have hh := join_ineq he
  obtain ⟨u⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (dim_board (finrank K X) : finrank K (Board (finrank K X)) = finrank K X)
  have le := ih _ ((A ∪ B).image u.symm) ((card_image_of_injective _ u.symm.injective).trans hc)
  have eq := quads_image (A ∪ B) u.symm.toLinearMap u.symm.injective 0
  simp only [add_zero,LinearEquiv.coe_coe] at eq
  rw [eq] at le
  rw [← qa,← qb]
  exact hh.trans le

lemma loss_cut {j h s b : ℕ} (hj : h = 2^j) (he : ∃ u, h = u+u)
    (hs : 1 ≤ s) (hb : 1 ≤ b) (ht : s+b ≤ h)
    (S A B : Finset E) (ha : A.card = h+s) (hc : B.card = b)
    (hn : S.card = h+(s+b)) (e : energy S = energy A + energy B + 6*M B B A A)
    (ua : quads A ≤ Q (h+s)) (ub : quads B ≤ Q b) (uj : Upper (s+b-1)) :
    quads S ≤ Q (h+(s+b)-1) := by
  have join := join_Q hs hb uj
  have a : (quads A:ℤ) ≤ Q (h+s) := by exact_mod_cast ua
  have c : (quads B:ℤ) ≤ Q b := by exact_mod_cast ub
  have l : (Q s:ℤ) + Q b ≤ Q (s+b-1) := by exact_mod_cast join
  have bound := mixed_bound (B := B) ha he hs
  rw [ha,hc,Nat.cast_add] at bound
  simp only [energy_count,ha,hc,hn,Nat.cast_add] at e
  have u := Q_diff hj (show s ≤ h by omega)
  have v := Q_diff hj (show s+b-1 ≤ h by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ s+b),Nat.cast_add,Nat.cast_one] at v
  have nn : 0 ≤ ((s:ℤ)-1)*(b-1:ℤ)*(h-b:ℤ) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  rw [show h+(s+b)-1 = h+(s+b-1) by omega]
  have : (quads S:ℤ) ≤ Q (h+(s+b-1)) := by linarith only [a,c,l,bound,e,u,v,nn]
  exact_mod_cast this

lemma Q_strict {j h t : ℕ} (hj : h = 2^j) (ht : t ≤ h) (hp : 2 ≤ t) :
    Q (h+t-1) < Q (h+t) := by
  have a := Q_diff hj ht
  have b := Q_diff (t := t-1) hj (by omega)
  rw [Nat.cast_sub (show 1 ≤ t by omega),Nat.cast_one] at b
  have c : (Q (t-1):ℤ) ≤ Q t := by exact_mod_cast Q_mono (Nat.sub_le t 1)
  have e : 0 < (h:ℤ)*(t-1:ℤ) := mul_pos (by omega) (by omega)
  rw [show h+t-1 = h+(t-1) by omega]
  have : (Q (h+(t-1)):ℤ) < Q (h+t) := by linarith only [a,b,c,e]
  exact_mod_cast this

/-! Induction on size. In dimension above the minimum, even the predecessor
bound holds. In the minimum dimension complementation reduces the size. -/

lemma high_full {d j n t : ℕ} (hd : j+1 < d) (ht : 1 ≤ t) (hu : t ≤ 2^j)
    (hn : n = 2^j+t) (S : Finset (Board d)) (hc : S.card = n) (full : d ≤ dim S)
    (ih : ∀ m < n, Upper m) :
    quads S ≤ Q (n-1) ∧ quads S < Q n := by
  by_cases small : ∀ g : Dual K (Board d), g ≠ 0 → ∀ i, (level S g i).card ≤ 2^j
  · have hv : 4*2^j ≤ Fintype.card (Board d) := by
      rw [card_board]
      have u : (2:ℕ)^(j+2) ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
      rw [pow_succ,pow_succ] at u; omega
    have he := balanced S (hc.trans hn) hu hv small
    have l := loss_balanced rfl hu ht S (hc.trans hn) he
    rw [hn]
    exact ⟨l.le,l.trans_le (Q_mono (Nat.sub_le _ _))⟩
  push Not at small
  obtain ⟨g,hg,v,hv⟩ := small
  let A := level S g v
  let B := level S g (v+1)
  have big : 2^j < A.card := hv
  obtain ⟨ce,ee,_⟩ := cut S g v
  change S.card = A.card + B.card at ce
  have hb : 1 ≤ B.card := by
    by_contra! bad
    have ha := eq_of_subset_of_card_le (show A ⊆ S from filter_subset _ _) (by omega)
    have dl := dim_level (j := d-1) (E := Board d) (by rw [dim_board]; omega) g hg v S
      (fun x hx => (mem_filter.mp (show x ∈ A by rwa [ha])).2)
    omega
  let s := A.card-2^j
  have hs : 1 ≤ s := by unfold s; omega
  have ha : A.card = 2^j+s := by unfold s; omega
  have he : ∃ u : ℕ, 2^j = u+u := by
    cases j with
    | zero => rw [pow_zero] at hu; omega
    | succ i => exact ⟨2^i,by rw [pow_succ]; omega⟩
  have l := loss_cut (j := j) rfl he hs hb (by omega) S A B ha rfl (by omega) ee
    (ih _ (by omega) d A ha) (ih _ (by omega) d B rfl) (ih _ (by omega))
  rw [show 2^j+(s+B.card) = n by omega] at l
  have st := Q_strict rfl hu (by omega : 2 ≤ t)
  rw [← hn] at st
  exact ⟨l,l.trans_lt st⟩

lemma high {d k n : ℕ} (hn : 1 ≤ n) (hk : IsLeast {i : ℕ | n ≤ 2^i} k)
    (S : Finset (Board d)) (hc : S.card = n) (hd : k < dim S)
    (ih : ∀ m < n, Upper m) :
    quads S ≤ Q (n-1) ∧ quads S < Q n := by
  have hkn : n ≤ 2^k := hk.1
  cases k with
  | zero =>
    have he : S.card ≤ 1 := by simpa [hc] using hkn
    rw [dim,vectorSpan_of_subsingleton K (card_le_one_iff_subsingleton.mp he),finrank_bot] at hd
    omega
  | succ j =>
    have hl : 2^j < n := by
      by_contra! h
      exact Nat.not_succ_le_self j (hk.2 h)
    rw [pow_succ] at hkn
    obtain ⟨A,ha,e,full,_⟩ := realize (S := S) (card_pos.mp (by omega))
    rw [energy_count,energy_count,ha] at e
    rw [show quads S = quads A by omega]
    exact high_full (t := n-2^j) hd (by omega) (by omega) (by omega) A (ha.trans hc) full ih

lemma least_dimension {d n : ℕ} (h : n ≤ 2^d) : ∃ k, IsLeast {i : ℕ | n ≤ 2^i} k := by
  have e : ∃ i : ℕ, n ≤ 2^i := ⟨d,h⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ hi => Nat.find_min' e hi⟩

lemma smaller {k n : ℕ} (hk : IsLeast {i : ℕ | n ≤ 2^i} k) (hn : 1 ≤ n) :
    2^k-n < n := by
  cases k with
  | zero => simp; omega
  | succ j =>
    have hl : 2^j < n := by
      by_contra! h
      exact Nat.not_succ_le_self j (hk.2 h)
    rw [pow_succ]; omega

lemma compare_compl {k n : ℕ} (A : Finset (Board k)) (ha : A.card = n) :
    (quads A:ℤ) - Q n = (quads Aᶜ:ℤ) - Q (2^k-n) := by
  have h : n ≤ 2^k := by simpa [ha] using card_le_univ A
  have e := complement A
  rw [energy_count,energy_count,card_compl,card_board,ha] at e
  have u := H_compl (d := k) (n := n) (m := 2^k-n) (by omega)
  unfold H at u
  linarith

lemma min_dim {d k n : ℕ} (hk : IsLeast {i : ℕ | n ≤ 2^i} k)
    {S : Finset (Board d)} (hc : S.card = n) (hd : dim S ≤ k) (hs : S.Nonempty) :
    dim S = k := by
  obtain ⟨A,ha,_⟩ := realize hs
  refine le_antisymm hd (hk.2 ?_)
  change n ≤ 2^(dim S)
  simpa only [ha,hc,card_board] using card_le_univ A

lemma upper (n : ℕ) : Upper n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d S hc
    rcases S.eq_empty_or_nonempty with rfl|hs
    · have z := energy_count (∅ : Finset (Board d))
      simp [energy,M] at z
      omega
    have hn : 1 ≤ n := hc ▸ card_pos.mpr hs
    obtain ⟨k,hk⟩ := least_dimension (d := n) (n := n) Nat.lt_two_pow_self.le
    rcases lt_or_ge k (dim S) with hd|hd
    · exact (high hn hk S hc hd ih).2.le
    have eq := min_dim hk hc hd hs
    obtain ⟨A,ha,e,_⟩ := realize hs
    subst k
    have ca := ha.trans hc
    have cc := ih _ (smaller hk hn) _ Aᶜ (by rw [card_compl,card_board,ca])
    have hh := compare_compl A ca
    rw [energy_count,energy_count,ha] at e
    omega

lemma q_eq {d n : ℕ} (h : n ≤ 2^d) : q d n = Q n := by
  refine le_antisymm (Finset.sup_le fun S hs => upper n d S (mem_powersetCard.mp hs).2) ?_
  rw [← Q_eq h]
  exact le_sup (f := quads) (mem_powersetCard.mpr ⟨subset_univ _,card_initial h⟩)

/-- Conjecture 6 of Byrapuram et al., “Maximum number of quads”. -/
theorem conjecture6 {d n k : ℕ} (hn : 1 ≤ n)
    (hk : IsLeast {i : ℕ | n ≤ 2^i} k) (S : Finset (Board d)) (hs : S.card = n)
    (hd : k < Module.finrank (ZMod 2) (vectorSpan (ZMod 2) (S : Set (Board d)))) :
    quads S ≤ q d (n-1) := by
  have h : n ≤ 2^d := by simpa [hs] using card_le_univ S
  rw [q_eq (show n-1 ≤ 2^d by omega)]
  exact (high hn hk S hs hd (fun m _ => upper m)).1

/-- The maximum is independent of the dimension once the board fits n cards. -/
theorem maximum_eq {d k n : ℕ} (hd : k ≤ d) (hn : n ≤ 2^k) :
    q d n = q k n := by
  rw [q_eq (hn.trans (Nat.pow_le_pow_right (by decide) hd)),q_eq hn]

lemma choose_two (n : ℕ) : (n.choose 2:ℤ)*2 = (n:ℤ)*(n-1:ℤ) := by
  cases n with
  | zero => simp
  | succ m =>
    have e := Nat.choose_succ_right_eq (m+1) 1
    rw [Nat.choose_one_right,Nat.add_sub_cancel] at e
    rw [show ((m+1:ℕ):ℤ)-1 = m by omega]
    exact_mod_cast e

/-- Recursion with both sides multiplied by four. -/
theorem recursion {d j h t : ℕ} (hj : h = 2^j) (hh : 2 ≤ h)
    (ht : t ≤ h) (hd : h+t ≤ 2^d) :
    4 * q d (h+t) = h.choose 3 + 2*h*t.choose 2 + 4*q d t := by
  rw [q_eq hd,q_eq (show t ≤ 2^d by omega)]
  have e : (h.choose 3:ℤ)*3 = (h.choose 2:ℤ)*(h-2:ℤ) := by
    rw [← Nat.cast_ofNat (R := ℤ) (n := 2),← Nat.cast_sub hh]
    exact_mod_cast Nat.choose_succ_right_eq h 2
  have f := congrArg (· * ((h:ℤ)-2)) (choose_two h)
  have g := congrArg (· * (h:ℤ)) (choose_two t)
  have hq := Q_diff hj ht
  have : (4:ℤ) * Q (h+t) = h.choose 3 + 2*(h:ℤ)*t.choose 2 + 4*(Q t:ℤ) := by
    linarith only [e,f,g,hq]
  exact_mod_cast this

/-! Extend an affine identification of two embedded spaces to the whole board. -/
lemma extend_equiv [Fintype E] [Fintype W]
    (f g : E →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Injective g)
    (u : E ≃ᵃ[K] E) (p : W) :
    ∃ e : W ≃ᵃ[K] W, ∀ x, e (f x) = g (u x) + p := by
  let a := LinearEquiv.ofInjective f hf
  let b := LinearEquiv.ofInjective g hg
  obtain ⟨r,hr⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((a.symm.trans u.linear).trans b)
  refine ⟨r.toAffineEquiv.trans (AffineEquiv.vaddConst K (g (u 0) + p)),fun x => ?_⟩
  have eq := hr (a x)
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at eq
  change g (u.linear x) = r (f x) at eq
  change r (f x) + (g (u 0) + p) = g (u x) + p
  rw [← eq,affine_formula u x,map_add,add_assoc]

lemma affine_compl [Fintype E] [DecidableEq E] (A : Finset E) (e : E ≃ᵃ[K] E) :
    Aᶜ.image e = (A.image e)ᶜ := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  simp only [mem_compl,mem_image,e.injective.eq_iff,exists_eq_right]

lemma classify (n : ℕ) {d : ℕ} (S : Finset (Board d)) (hc : S.card = n)
    (hq : quads S = Q n) :
    ∃ e : Board d ≃ᵃ[K] Board d, (initial d n).image e = S := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · subst n
      exact ⟨AffineEquiv.refl K _,by simp [initial]⟩
    have hn : 1 ≤ n := hc ▸ card_pos.mpr hs
    have cap : n ≤ 2^d := by simpa [hc] using card_le_univ S
    obtain ⟨k,hk⟩ := least_dimension cap
    have hd : dim S ≤ k := by
      by_contra! h
      exact (high hn hk S hc h (fun m _ => upper m)).2.ne hq
    have eq := min_dim hk hc hd hs
    subst k
    obtain ⟨A,ha,ea,_,g,p,hg,he⟩ := realize hs
    have ca := ha.trans hc
    have hkn : n ≤ 2^(dim S) := hk.1
    have cc : Aᶜ.card = 2^(dim S)-n := by rw [card_compl,card_board,ca]
    have cq : quads Aᶜ = Q (2^(dim S)-n) := by
      have hh := compare_compl A ca
      rw [energy_count,energy_count,ha] at ea
      omega
    obtain ⟨u,hu⟩ := ih _ (smaller hk hn) Aᶜ cc cq
    let v := (flipBits (dim S)).trans u
    have hv : (initial (dim S) n).image v = A := by
      change (initial (dim S) n).image (u ∘ (flipBits (dim S))) = A
      rw [← image_image,flip_initial (show 2^(dim S)-n+n = 2^(dim S) by omega),
        affine_compl,hu,compl_compl]
    obtain ⟨f,hf,fe⟩ := initial_embed (hk.2 cap) hkn
    obtain ⟨r,hr⟩ := extend_equiv f g hf hg v p
    refine ⟨r,?_⟩
    rw [← fe,image_image]
    calc
      _ = ((initial (dim S) n).image v).image (fun x => g x+p) := by
        rw [image_image]
        exact image_congr fun x _ => hr x
      _ = S := by rw [hv,he]

/-- The extremizers are precisely the affine images of the binary initial segment. -/
theorem best_unique {d n : ℕ} (S : Finset (Board d)) (hs : S.card = n) :
    quads S = q d n ↔ ∃ e : Board d ≃ᵃ[ZMod 2] Board d, (initial d n).image e = S := by
  have hn : n ≤ 2^d := by simpa [hs] using card_le_univ S
  rw [q_eq hn]
  refine ⟨classify n S hs,?_⟩
  rintro ⟨e,rfl⟩
  rw [quads_affine,Q_eq hn]

#print axioms conjecture6
#print axioms maximum_eq
#print axioms recursion
#print axioms best_unique
end EvenQuads
