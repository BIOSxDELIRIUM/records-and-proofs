import RigidPacking

/-! Build a rooted induced matching of six edges, keeping every double centre unsaturated. -/
open Finset LocalCount K4 Km OddStep
namespace ThirteenAudit
variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]

structure Rooted (g : V → V → Prop) [DecidableRel g] (u v : V) (S : Finset V)
    : Prop extends Pack g S where
  root : u ∈ S
  unique : ∀ x ∈ S, x ≠ u → x ∉ cl g v

variable (H : Model g) {u v : V} {S : Finset V}
include H

lemma initRoot (uv : g u v) {w : V} (wv : w ≠ v) (uw : g u w) :
    ∃ S : Finset V, Rooted g u v S ∧ S.card = 2 ∧ w ∈ S := by
  have ne := H.toC4Free.ne_of_adj uw
  have wout : w ∉ cl g v := fun e =>
    H.tri u v w uv ((mem_cl.mp e).resolve_left wv) (H.symm _ _ uw)
  let S : Finset V := {u,w}
  have count (x : V) : degIn g S x =
      (if g x w then 1 else 0) + (if g x u then 1 else 0) := by
    unfold S
    rw [degAdd (by simp [ne]),asSum,sum_singleton]
  have card : S.card = 2 := by simp [S,ne]
  refine ⟨S,⟨⟨?_,?_⟩,by simp [S],?_⟩,card,by simp [S]⟩
  · intro x hx
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · rw [count,ite_eq_left uw,ite_eq_right (H.irr _)]
    rw [count,ite_eq_left (H.symm _ _ uw),ite_eq_right (H.irr _)]
  · intro x
    rw [count]; split_ifs <;> decide
  · intro x hx e
    simp only [S,mem_insert,mem_singleton] at hx
    rw [hx.resolve_left e]; exact wout

/-- A uniform safety margin. The sharper double-centre bound gives 549 available vertices. -/
lemma available (P : Pack g S) (small : S.card ≤ 10) (v : V) :
    549 ≤ (cov g S ∪ touch g (doubles g S) ∪ cl g v)ᶜ.card := by
  let B := doubles g S
  have q := (counts H P).1
  change 2*B.card + 2*S.card = S.card*S.card at q
  have b : B.card ≤ 40 := by nlinarith only [q,small]
  have t : (touch g B).card ≤ 2113 := by
    have e := excluded H P (by omega)
    change 6*(touch g B).card+B.card*B.card ≤ 348*B.card+36*S.card at e
    by_cases k : B.card ≤ 35
    · omega
    by_cases j : B.card ≤ 39
    · have h := Nat.mul_le_mul (show 36 ≤ B.card by omega) (show 36 ≤ B.card by omega)
      omega
    rw [show B.card = 40 by omega] at e
    omega
  have cover : (cov g S).card ≤ 530 := by
    have a := (counts H P).2
    change (cov g S).card+B.card = 57*S.card at a
    by_cases e : S.card ≤ 9
    · omega
    rw [show S.card = 10 by omega] at q
    omega
  have z := card_cl H.toC4Free v
  rw [H.reg] at z
  have a1 := card_union_le (cov g S) (touch g B)
  have a2 := card_union_le (cov g S ∪ touch g B) (cl g v)
  have h := card_compl_add_card (cov g S ∪ touch g B ∪ cl g v)
  rw [H.size] at h
  change 549 ≤ (cov g S ∪ touch g B ∪ cl g v)ᶜ.card
  omega

lemma stepRoot (P : Rooted g u v S) (small : S.card ≤ 10) :
    ∃ S' : Finset V, Rooted g u v S' ∧ S'.card = S.card+2 ∧ S ⊆ S' := by
  let B := doubles g S
  let D := cov g S ∪ touch g B ∪ cl g v
  have large : 549 ≤ Dᶜ.card := available H P.toPack small v
  obtain ⟨x,hx,y,hy,xy⟩ := edge H (show 401 ≤ Dᶜ.card by omega)
  have separate : ∀ w ∈ Dᶜ, w ∉ S ∧ degIn g S w = 0 ∧
      (∀ z ∈ B, ¬g w z) ∧ w ∉ cl g v := by
    intro w hw
    have no := mem_compl.mp hw
    have n : w ∉ cov g S := fun h => no (mem_union_left _ (mem_union_left _ h))
    have m : w ∉ touch g B := fun h => no (mem_union_left _ (mem_union_right _ h))
    refine ⟨fun h => n (subset_cov S h),?_,avoidT.mp m,fun h => no (mem_union_right _ h)⟩
    rw [coverTouch H P.toPack] at n
    exact degZero.mpr (avoidT.mp n)
  obtain ⟨xn,xd,xb,xv⟩ := separate x hx
  obtain ⟨yn,yd,yb,yv⟩ := separate y hy
  have ne := H.toC4Free.ne_of_adj xy
  have xi : x ∉ insert y S := by simp [ne,xn]
  let R := insert x (insert y S)
  have count (z : V) : degIn g R z =
      degIn g S z + (if g z y then 1 else 0) + (if g z x then 1 else 0) := by
    rw [show R=insert x (insert y S) from rfl,degAdd xi,degAdd yn]
  refine ⟨R,⟨⟨?_,?_⟩,mem_insert_of_mem (mem_insert_of_mem P.root),?_⟩,?_,fun _ h => mem_insert_of_mem (mem_insert_of_mem h)⟩
  · intro z hz
    rw [count]
    rcases mem_insert.mp hz with rfl|hz
    · rw [xd,ite_eq_left xy,ite_eq_right (H.irr _)]
    rcases mem_insert.mp hz with rfl|hz
    · rw [yd,ite_eq_left (H.symm _ _ xy),ite_eq_right (H.irr _)]
    have nx : ¬g z x := fun h => degZero.mp xd z hz (H.symm _ _ h)
    have ny : ¬g z y := fun h => degZero.mp yd z hz (H.symm _ _ h)
    rw [P.one z hz,ite_eq_right ny,ite_eq_right nx]
  · intro z
    rw [count]
    by_cases b2 : degIn g S z = 2
    · have e : z ∈ B := memD.mpr b2
      rw [b2,ite_eq_right (show ¬g z y from fun h => yb z e (H.symm _ _ h)),
        ite_eq_right (show ¬g z x from fun h => xb z e (H.symm _ _ h))]
    have c := P.two z
    have bad : g z x → ¬g z y := fun a d => H.tri z x y a xy (H.symm _ _ d)
    by_cases a : g z x
    · rw [ite_eq_left a,ite_eq_right (bad a)]
      omega
    rw [ite_eq_right a]
    split <;> omega
  · intro z hz d
    rcases mem_insert.mp hz with rfl|hz
    · exact xv
    rcases mem_insert.mp hz with rfl|hz
    · exact yv
    exact P.unique z hz d
  · unfold R
    rw [card_insert_of_notMem xi,card_insert_of_notMem yn]

lemma twelveWith (uv : g u v) {w : V} (wv : w ≠ v) (uw : g u w) :
    ∃ S : Finset V, Rooted g u v S ∧ S.card = 12 ∧ w ∈ S := by
  obtain ⟨S₂,L₂,h₂,m₂⟩ := initRoot H uv wv uw
  obtain ⟨S₄,L₄,h₄,t₄⟩ := stepRoot H L₂ (by omega)
  obtain ⟨S₆,L₆,h₆,t₆⟩ := stepRoot H L₄ (by omega)
  obtain ⟨S₈,L₈,h₈,t₈⟩ := stepRoot H L₆ (by omega)
  obtain ⟨S₁₀,L₁₀,h₁₀,t₁₀⟩ := stepRoot H L₈ (by omega)
  obtain ⟨S₁₂,L₁₂,h₁₂,t₁₂⟩ := stepRoot H L₁₀ (by omega)
  exact ⟨S₁₂,L₁₂,by omega,t₁₂ (t₁₀ (t₈ (t₆ (t₄ m₂))))⟩

lemma twelve (uv : g u v) : ∃ S : Finset V, Rooted g u v S ∧ S.card = 12 := by
  have cp := card_erase_add_one (mem_nb.mpr uv)
  rw [H.reg] at cp
  obtain ⟨w,h⟩ := card_pos.mp (show 0 < ((nb g u).erase v).card by omega)
  obtain ⟨wv,wu⟩ := mem_erase.mp h
  obtain ⟨S,P,c,_⟩ := twelveWith H uv wv (mem_nb.mp wu)
  exact ⟨S,P,c⟩

end ThirteenAudit
