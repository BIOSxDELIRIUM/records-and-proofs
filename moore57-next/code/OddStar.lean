import OddCount
open Finset LocalCount K4 Km SimpleGraph
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g] {s n : ℕ}

/-- The disjoint branch estimate from MooreFive, without its degree restrictions. -/
lemma star (H : C4Free g) (A : Wide g (s+2) n) (S : Finset V) (cs : S.card=s)
    {x : V} (hx : x ∈ (cov g S)ᶜ) :
    let U := (cov g S)ᶜ
    let a := degIn g U x
    let d := (nb g x).card
    d*(U.card+1)+(a+1) ≤ d*(n+(a+1))+U.card := by
  have xw := mem_compl.mp hx
  have nx : x ∉ S := fun h => xw (subset_cov _ h)
  have ny : ∀ y, g x y → y ∉ S := fun y h hy =>
    xw (mem_biUnion.mpr ⟨y,hy,mem_cl.mpr (Or.inr (H.symm _ _ h))⟩)
  let W := cov g S
  let C := cl g x \ W
  let R := fun y => Rof g x y \ W
  let B := Fintype.card V - W.card
  let d := (nb g x).card
  let b := B+1-(n+C.card)
  have size : B+W.card=Fintype.card V := Nat.sub_add_cancel (card_le_univ _)
  
  have many : ∀ y ∈ nb g x, b ≤ (R y).card := by
    intro y hy
    have e := mem_nb.mp hy
    have card : (insert x (insert y S)).card=s+2 := by
      rw [card_insert_of_notMem (by simp [H.ne_of_adj e,nx] : x ∉ insert y S),
        card_insert_of_notMem (ny y e),cs]
    have bad := A (insert x (insert y S)) card
    have sub : cov g (insert x (insert y S)) ⊆ W ∪ C ∪ R y := by
      rw [cov_insert,cov_insert]
      intro u hu
      rcases mem_union.mp hu with h|h
      · by_cases uw : u ∈ W
        · exact mem_union_left _ (mem_union_left _ uw)
        exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h,uw⟩))
      rcases mem_union.mp h with h|h
      · by_cases uw : u ∈ W
        · exact mem_union_left _ (mem_union_left _ uw)
        rcases mem_union.mp (cl_sub e h) with h|h
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h,uw⟩))
        exact mem_union_right _ (mem_sdiff.mpr ⟨h,uw⟩)
      exact mem_union_left _ (mem_union_left _ h)
    have := card_le_card sub
    have := card_union_le (W ∪ C) (R y)
    have := card_union_le W C
    unfold b
    omega
  have dis : ∀ a ∈ nb g x, ∀ b ∈ nb g x, a ≠ b → Disjoint (R a) (R b) :=
    fun a ha b hb ne => (H.Rof_disj (mem_nb.mp ha) (mem_nb.mp hb) ne).mono
        sdiff_subset sdiff_subset
  have bound := le_card_biUnion R b (nb g x) dis many
  have empty : Disjoint (W ∪ C) ((nb g x).biUnion R) := by
    rw [Finset.disjoint_left]
    intro u hu h
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp h
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hy
    obtain ⟨_,ne,na⟩ := mem_Rof.mp hr
    have eq := mem_cl.mp (mem_sdiff.mp ((mem_union.mp hu).resolve_left hn)).1
    exact eq.elim ne na
  have cap := card_le_univ ((W ∪ C) ∪ (nb g x).biUnion R)
  rw [card_union_of_disjoint empty,card_union_of_disjoint
    (show Disjoint W C from disjoint_sdiff_self_right)] at cap
  have bt := Nat.mul_le_mul_left d (show B+1 ≤ b+(n+C.card) by unfold b;omega)
  rw [Nat.mul_add d b,Nat.mul_comm d b] at bt
  have a : C.card = degIn g (cov g S)ᶜ x + 1 := by
    rw [show C=cl g x ∩ (cov g S)ᶜ by ext; simp [C,W]]
    rw [clr H _ x, ite_eq_left hx]
  have sz : (cov g S)ᶜ.card = B := by rw [card_compl]
  rw [a] at bt cap
  dsimp only
  rw [sz]
  unfold d at *
  omega

def Range (s n d e : ℕ) : Prop :=
  (s=5 ∧ 2869 ≤ n ∧ n ≤ 2870 ∧ d=52 ∧ e=5) ∨
  (s=7 ∧ 2769 ≤ n ∧ n ≤ 2770 ∧ d=50 ∧ e=4)

lemma surcharge {a d e L : ℕ} (par : Range s n d e)
    (small : n + 2*d ≤ L) (ha : d ≤ a)
    (cap : (a+s)*(L+1)+(a+1) ≤ (a+s)*(n+(a+1))+L) : d+e ≤ a := by
  have m : 1 ≤ a+s := by rcases par with p|p <;> omega
  have dec : (a+s)*(n+2*d)+L ≤ (a+s)*L+(n+2*d) := by nlinarith only [m,small]
  have b : (a+s)*(2*d+1)+(a+1) ≤ (a+s)*(a+1)+n+2*d := by
    nlinarith only [cap,dec]
  by_contra! fail
  rcases par with ⟨rfl,lo,hi,rfl,rfl⟩|⟨rfl,lo,hi,rfl,rfl⟩
  · have h : a ≤ 56 := by omega
    nlinarith only [b,ha,h,hi]
  · have h : a ≤ 53 := by omega
    nlinarith only [b,ha,h,hi]

end OddStep
