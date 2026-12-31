import MooreResults

/- Counting the uncovered vertices after adding a pair, using only C4-freeness. -/
open Finset LocalCount K4 Km SimpleGraph
namespace OddStep
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop} [DecidableRel g]

def degIn (g : V → V → Prop) [DecidableRel g] (U : Finset V) (x : V) :=
  (nb g x ∩ U).card

def fare (a : ℕ) := a*(a-1)

lemma fare_le {a b : ℕ} (h : a ≤ b) : fare a ≤ fare b :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h _)

lemma oneCommon (H : C4Free g) {x y : V} (h : x ≠ y) :
    (nb g x ∩ nb g y).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_inter,mem_nb] at ha hb
  exact H.common_uniq h ha.1 ha.2 hb.1 hb.2

lemma moment (H : C4Free g) (U : Finset V) :
    ∑ x, fare (degIn g U x) ≤ fare U.card := by
  have aux (T : Finset V) : fare T.card = T.offDiag.card := by
    rw [offDiag_card,fare,Nat.mul_sub,Nat.mul_one]
  have layer (x : V) : fare (degIn g U x) =
      ∑ p ∈ U.offDiag, if g p.1 x ∧ g p.2 x then (1:ℕ) else 0 := by
    unfold degIn
    rw [aux,←card_filter]
    congr 1
    ext ⟨a,b⟩
    simp only [mem_offDiag,mem_filter,mem_inter,mem_nb]
    have u : g x a ↔ g a x := ⟨H.symm _ _,H.symm _ _⟩
    have v : g x b ↔ g b x := ⟨H.symm _ _,H.symm _ _⟩
    rw [u,v]
    tauto
  simp_rw [layer]
  rw [sum_comm,aux U,card_eq_sum_ones]
  apply sum_le_sum
  intro p hp
  rw [←card_filter]
  have e : univ.filter (fun x => g p.1 x ∧ g p.2 x) = nb g p.1 ∩ nb g p.2 := by
    ext; simp
  rw [e]
  exact oneCommon H (mem_offDiag.mp hp).2.2

lemma turn (H : C4Free g) (U T : Finset V) :
    ∑ x ∈ U, degIn g T x = ∑ y ∈ T, degIn g U y := by
  have h (A : Finset V) (x : V) :
      degIn g A x = ∑ y ∈ A, if g x y then 1 else 0 := by
    unfold degIn
    rw [←card_filter]
    congr 1
    ext; simp [and_comm]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => ?_))
  exact if_congr (show g x y ↔ g y x from ⟨H.symm _ _,H.symm _ _⟩) rfl rfl

lemma boundary (H : C4Free g) (S : Finset V) {x : V} (hx : x ∉ S) :
    degIn g (cov g S \ S) x ≤ S.card := by
  have sub : nb g x ∩ (cov g S \ S) ⊆ S.biUnion (fun y => nb g x ∩ nb g y) := by
    intro z hz
    obtain ⟨h,hr⟩ := mem_inter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hr
    obtain ⟨y,hy,e⟩ := mem_biUnion.mp h₁
    exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨h,mem_nb.mpr
      ((mem_cl.mp e).resolve_left (fun t => h₂ (t.symm ▸ hy)))⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 1 (fun y hy =>
    oneCommon H (show x ≠ y from fun e => hx (e.symm ▸ hy)))).trans (by simp))

lemma degree_split (H : C4Free g) (S : Finset V) {x : V} (hx : x ∈ (cov g S)ᶜ) :
    (nb g x).card = degIn g (cov g S)ᶜ x + degIn g (cov g S \ S) x := by
  have ns (y : V) (h : g x y) : y ∉ S := fun hy =>
    mem_compl.mp hx (mem_biUnion.mpr ⟨y,hy,mem_cl.mpr (Or.inr (H.symm _ _ h))⟩)
  have eq : nb g x ∩ (cov g S \ S) = nb g x ∩ cov g S := by
    ext y
    simp only [mem_inter,mem_sdiff,mem_nb]
    exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,ns y t.1⟩⟩
  have ec : nb g x ∩ (cov g S)ᶜ = nb g x \ cov g S := by ext; simp
  unfold degIn
  rw [eq,ec,card_sdiff_add_card_inter]

lemma clr (H : C4Free g) (U : Finset V) (x : V) :
    (cl g x ∩ U).card = degIn g U x + if x ∈ U then 1 else 0 := by
  unfold cl degIn
  by_cases h : x ∈ U
  · rw [ite_eq_left h,show insert x (nb g x) ∩ U = insert x (nb g x ∩ U) by
          ext z; simp; by_cases z=x <;> simp_all]
    rw [card_insert_of_notMem (by simp [H.irr])]
  · rw [ite_eq_right h,show insert x (nb g x) ∩ U = nb g x ∩ U by
          ext z; simp; by_cases z=x <;> simp_all,add_zero]

def Wide (g : V → V → Prop) [DecidableRel g] (m n : ℕ) :=
  ∀ S : Finset V, S.card=m → Fintype.card V + 1 ≤ (cov g S).card + n

variable {s n : ℕ}

lemma add_pair (H : C4Free g) (A : Wide g (s+2) n) (S : Finset V) (cs : S.card=s)
    {x y : V} (nx : x ∉ S) (ny : y ∉ S) (ne : x ≠ y) :
    let U := (cov g S)ᶜ
    U.card+1 ≤ n + (degIn g U x + if x ∈ U then 1 else 0) +
      (degIn g U y + if y ∈ U then 1 else 0) := by
  intro U
  have ct : (insert x (insert y S)).card=s+2 := by
    rw [card_insert_of_notMem (by simp [ne,nx] : x ∉ insert y S),card_insert_of_notMem ny,cs]
  have big := A _ ct
  have sub : cov g (insert x (insert y S)) ⊆ cov g S ∪ (cl g x ∩ U) ∪ (cl g y ∩ U) := by
    rw [cov_insert,cov_insert]
    intro z hz
    by_cases t : z ∈ cov g S
    · exact mem_union_left _ (mem_union_left _ t)
    have hu : z ∈ U := mem_compl.mpr t
    rcases mem_union.mp hz with b|b
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨b,hu⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_union.mp b).resolve_right t,hu⟩)
  have c := card_le_card sub
  have a := card_union_le (cov g S ∪ (cl g x ∩ U)) (cl g y ∩ U)
  have b := card_union_le (cov g S) (cl g x ∩ U)
  have e : U.card+(cov g S).card=Fintype.card V := card_compl_add_card _
  rw [clr H U] at a
  rw [clr H U] at b
  omega
end OddStep
