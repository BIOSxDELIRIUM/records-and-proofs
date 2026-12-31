import RamseyNearHigh

/-! The number of vertices of degree k−1 can only be 0, 2 or k.
For the middle case the two low vertices are at distance at least four. -/

namespace NearMoore
open Finset LocalCount
namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {g : V → V → Prop} [DecidableRel g]
  {k : ℕ} (H : Hyp g k)
include H

lemma leD (v : V) : deg g v ≤ k := by have := H.casesD v; omega

lemma low_nb {a x : V} (ha : deg g a = k-1) (e : g a x) : deg g x = k :=
  (H.casesD x).resolve_left (fun h => H.noAA ha h e)

lemma low_far {a b : V} (ha : deg g a = k-1) (hb : deg g b = k-1) (hn : a ≠ b) :
    b ∈ far g a :=
  mem_far.mpr ⟨hn.symm,H.noAA ha hb,fun z hz h =>
    hn (H.oneA (H.leD z) (H.flip hz) h ha hb)⟩

lemma low_disjoint {a b : V} (ha : deg g a = k-1) (hb : deg g b = k-1) (hn : a ≠ b) :
    Disjoint (nb g a) (nb g b) := by
  rw [Finset.disjoint_left]
  exact fun x hx hy => hn (H.oneA (H.leD x) (H.flip (mem_nb.mp hx)) (H.flip (mem_nb.mp hy)) ha hb)

lemma low_bound : (low g k).card ≤ k := by
  have hk := H.k5
  let U := (low g k).biUnion (nb g)
  have hU : U.card = (k-1)*(low g k).card :=
    card_biUnion_eq_mul (nb g) _ _
      (fun a ha b hb hn => H.low_disjoint (mem_low.mp ha) (mem_low.mp hb) hn)
      (fun _ h => mem_low.mp h)
  have disj : Disjoint U (low g k) := by
    rw [Finset.disjoint_left]
    intro x hx hl
    obtain ⟨a,ha,ex⟩ := mem_biUnion.mp hx
    exact H.noAA (mem_low.mp ha) (mem_low.mp hl) (mem_nb.mp ex)
  have cap := card_le_univ (U ∪ low g k)
  rw [card_union_of_disjoint disj,hU,H.order] at cap
  have e : (k-1)*(low g k).card + (low g k).card = k*(low g k).card :=
    LocalCount.mul_pred (by omega)
  by_contra! hl
  have t : k*(k+1) ≤ k*(low g k).card := Nat.mul_le_mul_left k hl
  rw [Nat.mul_add,Nat.mul_one] at t
  omega

lemma far_low_count {a : V} (ha : deg g a = k-1) : (far g a).card = k := by
  have hk := H.k5
  have h := H.far_const (v:=a) (k-1) (fun u hu => by
    have := H.r_plain hu
    have := H.low_nb ha hu
    omega)
  rw [ha] at h
  have e : (k-1)*(k-1)+2*k=k*k+1 := by nlinarith [show k-1+1=k by omega]
  omega

lemma far_count_other {a : V} (ha : a ∈ low g k) :
    (far g a \ low g k).card = k+1-(low g k).card := by
  have hi : far g a ∩ low g k = (low g k).erase a := by
    ext b
    rw [mem_inter,mem_erase]
    exact ⟨fun h => ⟨(mem_far.mp h.1).1,h.2⟩,fun h =>
      ⟨H.low_far (mem_low.mp ha) (mem_low.mp h.2) h.1.symm,h.2⟩⟩
  have := card_sdiff_add_card_inter (far g a) (low g k)
  rw [hi,H.far_low_count (mem_low.mp ha)] at this
  have := card_erase_add_one ha
  omega

lemma with_low_far {a x : V} (ha : deg g a = k-1) (ex : g a x) :
    (far g x).card = 1 := by
  have hk := H.k5
  have bx := H.low_nb ha ex
  have xa := H.flip ex
  have e := H.B_erase x (nb g x) (Finset.Subset.refl _) (mem_nb.mpr xa)
  have h := H.budget x
  rw [e] at h
  have b : (((nb g x).erase a).biUnion (Rof g x)).card = (k-1)*((nb g x).erase a).card := by
    apply card_biUnion_eq_mul _ _ _ (H.Rdisj x _ (erase_subset _ _))
    intro y hy
    rw [mem_erase,mem_nb] at hy
    have by' := (H.casesD y).resolve_left (fun h => hy.1 (H.oneA bx.le hy.2 xa h ha))
    have := H.r_plain hy.2
    unfold r at *
    omega
  rw [b,card_erase_of_mem (mem_nb.mpr xa)] at h
  have := H.low_r ha xa
  have e1 : (k-1)*(k-1)+2*k=k*k+1 := by nlinarith [show k-1+1=k by omega]
  unfold deg r at *
  rw [bx] at h
  omega

/-- A B vertex of full radius two cannot lie next to one end of a far B,B pair. -/
lemma far_BB_neighbour {x y z : V} (bx : deg g x = k) (by' : deg g y = k)
    (fz : z ∈ far g y) (ex : g x z) : ∃ a, g x a ∧ deg g a = k-1 := by
  have hk := H.k5
  by_contra! no
  have full := H.fullB bx (fun w hw => (H.casesD w).resolve_left (no w hw))
  obtain ⟨hzy,hyz,hfar⟩ := mem_far.mp fz
  have hyx : y ≠ x := by rintro rfl; exact hyz ex
  have hn : ¬g x y := fun h => hfar x (H.flip h) ex
  obtain ⟨u,hxu,huy⟩ := near (show y ∉ far g x by rw [full]; simp) hyx hn
  have hux := H.flip hxu
  have hm := H.branch_match huy hux hyx (fun h => hn (H.flip h)) (fun w _ => by rw [full]; simp)
  have hz : z ∈ Rof g u x ∩ far g y := mem_inter.mpr ⟨mem_Rof.mpr
    ⟨ex,fun h => hyz (h.symm ▸ H.flip huy),fun h => hfar u (H.flip huy) h⟩,fz⟩
  have t := card_pos.mpr ⟨z,hz⟩
  have := card_sdiff_add_card_inter (Rof g u x) (far g y)
  have := H.r_plain hux
  have := H.r_plain huy
  unfold r at *
  omega

lemma far_BB {y z : V} (by' : deg g y = k) (bz : deg g z = k) (fz : z ∈ far g y) :
    (low g k).card = k := by
  have hk := H.k5
  have t : (nb g z).card ≤ (low g k).card := by
    apply fit (fun x a => x = a ∨ g x a)
    · intro x hx
      rcases H.casesD x with ha|bx
      · exact ⟨x,mem_low.mpr ha,Or.inl rfl⟩
      obtain ⟨a,hxa,ha⟩ := H.far_BB_neighbour bx by' fz (H.flip (mem_nb.mp hx))
      exact ⟨a,mem_low.mpr ha,Or.inr hxa⟩
    · intro x hx w hw a ha h1 h2
      rw [mem_nb] at hx hw
      rw [mem_low] at ha
      have hza : z ≠ a := by rintro rfl; omega
      rcases h1 with h|h <;> rcases h2 with h'|h'
      · exact h.trans h'.symm
      · subst x
        exact (H.noTri hw h' (H.flip hx)).elim
      · subst w
        exact (H.noTri hx h (H.flip hw)).elim
      · exact H.common_uniq hza hx (H.flip h) hw (H.flip h')
  have := H.low_bound
  unfold deg at bz
  omega

lemma far_is_low (hcard : (low g k).card ≠ k) {x z : V} (bx : deg g x = k)
    (hz : z ∈ far g x) : deg g z = k-1 :=
  (H.casesD z).resolve_right (fun bz => hcard (H.far_BB bx bz hz))

lemma small_low (hcard : (low g k).card ≠ k) :
    (low g k).card = 0 ∨ (low g k).card = 2 := by
  have hk := H.k5
  have eq : (low g k).biUnion (nb g) =
      (low g k).biUnion (fun a => far g a \ low g k) := by
    ext x
    rw [mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨a,ha,hx⟩
      have ex := mem_nb.mp hx
      have bx := H.low_nb (mem_low.mp ha) ex
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (far g x).card by
        rw [H.with_low_far (mem_low.mp ha) ex]; decide)
      exact ⟨z,mem_low.mpr (H.far_is_low hcard bx hz),mem_sdiff.mpr
        ⟨H.far_symm hz,fun h => by have := mem_low.mp h; omega⟩⟩
    · rintro ⟨a,ha,hx⟩
      rw [mem_sdiff] at hx
      have bx := (H.casesD x).resolve_left (fun h => hx.2 (mem_low.mpr h))
      by_contra! hno
      have full := H.fullB bx (fun w hw => (H.casesD w).resolve_left (fun h =>
        hno w (mem_low.mpr h) (mem_nb.mpr (H.flip hw))))
      have := H.far_symm hx.1
      rw [full] at this
      exact notMem_empty _ this
  have d : ∀ a ∈ low g k, ∀ b ∈ low g k, a ≠ b →
      Disjoint (far g a \ low g k) (far g b \ low g k) := by
    intro a _ b _ hn
    rw [Finset.disjoint_left]
    intro x hx hy
    have bx := (H.casesD x).resolve_left (fun h => (mem_sdiff.mp hx).2 (mem_low.mpr h))
    exact hn (card_le_one.mp (H.farB bx) a (H.far_symm (mem_sdiff.mp hx).1)
      b (H.far_symm (mem_sdiff.mp hy).1))
  have he := congrArg Finset.card eq
  rw [card_biUnion_eq_mul (nb g) (k-1) _
        (fun a ha b hb hn => H.low_disjoint (mem_low.mp ha) (mem_low.mp hb) hn)
        (fun _ h => mem_low.mp h),
      card_biUnion_eq_mul _ (k+1-(low g k).card) _ d (fun _ h => H.far_count_other h)] at he
  by_cases hl : (low g k).card = 0
  · exact Or.inl hl
  have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) he
  omega

lemma gap (hcard : (low g k).card ≠ k) {a b x y : V} (ha : deg g a = k-1)
    (hb : deg g b = k-1) (hn : a ≠ b) (e : g a x) (f : g x y) (t : g y b) : False := by
  have bx := H.low_nb ha e
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (far g x).card by rw [H.with_low_far ha e]; decide)
  have az := H.far_is_low hcard bx hz
  have hza : z ≠ a := by
    rintro rfl
    exact (mem_far.mp hz).2.1 (H.flip e)
  have hzb : z ≠ b := by
    rintro rfl
    exact (mem_far.mp hz).2.2 y f t
  have large : ({a,b,z} : Finset V) ⊆ low g k := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> simp [*]
  have cap := card_le_card large
  rw [card_insert_of_notMem (by simp [hn, hza.symm]),card_insert_of_notMem
      (by simp [hzb.symm]),card_singleton] at cap
  have := H.small_low hcard
  omega

end Hyp
end NearMoore
