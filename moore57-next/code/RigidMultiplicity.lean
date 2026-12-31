import RigidThirteen

/-! Quantitative strengthening. For either orientation of a missing edge, all 56
choices of the initial mate give disjoint families by avoiding extra mates. -/
open Finset LocalCount K4 Km OddStep SimpleGraph
namespace ThirteenAudit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {g f : V → V → Prop} [DecidableRel g] [DecidableRel f]
variable (H : Model g) {u v w : V} {S : Finset V}

def Named (g f : V → V → Prop) [DecidableRel g] [DecidableRel f]
    (u v w : V) (T : Finset V) :=
    T.card = 13 ∧ (cov f T).card ≤ 669 ∧ u ∈ T ∧ v ∉ T ∧ nb g u ∩ T = {w}

include H

lemma noExtraMate (uv : g u v) (wv : w ≠ v) (uw : g u w)
    (P : Rooted g u v S) (s : S.card = 12) (hw : w ∈ S) :
    135 ≤ ((S ∪ doubles g S ∪ touch g (doubles g S) ∪ cl g v)ᶜ \ nb g u).card := by
  let B := doubles g S
  let A := (S ∪ B ∪ touch g B ∪ cl g v)ᶜ
  have av : 180 ≤ A.card := finishers H P.toPack s v
  have b : (nb g u ∩ B).card = 10 := by
    have q := (r_limits H P.toPack u).2 P.root
    change (nb g u ∩ B).card + 2 = S.card at q
    omega
  have vn : v ∉ B := by
    have t : ∀ x ∈ nb g v ∩ S, x=u := by
      intro x hx
      obtain ⟨vx,xs⟩ := mem_inter.mp hx
      by_contra ne
      exact P.unique x xs ne (mem_cl.mpr (Or.inr (mem_nb.mp vx)))
    have q : degIn g S v ≤ 1 :=
      card_le_one.mpr (fun x hx y hy => (t x hx).trans (t y hy).symm)
    intro h
    have z := memD.mp h
    omega
  have wn : w ∉ B := by
    intro h
    have z := memD.mp h
    have t := P.one w hw
    omega
  let D := nb g u \ B
  have wd : w ∈ D := mem_sdiff.mpr ⟨mem_nb.mpr uw,wn⟩
  have vd : v ∈ D.erase w := mem_erase.mpr ⟨wv.symm,mem_sdiff.mpr ⟨mem_nb.mpr uv,vn⟩⟩
  have incl : A ∩ nb g u ⊆ (D.erase w).erase v := by
    intro x hx
    obtain ⟨xa,xu⟩ := mem_inter.mp hx
    have n := mem_compl.mp xa
    simp only [mem_union,not_or] at n
    obtain ⟨⟨⟨xs,xb⟩,_⟩,xv⟩ := n
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨xu,xb⟩⟩⟩
    · exact fun e => xv (mem_cl.mpr (Or.inl e))
    · exact fun e => xs (e.symm ▸ hw)
  have d : D.card = 47 := by
    have q := card_sdiff_add_card_inter (nb g u) B
    rw [b,H.reg] at q
    unfold D
    omega
  have cap := card_le_card incl
  rw [card_erase_of_mem vd,card_erase_of_mem wd,d] at cap
  have q := card_sdiff_add_card_inter A (nb g u)
  change 135 ≤ (A \ nb g u).card
  omega

lemma forMate (uv : g u v) (le : ∀ x y, f x y → g x y) (miss : ¬f u v)
    (wv : w ≠ v) (uw : g u w) :
    ∃ F : Finset (Finset V), 135 ≤ F.card ∧ ∀ T ∈ F, Named g f u v w T := by
  obtain ⟨S,P,s,hw⟩ := twelveWith H uv wv uw
  let A := (S ∪ doubles g S ∪ touch g (doubles g S) ∪ cl g v)ᶜ \ nb g u
  have avoid : ∀ z ∈ A, z ∉ S := by
    intro z hz h
    exact mem_compl.mp (mem_sdiff.mp hz).1
      (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  have inject : Set.InjOn (fun z => insert z S) A := by
    intro x hx y _ eq
    change insert x S = insert y S at eq
    have q : x ∈ insert y S := by rw [←eq]; exact mem_insert_self x S
    exact (mem_insert.mp q).resolve_right (avoid x hx)
  refine ⟨A.image (fun z => insert z S),?_,?_⟩
  · rw [card_image_of_injOn inject]
    exact noExtraMate H uv wv uw P s hw
  intro T hT
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hT
  obtain ⟨ok,n⟩ := mem_sdiff.mp hz
  obtain ⟨c,r,uniq,card⟩ := finishAt H P s ok
  obtain ⟨out,bound⟩ := loss H uv le miss r uniq card
  refine ⟨c,bound,r,out,?_⟩
  have q : (nb g u ∩ S).card = 1 := P.one u P.root
  ext x
  rw [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨xu,xs⟩
    have m : x ∈ S := xs.resolve_left (fun e => n (e ▸ xu))
    exact card_le_one.mp q.le x (mem_inter.mpr ⟨xu,m⟩) w (mem_inter.mpr ⟨mem_nb.mpr uw,hw⟩)
  · rintro rfl
    exact ⟨mem_nb.mpr uw,Or.inr hw⟩

lemma oriented (uv : g u v) (le : ∀ x y, f x y → g x y) (miss : ¬f u v) :
    ∃ F : Finset (Finset V), 7560 ≤ F.card ∧ ∀ T ∈ F,
      T.card=13 ∧ (cov f T).card ≤ 669 ∧ u ∈ T ∧ v ∉ T := by
  let U := (nb g u).erase v
  have cu : U.card=56 := by
    unfold U
    rw [card_erase_of_mem (mem_nb.mpr uv),H.reg]
  have ex : ∀ w, ∃ F : Finset (Finset V), w ∈ U →
      135 ≤ F.card ∧ ∀ T ∈ F, Named g f u v w T := by
    intro w
    by_cases hw : w ∈ U
    · obtain ⟨ne,uw⟩ := mem_erase.mp hw
      obtain ⟨F,h⟩ := forMate H uv le miss ne (mem_nb.mp uw)
      exact ⟨F,fun _ => h⟩
    exact ⟨∅,fun h => (hw h).elim⟩
  let X := fun w => Classical.choose (ex w)
  have prop : ∀ w ∈ U, 135 ≤ (X w).card ∧ ∀ T ∈ X w, Named g f u v w T :=
    fun w => Classical.choose_spec (ex w)
  have dis : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (X x) (X y) := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro T tx ty
    have a := ((prop x hx).2 T tx).2.2.2.2
    have b := ((prop y hy).2 T ty).2.2.2.2
    have e : ({x} : Finset V) = {y} := a.symm.trans b
    exact ne (by simpa using e)
  refine ⟨U.biUnion X,?_,?_⟩
  · have k := le_card_biUnion X 135 U dis (fun w hw => (prop w hw).1)
    rw [cu] at k
    exact k
  intro T h
  obtain ⟨w,hw,e⟩ := mem_biUnion.mp h
  obtain ⟨a,b,c,d,_⟩ := (prop w hw).2 T e
  exact ⟨a,b,c,d⟩

omit H in
/-- At least 15,120 distinct small sides occur in complement copies. -/
theorem many13 (G M : SimpleGraph (Fin 3250)) (m : IsMoore 57 M)
    (sub : ∀ x y, G.Adj x y → M.Adj x y) {u v : Fin 3250}
    (uv : M.Adj u v) (miss : ¬G.Adj u v) :
    ∃ F : Finset (Finset (Fin 3250)), 15120 ≤ F.card ∧ ∀ T ∈ F, T.card=13 ∧
      ∃ R : Finset (Fin 3250), R.card=2581 ∧ ∀ x ∈ T, ∀ y ∈ R, y ≠ x ∧ ¬ G.Adj x y := by
  classical
  have h := modelOfMoore M m
  obtain ⟨A,ca,pa⟩ := oriented h uv sub miss
  obtain ⟨B,cb,pb⟩ := oriented h uv.symm sub (fun a => miss a.symm)
  have dis : Disjoint A B :=
    Finset.disjoint_left.mpr (fun T x y => (pb T y).2.2.2 (pa T x).2.2.1)
  refine ⟨A ∪ B,?_,?_⟩
  · rw [card_union_of_disjoint dis];omega
  intro T ht
  have q : T.card=13 ∧ (cov G.Adj T).card ≤ 669 := by
    rcases mem_union.mp ht with e|e
    · exact ⟨(pa T e).1,(pa T e).2.1⟩
    exact ⟨(pb T e).1,(pb T e).2.1⟩
  have cap := card_compl_add_card (cov G.Adj T)
  rw [Fintype.card_fin] at cap
  obtain ⟨R,r,c⟩ := exists_subset_card_eq (show 2581 ≤ (cov G.Adj T)ᶜ.card by omega)
  refine ⟨q.1,R,c,?_⟩
  intro x hx y hy
  have n : y ∉ cl G.Adj x := fun h => mem_compl.mp (r hy) (mem_biUnion.mpr ⟨x,hx,h⟩)
  rwa [mem_cl,not_or] at n

#print axioms noExtraMate
#print axioms forMate
#print axioms oriented
#print axioms many13
end ThirteenAudit
