import SharpE

/-! For orders 3249–3251 the Ramsey condition on five vertices descends to the
condition on triples. No existence or symmetry hypothesis is required. -/
open Finset LocalCount K4 Km SimpleGraph

namespace MooreBand
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Five (g : V → V → Prop) [DecidableRel g] (n : ℕ) : Prop extends C4Free g where
  nlo : 2973 ≤ n
  nhi : n ≤ 2974
  lo : 3249 ≤ Fintype.card V
  hi : Fintype.card V ≤ 3251
  big : ∀ S : Finset V, S.card = 5 → Fintype.card V + 1 ≤ (cov g S).card+n

lemma five_numerics (d c L n : ℕ) (hd : 49 ≤ d) (hd' : d ≤ 63)
    (hc : c+2 ≤ d) (h : n+108 ≤ L) (hn : n ≤ 2974)
    (fail : d*(L+1)+c ≤ d*(n+c)+L) : False := by
  have a : d*(n+108)+L ≤ d*L+(n+108) := by nlinarith only [hd,h]
  have b : d*c+2*d+d ≤ d*d+c+2 := by nlinarith only [hd,hc]
  have e : d*d+49*63 ≤ (49+63)*d := by nlinarith only [hd,hd']
  linarith only [a,b,e,hn,fail]

namespace Five
variable {g : V → V → Prop} [DecidableRel g] {n : ℕ} (H : Five g n)
include H

lemma degree_sum (T : Finset V) (h : T.card=5) : 271 ≤ ∑ x ∈ T, (nb g x).card := by
  have b := card_biUnion_le (s:=T) (t:=cl g)
  simp_rw [card_cl H.toC4Free] at b
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,h] at b
  have t := H.big T h
  unfold cov at t
  have := H.lo
  have := H.nhi
  omega

lemma walks (x : V) (hd : 5 ≤ (nb g x).card) :
    266*(nb g x).card + 5*(nc g x).card ≤ 16250 := by
  have a := K4.avg (fun u => (nb g u).card) (nb g x) 5 271 hd
    (fun T _ cT => H.degree_sum T cT)
  have b := Km.sum_deg_nb H.toC4Free x
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←Nat.cast_sum] at b
  have := H.hi
  omega

lemma maximum (x : V) : (nb g x).card ≤ 61 := by
  by_contra! h
  have := H.walks x (by omega)
  omega

lemma size_sum (S : Finset V) (hs : S.card ≤ 5) :
    271+61*S.card ≤ (∑ x ∈ S, (nb g x).card) + 305 := by
  obtain ⟨T,st,_,ct⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (show 5 ≤ (univ : Finset V).card by rw [card_univ];have := H.lo;omega)
  have h := H.degree_sum T ct
  have b := sum_le_card_nsmul (T \ S) (fun x => (nb g x).card) 61 (fun x _ => H.maximum x)
  rw [smul_eq_mul,card_sdiff_of_subset st,ct] at b
  have u := sum_sdiff (f:=fun x => (nb g x).card) st
  omega

lemma minimum (x : V) : 27 ≤ (nb g x).card := by
  have h := H.size_sum {x} (by simp)
  rw [card_singleton,sum_singleton] at h
  omega

lemma sparse : (univ.filter (fun x => (nb g x).card < 49)).card ≤ 4 := by
  by_contra! h
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
  have a := sum_le_card_nsmul T (fun x => (nb g x).card) 48
    (fun x hx => by have := (mem_filter.mp (sub hx)).2;omega)
  rw [smul_eq_mul,ct] at a
  have := H.degree_sum T ct
  omega

lemma nc_small (S : Finset V) (cs : S.card=3) :
    (S.biUnion (nc g)).card ≤ 1823 := by
  have b := H.size_sum S (by omega)
  have steps := sum_le_sum (s:=S) (fun x _ => H.walks x (by have := H.minimum x;omega))
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,smul_eq_mul,cs] at steps
  have := card_biUnion_le (s:=S) (t:=nc g)
  omega

lemma pick (S : Finset V) (cs : S.card=3) (w : (cov g S).card ≤ 170) :
    ∃ x, x ∉ cov g S ∧ 49 ≤ (nb g x).card ∧
      (cl g x \ cov g S).card + 2 ≤ (nb g x).card := by
  let C := S.offDiag.biUnion (fun p => nb g p.1 ∩ nb g p.2)
  let T := univ.filter (fun x => (nb g x).card < 49)
  let B := T ∪ (cov g S ∪ (S.biUnion (nc g) ∪ C.biUnion (nb g)))
  have c : C.card ≤ 3 := by
    have h := Band.centres H.toC4Free S
    rw [cs,show (3:ℕ).choose 2=3 by decide] at h
    exact h
  have cnt := card_biUnion_le_card_mul C (nb g) 61 (fun z _ => H.maximum z)
  have small : B.card < Fintype.card V := by
    have := H.nc_small S cs
    have := H.lo
    have : T.card ≤ 4 := H.sparse
    have := card_union_le T (cov g S ∪ (S.biUnion (nc g) ∪ C.biUnion (nb g)))
    have := card_union_le (cov g S) (S.biUnion (nc g) ∪ C.biUnion (nb g))
    have := card_union_le (S.biUnion (nc g)) (C.biUnion (nb g))
    unfold B
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (univ : Finset V).card by rw [card_univ];exact small)
  simp only [B,mem_union,not_or] at hx
  obtain ⟨xt,xw,xn,xc⟩ := hx
  have xl : 49 ≤ (nb g x).card := by
    simp only [T,mem_filter,mem_univ,true_and] at xt
    omega
  obtain ⟨F,hF,sub,adj⟩ := Km.lists H.toC4Free xw xn xc
  have z : F ⊆ cl g x ∩ cov g S :=
    fun z hz => mem_inter.mpr ⟨mem_cl.mpr (Or.inr (adj z hz)),sub hz⟩
  refine ⟨x,xw,xl,?_⟩
  have := card_le_card z
  have := card_sdiff_add_card_inter (cl g x) (cov g S)
  have := card_cl H.toC4Free x
  omega

lemma triple (S : Finset V) (cs : S.card=3) :
    Fintype.card V + 1 ≤ (cov g S).card+n+108 := by
  by_contra! fail
  have := H.hi
  have := H.nlo
  obtain ⟨x,xw,xl,hc⟩ := H.pick S cs (by omega)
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
  have large : n+108 ≤ B := by unfold W at size;omega
  have many : ∀ y ∈ nb g x, b ≤ (R y).card := by
    intro y hy
    have e := mem_nb.mp hy
    have card : (insert x (insert y S)).card=5 := by
      rw [card_insert_of_notMem (by simp [H.ne_of_adj e,nx] : x ∉ insert y S),
        card_insert_of_notMem (ny y e),cs]
    have bad := H.big (insert x (insert y S)) card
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
  refine five_numerics d C.card B n xl (by unfold d;have := H.maximum x;omega)
    hc large H.nhi ?_
  unfold d at *
  omega

end Five

theorem descent {N n : ℕ} (lo : 3249 ≤ N) (hi : N ≤ 3251)
    (a : 2973 ≤ n) (b : n ≤ 2974) (G : SimpleGraph (Fin N))
    (c4 : ¬cycleGraph 4 ⊑ G) (avoid : ¬completeBipartiteGraph (Fin 5) (Fin n) ⊑ Gᶜ) :
    ¬completeBipartiteGraph (Fin 3) (Fin (n+108)) ⊑ Gᶜ := by
  classical
  rw [contains_C4_iff] at c4
  rw [contains_Kmn_compl_iff] at avoid ⊢
  have H : Five G.Adj n := by
    refine ⟨c4Free_of_noC4 (fun _ _ h => h.symm) (fun _ => G.irrefl) c4,
      a,b,by rwa [Fintype.card_fin],by rwa [Fintype.card_fin],?_⟩
    intro T ct
    have cap := card_compl_add_card (cov G.Adj T)
    rw [Fintype.card_fin] at cap ⊢
    by_contra! e
    obtain ⟨U,sub,cU⟩ := exists_subset_card_eq (show n ≤ (cov G.Adj T)ᶜ.card by omega)
    apply avoid
    refine ⟨T,U,ct,cU,?_⟩
    intro t ht u hu
    have h : u ∉ cl G.Adj t :=
      fun e => mem_compl.mp (sub hu) (mem_biUnion.mpr ⟨t,ht,e⟩)
    rwa [mem_cl,not_or] at h
  rintro ⟨T,U,ct,cu,h⟩
  have cover := H.triple T ct
  have dis : Disjoint (cov G.Adj T) U := by
    rw [Finset.disjoint_left]
    intro z hz zu
    obtain ⟨t,ht,e⟩ := mem_biUnion.mp hz
    exact (mem_cl.mp e).elim (h t ht z zu).1 (h t ht z zu).2
  have cap := card_le_univ (cov G.Adj T ∪ U)
  rw [card_union_of_disjoint dis,cu] at cap
  omega

#print axioms descent
end MooreBand
