import BaerLower
import BaerUpper
import RamseyC4K3_K4Main

/-! Transfer the same construction to any number m of selected vertices.
For m=2 it is sharp throughout the same square-field family. -/
open Finset SimpleGraph PolarStrip LocalCount K4
namespace Baer

theorem not_forces_rows {F : Type} [Field F] {U : Type} [Fintype U] [DecidableEq U]
    {m n q N : ℕ} (embed : U → Point F) (inj : Function.Injective embed)
    (L : U → Finset U) (sizes : ∀ x, (L x).card = q)
    (inter : ∀ x y, x ≠ y → (L x ∩ L y).card ≤ 1)
    (hit : ∀ x u, u ∈ L x → inc (embed x) (embed u))
    (order : Fintype.card U = N) (hn : N + m.choose 2 < n + m*q) :
    ¬ Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) N := by
  classical
  intro h
  let e := (Fintype.equivFinOfCardEq order).symm
  let G : SimpleGraph (Fin N) := {
    Adj := fun i j => i ≠ j ∧ inc (embed (e i)) (embed (e j))
    symm := ⟨fun i j h => ⟨h.1.symm, swap h.2⟩⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }
  rcases h G with h|h
  · rw [contains_C4_iff] at h
    obtain ⟨a,b,c,d,_,ac,_,_,bd,_,h1,h2,h3,h4⟩ := h
    exact bd (e.injective (inj (meet (inj.ne (e.injective.ne ac)) _ _ h1.2 (swap h2.2)
      (swap h4.2) h3.2)))
  · rw [contains_Kmn_compl_iff] at h
    obtain ⟨T,S,hT,hS,free⟩ := h
    have bl := card_biUnion_lines L q sizes inter (T.map e.toEmbedding)
    have dis : Disjoint (S.map e.toEmbedding) ((T.map e.toEmbedding).biUnion L) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp hy'
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      exact (free u hu v hv).2 ⟨(free u hu v hv).1.symm,hit _ _ hyz⟩
    have cap := card_le_univ (S.map e.toEmbedding ∪ (T.map e.toEmbedding).biUnion L)
    rw [card_union_of_disjoint dis,card_map,hS,order] at cap
    rw [card_map,hT] at bl
    omega

theorem lower_for_all (r m n : ℕ) (hr : IsPrimePow r)
    (hn : (r^2)^2-r+m.choose 2 < n + m*r^2) :
    ¬ Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) ((r^2)^2-r) := by
  obtain ⟨p,a,hp,ha,hpa⟩ := (isPrimePow_nat_iff r).mp hr
  refine withSubfield p a (a*2) hp ha.ne' (by omega) (dvd_mul_right _ _)
    hpa (show p^(a*2) = r^2 by rw [pow_mul,hpa]) (N:=(r^2)^2-r) ?_ ?_
  · have hle : r ≤ (r^2)^2 := (Nat.le_self_pow (by decide : 2≠0) r).trans
      (Nat.le_self_pow (by decide : 2≠0) _)
    have e : r*(r+1) = r^2+r := by ring
    have e' : r^2*(r^2+1) = (r^2)^2+r^2 := by ring
    omega
  · intro F field U fintype dec embed inj S size small hit order
    exact not_forces_rows embed inj S size small hit order hn

/-- In a C4-free graph below q² some pair covers at most 2q-1 vertices.
This is the needed Harborth–Mengersen upper bound, with its own proof. -/
theorem pair_cover {V : Type*} [Fintype V] [DecidableEq V]
    {g : V → V → Prop} [DecidableRel g] (H : C4Free g) {q : ℕ}
    (hq : 4 ≤ q) (hN : Fintype.card V < q*q) (h2 : 2 ≤ Fintype.card V) :
    ∃ a b : V, a ≠ b ∧ (cl g a ∪ cl g b).card < 2*q := by
  by_contra! big
  have edge : ∀ v x, g v x → 2*q ≤ (nb g v).card + 1 + (Rof g v x).card := by
    intro v x e
    have cap : cl g v ∪ cl g x ⊆ cl g v ∪ Rof g v x :=
      union_subset subset_union_left (cl_sub e)
    have := card_le_card cap
    have := card_union_le (cl g v) (Rof g v x)
    have := big v x (H.ne_of_adj e)
    have := card_cl H v
    omega
  have mx : ∀ v, (nb g v).card < q := by
    intro v
    by_contra! hd
    by_cases hi : q+2 ≤ (nb g v).card
    · have p := budget_pair H v (2*q-5) (q-2) (by omega) (by omega) (by
        intro x y hx hy ne
        have pos : 0 < (cl g x ∩ cl g y).card := card_pos.mpr ⟨v,
          mem_inter.mpr ⟨mem_cl.mpr (Or.inr (H.symm _ _ hx)),
            mem_cl.mpr (Or.inr (H.symm _ _ hy))⟩⟩
        have := card_union_add_card_inter (cl g x) (cl g y)
        have := big x y ne
        have := card_cl H x
        have := card_cl H y
        have := H.deg_eq hx
        have := H.deg_eq hy
        have := H.Mof_card_le hx
        have := H.Mof_card_le hy
        omega)
      have hl := Nat.mul_le_mul_left (q-2) (show q ≤ (nb g v).card-2 by omega)
      nlinarith only [p,hl,hi,hN,hq,show 2*q-5+5=2*q by omega,show q-2+2=q by omega]
    rcases (show (nb g v).card=q ∨ (nb g v).card=q+1 by omega) with e|e
    · have p := H.budget v (nb g v) (Finset.Subset.refl _) (q-1)
        (fun u hu => by have := edge v u (mem_nb.mp hu); omega)
      rw [e] at p
      nlinarith only [p,hN,show q-1+1=q by omega]
    · have p := H.budget v (nb g v) (Finset.Subset.refl _) (q-2)
        (fun u hu => by have := edge v u (mem_nb.mp hu); omega)
      rw [e] at p
      nlinarith only [p,hN,show q-2+2=q by omega]
  obtain ⟨x,_,y,_,ne⟩ := one_lt_card.mp
    (show 1 < (univ : Finset V).card by rw [card_univ]; exact h2)
  have all : ∀ v, (nb g v).card = 0 := by
    intro v
    by_contra! h
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have := edge v u (mem_nb.mp hu)
    have := H.r_succ_le (mem_nb.mp hu)
    have := mx v
    have := mx u
    omega
  have := big x y ne
  have := card_union_le (cl g x) (cl g y)
  have := card_cl H x
  have := card_cl H y
  have := all x
  have := all y
  omega

theorem pair_upper (q N n : ℕ) (hq : 4 ≤ q) (hN : N < q*q)
    (hn : n + 2*q = N + 1) (h2 : 2 ≤ N) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin 2) (Fin n)) N := by
  classical
  intro G
  by_cases h : cycleGraph 4 ⊑ G
  · exact Or.inl h
  right
  rw [contains_C4_iff] at h
  rw [contains_Kmn_compl_iff]
  have H := c4Free_of_noC4 (adj:=G.Adj) (fun _ _ e => e.symm) (fun _ => G.irrefl) h
  obtain ⟨x,y,ne,small⟩ := pair_cover H hq (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  have cap := card_compl_add_card (cl G.Adj x ∪ cl G.Adj y)
  rw [Fintype.card_fin] at cap
  obtain ⟨T,sT,cT⟩ := exists_subset_card_eq
    (show n ≤ (cl G.Adj x ∪ cl G.Adj y)ᶜ.card by omega)
  refine ⟨{x,y},T,by simp [ne],cT,?_⟩
  intro u hu v hv
  have free := mem_compl.mp (sT hv)
  simp only [mem_union,mem_cl,not_or] at free
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact free.1
  · exact free.2

theorem graphRamsey_baer_pair (r : ℕ) (hr : IsPrimePow r) :
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 2) (Fin ((r^2)^2-2*r^2+2-r))) =
        (r^2)^2-r+1 := by
  have hr2 : 2 ≤ r := by
    obtain ⟨p,a,hp,ha,e⟩ := (isPrimePow_nat_iff r).mp hr
    rw [←e]
    exact hp.two_le.trans (Nat.le_self_pow ha.ne' _)
  have hq : 4 ≤ r^2 := by nlinarith
  have hsq : 2*r^2 + r ≤ (r^2)^2 := by nlinarith [Nat.le_self_pow (by decide : 2≠0) r]
  refine graphRamsey_eq_succ (pair_upper (r^2) _ _ hq ?_ ?_ ?_) (lower_for_all r 2 _ hr ?_)
  · rw [←sq]; omega
  · omega
  · omega
  · norm_num
    omega

theorem pair62 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 2) (Fin 62)) = 79 :=
  graphRamsey_baer_pair 3 Nat.prime_three.isPrimePow

#print axioms graphRamsey_baer_pair
#print axioms pair62
end Baer
