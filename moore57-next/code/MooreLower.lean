import MooreResults

/-! Lower bounds on both sides of the fifth-vertex reduction.
This version allows a self-incidence reserved in a partial column. -/
open Finset SimpleGraph PolarStrip
namespace MooreBand

theorem not_forces_partial {F : Type} [Field F] {U : Type} [Fintype U] [DecidableEq U]
    {m n q N : ℕ} (embed : U → Point F) (inj : Function.Injective embed)
    (L : U → Finset U) (sizes : ∀ x, (L x).card = q)
    (inter : ∀ x y, x ≠ y → (L x ∩ L y).card ≤ 1)
    (hit : ∀ x u, u ∈ L x → inc (embed x) (embed u) ∨ u=x)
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
      have ne : e v ≠ e u := e.injective.ne (free u hu v hv).1
      exact (free u hu v hv).2 ⟨(free u hu v hv).1.symm,(hit _ _ hyz).resolve_right ne⟩
    have cap := card_le_univ (S.map e.toEmbedding ∪ (T.map e.toEmbedding).biUnion L)
    rw [card_union_of_disjoint dis,card_map,hS,order] at cap
    rw [card_map,hT] at bl
    omega

theorem strip_any (q t u N m n : ℕ) (hp : IsPrimePow q)
    (ht : t < q) (hu : u ≤ q) (hN : N = t*(q+1)+1+u)
    (hn : N+m.choose 2 < n+m*(t+1)) :
    ¬ Forces (cycleGraph 4) (K m n) N := by
  classical
  obtain ⟨p,j,hprime,hj,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  have : Fact p.Prime := ⟨hprime⟩
  let F := GaloisField p j
  let _ : Fintype F := Fintype.ofFinite _
  have es : Fintype.card F = p^j := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p j hj.ne'
  obtain ⟨S⟩ := strip_data F t u (by omega) (by omega)
  refine not_forces_partial S.val S.injective S.covered S.card_covered
    (fun _ _ h => S.overlap h) (fun _ _ h => S.covered_mem h) ?_ hn
  rw [hN]
  simp only [Vertex,Core,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,es]

theorem strip_59 (u : ℕ) (hu : u ≤ 59) :
    ¬ Forces (cycleGraph 4) (K 5 (2922+u)) (3181+u) := by
  apply strip_any 59 53 u _ _ _ (Nat.Prime.isPrimePow (by norm_num)) (by decide) hu
  · rfl
  · rw [show (5:ℕ).choose 2=10 by decide]
    omega

lemma lower {N n : ℕ} (h : ¬ Forces (cycleGraph 4) (K 5 n) N)
    (hi : Forces (cycleGraph 4) (K 5 n) 3251) : N+1 ≤ R n := by
  have y : Forces (cycleGraph 4) (K 5 n) (R n) :=
    Nat.sInf_mem (s:={M | Forces (cycleGraph 4) (K 5 n) M}) ⟨_,hi⟩
  by_contra! p
  exact h (y.mono (by omega))

theorem intervals :
    (MooreExists 57 ∧ R 2973=3251 ∧ R 2974=3251) ∨
      (¬MooreExists 57 ∧ 3233 ≤ R 2973 ∧ R 2973 ≤ 3249 ∧ 3234 ≤ R 2974 ∧ R 2974 ≤ 3250) := by
  rcases dichotomy with b|⟨a,h₁,h₂⟩
  · exact Or.inl b
  exact Or.inr ⟨a,lower (N:=3232) (strip_59 51 (by decide)) first_high,h₁,
    lower (N:=3233) (strip_59 52 (by decide)) second_high,h₂⟩

#print axioms strip_any
#print axioms intervals
end MooreBand
