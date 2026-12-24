import RamseyC4K3_ConstBasic

open Finset LocalCount K4 Km

namespace KG

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- the vertices that a new member in general position to `S` must avoid -/
def badV (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) : Finset V :=
  cov adj S ∪ S.biUnion (nc adj) ∪
    (S.offDiag.biUnion (fun p => nb adj p.1 ∩ nb adj p.2)).biUnion (nb adj)

lemma cov_sub_badV (S : Finset V) : cov adj S ⊆ badV adj S :=
  fun _ h => mem_union_left _ (mem_union_left _ h)

lemma card_cov_le (H : C4Free adj) {D : ℕ} (hd : ∀ v, (nb adj v).card ≤ D) (S : Finset V) :
    (cov adj S).card ≤ S.card * (D + 1) := by
  unfold cov
  exact card_biUnion_le_card_mul _ _ _ (fun s _ => by
    rw [card_cl H]; exact Nat.add_le_add_right (hd s) 1)

/-- (G2) -/
theorem gp_step (H : C4Free adj) {S X : Finset V} (h1 : ∀ a ∈ X, a ∉ badV adj S)
    (h2 : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∀ p, adj a p → adj b p → p ∉ cov adj S) :
    Disjoint S X ∧
      (cov adj (S ∪ X)).card + S.card * X.card ≤ (cov adj S).card + (cov adj X).card := by
  have hb : ∀ a ∈ X, a ∉ cov adj S ∧ a ∉ S.biUnion (nc adj) ∧
      a ∉ (S.offDiag.biUnion (fun p => nb adj p.1 ∩ nb adj p.2)).biUnion (nb adj) := by
    intro a ha
    have h := h1 a ha
    unfold badV at h
    simp only [mem_union, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hdisj : Disjoint S X := by
    rw [Finset.disjoint_left]
    intro a haS haX
    exact (hb a haX).1 (subset_cov S haS)
  refine ⟨hdisj, ?_⟩
  have hF : ∀ a ∈ X, ∃ F : Finset V, F.card = S.card ∧ F ⊆ cov adj S ∧ ∀ p ∈ F, adj a p :=
    fun a ha => lists H (hb a ha).1 (hb a ha).2.1 (hb a ha).2.2
  choose! F hF1 hF2 hF3 using hF
  have hpd : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → Disjoint (F a) (F b) := by
    intro a ha b hb' hab
    rw [Finset.disjoint_left]
    intro p hpa hpb
    exact h2 a ha b hb' hab p (hF3 a ha p hpa) (hF3 b hb' p hpb) (hF2 a ha hpa)
  have hU0 : (X.biUnion F).card = ∑ a ∈ X, (F a).card := card_biUnion hpd
  have hU : (X.biUnion F).card = X.card * S.card := by
    rw [hU0, sum_congr rfl hF1, sum_const, smul_eq_mul]
  have hsub : X.biUnion F ⊆ cov adj S ∩ cov adj X := by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
    exact mem_inter.mpr ⟨hF2 a ha hpa,
      mem_biUnion.mpr ⟨a, ha, mem_cl.mpr (Or.inr (hF3 a ha p hpa))⟩⟩
  have h := card_union_add_le hsub
  have he : cov adj (S ∪ X) = cov adj S ∪ cov adj X := by
    unfold cov
    exact union_biUnion
  rw [he, mul_comm]
  rw [hU] at h
  exact h

theorem card_badV (H : C4Free adj) {D Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ D)
    (hz : ∀ v, (nc adj v).card ≤ Z) (S : Finset V) :
    (badV adj S).card ≤ S.card * (D + 1 + Z + S.card * D) := by
  unfold badV
  set C := S.offDiag.biUnion (fun p => nb adj p.1 ∩ nb adj p.2) with hC
  have c1 := card_cov_le H hd S
  have c2 : (S.biUnion (nc adj)).card ≤ S.card * Z :=
    card_biUnion_le_card_mul _ _ _ (fun s _ => hz s)
  have cC : C.card ≤ S.card * S.card := by
    have h1 : C.card ≤ S.offDiag.card * 1 := by
      refine card_biUnion_le_card_mul _ _ _ (fun p hp => ?_)
      rw [card_le_one]
      intro x hx y hy
      rw [mem_inter, mem_nb, mem_nb] at hx hy
      exact H.common_uniq (mem_offDiag.mp hp).2.2 hx.1 hx.2 hy.1 hy.2
    rw [offDiag_card] at h1
    omega
  have c3 : (C.biUnion (nb adj)).card ≤ S.card * S.card * D :=
    (card_biUnion_le_card_mul _ _ D (fun t _ => hd t)).trans (Nat.mul_le_mul_right _ cC)
  have e : S.card * (D + 1 + Z + S.card * D) = S.card * (D + 1) + S.card * Z + S.card * S.card * D := by
    ring
  rw [e]
  have u1 := card_union_le (cov adj S ∪ S.biUnion (nc adj)) (C.biUnion (nb adj))
  have u2 := card_union_le (cov adj S) (S.biUnion (nc adj))
  omega

theorem add_vertex (H : C4Free adj) {D Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ D)
    (hz : ∀ v, (nc adj v).card ≤ Z) (S A : Finset V)
    (hA : S.card * (D + 1 + Z + S.card * D) < A.card) :
    ∃ a ∈ A, (S ∪ {a}).card = S.card + 1 ∧
      (cov adj (S ∪ {a})).card + S.card ≤ (cov adj S).card + (cov adj {a}).card := by
  obtain ⟨a, haA, haB⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (card_badV H hd hz S) hA)
  have g := gp_step H (S := S) (X := {a}) (fun b hb => by rw [mem_singleton.mp hb]; exact haB)
    (fun b hb c hc hbc => absurd ((mem_singleton.mp hb).trans (mem_singleton.mp hc).symm) hbc)
  refine ⟨a, haA, ?_, ?_⟩
  · rw [card_union_of_disjoint g.1, card_singleton]
  · have h := g.2
    rw [card_singleton, mul_one] at h
    exact h

theorem add_dart (H : C4Free adj) {D Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ D)
    (hz : ∀ v, (nc adj v).card ≤ Z) (S : Finset V) (L : Finset (V × V)) (hL : L ⊆ darts adj)
    (hc : 2 * (S.card * (D + 1 + Z + S.card * D)) * D + S.card * (D + 1) * D < L.card) :
    ∃ p ∈ L, (S ∪ {p.1, p.2}).card = S.card + 2 ∧
      (cov adj (S ∪ {p.1, p.2})).card + 2 * S.card ≤ (cov adj S).card + (cov adj {p.1, p.2}).card := by
  set K := S.card * (D + 1 + Z + S.card * D) with hK
  set B := badV adj S with hB
  set W := cov adj S with hW
  have cB : B.card ≤ K := card_badV H hd hz S
  have cW : W.card ≤ S.card * (D + 1) := card_cov_le H hd S
  let B₁ : Finset (V × V) := B.biUnion (fun x => (nb adj x).image (fun y => (x, y)))
  let B₂ : Finset (V × V) := B.biUnion (fun y => (nb adj y).image (fun x => (x, y)))
  let B₃ : Finset (V × V) :=
    W.biUnion (fun z => (darts adj).filter (fun p => adj z p.1 ∧ adj z p.2))
  have c1 : B₁.card ≤ B.card * D :=
    card_biUnion_le_card_mul _ _ _ (fun x _ => card_image_le.trans (hd x))
  have c2 : B₂.card ≤ B.card * D :=
    card_biUnion_le_card_mul _ _ _ (fun x _ => card_image_le.trans (hd x))
  have c3 : B₃.card ≤ W.card * D := by
    refine card_biUnion_le_card_mul _ _ _ (fun z _ => le_trans ?_ (hd z))
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · exact mem_coe.mpr (mem_nb.mpr (mem_filter.mp (mem_coe.mp hp)).2.1)
    · have h1 := mem_filter.mp (mem_coe.mp hp)
      have h2 := mem_filter.mp (mem_coe.mp hp')
      have h3 := mem_darts.mp h1.1
      have h4 := mem_darts.mp h2.1
      rw [← h] at h4
      exact Prod.ext h (H.common_uniq (H.ne_of_adj h1.2.1) h1.2.2 h3 h2.2.2 h4)
  have d1 := Nat.mul_le_mul_right D cB
  have d2 := Nat.mul_le_mul_right D cW
  have e1 : 2 * K * D = K * D + K * D := by ring
  have u1 := card_union_le (B₁ ∪ B₂) B₃
  have u2 := card_union_le B₁ B₂
  obtain ⟨⟨x, y⟩, hp, hp'⟩ := exists_mem_notMem_of_card_lt_card
    (show (B₁ ∪ B₂ ∪ B₃).card < L.card by omega)
  have hxy : adj x y := mem_darts.mp (hL hp)
  simp only [mem_union, not_or] at hp'
  obtain ⟨⟨n1, n2⟩, n3⟩ := hp'
  have hx : x ∉ B := fun h => n1 (mem_biUnion.mpr ⟨x, h, mem_image.mpr ⟨y, mem_nb.mpr hxy, rfl⟩⟩)
  have hy : y ∉ B := fun h =>
    n2 (mem_biUnion.mpr ⟨y, h, mem_image.mpr ⟨x, mem_nb.mpr (H.symm _ _ hxy), rfl⟩⟩)
  have hq : ∀ q, adj x q → adj y q → q ∉ W := fun q h1 h2 h =>
    n3 (mem_biUnion.mpr ⟨q, h, mem_filter.mpr ⟨mem_darts.mpr hxy, H.symm _ _ h1, H.symm _ _ h2⟩⟩)
  have g := gp_step H (S := S) (X := {x, y})
    (by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with ha | ha <;> subst ha
      · exact hx
      · exact hy)
    (by
      intro a ha b hb hab q h1 h2
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst ha hb <;>
        first
        | exact absurd rfl hab
        | exact hq q h1 h2
        | exact hq q h2 h1)
  have hne := H.ne_of_adj hxy
  refine ⟨(x, y), hp, ?_, ?_⟩
  · show (S ∪ {x, y}).card = S.card + 2
    rw [card_union_of_disjoint g.1, card_pair hne]
  · show (cov adj (S ∪ {x, y})).card + 2 * S.card ≤ (cov adj S).card + (cov adj {x, y}).card
    have h := g.2
    rw [card_pair hne] at h
    omega

lemma tri_aux (H : C4Free adj) {S : Finset V} {a b c q : V} (hab : a ≠ b) (hac : adj a c)
    (hbc : adj b c) (hc : c ∉ cov adj S) (h1 : adj a q) (h2 : adj b q) : q ∉ cov adj S := by
  rw [H.common_uniq hab h1 h2 hac hbc]
  exact hc

theorem add_tri (H : C4Free adj) {D Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ D)
    (hz : ∀ v, (nc adj v).card ≤ Z) (S : Finset V) (L : Finset (V × V × V)) (hL : L ⊆ tri adj)
    (hc : 3 * (S.card * (D + 1 + Z + S.card * D)) * D < L.card) :
    ∃ t ∈ L, (S ∪ {t.1, t.2.1, t.2.2}).card = S.card + 3 ∧
      (cov adj (S ∪ {t.1, t.2.1, t.2.2})).card + 3 * S.card ≤
        (cov adj S).card + (cov adj {t.1, t.2.1, t.2.2}).card := by
  set K := S.card * (D + 1 + Z + S.card * D) with hK
  set B := badV adj S with hB
  have cB : B.card ≤ K := card_badV H hd hz S
  have hP : ∀ v, ((nb adj v ×ˢ nb adj v).filter (fun q => adj q.1 q.2)).card ≤ D :=
    fun v => (pairs_nb_le H v).trans (hd v)
  let T₁ : Finset (V × V × V) := B.biUnion
    (fun v => ((nb adj v ×ˢ nb adj v).filter (fun q => adj q.1 q.2)).image (fun q => (v, q.1, q.2)))
  let T₂ : Finset (V × V × V) := B.biUnion
    (fun v => ((nb adj v ×ˢ nb adj v).filter (fun q => adj q.1 q.2)).image (fun q => (q.1, v, q.2)))
  let T₃ : Finset (V × V × V) := B.biUnion
    (fun v => ((nb adj v ×ˢ nb adj v).filter (fun q => adj q.1 q.2)).image (fun q => (q.1, q.2, v)))
  have c1 : T₁.card ≤ B.card * D :=
    card_biUnion_le_card_mul _ _ _ (fun v _ => card_image_le.trans (hP v))
  have c2 : T₂.card ≤ B.card * D :=
    card_biUnion_le_card_mul _ _ _ (fun v _ => card_image_le.trans (hP v))
  have c3 : T₃.card ≤ B.card * D :=
    card_biUnion_le_card_mul _ _ _ (fun v _ => card_image_le.trans (hP v))
  have d1 := Nat.mul_le_mul_right D cB
  have e1 : 3 * K * D = K * D + K * D + K * D := by ring
  have u1 := card_union_le (T₁ ∪ T₂) T₃
  have u2 := card_union_le T₁ T₂
  obtain ⟨⟨x, y, z⟩, hp, hp'⟩ := exists_mem_notMem_of_card_lt_card
    (show (T₁ ∪ T₂ ∪ T₃).card < L.card by omega)
  have ht := mem_tri.mp (hL hp)
  have hxy : adj x y := ht.1
  have hyz : adj y z := ht.2.1
  have hxz : adj x z := ht.2.2
  have hyx := H.symm _ _ hxy
  have hzy := H.symm _ _ hyz
  have hzx := H.symm _ _ hxz
  simp only [mem_union, not_or] at hp'
  obtain ⟨⟨n1, n2⟩, n3⟩ := hp'
  have hx : x ∉ B := fun h => n1 (mem_biUnion.mpr ⟨x, h, mem_image.mpr ⟨(y, z),
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_nb.mpr hxy, mem_nb.mpr hxz⟩, hyz⟩, rfl⟩⟩)
  have hy : y ∉ B := fun h => n2 (mem_biUnion.mpr ⟨y, h, mem_image.mpr ⟨(x, z),
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_nb.mpr hyx, mem_nb.mpr hyz⟩, hxz⟩, rfl⟩⟩)
  have hz' : z ∉ B := fun h => n3 (mem_biUnion.mpr ⟨z, h, mem_image.mpr ⟨(x, y),
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_nb.mpr hzx, mem_nb.mpr hzy⟩, hxy⟩, rfl⟩⟩)
  have wx : x ∉ cov adj S := fun h => hx (cov_sub_badV S h)
  have wy : y ∉ cov adj S := fun h => hy (cov_sub_badV S h)
  have wz : z ∉ cov adj S := fun h => hz' (cov_sub_badV S h)
  have g := gp_step H (S := S) (X := {x, y, z})
    (by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with ha | ha | ha <;> subst ha
      · exact hx
      · exact hy
      · exact hz')
    (by
      intro a ha b hb hab q h1 h2
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> subst ha hb <;>
        first
        | exact absurd rfl hab
        | exact tri_aux H hab hxz hyz wz h1 h2
        | exact tri_aux H hab hyz hxz wz h1 h2
        | exact tri_aux H hab hxy hzy wy h1 h2
        | exact tri_aux H hab hzy hxy wy h1 h2
        | exact tri_aux H hab hyx hzx wx h1 h2
        | exact tri_aux H hab hzx hyx wx h1 h2)
  have h3 := card_triple H hxy hxz hyz
  refine ⟨(x, y, z), hp, ?_, ?_⟩
  · show (S ∪ {x, y, z}).card = S.card + 3
    rw [card_union_of_disjoint g.1, h3]
  · show (cov adj (S ∪ {x, y, z})).card + 3 * S.card ≤
      (cov adj S).card + (cov adj {x, y, z}).card
    have h := g.2
    rw [h3] at h
    omega

/-- the greedy choice of `j` edges, each in general position to the union of the previous ones -/
theorem greedy (H : C4Free adj) {D Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ D)
    (hz : ∀ v, (nc adj v).card ≤ Z) {m : ℕ} (L : Finset (V × V)) (hL : L ⊆ darts adj) {w : ℝ}
    (hw : ∀ p ∈ L, ((cov adj {p.1, p.2}).card : ℝ) ≤ w)
    (hc : 2 * (m * (D + 1 + Z + m * D)) * D + m * (D + 1) * D < L.card)
    (S0 : Finset V) (j : ℕ) (hj : S0.card + 2 * j ≤ m) :
    ∃ S : Finset V, S.card = S0.card + 2 * j ∧
      ((cov adj S).card : ℝ) ≤ (cov adj S0).card + j * w - 2 * j * S0.card - 2 * j * (j - 1) := by
  induction j with
  | zero => exact ⟨S0, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨S, hS1, hS2⟩ := ih (by omega)
    have hs : S.card ≤ m := by omega
    have hle : 2 * (S.card * (D + 1 + Z + S.card * D)) * D + S.card * (D + 1) * D ≤
        2 * (m * (D + 1 + Z + m * D)) * D + m * (D + 1) * D := by gcongr
    obtain ⟨p, hp, hp1, hp2⟩ := add_dart H hd hz S L hL (lt_of_le_of_lt hle hc)
    refine ⟨S ∪ {p.1, p.2}, by rw [hp1, hS1]; ring, ?_⟩
    have hw' := hw p hp
    have e : ((cov adj (S ∪ {p.1, p.2})).card : ℝ) + 2 * (S.card : ℝ) ≤
        (cov adj S).card + (cov adj {p.1, p.2}).card := by exact_mod_cast hp2
    rw [hS1] at e
    push_cast at e ⊢
    linarith

end KG
