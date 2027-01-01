import Mathlib

/-!
# One in h: sets whose h-fold sums miss an element

Lean 4 / Mathlib proof for the note "One in h" (BIOS × Delirium Research Lab, 1 January 2027).
Results, at the end of the file:
* `OneInH.upper_bound`: Theorem 1 of the note, for every finite abelian group and every target `t`;
* `OneInH.zmod_exact`: Corollary 3, the exact maximum for residues modulo `n` and every target `t`;
* `OneInH.bajnok_F5`: Conjecture F.5 of B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*,
  in the form given there;
* `OneInH.kneser_readable`: Kneser's theorem for finite abelian groups, which is not in Mathlib
  (proof after M. DeVos, A short proof of Kneser's addition theorem for abelian groups, arXiv:1303.3539).
Theorem 2 of the note (exactness for noncyclic groups) is not formalised here.
-/

-- ===== Part: Basic =====

/-!
# Basic definitions: h-fold sumsets, stabilizers, the bound `fval`

All groups are finite additive abelian groups.
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace OneInH

universe u

section Sumset

variable {G : Type*} [AddCommGroup G]

/-- `Avoids A h t`: no sum of `h` elements of `A` (repetitions allowed) equals `t`. -/
def Avoids (A : Finset G) (h : ℕ) (t : G) : Prop :=
  ∀ f : Fin h → G, (∀ i, f i ∈ A) → ∑ i, f i ≠ t

variable [DecidableEq G]

/-- `sumset A j` is the set of all sums of `j` elements of `A` (repetitions allowed). -/
def sumset (A : Finset G) (j : ℕ) : Finset G :=
  (Fintype.piFinset fun _ : Fin j => A).image fun f => ∑ i, f i

theorem mem_sumset {A : Finset G} {j : ℕ} {x : G} :
    x ∈ sumset A j ↔ ∃ f : Fin j → G, (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  simp [sumset, Fintype.mem_piFinset]

theorem avoids_iff {A : Finset G} {h : ℕ} {t : G} : Avoids A h t ↔ t ∉ sumset A h := by
  simp only [Avoids, mem_sumset, not_exists, not_and]

theorem sumset_zero (A : Finset G) : sumset A 0 = {0} := by
  ext x; simp [mem_sumset, eq_comm]

theorem sumset_succ (A : Finset G) (j : ℕ) : sumset A (j + 1) = sumset A j + A := by
  ext x
  simp only [mem_sumset, Finset.mem_add]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨∑ i : Fin j, f (Fin.castSucc i), ⟨fun i => f (Fin.castSucc i), fun i => hf _, rfl⟩,
      f (Fin.last j), hf _, ?_⟩
    rw [Fin.sum_univ_castSucc]
  · rintro ⟨y, ⟨f, hf, rfl⟩, z, hz, rfl⟩
    refine ⟨Fin.snoc (α := fun _ => G) f z, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hz
      · simpa using hf i
    · rw [Fin.sum_univ_castSucc]; simp

theorem sumset_one (A : Finset G) : sumset A 1 = A := by
  rw [sumset_succ, sumset_zero, Finset.singleton_zero, zero_add]

theorem sumset_add (A : Finset G) (i j : ℕ) : sumset A (i + j) = sumset A i + sumset A j := by
  induction j with
  | zero => rw [sumset_zero, Finset.singleton_zero, add_zero, add_zero]
  | succ j ih => rw [← add_assoc, sumset_succ, ih, sumset_succ, add_assoc]

theorem sumset_mul (A : Finset G) (i j : ℕ) : sumset (sumset A i) j = sumset A (i * j) := by
  induction j with
  | zero => rw [sumset_zero, Nat.mul_zero, sumset_zero]
  | succ j ih => rw [sumset_succ, ih, Nat.mul_succ, sumset_add]

theorem sumset_nonempty {A : Finset G} (hA : A.Nonempty) (j : ℕ) : (sumset A j).Nonempty := by
  induction j with
  | zero => rw [sumset_zero]; exact singleton_nonempty _
  | succ j ih => rw [sumset_succ]; exact ih.add hA

theorem sumset_image_hom {H : Type*} [AddCommGroup H] [DecidableEq H] (φ : G →+ H)
    (A : Finset G) (j : ℕ) : sumset (A.image φ) j = (sumset A j).image φ := by
  induction j with
  | zero => simp [sumset_zero]
  | succ j ih => rw [sumset_succ, sumset_succ, ih, Finset.image_add]

theorem sumset_translate (A : Finset G) (c : G) (j : ℕ) :
    sumset (A.image (· + c)) j = (sumset A j).image (· + j • c) := by
  ext x
  simp only [mem_sumset, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    choose g hg hgf using hf
    refine ⟨∑ i, g i, ⟨g, hg, rfl⟩, ?_⟩
    simp only [← hgf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
  · rintro ⟨y, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨fun i => f i + c, fun i => ⟨f i, hf i, rfl⟩, ?_⟩
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

end Sumset

section Stab

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The stabilizer (period group) of a finite set: `{g | S + g = S}`. -/
def stab (S : Finset G) : AddSubgroup G where
  carrier := {g | S.image (· + g) = S}
  zero_mem' := by
    show S.image (· + 0) = S
    simp only [add_zero, Finset.image_id']
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have : (fun x => x + (a + b)) = (fun x => x + b) ∘ (fun x => x + a) := by
      ext x; simp [add_assoc]
    rw [this, ← Finset.image_image, ha, hb]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    have hc : ((· + -a) ∘ (· + a) : G → G) = id := by ext x; simp
    rw [Finset.image_image, hc, Finset.image_id]

theorem mem_stab {S : Finset G} {g : G} : g ∈ stab S ↔ ∀ x ∈ S, x + g ∈ S := by
  constructor
  · intro hg x hx
    have hg' : S.image (· + g) = S := hg
    rw [← hg']
    exact mem_image_of_mem _ hx
  · intro hg
    show S.image (· + g) = S
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact hg x hx
    · rw [card_image_of_injective _ (add_left_injective g)]

theorem stab_eq_bot_iff {S : Finset G} :
    stab S = ⊥ ↔ ∀ g : G, S.image (· + g) = S → g = 0 := by
  rw [AddSubgroup.eq_bot_iff_forall]
  rfl

theorem add_mem_of_mem_stab {S : Finset G} {g x : G} (hg : g ∈ stab S) (hx : x ∈ S) :
    x + g ∈ S := mem_stab.1 hg x hx

theorem stab_le_stab_add (X Y : Finset G) : stab X ≤ stab (X + Y) := by
  intro g hg
  rw [mem_stab] at hg ⊢
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
  rw [add_right_comm]
  exact Finset.add_mem_add (hg x hx) hy

theorem stab_image_add (S : Finset G) (c : G) : stab (S.image (· + c)) = stab S := by
  ext g
  simp only [mem_stab, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro H x hx
    obtain ⟨y, hy, hyx⟩ := H x hx
    have : y = x + g := by
      apply add_right_cancel (b := c)
      rw [hyx]; abel
    rw [← this]; exact hy
  · intro H x hx
    exact ⟨x + g, H x hx, by abel⟩

end Stab

section Sat

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
/-- `sat K X = X + K`, the union of the `K`-cosets meeting `X`. -/
noncomputable def sat (K : AddSubgroup G) (X : Finset G) : Finset G :=
  univ.filter fun y => ∃ x ∈ X, y - x ∈ K

theorem mem_sat {K : AddSubgroup G} {X : Finset G} {y : G} :
    y ∈ sat K X ↔ ∃ x ∈ X, y - x ∈ K := by
  simp [sat]

theorem subset_sat (K : AddSubgroup G) (X : Finset G) : X ⊆ sat K X := by
  intro x hx
  exact mem_sat.2 ⟨x, hx, by simp⟩

theorem card_le_card_sat (K : AddSubgroup G) (X : Finset G) : X.card ≤ (sat K X).card :=
  card_le_card (subset_sat K X)

theorem sat_mono {K K' : AddSubgroup G} (hK : K ≤ K') {X X' : Finset G} (hX : X ⊆ X') :
    sat K X ⊆ sat K' X' := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_sat.1 hy
  exact mem_sat.2 ⟨x, hX hx, hK hyx⟩

theorem sat_union (K : AddSubgroup G) (X Y : Finset G) :
    sat K (X ∪ Y) = sat K X ∪ sat K Y := by
  ext y
  simp only [mem_sat, Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Or.inl hx, h⟩
    · exact ⟨x, Or.inr hx, h⟩

theorem sat_bot (X : Finset G) : sat ⊥ X = X := by
  ext y
  simp only [mem_sat, AddSubgroup.mem_bot, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨y, hy, rfl⟩

theorem sat_top {X : Finset G} (hX : X.Nonempty) : sat ⊤ X = univ := by
  ext y
  simp only [mem_sat, AddSubgroup.mem_top, and_true, Finset.mem_univ, iff_true]
  exact hX

theorem sat_empty (K : AddSubgroup G) : sat K ∅ = ∅ := by
  ext y; simp [mem_sat]

theorem sat_eq_self_of_le_stab {K : AddSubgroup G} {X : Finset G} (hK : K ≤ stab X) :
    sat K X = X := by
  apply Finset.Subset.antisymm _ (subset_sat K X)
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_sat.1 hy
  have := add_mem_of_mem_stab (hK hyx) hx
  simpa using this

theorem sat_nonempty {K : AddSubgroup G} {X : Finset G} (hX : X.Nonempty) :
    (sat K X).Nonempty := hX.mono (subset_sat K X)

/-- The number of elements of `G` mapping into a finite set of the quotient. -/
theorem card_filter_mk_mem (K : AddSubgroup G) [DecidableEq (G ⧸ K)] (T : Finset (G ⧸ K)) :
    (univ.filter fun y : G => (y : G ⧸ K) ∈ T).card = Nat.card K * T.card := by
  classical
  have h1 := Nat.card_congr
    (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet K (T : Set (G ⧸ K)))
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
  have h2 : (QuotientAddGroup.mk ⁻¹' (T : Set (G ⧸ K))) =
      ((univ.filter fun y : G => (y : G ⧸ K) ∈ T : Finset G) : Set G) := by
    ext; simp
  rw [h2, Set.ncard_coe_finset] at h1
  convert h1 using 2

theorem card_sat (K : AddSubgroup G) [DecidableEq (G ⧸ K)] (X : Finset G) :
    (sat K X).card = Nat.card K * (X.image (QuotientAddGroup.mk' K)).card := by
  classical
  rw [← card_filter_mk_mem]
  congr 1
  ext y
  simp only [mem_sat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    QuotientAddGroup.mk'_apply]
  constructor
  · rintro ⟨x, hx, hyx⟩
    refine ⟨x, hx, ?_⟩
    rw [QuotientAddGroup.eq_iff_sub_mem]
    rw [← neg_sub]; exact K.neg_mem hyx
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    rw [QuotientAddGroup.eq_iff_sub_mem] at hxy
    rw [← neg_sub]; exact K.neg_mem hxy

theorem card_dvd_card_sat (K : AddSubgroup G) (X : Finset G) :
    Nat.card K ∣ (sat K X).card := by
  classical
  rw [card_sat]; exact dvd_mul_right _ _

/-- The coset `c + K` as a finset. -/
theorem card_sat_singleton (K : AddSubgroup G) (c : G) : (sat K {c}).card = Nat.card K := by
  classical
  rw [card_sat]; simp

end Sat

section Count

variable {G : Type*} [AddCommGroup G]

/-- `Ncnt L h t`: number of solutions of `h • y = t` in `G ⧸ L`. -/
noncomputable def Ncnt (L : AddSubgroup G) (h : ℕ) (t : G) : ℕ :=
  Nat.card {y : G ⧸ L // h • y = (t : G ⧸ L)}

/-- The quantity `|L| * ⌈([G:L] - N_{G/L}(t)) / h⌉`. -/
noncomputable def fval (L : AddSubgroup G) (h : ℕ) (t : G) : ℕ :=
  Nat.card L * ((L.index - Ncnt L h t + h - 1) / h)

/-- `Bd G h t k`: some subgroup `L` has `k ≤ fval L h t`. -/
def Bd (G : Type*) [AddCommGroup G] (h : ℕ) (t : G) (k : ℕ) : Prop :=
  ∃ L : AddSubgroup G, k ≤ fval L h t

theorem Bd.mono {h : ℕ} {t : G} {k k' : ℕ} (hb : Bd G h t k) (hk : k' ≤ k) : Bd G h t k' := by
  obtain ⟨L, hL⟩ := hb
  exact ⟨L, hk.trans hL⟩

theorem Bd_zero (h : ℕ) (t : G) : Bd G h t 0 := ⟨⊥, Nat.zero_le _⟩

/-- `Mcnt L h t`: number of `x` with `h • x - t ∈ L`. -/
noncomputable def Mcnt (L : AddSubgroup G) (h : ℕ) (t : G) : ℕ :=
  Nat.card {x : G // h • x - t ∈ L}

theorem Mcnt_eq (L : AddSubgroup G) (h : ℕ) (t : G) :
    Mcnt L h t = Nat.card L * Ncnt L h t := by
  have e : {x : G // h • x - t ∈ L} ≃
      (QuotientAddGroup.mk ⁻¹' {y : G ⧸ L | h • y = (t : G ⧸ L)}) :=
    Equiv.subtypeEquivRight fun x => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
  rw [Mcnt, Nat.card_congr e, Nat.card_congr
    (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet L _), Nat.card_prod]
  rfl

theorem Ncnt_le_index (L : AddSubgroup G) (h : ℕ) (t : G) [Finite G] :
    Ncnt L h t ≤ L.index := by
  rw [Ncnt, AddSubgroup.index]
  exact Finite.card_subtype_le _

theorem Ncnt_bot (h : ℕ) (t : G) [Finite G] : Ncnt (⊥ : AddSubgroup G) h t =
    Nat.card {x : G // h • x = t} := by
  have := Mcnt_eq (⊥ : AddSubgroup G) h t
  rw [AddSubgroup.card_bot, one_mul] at this
  rw [← this, Mcnt]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [sub_eq_zero])

theorem fval_bot (h : ℕ) (t : G) [Finite G] : fval (⊥ : AddSubgroup G) h t =
    (Nat.card G - Nat.card {x : G // h • x = t} + h - 1) / h := by
  rw [fval, AddSubgroup.card_bot, one_mul, AddSubgroup.index_bot, Ncnt_bot]

/-- Shifting `t` by an element of `h • G` does not change the counts. -/
theorem Ncnt_add_nsmul (L : AddSubgroup G) (h : ℕ) (t y : G) :
    Ncnt L h (t + h • y) = Ncnt L h t := by
  rw [Ncnt, Ncnt]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight (-(y : G ⧸ L))) ?_)
  intro z
  simp only [Equiv.coe_addRight, smul_add, smul_neg, QuotientAddGroup.mk_add,
    QuotientAddGroup.mk_nsmul]
  constructor
  · intro hz; rw [hz]; abel
  · intro hz
    have := congrArg (· + h • (y : G ⧸ L)) hz
    simpa using this

theorem fval_add_nsmul (L : AddSubgroup G) (h : ℕ) (t y : G) :
    fval L h (t + h • y) = fval L h t := by
  rw [fval, fval, Ncnt_add_nsmul]

theorem Bd_add_nsmul_iff {h : ℕ} {t y : G} {k : ℕ} : Bd G h (t + h • y) k ↔ Bd G h t k := by
  simp only [Bd, fval_add_nsmul]

section Comap

variable [Finite G]

theorem card_comap_mk (H : AddSubgroup G) (Lb : AddSubgroup (G ⧸ H)) :
    Nat.card (Lb.comap (QuotientAddGroup.mk' H)) = Nat.card H * Nat.card Lb := by
  have e : (Lb.comap (QuotientAddGroup.mk' H)) ≃ (QuotientAddGroup.mk ⁻¹' (Lb : Set (G ⧸ H))) :=
    Equiv.subtypeEquivRight fun x => by simp
  rw [Nat.card_congr e, Nat.card_congr
    (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H _), Nat.card_prod]
  rfl

theorem Mcnt_comap_mk (H : AddSubgroup G) (Lb : AddSubgroup (G ⧸ H)) (h : ℕ) (t : G) :
    Mcnt (Lb.comap (QuotientAddGroup.mk' H)) h t = Nat.card H * Mcnt Lb h (t : G ⧸ H) := by
  have e : {x : G // h • x - t ∈ Lb.comap (QuotientAddGroup.mk' H)} ≃
      (QuotientAddGroup.mk ⁻¹' {y : G ⧸ H | h • y - (t : G ⧸ H) ∈ Lb}) :=
    Equiv.subtypeEquivRight fun x => by simp
  rw [Mcnt, Nat.card_congr e, Nat.card_congr
    (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H _), Nat.card_prod]
  rfl

theorem Ncnt_comap_mk (H : AddSubgroup G) (Lb : AddSubgroup (G ⧸ H)) (h : ℕ) (t : G) :
    Ncnt (Lb.comap (QuotientAddGroup.mk' H)) h t = Ncnt Lb h (t : G ⧸ H) := by
  have h1 := Mcnt_comap_mk H Lb h t
  rw [Mcnt_eq, Mcnt_eq, card_comap_mk] at h1
  have hpos : 0 < Nat.card H * Nat.card Lb := Nat.mul_pos Nat.card_pos Nat.card_pos
  rw [← mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

theorem fval_comap_mk (H : AddSubgroup G) (Lb : AddSubgroup (G ⧸ H)) (h : ℕ) (t : G) :
    fval (Lb.comap (QuotientAddGroup.mk' H)) h t = Nat.card H * fval Lb h (t : G ⧸ H) := by
  rw [fval, fval, card_comap_mk, Ncnt_comap_mk,
    AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective H), mul_assoc]

/-- (F1) A bound in a quotient lifts to a bound in the group. -/
theorem Bd_of_quot (H : AddSubgroup G) {h : ℕ} {t : G} {k : ℕ}
    (hb : Bd (G ⧸ H) h (t : G ⧸ H) k) : Bd G h t (Nat.card H * k) := by
  obtain ⟨Lb, hL⟩ := hb
  refine ⟨Lb.comap (QuotientAddGroup.mk' H), ?_⟩
  rw [fval_comap_mk]
  exact Nat.mul_le_mul_left _ hL

end Comap

/-- Bounds for several sets combine into a bound for the sum, with one subgroup. -/
theorem Bd_sum {ι : Type*} (S : Finset ι) (hS : S.Nonempty) {h : ℕ} {t : G} (k : ι → ℕ)
    (hk : ∀ i ∈ S, Bd G h t (k i)) : ∃ L : AddSubgroup G, ∑ i ∈ S, k i ≤ S.card * fval L h t := by
  classical
  have hk' : ∀ i, ∃ L : AddSubgroup G, i ∈ S → k i ≤ fval L h t := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨L, hL⟩ := hk i hi
      exact ⟨L, fun _ => hL⟩
    · exact ⟨⊥, fun h' => absurd h' hi⟩
  choose L hL using hk'
  obtain ⟨i0, hi0, hmax⟩ := S.exists_max_image (fun i => fval (L i) h t) hS
  refine ⟨L i0, ?_⟩
  calc ∑ i ∈ S, k i ≤ ∑ _i ∈ S, fval (L i0) h t :=
        Finset.sum_le_sum fun i hi => (hL i hi).trans (hmax i hi)
    _ = S.card * fval (L i0) h t := by rw [Finset.sum_const, smul_eq_mul]

end Count

end OneInH

-- ===== Part: GroupFacts =====

/-!
# Facts on finite abelian groups used in the main proof

* `card_fiber_eq`: fibres of a homomorphism.
* `card_zmod_nsmul_eq`: number of solutions of `h • z = τ` in `ZMod d`.
* `exists_quot_zmod_prime_pow`: cyclic quotients of prime power order (structure theorem).
* `lemmaD`, `lemmaW`: the Lemma of Step 3 of the paper proof.
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace OneInH

/-- Fibres of a homomorphism over points of the range are cosets of the kernel. -/
theorem card_fiber_of_mem {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) {b : B}
    (hb : b ∈ f.range) : Nat.card {a // f a = b} = Nat.card f.ker := by
  obtain ⟨a0, rfl⟩ := hb
  exact Nat.card_congr
    { toFun := fun a => ⟨a.1 - a0, by simp [AddMonoidHom.mem_ker, map_sub, a.2]⟩
      invFun := fun k => ⟨k.1 + a0, by simp [map_add, (AddMonoidHom.mem_ker).1 k.2]⟩
      left_inv := fun a => by ext; simp
      right_inv := fun k => by ext; simp }

theorem card_fiber_of_not_mem {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    {b : B} (hb : b ∉ f.range) : Nat.card {a // f a = b} = 0 := by
  rw [Nat.card_eq_zero]
  left
  exact ⟨fun a => hb ⟨a.1, a.2⟩⟩

/-! ### Solutions of `h • z = τ` in `ZMod d` -/

theorem range_nsmul_zmod (d h : ℕ) [NeZero d] :
    (nsmulAddMonoidHom (α := ZMod d) h).range =
      AddSubgroup.zmultiples ((d.gcd h : ℕ) : ZMod d) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨((z.val * (h / d.gcd h) : ℕ) : ℤ), ?_⟩
    rw [natCast_zsmul, nsmulAddMonoidHom_apply, nsmul_eq_mul, nsmul_eq_mul]
    have hh : h / d.gcd h * d.gcd h = h := Nat.div_mul_cancel (Nat.gcd_dvd_right d h)
    rw [← Nat.cast_mul, mul_assoc, hh, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  · rw [AddSubgroup.zmultiples_le]
    refine ⟨((d.gcdB h : ℤ) : ZMod d), ?_⟩
    rw [nsmulAddMonoidHom_apply, nsmul_eq_mul]
    have hb := Nat.gcd_eq_gcd_ab d h
    have : ((d.gcd h : ℤ) : ZMod d) = ((d * d.gcdA h + h * d.gcdB h : ℤ) : ZMod d) := by
      rw [hb]
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, zero_add] at this
    exact this.symm

theorem mem_zmultiples_gcd_iff (d g : ℕ) [NeZero d] (hg : g ∣ d) (τ : ZMod d) :
    τ ∈ AddSubgroup.zmultiples ((g : ℕ) : ZMod d) ↔ g ∣ τ.val := by
  constructor
  · rintro ⟨k, rfl⟩
    have h1 : (ZMod.castHom hg (ZMod g)) (k • ((g : ℕ) : ZMod d)) = 0 := by
      rw [map_zsmul, map_natCast, ZMod.natCast_self, smul_zero]
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
    exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  · rintro ⟨c, hc⟩
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨(c : ℤ), ?_⟩
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hc, ZMod.natCast_zmod_val]

theorem card_ker_nsmul_zmod (d h : ℕ) [NeZero d] :
    Nat.card (nsmulAddMonoidHom (α := ZMod d) h).ker = d.gcd h := by
  have hkr := AddSubgroup.card_mul_index (nsmulAddMonoidHom (α := ZMod d) h).ker
  rw [AddSubgroup.index_ker, range_nsmul_zmod, Nat.card_zmultiples,
    ZMod.addOrderOf_coe _ (NeZero.ne d), Nat.card_zmod,
    Nat.gcd_eq_right (Nat.gcd_dvd_left d h)] at hkr
  have hg : 0 < d.gcd h := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd : d / d.gcd h * d.gcd h = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d h)
  have hpos : 0 < d / d.gcd h := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d))
    (Nat.gcd_dvd_left d h)) hg
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [hkr, mul_comm, hd]

/-- Number of solutions of `h • z = τ` in `ZMod d`. -/
theorem card_zmod_nsmul_eq (d h : ℕ) [NeZero d] (τ : ZMod d) :
    Nat.card {z : ZMod d // h • z = τ} = if d.gcd h ∣ τ.val then d.gcd h else 0 := by
  have hiff : τ ∈ (nsmulAddMonoidHom (α := ZMod d) h).range ↔ d.gcd h ∣ τ.val := by
    rw [range_nsmul_zmod, mem_zmultiples_gcd_iff d _ (Nat.gcd_dvd_left d h)]
  split_ifs with hd
  · exact (card_fiber_of_mem (nsmulAddMonoidHom (α := ZMod d) h) (hiff.2 hd)).trans
      (card_ker_nsmul_zmod d h)
  · exact card_fiber_of_not_mem (nsmulAddMonoidHom (α := ZMod d) h) (fun hm => hd (hiff.1 hm))

/-- Transport of the count along an isomorphism `G ⧸ L ≃+ ZMod d`. -/
theorem Ncnt_zero_of_equiv {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (h d : ℕ) [NeZero d]
    (e : G ⧸ L ≃+ ZMod d) : Ncnt L h 0 = d.gcd h := by
  rw [Ncnt]
  have : Nat.card {y : G ⧸ L // h • y = ((0 : G) : G ⧸ L)} =
      Nat.card {z : ZMod d // h • z = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun y => ?_)
    simp only [QuotientAddGroup.mk_zero, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]
  rw [this, card_zmod_nsmul_eq]
  simp

theorem index_of_equiv {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (d : ℕ)
    (e : G ⧸ L ≃+ ZMod d) : L.index = d := by
  rw [AddSubgroup.index, Nat.card_congr e.toEquiv, Nat.card_zmod]

/-! ### Cyclic quotients of prime power order -/

/-- If `x` has `p`-power order larger than `p ^ k`, then `G` has a quotient `ZMod (p^(k+1))`. -/
theorem exists_quot_zmod_prime_pow {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (k a : ℕ) (x : G) (hxa : p ^ a • x = 0) (hxk : p ^ k • x ≠ 0) :
    ∃ L : AddSubgroup G, Nonempty (G ⧸ L ≃+ ZMod (p ^ (k + 1))) := by
  classical
  obtain ⟨ι, hι, q, hq, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  set y := φ x with hy
  have hyk : p ^ k • y ≠ 0 := by
    rw [hy, ← map_nsmul]
    intro h0
    exact hxk (φ.injective (by rw [h0, map_zero]))
  obtain ⟨i, hi⟩ : ∃ i, (DFinsupp.evalAddMonoidHom i) (p ^ k • y) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hyk (DFinsupp.ext fun i => by rw [DFinsupp.zero_apply]; exact hcon i)
  set z : ZMod (q i ^ e i) := (DFinsupp.evalAddMonoidHom i) y with hz
  have hzk : p ^ k • z ≠ 0 := by rw [hz, ← map_nsmul]; exact hi
  have hza : p ^ a • z = 0 := by
    rw [hz, ← map_nsmul, hy, ← map_nsmul, hxa, map_zero, map_zero]
  have hqi : q i = p := by
    by_contra hne
    have hcop : Nat.Coprime (p ^ a) (q i ^ e i) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hq i)).2 (Ne.symm hne))
    apply hzk
    have hz0 : z = 0 := by
      have hu : IsUnit ((p ^ a : ℕ) : ZMod (q i ^ e i)) :=
        (ZMod.unitOfCoprime _ hcop).isUnit
      rw [nsmul_eq_mul] at hza
      exact (hu.mul_right_eq_zero).1 hza
    rw [hz0, smul_zero]
  have hek : k + 1 ≤ e i := by
    by_contra hlt
    push Not at hlt
    apply hzk
    rw [nsmul_eq_mul]
    have : ((p ^ k : ℕ) : ZMod (q i ^ e i)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, hqi]
      exact pow_dvd_pow p (by omega)
    rw [this, zero_mul]
  have hdvd : p ^ (k + 1) ∣ q i ^ e i := by rw [hqi]; exact pow_dvd_pow p hek
  let ψ : G →+ ZMod (p ^ (k + 1)) :=
    (ZMod.castHom hdvd (ZMod (p ^ (k + 1)))).toAddMonoidHom.comp
      ((DFinsupp.evalAddMonoidHom i).comp φ.toAddMonoidHom)
  have hψ : Function.Surjective ψ := by
    intro w
    obtain ⟨u, hu⟩ := ZMod.castHom_surjective hdvd w
    refine ⟨φ.symm (DirectSum.of (fun i => ZMod (q i ^ e i)) i u), ?_⟩
    have h1 : (DFinsupp.evalAddMonoidHom i)
        (DirectSum.of (fun i => ZMod (q i ^ e i)) i u) = u := by
      show (DFinsupp.single i u : Π₀ i, ZMod (q i ^ e i)) i = u
      exact DFinsupp.single_eq_same
    show (ZMod.castHom hdvd (ZMod (p ^ (k + 1))))
      ((DFinsupp.evalAddMonoidHom i) (φ (φ.symm _))) = w
    rw [AddEquiv.apply_symm_apply, h1, hu]
  exact ⟨ψ.ker, ⟨QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ⟩⟩

/-! ### Products of primes `≡ 1 (mod q)` -/

theorem dvd_sub_one_of_prime_factors (q : ℕ) :
    ∀ m : ℕ, 0 < m → (∀ ℓ, ℓ.Prime → ℓ ∣ m → q ∣ ℓ - 1) → q ∣ m - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hprime
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have : m = 1 := by omega
      subst this; simp
    · have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
      obtain ⟨m', hm'⟩ := Nat.minFac_dvd m
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · rw [h0, mul_zero] at hm'; omega
        · exact h0
      have hlt : m' < m := by
        rw [hm']
        exact lt_mul_left hm'pos hmf.one_lt
      have h1 := ih m' hlt hm'pos fun ℓ hℓ hd => hprime ℓ hℓ (hm' ▸ Dvd.dvd.mul_left hd _)
      have h2 := hprime _ hmf (Nat.minFac_dvd m)
      have hℓ1 : 1 ≤ m.minFac := hmf.one_lt.le
      have key : m - 1 = (m.minFac - 1) * m' + (m' - 1) := by
        have e1 : (m.minFac - 1) * m' = m.minFac * m' - m' := Nat.sub_one_mul _ _
        have e2 : m' ≤ m.minFac * m' := Nat.le_mul_of_pos_left m' hmf.pos
        have e3 : m = m.minFac * m' := hm'
        generalize m.minFac * m' = X at e1 e2 e3
        rw [e1]
        omega
      rw [key]
      exact dvd_add (Dvd.dvd.mul_right h2 _) h1

/-! ### The lemma: `q ∣ |Q| - N_Q(u)` for `u ∈ p^(b-1) Q` -/

/-- The order of the kernel of multiplication by `p^b` is a power of `p`. -/
theorem card_ker_nsmul_prime_pow {Q : Type*} [AddCommGroup Q] [Finite Q] {p : ℕ}
    (hp : p.Prime) (b : ℕ) :
    ∃ j, Nat.card (nsmulAddMonoidHom (α := Q) (p ^ b)).ker = p ^ j := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {ℓ} hℓ hdvd => ?_⟩
  have := Fact.mk hℓ
  obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' ℓ hdvd
  have hz0 : p ^ b • z = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    exact (AddMonoidHom.mem_ker).1 z.2
  have := addOrderOf_dvd_of_nsmul_eq_zero hz0
  rw [hz] at this
  exact (Nat.prime_dvd_prime_iff_eq hℓ hp).1 (hℓ.dvd_of_dvd_pow this)

theorem lemmaD {Q : Type*} [AddCommGroup Q] [Finite Q] {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hcond : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.card Q → ℓ ≠ p → p ^ b ∣ ℓ - 1) (v : Q) :
    p ^ b ∣ Nat.card Q - Nat.card {y : Q // p ^ b • y = p ^ (b - 1) • v} := by
  set μ := nsmulAddMonoidHom (α := Q) (p ^ b) with hμ
  have hkr : Nat.card μ.ker * Nat.card μ.range = Nat.card Q := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  obtain ⟨j, hj⟩ := card_ker_nsmul_prime_pow (Q := Q) hp b
  by_cases hu : p ^ (b - 1) • v ∈ μ.range
  · -- `N = |ker|`
    have hfib : Nat.card {y : Q // p ^ b • y = p ^ (b - 1) • v} = Nat.card μ.ker :=
      card_fiber_of_mem μ hu
    rw [hfib]
    rcases Nat.lt_or_ge j b with hjb | hjb
    · -- then `p ∤ |range|`
      have hpR : ¬ p ∣ Nat.card μ.range := by
        intro hpd
        have := Fact.mk hp
        obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' p hpd
        obtain ⟨w, hw⟩ := z.2
        have hzq : addOrderOf (z : Q) = p := by rw [AddSubgroup.addOrderOf_coe, hz]
        have hw' : p ^ b • w = (z : Q) := hw
        have hzne : (z : Q) ≠ 0 := by
          intro h0; rw [h0, addOrderOf_zero] at hzq; exact hp.one_lt.ne hzq
        have hwo : addOrderOf w = p ^ (b + 1) := by
          apply Nat.eq_prime_pow_of_dvd_least_prime_pow hp
          · intro hd
            exact hzne (hw' ▸ addOrderOf_dvd_iff_nsmul_eq_zero.1 hd)
          · apply addOrderOf_dvd_of_nsmul_eq_zero
            have e : p ^ (b + 1) • w = p • (p ^ b • w) := by rw [smul_smul, ← pow_succ']
            rw [e, hw', ← hzq, addOrderOf_nsmul_eq_zero]
        have hmem : p • w ∈ μ.ker := by
          rw [AddMonoidHom.mem_ker, hμ, nsmulAddMonoidHom_apply, smul_smul, ← pow_succ,
            ← hwo, addOrderOf_nsmul_eq_zero]
        have h1 : addOrderOf (p • w) ∣ p ^ j := by
          rw [← hj, ← AddSubgroup.addOrderOf_mk (p • w) hmem]
          exact addOrderOf_dvd_natCard _
        have h2 : addOrderOf (p • w) = p ^ b := by
          rw [addOrderOf_nsmul' w hp.ne_zero, hwo, pow_succ,
            Nat.gcd_eq_right (dvd_mul_left p _), Nat.mul_div_cancel _ hp.pos]
        rw [h2] at h1
        have := Nat.pow_dvd_pow_iff_le_right hp.one_lt |>.1 h1
        omega
      have hRpos : 0 < Nat.card μ.range := Nat.card_pos
      have hR : p ^ b ∣ Nat.card μ.range - 1 := by
        apply dvd_sub_one_of_prime_factors _ _ hRpos
        intro ℓ hℓ hd
        apply hcond ℓ hℓ (hkr ▸ Dvd.dvd.mul_left hd _)
        rintro rfl
        exact hpR hd
      have : Nat.card Q - Nat.card μ.ker = Nat.card μ.ker * (Nat.card μ.range - 1) := by
        rw [← hkr, Nat.mul_sub_one]
      rw [this]
      exact Dvd.dvd.mul_left hR _
    · have h1 : p ^ b ∣ Nat.card μ.ker := hj ▸ pow_dvd_pow p hjb
      have h2 : p ^ b ∣ Nat.card Q := hkr ▸ Dvd.dvd.mul_right h1 _
      exact Nat.dvd_sub h2 h1
  · -- `N = 0`: then `p^b ∣ |Q|`
    have hfib : Nat.card {y : Q // p ^ b • y = p ^ (b - 1) • v} = 0 :=
      card_fiber_of_not_mem μ hu
    rw [hfib, Nat.sub_zero]
    by_contra hnd
    apply hu
    set n := Nat.card Q with hn
    have hn0 : n ≠ 0 := Nat.card_pos.ne'
    set c := n.factorization p with hc
    have hcb : c < b := by
      by_contra hbc
      push Not at hbc
      exact hnd ((pow_dvd_pow p hbc).trans (Nat.ordProj_dvd n p))
    set ρ := n / p ^ c with hρ
    have hcop : Nat.Coprime p ρ := Nat.coprime_ordCompl hp hn0
    have hnρ : p ^ c * ρ = n := Nat.ordProj_mul_ordCompl_eq_self n p
    obtain ⟨α, β, hαβ⟩ := (Nat.isCoprime_iff_coprime.2 hcop)
    -- `γ := α` is an inverse of `p` modulo `ρ`
    refine ⟨α • v, ?_⟩
    rw [hμ, nsmulAddMonoidHom_apply]
    have hdiv : (n : ℤ) ∣ (p : ℤ) ^ b * α - (p : ℤ) ^ (b - 1) := by
      have e1 : (p : ℤ) ^ b * α - (p : ℤ) ^ (b - 1) = (p : ℤ) ^ (b - 1) * (α * p - 1) := by
        have : (p : ℤ) ^ b = (p : ℤ) ^ (b - 1) * p := by
          rw [← pow_succ]; congr 1; omega
        rw [this]; ring
      rw [e1, ← hnρ, Nat.cast_mul, Nat.cast_pow]
      apply mul_dvd_mul (pow_dvd_pow _ (by omega))
      refine ⟨-β, ?_⟩
      linarith
    have hz : ((p : ℤ) ^ b * α - (p : ℤ) ^ (b - 1)) • v = 0 := by
      apply (addOrderOf_dvd_iff_zsmul_eq_zero).1
      exact (Int.natCast_dvd_natCast.2 (addOrderOf_dvd_natCard v)).trans hdiv
    have hz' : ((p : ℤ) ^ b * α) • v = ((p : ℤ) ^ (b - 1)) • v := by
      rw [← sub_eq_zero, ← sub_smul]; exact hz
    rw [← natCast_zsmul, smul_smul, ← natCast_zsmul]
    push_cast
    exact hz'

/-- The Lemma of the paper proof: all `fval` for multiplication by `q = p^b` are at most
`(|K| - N_K(u)) / q` when `u ∈ p^(b-1) K`. -/
theorem lemmaW {K : Type*} [AddCommGroup K] [Finite K] {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hcond : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.card K → ℓ ≠ p → p ^ b ∣ ℓ - 1) (v : K)
    (L : AddSubgroup K) :
    fval L (p ^ b) (p ^ (b - 1) • v) ≤
      (Nat.card K - Nat.card {y : K // p ^ b • y = p ^ (b - 1) • v}) / p ^ b := by
  set q := p ^ b with hq
  have hqpos : 0 < q := pow_pos hp.pos b
  have hD := lemmaD (Q := K ⧸ L) hp hb (fun ℓ hℓ hd hne => hcond ℓ hℓ
    (hd.trans (AddSubgroup.card_quotient_dvd_card L)) hne) (v : K ⧸ L)
  have hN : Ncnt L q (p ^ (b - 1) • v) =
      Nat.card {y : K ⧸ L // q • y = p ^ (b - 1) • (v : K ⧸ L)} := by
    rw [Ncnt, QuotientAddGroup.mk_nsmul]
  rw [← hN, ← AddSubgroup.index] at hD
  obtain ⟨c, hc⟩ := hD
  have hceil : (L.index - Ncnt L q (p ^ (b - 1) • v) + q - 1) / q = c := by
    rw [hc]
    have : q * c + q - 1 = q * c + (q - 1) := by omega
    rw [this, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega), add_zero]
  rw [fval, hceil]
  have hM := Mcnt_eq L q (p ^ (b - 1) • v)
  have hidx := AddSubgroup.card_mul_index L
  have hle : Nat.card {y : K // q • y = p ^ (b - 1) • v} ≤ Mcnt L q (p ^ (b - 1) • v) := by
    rw [Mcnt]
    exact Nat.card_le_card_of_injective
      (fun y => ⟨y.1, by rw [y.2, sub_self]; exact L.zero_mem⟩)
      (fun y1 y2 h => by
        apply Subtype.ext
        have := congrArg (fun z : {x : K // q • x - p ^ (b - 1) • v ∈ L} => z.1) h
        simpa using this)
  apply (Nat.le_div_iff_mul_le hqpos).2
  have hNle := Ncnt_le_index L q (p ^ (b - 1) • v)
  calc Nat.card L * c * q = Nat.card L * (L.index - Ncnt L q (p ^ (b - 1) • v)) := by
        rw [hc]; ring
    _ = Nat.card K - Mcnt L q (p ^ (b - 1) • v) := by
        rw [hM, ← hidx, Nat.mul_sub]
    _ ≤ Nat.card K - Nat.card {y : K // q • y = p ^ (b - 1) • v} := Nat.sub_le_sub_left hle _

end OneInH

-- ===== Part: Main =====

/-!
# Theorem 1 of the note, assuming Kneser's theorem for aperiodic sumsets

Induction on `|G| + h`, for all `t` at once.
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OneInH

universe u

/-- Kneser's theorem for aperiodic sumsets, as an explicit hypothesis:
if `X + Y` is not fixed by any nonzero translation, then `|X| + |Y| ≤ |X + Y| + 1`. -/
def KneserAperiodic : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] (X Y : Finset G),
    X.Nonempty → Y.Nonempty → (∀ g : G, (X + Y).image (· + g) = X + Y → g = 0) →
      X.card + Y.card ≤ (X + Y).card + 1

/-! ### (K): consequences of Kneser's theorem for `jA` -/

theorem stab_sumset_le {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {j h : ℕ}
    (hj : j ≤ h) : stab (sumset A j) ≤ stab (sumset A h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [sumset_add]
  exact stab_le_stab_add _ _

theorem card_sumset_ge (hK : KneserAperiodic.{u}) {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty) {h : ℕ} (hap : stab (sumset A h) = ⊥) :
    ∀ j, 1 ≤ j → j ≤ h → j * (A.card - 1) + 1 ≤ (sumset A j).card := by
  intro j hj1 hjh
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [sumset_one]; have := hA.card_pos; omega
    · have ih' := ih hj (by omega)
      have hap' : stab (sumset A (j + 1)) = ⊥ := le_bot_iff.1 (hap ▸ stab_sumset_le A hjh)
      have hk := hK G (sumset A j) A (sumset_nonempty hA j) hA
        (by rw [← sumset_succ]; exact stab_eq_bot_iff.1 hap')
      rw [← sumset_succ] at hk
      have hc := hA.card_pos
      rw [Nat.succ_mul]
      omega

/-! ### Step 3: slicing along a subgroup killed by `h` -/

theorem slice_bound {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
    (E : AddSubgroup G) (φ : G →+ G) (hφE : ∀ x, φ x ∈ E) (hφid : ∀ x ∈ E, φ x = x)
    (hE : ∀ x ∈ E, h • x = 0)
    (IH : ∀ A' : Finset (G ⧸ E), Avoids A' h 0 → Bd (G ⧸ E) h 0 A'.card)
    (A : Finset G) (hA : Avoids A h 0) : Bd G h 0 A.card := by
  classical
  set Ef : Finset G := univ.filter (· ∈ E) with hEf_def
  have hEf : Ef.Nonempty := ⟨0, by simp [Ef]⟩
  set S : G → Finset G := fun e => A.filter (fun a => φ a = e) with hS
  have hinj : ∀ e, Set.InjOn (QuotientAddGroup.mk' E) (S e : Set G) := by
    intro e x hx y hy hxy
    simp only [hS, coe_filter, Set.mem_ofPred_eq] at hx hy
    have hmem : x - y ∈ E := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_iff_sub_mem] at hxy
      exact hxy
    have := hφid _ hmem
    rw [map_sub, hx.2, hy.2, sub_self] at this
    exact (sub_eq_zero.1 this.symm)
  have hav : ∀ e ∈ Ef, Avoids ((S e).image (QuotientAddGroup.mk' E)) h 0 := by
    intro e he f hf hsum
    have he' : e ∈ E := by simpa [Ef] using he
    choose g hg hgf using fun i => Finset.mem_image.1 (hf i)
    have hgA : ∀ i, g i ∈ A := fun i => (Finset.mem_filter.1 (hg i)).1
    have hgφ : ∀ i, φ (g i) = e := fun i => (Finset.mem_filter.1 (hg i)).2
    have hsE : ∑ i, g i ∈ E := by
      rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_sum]
      simp only [hgf]
      exact hsum
    have h1 : φ (∑ i, g i) = 0 := by
      rw [map_sum]
      simp only [hgφ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact hE e he'
    rw [hφid _ hsE] at h1
    exact hA g hgA h1
  have hbd : ∀ e ∈ Ef, Bd (G ⧸ E) h 0 (S e).card := fun e he => by
    have := IH _ (hav e he)
    rwa [card_image_of_injOn (hinj e)] at this
  obtain ⟨Lb, hLb⟩ := Bd_sum Ef hEf (fun e => (S e).card) hbd
  have hsum : A.card = ∑ e ∈ Ef, (S e).card :=
    card_eq_sum_card_fiberwise (fun a _ => by simp [Ef, hφE])
  have hcardEf : Ef.card = Nat.card E := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hq : Bd (G ⧸ E) h ((0 : G) : G ⧸ E) (fval Lb h 0) :=
    ⟨Lb, by rw [QuotientAddGroup.mk_zero]⟩
  refine (Bd_of_quot E hq).mono ?_
  rw [hsum, ← hcardEf]
  exact hLb

/-! ### The induction -/

/-- The statement proved by induction on `N ≥ |G| + h`. -/
def MainStmt (N : ℕ) : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] (h : ℕ) (t : G) (A : Finset G),
    0 < h → Nat.card G + h ≤ N → Avoids A h t → Bd G h t A.card

theorem card_sumset_le_of_avoids {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {h : ℕ} {t : G} (hA : Avoids A h t) :
    (sumset A h).card ≤ Nat.card G - 1 := by
  have hsub : sumset A h ⊆ univ.erase t := by
    intro x hx
    rw [mem_erase]
    exact ⟨fun hxt => (avoids_iff.1 hA) (hxt ▸ hx), mem_univ _⟩
  have := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ] at this
  rw [Nat.card_eq_fintype_card]
  exact this

/-- The case `h = 1`. -/
theorem bound_h_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {t : G}
    {A : Finset G} (hA : Avoids A 1 t) : Bd G 1 t A.card := by
  refine ⟨⊥, ?_⟩
  rw [fval_bot]
  have h1 : Nat.card {x : G // 1 • x = t} = 1 := by
    simp only [one_smul]
    exact Nat.card_unique
  rw [h1, Nat.add_sub_cancel, Nat.div_one]
  have := card_sumset_le_of_avoids hA
  rwa [sumset_one] at this

/-- Step 1: `hA` periodic. -/
theorem step_periodic {N : ℕ} (ih : MainStmt.{u} N) {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {h : ℕ} (hh : 0 < h) {t : G} {A : Finset G} (hN : Nat.card G + h ≤ N + 1)
    (hA : Avoids A h t) (hper : stab (sumset A h) ≠ ⊥) : Bd G h t A.card := by
  classical
  set H := stab (sumset A h) with hH
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  set Ab := A.image (QuotientAddGroup.mk' H) with hAb
  have hav : Avoids Ab h (t : G ⧸ H) := by
    intro f hf hsum
    choose g hg hgf using fun i => Finset.mem_image.1 (hf i)
    have hmk : ((∑ i, g i : G) : G ⧸ H) = (t : G ⧸ H) := by
      rw [← QuotientAddGroup.mk'_apply, map_sum]
      simp only [hgf]
      exact hsum
    rw [QuotientAddGroup.eq_iff_sub_mem] at hmk
    have hmem : ∑ i, g i ∈ sumset A h := mem_sumset.2 ⟨g, hg, rfl⟩
    have ht : t ∈ sumset A h := by
      have := add_mem_of_mem_stab (H.neg_mem hmk) hmem
      simpa using this
    exact (avoids_iff.1 hA) ht
  have hcardH : 1 < Nat.card H := (AddSubgroup.one_lt_card_iff_ne_bot H).2 hper
  have hcardQ : Nat.card (G ⧸ H) < Nat.card G := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H]
    exact lt_mul_right Nat.card_pos hcardH
  have hb := ih (G ⧸ H) h (t : G ⧸ H) Ab hh (by omega) hav
  refine (Bd_of_quot H hb).mono ?_
  calc A.card ≤ (sat H A).card := card_le_card_sat H A
    _ = Nat.card H * Ab.card := card_sat H A

/-- Inequality (I): for every subgroup `L`, `h ⌈([G:L] - N)/h⌉ < [G:L]`. -/
theorem ineq_I {G : Type*} [AddCommGroup G] [Fintype G] {h : ℕ} {t : G} {a : ℕ}
    (hlt : ∀ L : AddSubgroup G, fval L h t < a) (hKn : h * (a - 1) + 1 ≤ Nat.card G - 1)
    (L : AddSubgroup G) : h * ((L.index - Ncnt L h t + h - 1) / h) < L.index := by
  have h1 := hlt L
  rw [fval] at h1
  set c := (L.index - Ncnt L h t + h - 1) / h
  have h2 : Nat.card L * c ≤ a - 1 := by omega
  have h3 : h * (Nat.card L * c) ≤ h * (a - 1) := Nat.mul_le_mul_left h h2
  have h4 : h * (a - 1) < Nat.card G := by omega
  have h5 := AddSubgroup.card_mul_index L
  have hpos : 0 < Nat.card L := Nat.card_pos
  have h6 : Nat.card L * (h * c) < Nat.card L * L.index := by
    calc Nat.card L * (h * c) = h * (Nat.card L * c) := by ring
      _ < Nat.card G := by omega
      _ = Nat.card L * L.index := h5.symm
  exact Nat.lt_of_mul_lt_mul_left h6

theorem ceil_mul_ge {x h : ℕ} (hh : 0 < h) : x ≤ h * ((x + h - 1) / h) := by
  have h1 := Nat.div_add_mod (x + h - 1) h
  have h2 := Nat.mod_lt (x + h - 1) hh
  omega

/-- From (I) at a quotient `ZMod p^(b+1)`: `s ∣ p - 1`. -/
theorem large_arith {p b s : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hI : p ^ b * s * ((p ^ (b + 1) - p ^ b + p ^ b * s - 1) / (p ^ b * s)) < p ^ (b + 1)) :
    s ∣ p - 1 := by
  set h := p ^ b * s with hh
  have hpb : 0 < p ^ b := pow_pos hp.pos b
  have hhpos : 0 < h := Nat.mul_pos hpb hs
  set c := (p ^ (b + 1) - p ^ b + h - 1) / h with hc
  have h1 : p ^ (b + 1) - p ^ b ≤ h * c := ceil_mul_ge hhpos
  have e1 : p ^ (b + 1) - p ^ b = p ^ b * (p - 1) := by
    rw [Nat.mul_sub_one, pow_succ]
  have e2 : p ^ (b + 1) = p ^ b * p := pow_succ p b
  rw [e1] at h1
  rw [e2] at hI
  have h3 : p ^ b * (p - 1) ≤ p ^ b * (s * c) := by rw [← mul_assoc]; exact h1
  have h4 : p ^ b * (s * c) < p ^ b * p := by rw [← mul_assoc]; exact hI
  have h5 := Nat.le_of_mul_le_mul_left h3 hpb
  have h6 := Nat.lt_of_mul_lt_mul_left h4
  exact ⟨c, by omega⟩

/-- From (I) at a quotient of prime order `ℓ` coprime to `h`: `h ∣ ℓ - 1`. -/
theorem prime_arith {ℓ h : ℕ} (hh : 0 < h) (hI : h * ((ℓ - 1 + h - 1) / h) < ℓ) : h ∣ ℓ - 1 := by
  have h1 := ceil_mul_ge (x := ℓ - 1) hh
  exact ⟨(ℓ - 1 + h - 1) / h, by omega⟩

end OneInH

-- ===== Part: Core =====

/-!
# Steps 2-5 of the proof of Theorem 1 and the induction
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OneInH

universe u

/-- Step 3: a prime `p ∣ gcd(|G|, h)` whose Sylow part is killed by `p^(v_p h)` ("small")
gives the bound by slicing along the `p`-part. -/
theorem small_prime_bound {N : ℕ} (ih : MainStmt.{u} N) {G : Type u} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {h : ℕ} (hh : 0 < h) {A : Finset G}
    (hN : Nat.card G + h ≤ N + 1) (hA : Avoids A h 0) {p : ℕ} (hp : p.Prime)
    (hpn : p ∣ Nat.card G) (_hph : p ∣ h)
    (hsmall : ∀ x : G, p ^ (Nat.card G).factorization p • x = 0 →
      p ^ h.factorization p • x = 0) :
    Bd G h 0 A.card := by
  classical
  set n := Nat.card G with hn
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  set a := n.factorization p with ha
  set r := ordCompl[p] n with hr
  have har : p ^ a * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ a) r := Nat.Coprime.pow_left a (Nat.coprime_ordCompl hp hn0)
  obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hcop
  let E : AddSubgroup G := (nsmulAddMonoidHom (α := G) (p ^ a)).ker
  have hmemE : ∀ x, x ∈ E ↔ p ^ a • x = 0 := fun x => AddMonoidHom.mem_ker
  let φ : G →+ G := AddMonoidHom.mk' (fun x => (β * r : ℤ) • x) (fun x y => smul_add _ x y)
  have hφ : ∀ x, φ x = (β * r : ℤ) • x := fun x => rfl
  have hnx : ∀ x : G, n • x = 0 := fun x => card_nsmul_eq_zero'
  have hφE : ∀ x, φ x ∈ E := by
    intro x
    rw [hmemE, hφ, ← natCast_zsmul, smul_smul]
    have : ((p ^ a : ℕ) : ℤ) * (β * r) = β * (n : ℤ) := by rw [← har]; push_cast; ring
    rw [this, ← smul_smul, natCast_zsmul, hnx, smul_zero]
  have hφid : ∀ x ∈ E, φ x = x := by
    intro x hx
    rw [hmemE] at hx
    have e1 : (β * r : ℤ) = (1 : ℤ) - α * ((p ^ a : ℕ) : ℤ) := by rw [← hαβ]; ring
    rw [hφ, e1, sub_smul, one_smul, ← smul_smul, natCast_zsmul, hx, smul_zero, sub_zero]
  have hE : ∀ x ∈ E, h • x = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := Nat.ordProj_dvd h p
    rw [hk, mul_comm, ← smul_smul, hsmall x ((hmemE x).1 hx), smul_zero]
  have ha1 : 1 ≤ a := hp.factorization_pos_of_dvd hn0 hpn
  have hEbot : E ≠ ⊥ := by
    have := Fact.mk hp
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' p hpn
    have hyE : y ∈ E := by
      rw [hmemE]
      apply addOrderOf_dvd_iff_nsmul_eq_zero.1
      rw [hy]
      exact dvd_pow_self p (by omega)
    intro hbot
    rw [hbot, AddSubgroup.mem_bot] at hyE
    rw [hyE, addOrderOf_zero] at hy
    exact hp.one_lt.ne hy
  letI : Fintype (G ⧸ E) := Fintype.ofFinite _
  have hcardQ : Nat.card (G ⧸ E) < n := by
    rw [hn, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup E]
    exact lt_mul_right Nat.card_pos ((AddSubgroup.one_lt_card_iff_ne_bot E).2 hEbot)
  exact slice_bound E φ hφE hφid hE (fun A' hA' => ih (G ⧸ E) h 0 A' hh (by omega) hA') A hA

theorem large_arith' {p b s h : ℕ} (hp : p.Prime) (hs : 0 < s) (hhs : h = p ^ b * s)
    (hI : h * ((p ^ (b + 1) - p ^ b + h - 1) / h) < p ^ (b + 1)) : s ∣ p - 1 := by
  subst hhs
  exact large_arith hp hs hI

/-- Step 4 (`s > 1`): contradiction via `B = sA` and the induction hypothesis for `(G, q)`. -/
theorem step4 {N : ℕ} (hK : KneserAperiodic.{u}) (ih : MainStmt.{u} N) {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {p b s : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hs : 1 < s) (hsn : Nat.Coprime s (Nat.card G))
    (hcond : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.card G → ℓ ≠ p → p ^ b ∣ ℓ - 1)
    {A : Finset G} (hAne : A.Nonempty) (hN : Nat.card G + p ^ b * s ≤ N + 1)
    (hA : Avoids A (p ^ b * s) 0) (hap : stab (sumset A (p ^ b * s)) = ⊥)
    (hbot : fval (⊥ : AddSubgroup G) (p ^ b * s) 0 < A.card) : False := by
  set q := p ^ b with hq
  have hqpos : 0 < q := pow_pos hp.pos b
  set n := Nat.card G with hn
  set B := sumset A s with hB
  have hBav : Avoids B q 0 := by
    rw [avoids_iff, hB, sumset_mul, mul_comm]
    exact avoids_iff.1 hA
  have hBcard : s * (A.card - 1) + 1 ≤ B.card :=
    card_sumset_ge hK hAne hap s (by omega) (Nat.le_mul_of_pos_left s hqpos)
  have hqh : q < q * s := lt_mul_right hqpos hs
  obtain ⟨L, hL⟩ := ih G q 0 B hqpos (by omega) hBav
  have hW := lemmaW (K := G) hp hb hcond 0 L
  rw [smul_zero] at hW
  -- the counts for `q` and for `h = q s` agree since `s` is invertible on `G`
  have hmq : Nat.card {y : G // q • y = 0} = Nat.card {y : G // (q * s) • y = 0} := by
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hsn
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
    constructor
    · intro hy
      rw [mul_comm, ← smul_smul, hy, smul_zero]
    · intro hy
      have h1 : s • (q • y) = 0 := by rw [smul_smul, mul_comm, hy]
      have h2 : n • (q • y) = 0 := card_nsmul_eq_zero'
      have e1 : q • y = ((α * s + β * n : ℤ)) • (q • y) := by rw [hαβ, one_smul]
      rw [e1, add_smul, ← smul_smul, ← smul_smul, natCast_zsmul, natCast_zsmul, h1, h2,
        smul_zero, smul_zero, add_zero]
  rw [hmq] at hW
  set m := Nat.card {y : G // (q * s) • y = 0} with hm
  have hB1 : B.card * q ≤ n - m := (Nat.le_div_iff_mul_le hqpos).1 (hL.trans hW)
  rw [fval_bot] at hbot
  have hbot' := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hqpos (by omega))).1 hbot
  have hApos : 0 < A.card := hAne.card_pos
  obtain ⟨a1, ha1⟩ : ∃ a1, A.card = a1 + 1 := ⟨A.card - 1, by omega⟩
  have hX1 : A.card * (q * s) = q * (s * (A.card - 1)) + q * s := by
    rw [ha1, Nat.add_sub_cancel]; ring
  have hX2 : (s * (A.card - 1) + 1) * q ≤ B.card * q := Nat.mul_le_mul_right q hBcard
  have hX3 : (s * (A.card - 1) + 1) * q = q * (s * (A.card - 1)) + q := by ring
  omega

/-- Step 5 (`h = p^b`): contradiction via the cosets of a subgroup of index `p`. -/
theorem step5 {N : ℕ} (ih : MainStmt.{u} N) {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hpn : p ∣ Nat.card G)
    (hcond : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.card G → ℓ ≠ p → p ^ b ∣ ℓ - 1)
    {A : Finset G} (hN : Nat.card G + p ^ b ≤ N + 1) (hA : Avoids A (p ^ b) 0)
    (hbot : fval (⊥ : AddSubgroup G) (p ^ b) 0 < A.card) : False := by
  classical
  set h := p ^ b with hh_def
  have hhpos : 0 < h := pow_pos hp.pos b
  set n := Nat.card G with hn
  have := Fact.mk hp
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' p hpn
  have hy1 : p ^ 1 • y = 0 := by rw [pow_one, ← hy]; exact addOrderOf_nsmul_eq_zero y
  have hy0 : p ^ 0 • y ≠ 0 := by
    rw [pow_zero, one_smul]; intro h0; rw [h0, addOrderOf_zero] at hy; exact hp.one_lt.ne hy
  obtain ⟨K, ⟨e⟩⟩ := exists_quot_zmod_prime_pow hp 0 1 y hy1 hy0
  have hidx : K.index = p := by rw [index_of_equiv K _ e, zero_add, pow_one]
  have hpx : ∀ x : G, p • x ∈ K := fun x => hidx ▸ AddSubgroup.nsmul_index_mem K x
  have hhx : ∀ x : G, h • x ∈ K := by
    intro x
    have : h • x = p ^ (b - 1) • (p • x) := by
      rw [smul_smul, pow_sub_one_mul (by omega : b ≠ 0)]
    rw [this]; exact K.nsmul_mem (hpx x) _
  have hKmul := AddSubgroup.card_mul_index K
  rw [hidx] at hKmul
  have hcardK : Nat.card K < n := by
    have hKpos : 0 < Nat.card K := Nat.card_pos
    have := hp.two_le
    rw [hn, ← hKmul]
    nlinarith
  letI : Fintype (G ⧸ K) := Fintype.ofFinite _
  let xc : G ⧸ K → G := fun c => Quotient.out c
  have hxc : ∀ c, ((xc c : G) : G ⧸ K) = c := fun c => QuotientAddGroup.out_eq' c
  let Ac : G ⧸ K → Finset K := fun c => univ.filter (fun k : K => xc c + (k : G) ∈ A)
  let tc : G ⧸ K → K := fun c => ⟨-(h • xc c), K.neg_mem (hhx _)⟩
  let vc : G ⧸ K → K := fun c => ⟨-(p • xc c), K.neg_mem (hpx _)⟩
  have htv : ∀ c, tc c = p ^ (b - 1) • vc c := by
    intro c
    apply Subtype.ext
    show -(h • xc c) = p ^ (b - 1) • -(p • xc c)
    rw [smul_neg, smul_smul, pow_sub_one_mul (by omega : b ≠ 0), hh_def]
  have hav : ∀ c, Avoids (Ac c) h (tc c) := by
    intro c f hf hsum
    apply hA (fun i => xc c + (f i : G)) (fun i => (Finset.mem_filter.1 (hf i)).2)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ∑ i, (f i : G) = ((∑ i, f i : K) : G) :=
      (AddSubmonoidClass.coe_finsetSum f univ).symm
    rw [h1, hsum]
    simp [tc]
  have hcondK : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.card K → ℓ ≠ p → p ^ b ∣ ℓ - 1 :=
    fun ℓ hℓ hd hne => hcond ℓ hℓ (hd.trans (AddSubgroup.card_addSubgroup_dvd_card K)) hne
  have hbd : ∀ c, (Ac c).card * h ≤ Nat.card K - Nat.card {z : K // h • z = tc c} := by
    intro c
    obtain ⟨L, hL⟩ := ih K h (tc c) (Ac c) hhpos (by omega) (hav c)
    have hW := lemmaW (K := K) hp hb hcondK (vc c) L
    rw [← htv] at hW
    exact (Nat.le_div_iff_mul_le hhpos).1 (hL.trans hW)
  have hNc_le : ∀ c, Nat.card {z : K // h • z = tc c} ≤ Nat.card K :=
    fun c => Finite.card_subtype_le _
  -- `|A_c| = |A ∩ c|`
  have hAc : ∀ c, (Ac c).card = (A.filter (fun a : G => (a : G ⧸ K) = c)).card := by
    intro c
    apply Finset.card_bij (fun (k : K) _ => xc c + (k : G))
    · intro k hk
      simp only [Ac, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_filter]
      refine ⟨hk, ?_⟩
      rw [QuotientAddGroup.mk_add, hxc, (QuotientAddGroup.eq_zero_iff (k : G)).2 k.2, add_zero]
    · intro k1 _ k2 _ h12
      exact Subtype.ext (add_left_cancel h12)
    · intro a ha
      simp only [Finset.mem_filter] at ha
      refine ⟨⟨a - xc c, ?_⟩, ?_, ?_⟩
      · rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hxc, ha.2, sub_self]
      · simp [Ac, ha.1]
      · simp
  have hS1 : ∑ c, (Ac c).card = A.card := by
    simp only [hAc]
    exact (Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ _)).symm
  -- `N_K(t_c) = |{x ∈ c : h x = 0}|`
  have hNc : ∀ c, Nat.card {z : K // h • z = tc c} =
      (univ.filter (fun x : G => (x : G ⧸ K) = c ∧ h • x = 0)).card := by
    intro c
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun z => ⟨xc c + (z.1 : G), ?_, ?_⟩
        invFun := fun x => ⟨⟨x.1 - xc c, ?_⟩, ?_⟩
        left_inv := fun z => by ext; simp
        right_inv := fun x => by ext; simp }
    · rw [QuotientAddGroup.mk_add, hxc, (QuotientAddGroup.eq_zero_iff (z.1 : G)).2 z.1.2,
        add_zero]
    · have hz := congrArg Subtype.val z.2
      simp only [AddSubgroup.coe_nsmul, tc] at hz
      rw [smul_add, hz, add_neg_cancel]
    · rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hxc, x.2.1, sub_self]
    · apply Subtype.ext
      simp only [AddSubgroup.coe_nsmul, tc, smul_sub, x.2.2, zero_sub]
  have hS2 : ∑ c, Nat.card {z : K // h • z = tc c} = Nat.card {x : G // h • x = 0} := by
    simp only [hNc]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := fun x : G => (x : G ⧸ K)) (t := univ)
        (fun x _ => mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ext x
    simp [and_comm]
  have hS3 : ∑ _c : G ⧸ K, Nat.card K = n := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ← AddSubgroup.index, hidx, mul_comm, hKmul]
  have hsum : A.card * h ≤ n - Nat.card {x : G // h • x = 0} := by
    calc A.card * h = ∑ c, (Ac c).card * h := by rw [← hS1, Finset.sum_mul]
      _ ≤ ∑ c, (Nat.card K - Nat.card {z : K // h • z = tc c}) :=
          Finset.sum_le_sum fun c _ => hbd c
      _ = ∑ _c : G ⧸ K, Nat.card K - ∑ c, Nat.card {z : K // h • z = tc c} :=
          Finset.sum_tsub_distrib _ fun c _ => hNc_le c
      _ = n - Nat.card {x : G // h • x = 0} := by rw [hS2, hS3]
  rw [fval_bot] at hbot
  have h1 := (Nat.div_lt_iff_lt_mul hhpos).1 hbot
  omega

end OneInH

-- ===== Part: Theorem1 =====

/-!
# Theorem 1 under the explicit Kneser hypothesis
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OneInH

universe u

/-- Steps 2-5 for `t = 0`: `hA` aperiodic and `|G[h]| ≥ 2`. -/
theorem core {N : ℕ} (hK : KneserAperiodic.{u}) (ih : MainStmt.{u} N) {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (hh : 2 ≤ h) {A : Finset G}
    (hN : Nat.card G + h ≤ N + 1) (hA : Avoids A h 0) (hAne : A.Nonempty)
    (hap : stab (sumset A h) = ⊥) (hm : 2 ≤ Nat.card {x : G // h • x = 0}) :
    Bd G h 0 A.card := by
  by_contra hnot
  have hlt : ∀ L : AddSubgroup G, fval L h 0 < A.card := fun L => by
    by_contra hge
    push Not at hge
    exact hnot ⟨L, hge⟩
  set n := Nat.card G with hn
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  have hh0 : h ≠ 0 := by omega
  have hKn : h * (A.card - 1) + 1 ≤ n - 1 :=
    (card_sumset_ge hK hAne hap h (by omega) le_rfl).trans (card_sumset_le_of_avoids hA)
  have hI := ineq_I hlt hKn
  -- Step 3: every prime dividing `n` and `h` is large
  have hlarge : ∀ p, p.Prime → p ∣ n → p ∣ h →
      ∃ x : G, p ^ n.factorization p • x = 0 ∧ p ^ h.factorization p • x ≠ 0 := by
    intro p hp hpn hph
    by_contra hcon
    push Not at hcon
    exact hnot (small_prime_bound ih (by omega) hN hA hp hpn hph hcon)
  -- so `h / p^(v_p h)` divides `p - 1`
  have hsp : ∀ p, p.Prime → p ∣ n → p ∣ h → ordCompl[p] h ∣ p - 1 := by
    intro p hp hpn hph
    obtain ⟨x, hxa, hxb⟩ := hlarge p hp hpn hph
    obtain ⟨L, ⟨e⟩⟩ := exists_quot_zmod_prime_pow hp _ _ x hxa hxb
    have hidx := index_of_equiv L _ e
    have : NeZero (p ^ (h.factorization p + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hN' := Ncnt_zero_of_equiv L h _ e
    have hcop : Nat.Coprime p (ordCompl[p] h) := Nat.coprime_ordCompl hp hh0
    have hspos : 0 < ordCompl[p] h := Nat.ordCompl_pos p hh0
    set b := h.factorization p with hb
    set s := ordCompl[p] h with hs
    have hhs : h = p ^ b * s := (Nat.ordProj_mul_ordCompl_eq_self h p).symm
    have hgcd : (p ^ (b + 1)).gcd h = p ^ b := by
      rw [pow_succ]
      conv_lhs => rw [hhs]
      rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop, mul_one]
    have := hI L
    rw [hidx, hN', hgcd] at this
    exact large_arith' hp hspos hhs this
  -- a prime dividing `n` and `h` exists since `|G[h]| ≥ 2`
  obtain ⟨p, hp, hpn, hph⟩ : ∃ p, p.Prime ∧ p ∣ n ∧ p ∣ h := by
    obtain ⟨x, hx0, hxh⟩ : ∃ x : G, x ≠ 0 ∧ h • x = 0 := by
      by_contra hcon
      push Not at hcon
      have : Nat.card {x : G // h • x = 0} ≤ 1 := by
        rw [Finite.card_le_one_iff_subsingleton]
        constructor
        intro a b
        have ha : a.1 = 0 := by by_contra h0; exact hcon a.1 h0 a.2
        have hb : b.1 = 0 := by by_contra h0; exact hcon b.1 h0 b.2
        exact Subtype.ext (ha.trans hb.symm)
      omega
    have ho1 : addOrderOf x ≠ 1 := by rwa [Ne, AddMonoid.addOrderOf_eq_one_iff]
    exact ⟨(addOrderOf x).minFac, Nat.minFac_prime ho1,
      (Nat.minFac_dvd _).trans (addOrderOf_dvd_natCard x),
      (Nat.minFac_dvd _).trans (addOrderOf_dvd_of_nsmul_eq_zero hxh)⟩
  -- and it is unique
  have huniq : ∀ ℓ, ℓ.Prime → ℓ ∣ n → ℓ ∣ h → ℓ = p := by
    have key : ∀ p1 p2, p1.Prime → p2.Prime → p1 ∣ n → p1 ∣ h → p2 ∣ h → p1 < p2 → False := by
      intro p1 p2 hp1 hp2 hp1n hp1h hp2h hlt12
      have h1 := hsp p1 hp1 hp1n hp1h
      have h2 : p2 ∣ ordCompl[p1] h := by
        have hcop : Nat.Coprime p2 (p1 ^ h.factorization p1) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_primes hp2 hp1).2 (by omega))
        rw [← Nat.ordProj_mul_ordCompl_eq_self h p1] at hp2h
        exact hcop.dvd_of_dvd_mul_left hp2h
      have h3 : ordCompl[p1] h ≤ p1 - 1 := Nat.le_of_dvd (by have := hp1.two_le; omega) h1
      have h4 : p2 ≤ ordCompl[p1] h := Nat.le_of_dvd (Nat.ordCompl_pos p1 hh0) h2
      omega
    intro ℓ hℓ hℓn hℓh
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hlt'
    · exact key ℓ p hℓ hp hℓn hℓh hph hlt'
    · exact key p ℓ hp hℓ hpn hph hℓh hlt'
  set b := h.factorization p with hb_def
  set s := ordCompl[p] h with hs_def
  have hhbs : h = p ^ b * s := (Nat.ordProj_mul_ordCompl_eq_self h p).symm
  have hb1 : 1 ≤ b := hp.factorization_pos_of_dvd hh0 hph
  have hspos : 0 < s := Nat.ordCompl_pos p hh0
  have hsn : Nat.Coprime s n := by
    apply Nat.coprime_of_dvd
    intro k hk hks hkn
    have hkh : k ∣ h := hks.trans (Nat.ordCompl_dvd h p)
    have hkp := huniq k hk hkn hkh
    subst hkp
    exact (Nat.Prime.coprime_iff_not_dvd hk).1 (Nat.coprime_ordCompl hk hh0) hks
  have hcond : ∀ ℓ, ℓ.Prime → ℓ ∣ n → ℓ ≠ p → p ^ b ∣ ℓ - 1 := by
    intro ℓ hℓ hℓn hne
    have hℓh : ¬ ℓ ∣ h := fun hd => hne (huniq ℓ hℓ hℓn hd)
    have := Fact.mk hℓ
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' ℓ hℓn
    have hy1 : ℓ ^ 1 • y = 0 := by rw [pow_one, ← hy]; exact addOrderOf_nsmul_eq_zero y
    have hy0 : ℓ ^ 0 • y ≠ 0 := by
      rw [pow_zero, one_smul]; intro h0; rw [h0, addOrderOf_zero] at hy; exact hℓ.one_lt.ne hy
    obtain ⟨L, ⟨e⟩⟩ := exists_quot_zmod_prime_pow hℓ 0 1 y hy1 hy0
    have : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    have hidx := index_of_equiv L _ e
    have hN' := Ncnt_zero_of_equiv L h _ e
    have hgcd : (ℓ ^ (0 + 1)).gcd h = 1 := by
      rw [zero_add, pow_one]; exact (Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓh
    have hIL := hI L
    rw [hidx, hN', hgcd, zero_add, pow_one] at hIL
    exact (Dvd.intro s hhbs.symm).trans (prime_arith (by omega) hIL)
  have hbot := hlt ⊥
  rcases Nat.lt_or_ge 1 s with hs1 | hs1
  · -- Step 4
    rw [hhbs] at hN hA hap hbot
    exact step4 hK ih hp hb1 hs1 hsn hcond hAne hN hA hap hbot
  · -- Step 5
    have hs1' : s = 1 := by omega
    rw [hs1', mul_one] at hhbs
    rw [hhbs] at hN hA hbot
    exact step5 ih hp hb1 hpn hcond hN hA hbot

/-- Step 2: `hA` aperiodic. Either `N_G(t) ≤ 1`, or translate to `t = 0` and use `core`. -/
theorem step_aperiodic {N : ℕ} (hK : KneserAperiodic.{u}) (ih : MainStmt.{u} N) {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (hh : 2 ≤ h) {t : G} {A : Finset G}
    (hN : Nat.card G + h ≤ N + 1) (hA : Avoids A h t) (hAne : A.Nonempty)
    (hap : stab (sumset A h) = ⊥) : Bd G h t A.card := by
  have hKn : h * (A.card - 1) + 1 ≤ Nat.card G - 1 :=
    (card_sumset_ge hK hAne hap h (by omega) le_rfl).trans (card_sumset_le_of_avoids hA)
  by_cases hmt : Nat.card {x : G // h • x = t} ≤ 1
  · refine ⟨⊥, ?_⟩
    rw [fval_bot]
    apply (Nat.le_div_iff_mul_le (by omega)).2
    have hApos := hAne.card_pos
    have e1 : A.card * h = h * (A.card - 1) + h := by
      obtain ⟨a1, ha1⟩ : ∃ a1, A.card = a1 + 1 := ⟨A.card - 1, by omega⟩
      rw [ha1, Nat.add_sub_cancel]; ring
    omega
  · push Not at hmt
    obtain ⟨y, hy⟩ : ∃ y : G, h • y = t := by
      by_contra hcon
      push Not at hcon
      have : Nat.card {x : G // h • x = t} = 0 := by
        rw [Nat.card_eq_zero]; left; exact ⟨fun x => hcon x.1 x.2⟩
      omega
    set A' := A.image (· + -y) with hA'_def
    have hsum' : sumset A' h = (sumset A h).image (· + h • -y) := sumset_translate A (-y) h
    have hA' : Avoids A' h 0 := by
      rw [avoids_iff, hsum']
      intro h0
      obtain ⟨z, hz, hz0⟩ := Finset.mem_image.1 h0
      have : z = t := by
        rw [← hy]
        have := congrArg (· + h • y) hz0
        simpa [smul_neg] using this
      exact (avoids_iff.1 hA) (this ▸ hz)
    have hap' : stab (sumset A' h) = ⊥ := by rw [hsum', stab_image_add]; exact hap
    have hm' : 2 ≤ Nat.card {x : G // h • x = 0} := by
      have : Nat.card {x : G // h • x = 0} = Nat.card {x : G // h • x = t} :=
        Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight y) (fun x => by
          simp only [Equiv.coe_addRight, smul_add, hy]
          constructor
          · intro hx; rw [hx, zero_add]
          · intro hx; simpa using hx))
      omega
    have hcard : A'.card = A.card := card_image_of_injective _ (add_left_injective _)
    have hc := core hK ih hh hN hA' (hAne.image _) hap' hm'
    rw [hcard] at hc
    have ht : t = 0 + h • y := by rw [zero_add, hy]
    rw [ht, Bd_add_nsmul_iff]
    exact hc

theorem main (hK : KneserAperiodic.{u}) : ∀ N, MainStmt.{u} N := by
  intro N
  induction N with
  | zero =>
    intro G _ _ _ h t A hh hN
    have := Nat.card_pos (α := G)
    omega
  | succ N ih =>
    intro G _ _ _ h t A hh hN hA
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact Bd_zero h t
    rcases Nat.lt_or_ge h 2 with h1 | h2
    · obtain rfl : h = 1 := by omega
      exact bound_h_one hA
    by_cases hper : stab (sumset A h) = ⊥
    · exact step_aperiodic hK ih h2 hN hA hAne hper
    · exact step_periodic ih hh hN hA hper

/-- **Theorem 1** (under Kneser's theorem for aperiodic sumsets). -/
theorem upper_bound_of_kneser (hK : KneserAperiodic.{u}) {G : Type u} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (h : ℕ) (hh : 1 ≤ h) (t : G) (A : Finset G)
    (hA : ∀ f : Fin h → G, (∀ i, f i ∈ A) → ∑ i, f i ≠ t) :
    ∃ L : AddSubgroup G, A.card ≤ Nat.card L *
      ((L.index - Nat.card {x : G ⧸ L // h • x = (t : G ⧸ L)} + h - 1) / h) :=
  main hK _ G h t A hh le_rfl hA

end OneInH

-- ===== Part: Cyclic =====

/-!
# Corollary 3: the exact value for cyclic groups, and Bajnok's F.5 (under Kneser)
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OneInH

/-! ### Subgroups of `ZMod n` -/

/-- For `L ≤ ZMod n` of index `d`: `d ∣ n`, `|L| = n/d`, and the number of solutions of
`h y = t` in the quotient is `gcd(d,h)` or `0`. -/
theorem zmod_subgroup_data (n : ℕ) [NeZero n] (L : AddSubgroup (ZMod n)) (h : ℕ)
    (t : ZMod n) :
    L.index ∣ n ∧ Nat.card L = n / L.index ∧
      Ncnt L h t = if L.index.gcd h ∣ t.val then L.index.gcd h else 0 := by
  set d := L.index with hd
  have hdn : d ∣ n := by
    have := L.index_dvd_card
    rwa [Nat.card_zmod] at this
  have hd0 : 0 < d := Nat.pos_of_ne_zero L.index_ne_zero_of_finite
  have : NeZero d := ⟨hd0.ne'⟩
  set ψ : ZMod n →+ ZMod d := (ZMod.castHom hdn (ZMod d)).toAddMonoidHom with hψ
  have hψs : Function.Surjective ψ := ZMod.castHom_surjective hdn
  have hψx : ∀ x : ZMod n, ψ x = (x.val : ZMod d) := by
    intro x
    show (ZMod.castHom hdn (ZMod d)) x = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hcardL : Nat.card L * d = n := by rw [hd, AddSubgroup.card_mul_index, Nat.card_zmod]
  have hcardK : Nat.card ψ.ker * d = n := by
    have := AddSubgroup.card_mul_index ψ.ker
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective ψ hψs,
      AddSubgroup.card_top, Nat.card_zmod, Nat.card_zmod] at this
    exact this
  have hle : ψ.ker ≤ L := by
    intro x hx
    rw [AddMonoidHom.mem_ker, hψx, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨c, hc⟩ := hx
    have hx' : x = c • (d • (1 : ZMod n)) := by
      rw [smul_smul, nsmul_eq_mul, mul_one, mul_comm, ← hc]
      exact (ZMod.natCast_zmod_val x).symm
    rw [hx']
    exact L.nsmul_mem (AddSubgroup.nsmul_index_mem L 1) c
  have hLK : ψ.ker = L := by
    apply AddSubgroup.eq_of_le_of_card_ge hle
    have h1 : Nat.card L * d = Nat.card ψ.ker * d := by rw [hcardL, hcardK]
    exact (Nat.eq_of_mul_eq_mul_right hd0 h1).le
  let e : ZMod n ⧸ L ≃+ ZMod d :=
    (QuotientAddGroup.quotientAddEquivOfEq hLK.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψs)
  have he : ∀ x : ZMod n, e (x : ZMod n ⧸ L) = ψ x := fun x => rfl
  refine ⟨hdn, Nat.eq_div_of_mul_eq_left hd0.ne' hcardL, ?_⟩
  have hN : Ncnt L h t = Nat.card {z : ZMod d // h • z = ((t.val : ℕ) : ZMod d)} := by
    rw [Ncnt]
    refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun y => ?_)
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [← hψx, ← he, ← map_nsmul]
    exact e.injective.eq_iff.symm
  rw [hN, card_zmod_nsmul_eq, ZMod.val_natCast]
  simp only [Nat.dvd_mod_iff (Nat.gcd_dvd_left d h)]

/-! ### The construction -/

/-- The set `{a + i + d j : i < l, j < n/d}` in `ZMod n`. -/
def progSet (n d l : ℕ) (a : ℤ) : Finset (ZMod n) :=
  ((Finset.range l) ×ˢ (Finset.range (n / d))).image
    fun ij => ((a + ij.1 + d * ij.2 : ℤ) : ZMod n)

theorem card_progSet {n d l : ℕ} (a : ℤ) (hd : d ∣ n) (hd0 : 0 < d) (hl : l ≤ d) :
    (progSet n d l a).card = l * (n / d) := by
  obtain ⟨k, hk⟩ := hd
  have hnd : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ hd0]
  rw [progSet, card_image_of_injOn, card_product, card_range, card_range]
  rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' heq
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, hnd] at hij hij'
  simp only at heq
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
  have hdn : (d : ℤ) ∣ (n : ℤ) := ⟨k, by rw [hk]; push_cast; ring⟩
  have e1 : (a + (i' : ℤ) + d * j') - (a + i + d * j) = ((i' : ℤ) - i) + d * ((j' : ℤ) - j) := by
    ring
  rw [e1] at heq
  have hi : (i' : ℤ) - i = 0 := by
    have h1 : (d : ℤ) ∣ (i' : ℤ) - i := by
      have := hdn.trans heq
      exact (Int.dvd_add_left (dvd_mul_right _ _)).1 this
    apply Int.eq_zero_of_abs_lt_dvd h1
    rw [abs_lt]
    constructor <;> omega
  have hj : (j' : ℤ) - j = 0 := by
    rw [hi, zero_add, hk] at heq
    push_cast at heq
    have h2 : (k : ℤ) ∣ (j' : ℤ) - j :=
      (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd0.ne') heq)
    apply Int.eq_zero_of_abs_lt_dvd h2
    rw [abs_lt]
    constructor <;> omega
  simp only [Prod.mk.injEq]
  constructor <;> omega

theorem avoids_progSet {n d l h r : ℕ} [NeZero n] {a : ℤ} (t : ZMod n) (hd : d ∣ n)
    (hd0 : 0 < d) (hh : 0 < h) (hr : 1 ≤ r) (hlr : 1 ≤ l → h * (l - 1) + r < d)
    (ha : (d : ℤ) ∣ h * a - (t.val + r)) : Avoids (progSet n d l a) h t := by
  intro f hf hsum
  choose ij hij hf' using fun k => Finset.mem_image.1 (hf k)
  have hij' : ∀ k, (ij k).1 < l ∧ (ij k).2 < n / d := by
    intro k
    have := hij k
    simp only [Finset.mem_product, Finset.mem_range] at this
    exact this
  have hl1 : 1 ≤ l := by have := (hij' ⟨0, hh⟩).1; omega
  set ψ := ZMod.castHom hd (ZMod d) with hψ
  have h1 : ψ (∑ k, f k) = ψ t := by rw [hsum]
  rw [map_sum] at h1
  have h2 : ∀ k, ψ (f k) = ((a + (ij k).1 : ℤ) : ZMod d) := by
    intro k
    rw [← hf' k, map_intCast]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero]
  simp only [h2] at h1
  have h3 : ψ t = ((t.val : ℤ) : ZMod d) := by
    rw [hψ, ZMod.castHom_apply, ZMod.cast_eq_val]
    push_cast
    rfl
  rw [h3, ← Int.cast_sum, ZMod.intCast_eq_intCast_iff_dvd_sub, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  set S : ℤ := ∑ k, ((ij k).1 : ℤ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have hSle : S ≤ h * (l - 1 : ℕ) := by
    calc S ≤ ∑ _k : Fin h, ((l - 1 : ℕ) : ℤ) :=
          Finset.sum_le_sum fun k _ => by have := (hij' k).1; omega
      _ = h * (l - 1 : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiv : (d : ℤ) ∣ r + S := by
    have := dvd_add h1 ha
    have e1 : (t.val : ℤ) - (h * a + S) + (h * a - (t.val + r)) = -(r + S) := by ring
    rw [e1] at this
    exact (dvd_neg).1 this
  have hlt := hlr hl1
  have hz := Int.eq_zero_of_abs_lt_dvd hdiv (by
    rw [abs_lt]
    constructor
    · omega
    · have : (h : ℤ) * ((l - 1 : ℕ) : ℤ) + r < d := by exact_mod_cast hlt
      omega)
  omega

/-- For every divisor `d` of `n` the value at `d` is attained. -/
theorem exists_set_aux {n d h l r : ℕ} [NeZero n] (hh : 0 < h) (t : ZMod n) (hd : d ∣ n)
    (hd0 : 0 < d) (hr1 : 1 ≤ r) (hgr : d.gcd h ∣ t.val + r) (hl : l ≤ d)
    (hlr : 1 ≤ l → h * (l - 1) + r < d) :
    ∃ A : Finset (ZMod n), Avoids A h t ∧ A.card = l * (n / d) := by
  obtain ⟨c, hc⟩ := hgr
  refine ⟨progSet n d l (d.gcdB h * c), avoids_progSet t hd hd0 hh hr1 hlr ?_,
    card_progSet _ hd hd0 hl⟩
  have hb := Nat.gcd_eq_gcd_ab d h
  have e1 : (h : ℤ) * (d.gcdB h * c) - (t.val + r) = -(d * (d.gcdA h * c)) := by
    have : ((t.val + r : ℕ) : ℤ) = (d.gcd h : ℤ) * c := by rw [hc]; push_cast; ring
    push_cast at this
    rw [this, hb]
    ring
  rw [e1]
  exact (dvd_neg).2 (dvd_mul_right _ _)

theorem exists_set_of_divisor {n h : ℕ} [NeZero n] (hh : 0 < h) (t : ZMod n) {d : ℕ}
    (hd : d ∈ n.divisors) :
    ∃ A : Finset (ZMod n), Avoids A h t ∧
      A.card = (d - (if d.gcd h ∣ t.val then d.gcd h else 0) + h - 1) / h * (n / d) := by
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hg0 : 0 < d.gcd h := Nat.gcd_pos_of_pos_left _ hd0
  have hgd : d.gcd h ∣ d := Nat.gcd_dvd_left d h
  have hgh : d.gcd h ∣ h := Nat.gcd_dvd_right d h
  have hgle : d.gcd h ≤ d := Nat.le_of_dvd hd0 hgd
  -- `l ≤ d` in both cases
  have hlle : ∀ N, (d - N + h - 1) / h ≤ d := by
    intro N
    apply Nat.div_le_of_le_mul
    have : d + h - 1 ≤ h * d := by
      have h1 : h * d = d + (h - 1) * d := by
        rw [Nat.sub_one_mul]
        have : d ≤ h * d := Nat.le_mul_of_pos_left d hh
        omega
      have h2 : h - 1 ≤ (h - 1) * d := Nat.le_mul_of_pos_right _ hd0
      omega
    omega
  have hceil : ∀ x, h * ((x + h - 1) / h) ≤ x + h - 1 := fun x => Nat.mul_div_le _ _
  by_cases hgT : d.gcd h ∣ t.val
  · -- `g ∣ t`: take `r = g`
    rw [ite_eq_left hgT]
    refine exists_set_aux hh t hdn hd0 hg0 (dvd_add hgT dvd_rfl) (hlle _) ?_
    intro hl1
    have h1 := hceil (d - d.gcd h)
    have hpos : 1 ≤ d - d.gcd h := by
      by_contra hcon
      push Not at hcon
      have : (d - d.gcd h + h - 1) / h = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have e1 : h * ((d - d.gcd h + h - 1) / h - 1) = h * ((d - d.gcd h + h - 1) / h) - h :=
      Nat.mul_sub_one _ _
    omega
  · -- `g ∤ t`: take `r = g - t mod g`
    rw [ite_eq_right hgT]
    have hmod : t.val % d.gcd h ≠ 0 := fun h0 => hgT (Nat.dvd_of_mod_eq_zero h0)
    have hmodlt : t.val % d.gcd h < d.gcd h := Nat.mod_lt _ hg0
    refine exists_set_aux (r := d.gcd h - t.val % d.gcd h) hh t hdn hd0 (by omega) ?_
      (hlle 0) ?_
    · have := Nat.div_add_mod t.val (d.gcd h)
      exact ⟨t.val / d.gcd h + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
    · intro hl1
      rw [Nat.sub_zero] at hl1 ⊢
      have h1 := hceil d
      have e1 : h * ((d + h - 1) / h - 1) = h * ((d + h - 1) / h) - h := Nat.mul_sub_one _ _
      have hlt : h * ((d + h - 1) / h - 1) < d := by omega
      have hdvd : d.gcd h ∣ d - h * ((d + h - 1) / h - 1) :=
        Nat.dvd_sub hgd (Dvd.dvd.mul_right hgh _)
      have hge : d.gcd h ≤ d - h * ((d + h - 1) / h - 1) := Nat.le_of_dvd (by omega) hdvd
      omega

/-- **Corollary 3** (under Kneser's theorem for aperiodic sumsets). -/
theorem zmod_exact_of_kneser (hK : KneserAperiodic.{0}) (n h : ℕ) (hn : 0 < n) (hh : 0 < h)
    (t : ZMod n) :
    IsGreatest {k | ∃ A : Finset (ZMod n),
        (∀ f : Fin h → ZMod n, (∀ i, f i ∈ A) → ∑ i, f i ≠ t) ∧ A.card = k}
      (n.divisors.sup fun d =>
        (d - (if d.gcd h ∣ t.val then d.gcd h else 0) + h - 1) / h * (n / d)) := by
  have : NeZero n := ⟨hn.ne'⟩
  set F : ℕ → ℕ := fun d =>
    (d - (if d.gcd h ∣ t.val then d.gcd h else 0) + h - 1) / h * (n / d) with hF
  constructor
  · obtain ⟨d, hd, hdF⟩ :=
      Finset.exists_mem_eq_sup n.divisors ⟨n, Nat.mem_divisors_self n hn.ne'⟩ F
    obtain ⟨A, hA, hcard⟩ := exists_set_of_divisor hh t hd
    exact ⟨A, hA, by rw [hcard, hdF]⟩
  · rintro k ⟨A, hA, rfl⟩
    obtain ⟨L, hL⟩ := upper_bound_of_kneser hK h hh t A hA
    change A.card ≤ fval L h t at hL
    obtain ⟨hdn, hcardL, hN⟩ := zmod_subgroup_data n L h t
    have hmem : L.index ∈ n.divisors := Nat.mem_divisors.2 ⟨hdn, hn.ne'⟩
    rw [fval, hN, hcardL, mul_comm] at hL
    exact hL.trans (Finset.le_sup (f := F) hmem)

/-- The integer form used in Bajnok's book: `⌊(d - 1 - g)/h⌋ + 1 = ⌈(d - g)/h⌉` for `g ≤ d`. -/
theorem floor_form (d g h : ℕ) (hgd : g ≤ d) (hh : 0 < h) :
    (((d : ℤ) - 1 - g) / h + 1).toNat = (d - g + h - 1) / h := by
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have e1 : ((d : ℤ) - 1 - g) / h + 1 = ((d : ℤ) - 1 - g + 1 * h) / h := by
    rw [Int.add_mul_ediv_right _ _ hh']
  have e2 : ((d : ℤ) - 1 - g + 1 * h) = ((d - g + h - 1 : ℕ) : ℤ) := by
    have : 1 ≤ d - g + h := by omega
    push_cast [Nat.sub_add_comm hgd, this]
    omega
  rw [e1, e2, ← Int.natCast_ediv, Int.toNat_natCast]

/-- **Bajnok's conjecture F.5** (under Kneser's theorem for aperiodic sumsets). -/
theorem bajnok_F5_of_kneser (hK : KneserAperiodic.{0}) (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    IsGreatest {k | ∃ A : Finset (ZMod n),
        (∀ f : Fin h → ZMod n, (∀ i, f i ∈ A) → ∑ i, f i ≠ 0) ∧ A.card = k}
      (n.divisors.sup fun d => (((d : ℤ) - 1 - d.gcd h) / h + 1).toNat * (n / d)) := by
  have H := zmod_exact_of_kneser hK n h hn hh 0
  have hsup : (n.divisors.sup fun d =>
        (d - (if d.gcd h ∣ (0 : ZMod n).val then d.gcd h else 0) + h - 1) / h * (n / d)) =
      n.divisors.sup fun d => (((d : ℤ) - 1 - d.gcd h) / h + 1).toNat * (n / d) := by
    apply Finset.sup_congr rfl
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [ZMod.val_zero, ite_eq_left (dvd_zero _),
      floor_form d (d.gcd h) h (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d h)) hh]
  rwa [hsup] at H

end OneInH

-- ===== Part: Kneser =====

/-!
# Kneser's addition theorem for finite abelian groups

Proof of M. DeVos, *A short proof of Kneser's addition theorem for abelian groups* (2014):
induction on `|A + B| + |A|`, quotient by the stabilizer, then the "convergent" argument.
We prove `|A + K| + |B + K| ≤ |A + B| + |K|` with `K = stab (A + B)`.
-/

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OneInH

universe u

section Lemmas

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem mem_sat_singleton {H : AddSubgroup G} {c y : G} : y ∈ sat H {c} ↔ y - c ∈ H := by
  simp [mem_sat]

theorem stab_empty : stab (∅ : Finset G) = ⊤ :=
  eq_top_iff.2 fun g _ => mem_stab.2 fun x hx => by simp at hx

open Classical in
/-- For `H' ≤ H` and `c ∈ U`: `|U + H'| + |H| ≤ |U + H| + |(U ∩ (c + H)) + H'|`. -/
theorem sat_coset_bound {H' H : AddSubgroup G} (hle : H' ≤ H) (U : Finset G) {c : G}
    (hc : c ∈ U) :
    (sat H' U).card + Nat.card H ≤
      (sat H U).card + (sat H' (U.filter (fun x => x - c ∈ H))).card := by
  classical
  set P := sat H {c} with hP
  have h1 : sat H' U ∪ P ⊆ sat H U := by
    apply union_subset (sat_mono hle (Subset.refl _))
    intro y hy
    rw [mem_sat_singleton] at hy
    exact mem_sat.2 ⟨c, hc, hy⟩
  have h2 : sat H' U ∩ P ⊆ sat H' (U.filter (fun x => x - c ∈ H)) := by
    intro y hy
    rw [mem_inter, mem_sat_singleton] at hy
    obtain ⟨x, hx, hyx⟩ := mem_sat.1 hy.1
    refine mem_sat.2 ⟨x, mem_filter.2 ⟨hx, ?_⟩, hyx⟩
    have : x - c = (y - c) - (y - x) := by abel
    rw [this]
    exact H.sub_mem hy.2 (hle hyx)
  have h3 := card_union_add_card_inter (sat H' U) P
  have h4 := card_le_card h1
  have h5 := card_le_card h2
  have h6 : P.card = Nat.card H := card_sat_singleton H c
  omega

theorem add_add_le_of_dvd {m x y z : ℕ} (hx : m ∣ x) (hy : m ∣ y) (hz : m ∣ z)
    (hlt : x + y < z) : x + y + m ≤ z := by
  obtain ⟨α, rfl⟩ := hx
  obtain ⟨β, rfl⟩ := hy
  obtain ⟨γ, rfl⟩ := hz
  have h1 : α + β < γ := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_left m hc
    rw [Nat.mul_add] at this
    omega
  have := Nat.mul_le_mul_left m (show α + β + 1 ≤ γ by omega)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
  exact this

theorem disjoint_of_coset {S C X : Finset G} {H : AddSubgroup G} {c h0 : G}
    (hCH : H ≤ stab C) (hCS : C ⊆ S) (hX : ∀ z ∈ X, z - c ∈ H) (hh0 : h0 ∈ H)
    (hout : c + h0 ∉ S) : Disjoint C X := by
  rw [Finset.disjoint_left]
  intro z hzC hzX
  have hg : c + h0 - z ∈ H := by
    have : c + h0 - z = h0 - (z - c) := by abel
    rw [this]
    exact H.sub_mem hh0 (hX z hzX)
  have h1 := add_mem_of_mem_stab (hCH hg) hzC
  have : z + (c + h0 - z) = c + h0 := by abel
  rw [this] at h1
  exact hout (hCS h1)

theorem stab_le_of_coset {X : Finset G} {H : AddSubgroup G} {c : G} (hXne : X.Nonempty)
    (hX : ∀ z ∈ X, z - c ∈ H) : stab X ≤ H := by
  intro g hg
  obtain ⟨z, hz⟩ := hXne
  have h1 := hX _ (add_mem_of_mem_stab hg hz)
  have h2 := hX z hz
  have : g = (z + g - c) - (z - c) := by abel
  rw [this]
  exact H.sub_mem h1 h2

theorem card_stab_lt_of_coset {X : Finset G} {H : AddSubgroup G} {c h0 : G}
    (hXne : X.Nonempty) (hX : ∀ z ∈ X, z - c ∈ H) (hh0 : h0 ∈ H) (hout : c + h0 ∉ X) :
    Nat.card (stab X) < Nat.card H := by
  have hle := stab_le_of_coset hXne hX
  rcases Nat.lt_or_ge (Nat.card (stab X)) (Nat.card H) with h | h
  · exact h
  · exfalso
    have heq := AddSubgroup.eq_of_le_of_card_ge hle h
    obtain ⟨z, hz⟩ := hXne
    have hg : c + h0 - z ∈ stab X := by
      rw [heq]
      have : c + h0 - z = h0 - (z - c) := by abel
      rw [this]
      exact H.sub_mem hh0 (hX z hz)
    have h1 := add_mem_of_mem_stab hg hz
    have : z + (c + h0 - z) = c + h0 := by abel
    rw [this] at h1
    exact hout h1

theorem stab_union_eq {C X : Finset G} {H : AddSubgroup G} {c h0 : G}
    (hCH : H ≤ stab C) (hXne : X.Nonempty) (hX : ∀ z ∈ X, z - c ∈ H) (hh0 : h0 ∈ H)
    (hout : c + h0 ∉ C ∪ X) : stab (C ∪ X) = stab X := by
  apply le_antisymm
  · intro g hg
    obtain ⟨z, hz⟩ := hXne
    have hgH : g ∈ H := by
      have hzg := add_mem_of_mem_stab hg (mem_union_right C hz)
      rcases mem_union.1 hzg with hC | hXg
      · exfalso
        have hw : c + h0 - z ∈ H := by
          have : c + h0 - z = h0 - (z - c) := by abel
          rw [this]
          exact H.sub_mem hh0 (hX z hz)
        have h1 := add_mem_of_mem_stab (hCH hw) hC
        have h2 : z + g + (c + h0 - z) + -g ∈ C ∪ X :=
          add_mem_of_mem_stab ((stab (C ∪ X)).neg_mem hg) (mem_union_left X h1)
        have : z + g + (c + h0 - z) + -g = c + h0 := by abel
        rw [this] at h2
        exact hout h2
      · have : g = (z + g - c) - (z - c) := by abel
        rw [this]
        exact H.sub_mem (hX _ hXg) (hX z hz)
    rw [mem_stab]
    intro x hx
    have hxg := add_mem_of_mem_stab hg (mem_union_right C hx)
    rcases mem_union.1 hxg with hC | hXg
    · exfalso
      have hw : c + h0 - (x + g) ∈ H := by
        have : c + h0 - (x + g) = h0 - (x - c) - g := by abel
        rw [this]
        exact H.sub_mem (H.sub_mem hh0 (hX x hx)) hgH
      have h1 := add_mem_of_mem_stab (hCH hw) hC
      have : x + g + (c + h0 - (x + g)) = c + h0 := by abel
      rw [this] at h1
      exact hout (mem_union_left X h1)
    · exact hXg
  · intro g hg
    have hgH := stab_le_of_coset hXne hX hg
    rw [mem_stab]
    intro y hy
    rcases mem_union.1 hy with hC | hXy
    · exact mem_union_left X (add_mem_of_mem_stab (hCH hgH) hC)
    · exact mem_union_right C (add_mem_of_mem_stab hg hXy)

end Lemmas

/-- The statement proved by induction on `N ≥ |A + B| + |A|`. -/
def KStmt (N : ℕ) : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G),
    A.Nonempty → B.Nonempty → (A + B).card + A.card ≤ N →
      (sat (stab (A + B)) A).card + (sat (stab (A + B)) B).card ≤
        (A + B).card + Nat.card (stab (A + B))

/-- The main step of DeVos' proof: `A + B` aperiodic and `∅ ≠ A ∩ B ≠ A`. -/
theorem devos_core {N : ℕ} (ih : KStmt.{u} N) {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B : Finset G} (hN : (A + B).card + A.card ≤ N + 1)
    (hI : (A ∩ B).Nonempty) (hI' : A ∩ B ≠ A) (hap : stab (A + B) = ⊥) :
    A.card + B.card ≤ (A + B).card + 1 := by
  classical
  set U := A ∪ B with hU
  set I := A ∩ B with hIdef
  have hUI : U.card + I.card = A.card + B.card := card_union_add_card_inter A B
  have hIA : I.card < A.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hI'⟩)
  have hAne : A.Nonempty := hI.mono inter_subset_left
  have hUne : U.Nonempty := hAne.mono subset_union_left
  -- convergents
  set cands := (A + B).powerset.filter
    (fun C => I.card + (sat (stab C) U).card ≤ C.card + Nat.card (stab C)) with hcands
  have hIU : I + U ⊆ A + B := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    rcases mem_union.1 hy with hyA | hyB
    · rw [add_comm x y]
      exact add_mem_add hyA (mem_inter.1 hx).2
    · exact add_mem_add (mem_inter.1 hx).1 hyB
  have hC0 : I + U ∈ cands := by
    rw [hcands, mem_filter, mem_powerset]
    refine ⟨hIU, ?_⟩
    have hm : (I + U).card + I.card ≤ N := by
      have := card_le_card hIU
      omega
    have h1 := ih G I U hI hUne hm
    have h2 := card_le_card_sat (stab (I + U)) I
    omega
  obtain ⟨C, hCmem, hCmin⟩ := cands.exists_min_image (fun C => Nat.card (stab C)) ⟨_, hC0⟩
  rw [hcands, mem_filter, mem_powerset] at hCmem
  obtain ⟨hCsub, hCconv⟩ := hCmem
  have hCne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hCe
    rw [hCe, stab_empty, sat_top hUne, AddSubgroup.card_top, card_empty, card_univ,
      ← Nat.card_eq_fintype_card] at hCconv
    have := hI.card_pos
    omega
  set H := stab C with hHdef
  have hnotconv : ∀ C' ⊆ A + B, Nat.card (stab C') < Nat.card H →
      C'.card + Nat.card (stab C') < I.card + (sat (stab C') U).card := by
    intro C' hC' hlt
    by_contra hcon
    push Not at hcon
    have := hCmin C' (by rw [hcands, mem_filter, mem_powerset]; exact ⟨hC', hcon⟩)
    omega
  by_cases hH : H = ⊥
  · rw [hH, sat_bot, AddSubgroup.card_bot] at hCconv
    have := card_le_card hCsub
    omega
  exfalso
  have hHcard : 1 < Nat.card H := (AddSubgroup.one_lt_card_iff_ne_bot H).2 hH
  obtain ⟨a, ha, b, hb, h0, hh0, hout⟩ : ∃ a ∈ A, ∃ b ∈ B, ∃ h0 ∈ H, a + b + h0 ∉ A + B := by
    by_contra hcon
    push Not at hcon
    apply hH
    rw [eq_bot_iff]
    intro g hg
    rw [← hap, mem_stab]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hx
    exact hcon a ha b hb g hg
  have hCH : H ≤ stab C := le_rfl
  -- one pair `(A_i, B_i)` inside the cosets `a + H`, `b + H`
  have pair : ∀ Ai Bi : Finset G, Ai ⊆ A → Bi ⊆ B → Ai.Nonempty → Bi.Nonempty →
      (∀ z ∈ Ai + Bi, z - (a + b) ∈ H) →
      (sat H U).card + (sat (stab (Ai + Bi)) Ai).card + (sat (stab (Ai + Bi)) Bi).card <
          Nat.card H + (sat (stab (Ai + Bi)) U).card ∧
        (Ai + Bi).card + C.card ≤ (A + B).card ∧
        (sat (stab (Ai + Bi)) Ai).card + (sat (stab (Ai + Bi)) Bi).card ≤
          (Ai + Bi).card + Nat.card (stab (Ai + Bi)) ∧
        stab (Ai + Bi) ≤ H := by
    intro Ai Bi hAi hBi hAine hBine hXi
    have hXsub : Ai + Bi ⊆ A + B := add_subset_add hAi hBi
    have hXne : (Ai + Bi).Nonempty := hAine.add hBine
    have hdisj : Disjoint C (Ai + Bi) := disjoint_of_coset hCH hCsub hXi hh0 hout
    have hHiH : stab (Ai + Bi) ≤ H := stab_le_of_coset hXne hXi
    have hHilt : Nat.card (stab (Ai + Bi)) < Nat.card H :=
      card_stab_lt_of_coset hXne hXi hh0 fun hm => hout (hXsub hm)
    have hCX : stab (C ∪ (Ai + Bi)) = stab (Ai + Bi) :=
      stab_union_eq hCH hXne hXi hh0 fun hm => hout ((union_subset hCsub hXsub) hm)
    have hnc := hnotconv (C ∪ (Ai + Bi)) (union_subset hCsub hXsub) (by rw [hCX]; exact hHilt)
    rw [hCX, card_union_of_disjoint hdisj] at hnc
    have hCXcard : C.card + (Ai + Bi).card ≤ (A + B).card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset hCsub hXsub)
    have hmeas : (Ai + Bi).card + Ai.card ≤ N := by
      have := hCne.card_pos
      have := card_le_card hAi
      omega
    have hIH := ih G Ai Bi hAine hBine hmeas
    refine ⟨by omega, by omega, hIH, hHiH⟩
  -- the four pieces
  set A1 := A.filter (fun x => x - a ∈ H) with hA1
  set B2 := B.filter (fun x => x - a ∈ H) with hB2
  set A2 := A.filter (fun x => x - b ∈ H) with hA2
  set B1 := B.filter (fun x => x - b ∈ H) with hB1
  have hX1 : ∀ z ∈ A1 + B1, z - (a + b) ∈ H := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    have : x + y - (a + b) = (x - a) + (y - b) := by abel
    rw [this]
    exact H.add_mem (mem_filter.1 hx).2 (mem_filter.1 hy).2
  have hX2 : ∀ z ∈ A2 + B2, z - (a + b) ∈ H := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    have : x + y - (a + b) = (x - b) + (y - a) := by abel
    rw [this]
    exact H.add_mem (mem_filter.1 hx).2 (mem_filter.1 hy).2
  have haA1 : a ∈ A1 := mem_filter.2 ⟨ha, by simp⟩
  have hbB1 : b ∈ B1 := mem_filter.2 ⟨hb, by simp⟩
  obtain ⟨E1, D1, K1, S1⟩ := pair A1 B1 (filter_subset _ _) (filter_subset _ _) ⟨a, haA1⟩
    ⟨b, hbB1⟩ hX1
  set H1 := stab (A1 + B1) with hH1
  have hUa : U.filter (fun x => x - a ∈ H) = A1 ∪ B2 := by rw [hU, filter_union]
  have hUb : U.filter (fun x => x - b ∈ H) = A2 ∪ B1 := by rw [hU, filter_union]
  have La := sat_coset_bound S1 U (c := a) (mem_union_left _ ha)
  have Lb := sat_coset_bound S1 U (c := b) (mem_union_right _ hb)
  rw [hUa] at La
  rw [hUb] at Lb
  have hB2ne : B2.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hB2e
    rw [hB2e, union_empty] at La
    omega
  have hA2ne : A2.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hA2e
    rw [hA2e, empty_union] at Lb
    omega
  have hab : a - b ∉ H := by
    intro habH
    have hB21 : B2 = B1 := by
      rw [hB2, hB1]
      apply filter_congr
      intro x _
      constructor
      · intro hx
        have : x - b = (x - a) + (a - b) := by abel
        rw [this]
        exact H.add_mem hx habH
      · intro hx
        have : x - a = (x - b) - (a - b) := by abel
        rw [this]
        exact H.sub_mem hx habH
    rw [hB21, sat_union H1 A1 B1] at La
    have := card_union_le (sat H1 A1) (sat H1 B1)
    omega
  obtain ⟨E2, D2, K2, S2⟩ := pair A2 B2 (filter_subset _ _) (filter_subset _ _) hA2ne hB2ne hX2
  set H2 := stab (A2 + B2) with hH2
  -- inequality (2) for `i = 1, 2`
  have T1 : (sat H1 A1).card + (sat H1 B1).card + Nat.card H1 ≤ Nat.card H := by
    have := card_le_card (sat_mono S1 (Subset.refl U))
    exact add_add_le_of_dvd (card_dvd_card_sat H1 A1) (card_dvd_card_sat H1 B1)
      (AddSubgroup.card_dvd_of_le S1) (by omega)
  have T2 : (sat H2 A2).card + (sat H2 B2).card + Nat.card H2 ≤ Nat.card H := by
    have := card_le_card (sat_mono S2 (Subset.refl U))
    exact add_add_le_of_dvd (card_dvd_card_sat H2 A2) (card_dvd_card_sat H2 B2)
      (AddSubgroup.card_dvd_of_le S2) (by omega)
  have hA1c := card_le_card_sat H1 A1
  have hB1c := card_le_card_sat H1 B1
  have hA2c := card_le_card_sat H2 A2
  have hB2c := card_le_card_sat H2 B2
  -- inequality (3): the parts of the two cosets outside `U`
  set S := univ.filter (fun y => y - a ∈ H ∧ y ∉ U) with hS
  set T := univ.filter (fun y => y - b ∈ H ∧ y ∉ U) with hT
  have hSTU : U.card + S.card + T.card ≤ (sat H U).card := by
    have hdUS : Disjoint U S := by
      rw [Finset.disjoint_left]
      intro y hy hyS
      exact (mem_filter.1 hyS).2.2 hy
    have hdUT : Disjoint U T := by
      rw [Finset.disjoint_left]
      intro y hy hyT
      exact (mem_filter.1 hyT).2.2 hy
    have hdST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro y hyS hyT
      apply hab
      have : a - b = (y - b) - (y - a) := by abel
      rw [this]
      exact H.sub_mem (mem_filter.1 hyT).2.1 (mem_filter.1 hyS).2.1
    have hsub : U ∪ S ∪ T ⊆ sat H U := by
      apply union_subset (union_subset (subset_sat H U) _)
      · intro y hy
        exact mem_sat.2 ⟨b, mem_union_right _ hb, (mem_filter.1 hy).2.1⟩
      · intro y hy
        exact mem_sat.2 ⟨a, mem_union_left _ ha, (mem_filter.1 hy).2.1⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hdUT, hdST⟩),
      card_union_of_disjoint hdUS] at this
    exact this
  have hABnc : (A + B).card + 1 < I.card + U.card := by
    have := hnotconv (A + B) (Subset.refl _) (by rw [hap, AddSubgroup.card_bot]; exact hHcard)
    rwa [hap, AddSubgroup.card_bot, sat_bot] at this
  have hPa : Nat.card H ≤ S.card + A1.card + B2.card := by
    have hsub : sat H {a} ⊆ S ∪ A1 ∪ B2 := by
      intro y hy
      rw [mem_sat_singleton] at hy
      by_cases hyU : y ∈ U
      · rcases mem_union.1 hyU with hyA | hyB
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hyA, hy⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hyB, hy⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hy, hyU⟩))
    have h1 := card_le_card hsub
    rw [card_sat_singleton] at h1
    have h2 := card_union_le (S ∪ A1) B2
    have h3 := card_union_le S A1
    omega
  have hPb : Nat.card H ≤ T.card + A2.card + B1.card := by
    have hsub : sat H {b} ⊆ T ∪ A2 ∪ B1 := by
      intro y hy
      rw [mem_sat_singleton] at hy
      by_cases hyU : y ∈ U
      · rcases mem_union.1 hyU with hyA | hyB
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hyA, hy⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hyB, hy⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hy, hyU⟩))
    have h1 := card_le_card hsub
    rw [card_sat_singleton] at h1
    have h2 := card_union_le (T ∪ A2) B1
    have h3 := card_union_le T A2
    omega
  omega

/-- Step 1 of DeVos' proof: pass to the quotient by the stabilizer. -/
theorem kneser_quot_step {N : ℕ} (ih : KStmt.{u} N) {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hN : (A + B).card + A.card ≤ N + 1) (hK : stab (A + B) ≠ ⊥) :
    (sat (stab (A + B)) A).card + (sat (stab (A + B)) B).card ≤
      (A + B).card + Nat.card (stab (A + B)) := by
  classical
  set K := stab (A + B) with hKdef
  letI : Fintype (G ⧸ K) := Fintype.ofFinite _
  set φ := QuotientAddGroup.mk' K with hφ
  set A' := A.image φ with hA'
  set B' := B.image φ with hB'
  have hsum : A' + B' = (A + B).image φ := (Finset.image_add φ).symm
  have hAB : (A + B).card = Nat.card K * ((A + B).image φ).card := by
    rw [← card_sat, sat_eq_self_of_le_stab le_rfl]
  have hcardK : 1 < Nat.card K := (AddSubgroup.one_lt_card_iff_ne_bot K).2 hK
  have hstab : stab (A' + B') = ⊥ := by
    rw [hsum, AddSubgroup.eq_bot_iff_forall]
    intro y hy
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K y
    have hgK : g ∈ K := by
      rw [hKdef, mem_stab]
      intro x hx
      have h1 : φ x + φ g ∈ (A + B).image φ := add_mem_of_mem_stab hy (mem_image_of_mem φ hx)
      rw [← map_add] at h1
      obtain ⟨x', hx', hxx'⟩ := mem_image.1 h1
      rw [hφ, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_iff_sub_mem] at hxx'
      have h2 := add_mem_of_mem_stab (K.neg_mem hxx') hx'
      have : x' + -(x' - (x + g)) = x + g := by abel
      rwa [this] at h2
    exact (QuotientAddGroup.eq_zero_iff g).2 hgK
  have hmeas : (A' + B').card + A'.card ≤ N := by
    have h1 : (A' + B').card < (A + B).card := by
      rw [hsum, hAB]
      have hpos : 0 < ((A + B).image φ).card := ((hA.add hB).image φ).card_pos
      nlinarith
    have h2 : A'.card ≤ A.card := card_image_le
    omega
  have h3 := ih (G ⧸ K) A' B' (hA.image φ) (hB.image φ) hmeas
  rw [hstab, sat_bot, sat_bot, AddSubgroup.card_bot] at h3
  rw [card_sat K A, card_sat K B, hAB, ← hsum]
  have h4 := Nat.mul_le_mul_left (Nat.card K) h3
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h4
  exact h4

/-- The aperiodic case: translate `B` so that `∅ ≠ A ∩ B ≠ A`, then `devos_core`. -/
theorem kneser_aperiodic_step {N : ℕ} (ih : KStmt.{u} N) {G : Type u} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A B : Finset G} (hA : A.Nonempty) (_hB : B.Nonempty)
    (hN : (A + B).card + A.card ≤ N + 1) (hK : stab (A + B) = ⊥) :
    A.card + B.card ≤ (A + B).card + 1 := by
  obtain ⟨a, rfl⟩ | ⟨a, ha, a', ha', hne⟩ := hA.exists_eq_singleton_or_nontrivial
  · rw [singleton_add, card_vadd_finset, card_singleton]
    omega
  · have hnot : a' - a ∉ stab B := by
      intro hmem
      have h1 : a' - a ∈ stab (A + B) := by
        have := stab_le_stab_add B A hmem
        rwa [add_comm B A] at this
      rw [hK, AddSubgroup.mem_bot, sub_eq_zero] at h1
      exact hne h1.symm
    obtain ⟨b, hb, hbout⟩ : ∃ b ∈ B, b + (a' - a) ∉ B := by
      by_contra hcon
      push Not at hcon
      exact hnot (mem_stab.2 hcon)
    set B1 := B.image (· + (a - b)) with hB1def
    have hB1 : B1.card = B.card := card_image_of_injective _ (add_left_injective _)
    have hsum1 : A + B1 = (A + B).image (· + (a - b)) := by
      ext z
      simp only [hB1def, mem_add, mem_image]
      constructor
      · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨x, hx, y + (a - b), ⟨y, hy, rfl⟩, by abel⟩
    have hI : (A ∩ B1).Nonempty :=
      ⟨a, mem_inter.2 ⟨ha, mem_image.2 ⟨b, hb, by abel⟩⟩⟩
    have hI' : A ∩ B1 ≠ A := by
      intro heq
      have h1 : a' ∈ A ∩ B1 := by rw [heq]; exact ha'
      obtain ⟨b', hb', hb'eq⟩ := mem_image.1 (mem_inter.1 h1).2
      have h2 : b' = b + (a' - a) := by rw [← hb'eq]; abel
      exact hbout (h2 ▸ hb')
    have hcard1 : (A + B1).card = (A + B).card := by
      rw [hsum1, card_image_of_injective _ (add_left_injective _)]
    have hstab1 : stab (A + B1) = ⊥ := by rw [hsum1, stab_image_add]; exact hK
    have h3 := devos_core ih (by rw [hcard1]; exact hN) hI hI' hstab1
    rw [hB1, hcard1] at h3
    exact h3

theorem kneser_all : ∀ N, KStmt.{u} N := by
  intro N
  induction N with
  | zero =>
    intro G _ _ _ A B hA hB hN
    have := hA.card_pos
    omega
  | succ N ih =>
    intro G _ _ _ A B hA hB hN
    by_cases hK : stab (A + B) = ⊥
    · rw [hK, sat_bot, sat_bot, AddSubgroup.card_bot]
      exact kneser_aperiodic_step ih hA hB hN hK
    · exact kneser_quot_step ih hA hB hN hK

/-- **Kneser's theorem** for finite abelian groups: with `K` the stabilizer of `A + B`,
`|A + K| + |B + K| ≤ |A + B| + |K|`. -/
theorem kneser {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (sat (stab (A + B)) A).card + (sat (stab (A + B)) B).card ≤
      (A + B).card + Nat.card (stab (A + B)) :=
  kneser_all _ G A B hA hB le_rfl

/-- The aperiodic form used in the main proof holds. -/
theorem kneserAperiodic : KneserAperiodic.{u} := by
  intro G _ _ _ X Y hX hY hap
  have h1 := kneser hX hY
  rw [stab_eq_bot_iff.2 hap, sat_bot, sat_bot, AddSubgroup.card_bot] at h1
  exact h1

end OneInH

-- ===== Part: Final =====

/-!
# The three main theorems, without any hypothesis

* `OneInH.upper_bound` (Theorem 1): if no sum of `h` elements of `A` (repetitions allowed)
  equals `t`, then for some subgroup `L`,
  `|A| ≤ |L| * ⌈([G:L] - #{x ∈ G/L : h x = t}) / h⌉`.
* `OneInH.zmod_exact` (Corollary 3): for `ZMod n` the maximum of `|A|` is
  `max_{d ∣ n} ⌈(d - N_d(t)) / h⌉ * (n/d)` with `N_d(t) = gcd(d,h)` if `gcd(d,h) ∣ t`, else `0`.
* `OneInH.bajnok_F5` (Bajnok, conjecture F.5, `t = 0`): the maximum is
  `max_{d ∣ n} (⌊(d - 1 - gcd(d,h)) / h⌋ + 1) * (n/d)`. The floor is integer division in `ℤ`
  (`Int.ediv`, which rounds down for `h > 0`); for `d = gcd(d,h)` the factor is
  `⌊-1/h⌋ + 1 = 0`. `Int.toNat` only converts the (nonnegative) factor to `ℕ`.

Kneser's theorem is proved in the part "Kneser" (`OneInH.kneser`).
-/

open Finset
open scoped Pointwise

namespace OneInH

/-- **Theorem 1.** -/
theorem upper_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : ℕ)
    (hh : 1 ≤ h) (t : G) (A : Finset G)
    (hA : ∀ f : Fin h → G, (∀ i, f i ∈ A) → ∑ i, f i ≠ t) :
    ∃ L : AddSubgroup G, A.card ≤ Nat.card L *
      ((L.index - Nat.card {x : G ⧸ L // h • x = (t : G ⧸ L)} + h - 1) / h) :=
  upper_bound_of_kneser kneserAperiodic h hh t A hA

/-- **Corollary 3.** The largest size of `A ⊆ ZMod n` such that no sum of `h` elements of `A`
equals `t`. -/
theorem zmod_exact (n h : ℕ) (hn : 0 < n) (hh : 0 < h) (t : ZMod n) :
    IsGreatest {k | ∃ A : Finset (ZMod n),
        (∀ f : Fin h → ZMod n, (∀ i, f i ∈ A) → ∑ i, f i ≠ t) ∧ A.card = k}
      (n.divisors.sup fun d =>
        (d - (if d.gcd h ∣ t.val then d.gcd h else 0) + h - 1) / h * (n / d)) :=
  zmod_exact_of_kneser kneserAperiodic n h hn hh t

/-- **Bajnok's conjecture F.5.** The largest size of a zero-`h`-sum-free set in `ZMod n`
(sums of `h` elements with repetitions). -/
theorem bajnok_F5 (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    IsGreatest {k | ∃ A : Finset (ZMod n),
        (∀ f : Fin h → ZMod n, (∀ i, f i ∈ A) → ∑ i, f i ≠ 0) ∧ A.card = k}
      (n.divisors.sup fun d => (((d : ℤ) - 1 - d.gcd h) / h + 1).toNat * (n / d)) :=
  bajnok_F5_of_kneser kneserAperiodic n h hn hh

open Classical in
/-- **Kneser's theorem** (readable form): `K` is the stabilizer of `A + B` and
`|A + K| + |B + K| ≤ |A + B| + |K|`. -/
theorem kneser_readable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ K : AddSubgroup G, (∀ g, g ∈ K ↔ (A + B).image (· + g) = A + B) ∧
      (univ.filter fun y => ∃ a ∈ A, y - a ∈ K).card +
        (univ.filter fun y => ∃ b ∈ B, y - b ∈ K).card ≤ (A + B).card + Nat.card K :=
  ⟨stab (A + B), fun _ => Iff.rfl, kneser hA hB⟩

end OneInH

#print axioms OneInH.upper_bound
#print axioms OneInH.zmod_exact
#print axioms OneInH.bajnok_F5
#print axioms OneInH.kneser_readable
#print axioms OneInH.kneserAperiodic
