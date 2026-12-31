import RamseyPolarStrip

/-! A lower bound from the complement of a subfield plane.
The incidence relation retains self-incidences. The graph is simple by Strip.count. -/
open Finset PolarStrip

namespace Baer

variable {K L : Type} [Field K] [Field L]

def up (f : K →+* L) : Point K → Point L
  | none => none
  | some (a,none) => infP (f a)
  | some (a,some b) => pt (f a) (f b)

lemma up_inj (f : K →+* L) : Function.Injective (up f) := by
  rintro (_|⟨a,_|b⟩) (_|⟨c,_|d⟩) h <;> simp [up,infP,pt,f.injective.eq_iff] at * <;> assumption

lemma up_inc (f : K →+* L) {a b : Point K} (h : inc a b) :
    inc (up f a) (up f b) := by
  rcases a with (_|⟨i,_|j⟩) <;> rcases b with (_|⟨u,_|v⟩) <;>
    simp [up,inc,infP,pt] at h ⊢
  all_goals first | exact congrArg f h | exact (by simpa using congrArg f h)

lemma common (x y : Point K) : ∃ z, inc x z ∧ inc y z := by
  rcases x with (_|⟨a,_|b⟩) <;> rcases y with (_|⟨c,_|d⟩)
  · exact ⟨none,trivial,trivial⟩
  · exact ⟨none,trivial,trivial⟩
  · exact ⟨infP c,trivial,rfl⟩
  · exact ⟨none,trivial,trivial⟩
  · exact ⟨none,trivial,trivial⟩
  · exact ⟨pt a (c*a-d),rfl,(add_sub_cancel d (c*a)).symm⟩
  · exact ⟨infP a,rfl,trivial⟩
  · exact ⟨pt c (a*c-b),(add_sub_cancel b (a*c)).symm,rfl⟩
  · by_cases h : a = c
    · subst c
      exact ⟨infP a,rfl,rfl⟩
    let t := (b-d)/(a-c)
    have e : (a-c)*t = b-d := mul_div_cancel₀ _ (sub_ne_zero.mpr h)
    refine ⟨pt t (a*t-b),?_,?_⟩
    · simp [inc,add_sub_cancel]
    · change c*t = d+(a*t-b)
      calc
        c*t = d+(a*t-b)-((a-c)*t)+(b-d) := by ring
        _ = d+(a*t-b) := by rw [e, sub_add_cancel]

def row : Point L → Option L → Point L
  | none, none => none
  | none, some x => infP x
  | some (_,none), none => none
  | some (a,none), some x => pt a x
  | some (a,some _), none => infP a
  | some (a,some b), some x => pt x (a*x-b)

lemma row_inj (x : Point L) : Function.Injective (row x) := by
  rcases x with (_|⟨a,_|b⟩) <;> rintro (_|u) (_|v) h <;>
    simp [row,infP,pt] at h ⊢
  all_goals first | exact h | exact h.1

lemma row_inc (x : Point L) (u : Option L) : inc x (row x u) := by
  rcases x with (_|⟨a,_|b⟩) <;> rcases u with (_|u) <;>
    simp [inc,row,infP,pt,add_sub_cancel]

variable [Fintype K] [Fintype L]

/-- The same subfield deletion gives row certificates for every number of chosen vertices. -/
lemma withRows (f : K →+* L) {N t : ℕ} {P : Prop}
    (hcard : t+1 = Fintype.card L)
    (hN : N + (Fintype.card K * (Fintype.card K+1)+1) =
      Fintype.card L * (Fintype.card L + 1)+1)
    (finish : ∀ (U : Type) [Fintype U] [DecidableEq U]
      (embed : U → Point L) (_ : Function.Injective embed)
      (S : U → Finset U), (∀ x, (S x).card=t+1) →
      (∀ x y, x ≠ y → (S x ∩ S y).card ≤ 1) →
      (∀ x u, u ∈ S x → inc (embed x) (embed u)) → Fintype.card U=N → P) : P := by
  classical
  let D := univ.map (⟨up f, up_inj f⟩ : Point K ↪ Point L)
  let U := {x : Point L // x ∉ D}
  have order : Fintype.card U = N := by
    unfold U
    rw [Fintype.card_subtype_compl (fun x => x ∈ D), Fintype.card_coe D]
    unfold D
    rw [card_map,card_univ]
    simp only [Point,Fintype.card_option,Fintype.card_prod]
    omega
  let R := fun x : U => univ.map (⟨row x.val,row_inj x.val⟩ : Option L ↪ Point L)
  have hit : ∀ x : U, ∀ y ∈ R x, inc x.val y := by
    intro x y h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact row_inc _ _
  have little : ∀ x : U, ((R x) ∩ D).card ≤ 1 := by
    intro x
    rw [card_le_one]
    intro v hv w hw
    obtain ⟨vr,vd⟩ := mem_inter.mp hv
    obtain ⟨wr,wd⟩ := mem_inter.mp hw
    obtain ⟨a,_,rfl⟩ := mem_map.mp vd
    obtain ⟨b,_,rfl⟩ := mem_map.mp wd
    by_contra ne
    obtain ⟨c,ac,bc⟩ := common a b
    have he : x.val = up f c :=
      meet ne _ _ (swap (hit x _ vr)) (swap (hit x _ wr)) (up_inc f ac) (up_inc f bc)
    exact x.property (mem_map.mpr ⟨c,mem_univ _,he.symm⟩)
  have enough : ∀ x : U, ∃ S : Finset U, S.card = t+1 ∧ ∀ u ∈ S, inc x.val u.val := by
    intro x
    let S : Finset U := (R x).subtype (fun z => z ∉ D)
    have big : t+1 ≤ S.card := by
      unfold S
      rw [card_subtype, show (R x).filter (fun z => z ∉ D) = R x \ D by ext; simp]
      have size : (R x).card = Fintype.card L + 1 := by
        unfold R
        rw [card_map,card_univ,Fintype.card_option]
      have := little x
      have := card_sdiff_add_card_inter (R x) D
      omega
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq big
    exact ⟨T,ht,fun u hu => hit x _ (mem_subtype.mp (hT hu))⟩
  choose S hS using enough
  have inj : Function.Injective (fun x : U => x.val) := Subtype.val_injective
  refine finish U (fun x : U => x.val) inj S (fun x => (hS x).1) ?_
    (fun x u h => (hS x).2 u h) order
  intro x y ne
  rw [card_le_one]
  intro u hu v hv
  obtain ⟨ux,uy⟩ := mem_inter.mp hu
  obtain ⟨vx,vy⟩ := mem_inter.mp hv
  exact inj (meet (inj.ne ne) _ _ ((hS x).2 u ux) ((hS y).2 u uy)
    ((hS x).2 v vx) ((hS y).2 v vy))

/-- Any pair of nested finite fields gives the lower witness, regardless of parity. -/
theorem withSubfield (p a b : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : a ∣ b) {r q N : ℕ} {P : Prop} (hr : p^a = r) (hq : p^b = q)
    (hN : N + r*(r+1) = q*(q+1))
    (finish : ∀ (F : Type) [Field F] (U : Type) [Fintype U] [DecidableEq U]
      (embed : U → Point F) (_ : Function.Injective embed)
      (S : U → Finset U), (∀ x, (S x).card=q) →
      (∀ x y, x ≠ y → (S x ∩ S y).card ≤ 1) →
      (∀ x u, u ∈ S x → inc (embed x) (embed u)) → Fintype.card U=N → P) : P := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let K := GaloisField p a
  let L := GaloisField p b
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Fintype L := Fintype.ofFinite _
  have eK : Fintype.card K = r := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p a ha).trans hr
  have eL : Fintype.card L = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p b hb).trans hq
  obtain ⟨f⟩ : Nonempty (K →ₐ[ZMod p] L) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank p ha,GaloisField.finrank p hb]
      exact hd)
  have pos := Fintype.card_pos (α:=L)
  refine withRows f.toRingHom (N:=N) (t:=q-1) (by omega) ?_ ?_
  · rw [eK,eL]
    omega
  · rw [Nat.sub_add_cancel (show 1 ≤ q by omega)]
    exact finish L

theorem below_of_subfield (p a b : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : a ∣ b) {r q N n : ℕ} (hr : p^a = r) (hq : p^b = q)
    (hN : N + r*(r+1) = q*(q+1)) (hn : N < n+3*(q-1)) :
    ¬ Arrows N n := by
  refine withSubfield p a b hp ha hb hd hr hq hN ?_
  intro F field U fintype dec embed inj S card small hit order
  refine Strip.count embed inj S ?_ (fun {_ _} h => small _ _ h)
    (fun {_ _} h => Or.inl (hit _ _ h)) order hn
  have : 0 < q := hq ▸ pow_pos hp.pos _
  intro x
  rw [card]
  omega

#print axioms below_of_subfield
end Baer
