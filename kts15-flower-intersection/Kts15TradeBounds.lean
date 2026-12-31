namespace Kts15TradeBounds

abbrev Triple := Nat × Nat × Nat

-- Part 1: Universal Steiner Trade Exclusion (|T1| = |T2| not in {1, 2, 3, 5})
-- ============================================================

def inT (t : Triple) (x : Nat) : Prop :=
  t.1 = x ∨ t.2.1 = x ∨ t.2.2 = x

def pairIn (x y : Nat) (t : Triple) : Prop :=
  x ≠ y ∧ inT t x ∧ inT t y

def ordered (t : Triple) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2

structure SteinerTrade where
  T1 : List Triple
  T2 : List Triple
  nodup1 : T1.Nodup
  nodup2 : T2.Nodup
  ord1 : ∀ t ∈ T1, ordered t
  ord2 : ∀ t ∈ T2, ordered t
  disj : ∀ t, t ∈ T1 → t ∉ T2
  uniq1 : ∀ t₁ ∈ T1, ∀ t₂ ∈ T1, ∀ x y, pairIn x y t₁ → pairIn x y t₂ → t₁ = t₂
  uniq2 : ∀ t₁ ∈ T2, ∀ t₂ ∈ T2, ∀ x y, pairIn x y t₁ → pairIn x y t₂ → t₁ = t₂
  cov12 : ∀ t₁ ∈ T1, ∀ x y, pairIn x y t₁ → ∃ t₂ ∈ T2, pairIn x y t₂
  cov21 : ∀ t₂ ∈ T2, ∀ x y, pairIn x y t₂ → ∃ t₁ ∈ T1, pairIn x y t₁

def SteinerTrade.symm (tr : SteinerTrade) : SteinerTrade where
  T1 := tr.T2
  T2 := tr.T1
  nodup1 := tr.nodup2
  nodup2 := tr.nodup1
  ord1 := tr.ord2
  ord2 := tr.ord1
  disj := fun t ht2 ht1 => tr.disj t ht1 ht2
  uniq1 := tr.uniq2
  uniq2 := tr.uniq1
  cov12 := tr.cov21
  cov21 := tr.cov12

theorem mem_eq_of_two {a b : Triple} (ha : ordered a) (hb : ordered b)
    (x y : Nat) (hxy : x ≠ y)
    (hx : inT a x) (hy : inT a y)
    (x' : Nat) (hxa : x' ≠ x) (hxb : x' ≠ y)
    (hx'a : inT a x') (hb_x : inT b x) (hb_y : inT b y) (hb_x' : inT b x') : a = b := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  simp only [ordered, inT] at *
  have h1 : a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by omega
  rcases h1 with ⟨rfl, rfl, rfl⟩; rfl

theorem inT_iff_three (u : Triple) (x y z : Nat)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : inT u x) (hy : inT u y) (hz : inT u z) :
    ∀ w, inT u w ↔ w = x ∨ w = y ∨ w = z := by
  intro w
  rcases u with ⟨u1, u2, u3⟩
  simp only [inT] at *
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> omega

theorem third_of_triple (u : Triple) (ho : ordered u) {x y : Nat}
    (hx : inT u x) (hy : inT u y) (hxy : x ≠ y) :
    ∃ w, w ≠ x ∧ w ≠ y ∧ inT u w ∧ ∀ z, inT u z ↔ z = x ∨ z = y ∨ z = w := by
  rcases u with ⟨u1, u2, u3⟩
  simp only [ordered, inT] at ho hx hy ⊢
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | exact False.elim (hxy rfl)
    | exact ⟨u3, by omega, by omega, by omega, fun z => by omega⟩
    | exact ⟨u2, by omega, by omega, by omega, fun z => by omega⟩
    | exact ⟨u1, by omega, by omega, by omega, fun z => by omega⟩

theorem deg_ge_two_left (tr : SteinerTrade) {t : Triple} (ht : t ∈ tr.T1) {x : Nat} (hx : inT t x) :
    ∃ t' ∈ tr.T1, t' ≠ t ∧ inT t' x := by
  rcases t with ⟨a, b, c⟩
  have hord := tr.ord1 (a, b, c) ht
  have hord' : a < b ∧ b < c := hord
  simp only [inT] at hx
  have htwo : ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ inT (a, b, c) y ∧ inT (a, b, c) z := by
    rcases hx with rfl | rfl | rfl
    · exact ⟨b, c, by omega, by omega, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨a, c, by omega, by omega, by omega, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨a, b, by omega, by omega, by omega, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  rcases htwo with ⟨y, z, hyx, hzx, hyz, hy, hz⟩
  have hxt : inT (a, b, c) x := by simp only [inT]; omega
  obtain ⟨u, hu, hpu⟩ := tr.cov12 (a, b, c) ht x y ⟨hyx.symm, hxt, hy⟩
  have hne : u ≠ (a, b, c) := fun heq => tr.disj _ ht (heq ▸ hu)
  have hnz : ¬ inT u z := fun hzu =>
    hne (mem_eq_of_two hord (tr.ord2 u hu) x y hyx.symm hxt hy z hzx hyz.symm hz hpu.2.1 hpu.2.2 hzu).symm
  obtain ⟨w, hwx, hwy, hw, _⟩ := third_of_triple u (tr.ord2 u hu) hpu.2.1 hpu.2.2 hyx.symm
  have hwz : w ≠ z := fun h => hnz (h ▸ hw)
  obtain ⟨t', ht', hpt'⟩ := tr.cov21 u hu x w ⟨hwx.symm, hpu.2.1, hw⟩
  refine ⟨t', ht', ?_, hpt'.2.1⟩
  intro heq
  subst heq
  have := (inT_iff_three (a, b, c) x y z hyx.symm hzx.symm hyz hxt hy hz w).mp hpt'.2.2
  omega

theorem three_distinct_in_T2 (tr : SteinerTrade) {t : Triple} (ht : t ∈ tr.T1) :
    ∃ d e f u1 u2 u3,
      d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
      d ≠ t.1 ∧ d ≠ t.2.1 ∧ d ≠ t.2.2 ∧
      e ≠ t.1 ∧ e ≠ t.2.1 ∧ e ≠ t.2.2 ∧
      f ≠ t.1 ∧ f ≠ t.2.1 ∧ f ≠ t.2.2 ∧
      u1 ∈ tr.T2 ∧ u2 ∈ tr.T2 ∧ u3 ∈ tr.T2 ∧
      u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      (∀ z, inT u1 z ↔ z = t.1 ∨ z = t.2.1 ∨ z = d) ∧
      (∀ z, inT u2 z ↔ z = t.1 ∨ z = t.2.2 ∨ z = e) ∧
      (∀ z, inT u3 z ↔ z = t.2.1 ∨ z = t.2.2 ∨ z = f) := by
  rcases t with ⟨a, b, c⟩
  have hord := tr.ord1 (a, b, c) ht
  have hord' : a < b ∧ b < c := hord
  obtain ⟨u1, hu1, hp1⟩ := tr.cov12 (a, b, c) ht a b ⟨by omega, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  obtain ⟨u2, hu2, hp2⟩ := tr.cov12 (a, b, c) ht a c ⟨by omega, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  obtain ⟨u3, hu3, hp3⟩ := tr.cov12 (a, b, c) ht b c ⟨by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  have hne1 : u1 ≠ (a, b, c) := fun h => tr.disj _ ht (h ▸ hu1)
  have hne2 : u2 ≠ (a, b, c) := fun h => tr.disj _ ht (h ▸ hu2)
  have hne3 : u3 ≠ (a, b, c) := fun h => tr.disj _ ht (h ▸ hu3)
  have h12 : u1 ≠ u2 := fun h => hne1 (mem_eq_of_two hord (tr.ord2 u1 hu1) a b (by omega)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) c (by omega) (by omega) (Or.inr (Or.inr rfl)) hp1.2.1 hp1.2.2 (h ▸ hp2.2.2)).symm
  have h13 : u1 ≠ u3 := fun h => hne1 (mem_eq_of_two hord (tr.ord2 u1 hu1) a b (by omega)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) c (by omega) (by omega) (Or.inr (Or.inr rfl)) hp1.2.1 hp1.2.2 (h ▸ hp3.2.2)).symm
  have h23 : u2 ≠ u3 := fun h => hne2 (mem_eq_of_two hord (tr.ord2 u2 hu2) a c (by omega)
    (Or.inl rfl) (Or.inr (Or.inr rfl)) b (by omega) (by omega) (Or.inr (Or.inl rfl)) hp2.2.1 hp2.2.2 (h ▸ hp3.2.1)).symm
  obtain ⟨d, hda, hdb, hdu1, hu1eq⟩ := third_of_triple u1 (tr.ord2 u1 hu1) hp1.2.1 hp1.2.2 (by omega)
  obtain ⟨e, hea, hec, heu2, hu2eq⟩ := third_of_triple u2 (tr.ord2 u2 hu2) hp2.2.1 hp2.2.2 (by omega)
  obtain ⟨f, hfb, hfc, hfu3, hu3eq⟩ := third_of_triple u3 (tr.ord2 u3 hu3) hp3.2.1 hp3.2.2 (by omega)
  have hdc : d ≠ c := fun h => hne1 (mem_eq_of_two hord (tr.ord2 u1 hu1) a b (by omega)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) c (by omega) (by omega) (Or.inr (Or.inr rfl)) hp1.2.1 hp1.2.2 (h ▸ hdu1)).symm
  have heb : e ≠ b := fun h => hne2 (mem_eq_of_two hord (tr.ord2 u2 hu2) a c (by omega)
    (Or.inl rfl) (Or.inr (Or.inr rfl)) b (by omega) (by omega) (Or.inr (Or.inl rfl)) hp2.2.1 hp2.2.2 (h ▸ heu2)).symm
  have hfa : f ≠ a := fun h => hne3 (mem_eq_of_two hord (tr.ord2 u3 hu3) b c (by omega)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) a (by omega) (by omega) (Or.inl rfl) hp3.2.1 hp3.2.2 (h ▸ hfu3)).symm
  have hde : d ≠ e := fun h => h12 (tr.uniq2 u1 hu1 u2 hu2 a d ⟨hda.symm, hp1.2.1, hdu1⟩ ⟨hda.symm, hp2.2.1, h ▸ heu2⟩)
  have hdf : d ≠ f := fun h => h13 (tr.uniq2 u1 hu1 u3 hu3 b d ⟨hdb.symm, hp1.2.2, hdu1⟩ ⟨hdb.symm, hp3.2.1, h ▸ hfu3⟩)
  have hef : e ≠ f := fun h => h23 (tr.uniq2 u2 hu2 u3 hu3 c e ⟨hec.symm, hp2.2.2, heu2⟩ ⟨hec.symm, hp3.2.2, h ▸ hfu3⟩)
  exact ⟨d, e, f, u1, u2, u3, hde, hdf, hef, hda, hdb, hdc, hea, heb, hec, hfa, hfb, hfc,
    hu1, hu2, hu3, h12, h13, h23, hu1eq, hu2eq, hu3eq⟩

theorem nodup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ (s t : List α), s.Nodup → (∀ a ∈ s, a ∈ t) → s.length ≤ t.length
  | [], _, _, _ => by simp
  | a :: s, t, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ t := hsub a (List.mem_cons_self ..)
    have hrem : ∀ b ∈ s, b ∈ t.erase a := fun b hb =>
      (List.mem_erase_of_ne (fun h : b = a => hnd.1 (h ▸ hb))).mpr (hsub b (List.mem_cons_of_mem a hb))
    have hlen := nodup_subset_len_le s (t.erase a) hnd.2 hrem
    have her := List.length_erase_of_mem ha
    have hpos : 0 < t.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem list_card_ge_three {α : Type} [DecidableEq α] {l : List α} {x y z : α}
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ l.length := by
  have hnd : ([x, y, z] : List α).Nodup := by simp [hxy, hxz, hyz]
  have hsub : ∀ a ∈ ([x, y, z] : List α), a ∈ l := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> assumption
  simpa using nodup_subset_len_le [x, y, z] l hnd hsub

theorem list_eq_three_mem {α : Type} [DecidableEq α] {l : List α} {x y z : α}
    (hlen : l.length = 3) (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ w ∈ l, w = x ∨ w = y ∨ w = z := by
  intro w hw
  by_cases hwx : w = x; · exact Or.inl hwx
  by_cases hwy : w = y; · exact Or.inr (Or.inl hwy)
  by_cases hwz : w = z; · exact Or.inr (Or.inr hwz)
  have hnd : ([w, x, y, z] : List α).Nodup := by simp [hwx, hwy, hwz, hxy, hxz, hyz]
  have hsub : ∀ a ∈ ([w, x, y, z] : List α), a ∈ l := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have := nodup_subset_len_le [w, x, y, z] l hnd hsub
  simp at this
  omega

theorem list_eq_five_rem {α : Type} [DecidableEq α] {l : List α} {x y z : α}
    (hlen : l.length = 5) (hnd : l.Nodup)
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ u4 u5, u4 ∈ l ∧ u5 ∈ l ∧ u4 ≠ u5 ∧
      u4 ≠ x ∧ u4 ≠ y ∧ u4 ≠ z ∧
      u5 ≠ x ∧ u5 ≠ y ∧ u5 ≠ z ∧
      ∀ w ∈ l, w = x ∨ w = y ∨ w = z ∨ w = u4 ∨ w = u5 := by
  let r1 := l.erase x
  have h1 : r1.length = 4 := by rw [List.length_erase_of_mem hx, hlen]
  have hnd1 : r1.Nodup := hnd.erase x
  have hy1 : y ∈ r1 := (List.mem_erase_of_ne hxy.symm).mpr hy
  let r2 := r1.erase y
  have h2 : r2.length = 3 := by rw [List.length_erase_of_mem hy1, h1]
  have hnd2 : r2.Nodup := hnd1.erase y
  have hz2 : z ∈ r2 := (List.mem_erase_of_ne hyz.symm).mpr ((List.mem_erase_of_ne hxz.symm).mpr hz)
  let r3 := r2.erase z
  have h3 : r3.length = 2 := by rw [List.length_erase_of_mem hz2, h2]
  have hnd3 : r3.Nodup := hnd2.erase z
  match hr3 : r3 with
  | [u4, u5] =>
    have hu4_3 : u4 ∈ r3 := by simp [hr3]
    have hu5_3 : u5 ∈ r3 := by simp [hr3]
    have h45 : u4 ≠ u5 := by
      have : ([u4, u5] : List α).Nodup := hr3 ▸ hnd3
      simpa using this
    have hne_from : ∀ w ∈ r3, w ∈ l ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
      intro w hw
      have hwz : w ≠ z := fun he => by subst he; exact hnd2.not_mem_erase hw
      have hw2 : w ∈ r2 := List.mem_of_mem_erase hw
      have hwy : w ≠ y := fun he => by subst he; exact hnd1.not_mem_erase hw2
      have hw1 : w ∈ r1 := List.mem_of_mem_erase hw2
      have hwx : w ≠ x := fun he => by subst he; exact hnd.not_mem_erase hw1
      exact ⟨List.mem_of_mem_erase hw1, hwx, hwy, hwz⟩
    have p4 := hne_from u4 hu4_3
    have p5 := hne_from u5 hu5_3
    refine ⟨u4, u5, p4.1, p5.1, h45, p4.2.1, p4.2.2.1, p4.2.2.2, p5.2.1, p5.2.2.1, p5.2.2.2, ?_⟩
    intro w hw
    by_cases hwx : w = x; · exact Or.inl hwx
    by_cases hwy : w = y; · exact Or.inr (Or.inl hwy)
    by_cases hwz : w = z; · exact Or.inr (Or.inr (Or.inl hwz))
    have hw3 : w ∈ r3 :=
      (List.mem_erase_of_ne hwz).mpr ((List.mem_erase_of_ne hwy).mpr ((List.mem_erase_of_ne hwx).mpr hw))
    rw [hr3] at hw3
    simp at hw3
    rcases hw3 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | [] => simp at h3
  | [_] => simp at h3
  | _ :: _ :: _ :: _ => simp at h3

theorem trade_card_ne_one (tr : SteinerTrade) (hne : tr.T1 ≠ []) : tr.T2.length ≠ 1 := by
  intro h1
  cases hT1 : tr.T1 with
  | nil => exact hne hT1
  | cons t _ =>
    obtain ⟨_, _, _, u1, u2, u3, _, _, _, _, _, _, _, _, _, _, _, _, hu1, hu2, hu3, h12, h13, h23, _⟩ :=
      three_distinct_in_T2 tr (by simp [hT1] : t ∈ tr.T1)
    have hge := list_card_ge_three hu1 hu2 hu3 h12 h13 h23
    omega

theorem trade_card_ne_two (tr : SteinerTrade) (hne : tr.T1 ≠ []) : tr.T2.length ≠ 2 := by
  intro h2
  cases hT1 : tr.T1 with
  | nil => exact hne hT1
  | cons t _ =>
    obtain ⟨_, _, _, u1, u2, u3, _, _, _, _, _, _, _, _, _, _, _, _, hu1, hu2, hu3, h12, h13, h23, _⟩ :=
      three_distinct_in_T2 tr (by simp [hT1] : t ∈ tr.T1)
    have hge := list_card_ge_three hu1 hu2 hu3 h12 h13 h23
    omega

theorem trade_card_ne_three (tr : SteinerTrade) (hne : tr.T1 ≠ []) : tr.T2.length ≠ 3 := by
  intro h3
  cases hT1 : tr.T1 with
  | nil => exact hne hT1
  | cons t _ =>
    obtain ⟨d, _, _, u1, u2, u3, _, _, _, hda, hdb, hdc, _, _, _, _, _, _,
      hu1, hu2, hu3, h12, h13, h23, hu1eq, hu2eq, hu3eq⟩ := three_distinct_in_T2 tr (by simp [hT1] : t ∈ tr.T1)
    have hdu1 : inT u1 d := (hu1eq d).mpr (Or.inr (Or.inr rfl))
    obtain ⟨u', hu', hune, hdu'⟩ := deg_ge_two_left tr.symm hu1 hdu1
    rcases list_eq_three_mem h3 hu1 hu2 hu3 h12 h13 h23 u' hu' with rfl | rfl | rfl
    · exact hune rfl
    · have := (hu2eq d).mp hdu'; omega
    · have := (hu3eq d).mp hdu'; omega

private theorem no_all_three_five (tr : SteinerTrade)
    (a b c d e f : Nat) (x1 x2 x3 v w : Triple)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c)
    (hx1 : x1 ∈ tr.T2) (hx2 : x2 ∈ tr.T2) (hx3 : x3 ∈ tr.T2) (hv : v ∈ tr.T2) (hw : w ∈ tr.T2)
    (hvw : v ≠ w) (hw1 : w ≠ x1) (hw2 : w ≠ x2) (hw3 : w ≠ x3)
    (hall : ∀ u ∈ tr.T2, u = x1 ∨ u = x2 ∨ u = x3 ∨ u = v ∨ u = w)
    (h1eq : ∀ z, inT x1 z ↔ z = a ∨ z = b ∨ z = d)
    (h2eq : ∀ z, inT x2 z ↔ z = a ∨ z = c ∨ z = e)
    (h3eq : ∀ z, inT x3 z ↔ z = b ∨ z = c ∨ z = f)
    (hveq : ∀ z, inT v z ↔ z = d ∨ z = e ∨ z = f) : False := by
  have hmem_other : ∀ x, inT w x → x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f := by
    intro x hwx
    obtain ⟨u, hu, hne', hux⟩ := deg_ge_two_left tr.symm hw hwx
    rcases hall u hu with rfl | rfl | rfl | rfl | rfl
    · have := (h1eq x).mp hux; omega
    · have := (h2eq x).mp hux; omega
    · have := (h3eq x).mp hux; omega
    · have := (hveq x).mp hux; omega
    · exact False.elim (hne' rfl)
  have hpair : ∀ x y, x ≠ y → inT w x → inT w y →
      (x = a ∧ y = f) ∨ (x = f ∧ y = a) ∨
      (x = b ∧ y = e) ∨ (x = e ∧ y = b) ∨
      (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
    intro x y hxy hwx hwy
    have mx := hmem_other x hwx
    have my := hmem_other y hwy
    have n1 : ¬ (inT x1 x ∧ inT x1 y) := fun ⟨p, q⟩ => hw1 (tr.uniq2 w hw x1 hx1 x y ⟨hxy, hwx, hwy⟩ ⟨hxy, p, q⟩)
    have n2 : ¬ (inT x2 x ∧ inT x2 y) := fun ⟨p, q⟩ => hw2 (tr.uniq2 w hw x2 hx2 x y ⟨hxy, hwx, hwy⟩ ⟨hxy, p, q⟩)
    have n3 : ¬ (inT x3 x ∧ inT x3 y) := fun ⟨p, q⟩ => hw3 (tr.uniq2 w hw x3 hx3 x y ⟨hxy, hwx, hwy⟩ ⟨hxy, p, q⟩)
    have nv : ¬ (inT v x ∧ inT v y) := fun ⟨p, q⟩ => hvw (tr.uniq2 w hw v hv x y ⟨hxy, hwx, hwy⟩ ⟨hxy, p, q⟩).symm
    rcases mx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases my with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exfalso; exact n1 ⟨(h1eq _).mpr (Or.inl rfl), (h1eq _).mpr (Or.inr (Or.inl rfl))⟩
    · exfalso; exact n2 ⟨(h2eq _).mpr (Or.inl rfl), (h2eq _).mpr (Or.inr (Or.inl rfl))⟩
    · exfalso; exact n1 ⟨(h1eq _).mpr (Or.inl rfl), (h1eq _).mpr (Or.inr (Or.inr rfl))⟩
    · exfalso; exact n2 ⟨(h2eq _).mpr (Or.inl rfl), (h2eq _).mpr (Or.inr (Or.inr rfl))⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; exact n1 ⟨(h1eq _).mpr (Or.inr (Or.inl rfl)), (h1eq _).mpr (Or.inl rfl)⟩
    · exact absurd rfl hxy
    · exfalso; exact n3 ⟨(h3eq _).mpr (Or.inl rfl), (h3eq _).mpr (Or.inr (Or.inl rfl))⟩
    · exfalso; exact n1 ⟨(h1eq _).mpr (Or.inr (Or.inl rfl)), (h1eq _).mpr (Or.inr (Or.inr rfl))⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exfalso; exact n3 ⟨(h3eq _).mpr (Or.inl rfl), (h3eq _).mpr (Or.inr (Or.inr rfl))⟩
    · exfalso; exact n2 ⟨(h2eq _).mpr (Or.inr (Or.inl rfl)), (h2eq _).mpr (Or.inl rfl)⟩
    · exfalso; exact n3 ⟨(h3eq _).mpr (Or.inr (Or.inl rfl)), (h3eq _).mpr (Or.inl rfl)⟩
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exfalso; exact n2 ⟨(h2eq _).mpr (Or.inr (Or.inl rfl)), (h2eq _).mpr (Or.inr (Or.inr rfl))⟩
    · exfalso; exact n3 ⟨(h3eq _).mpr (Or.inr (Or.inl rfl)), (h3eq _).mpr (Or.inr (Or.inr rfl))⟩
    · exfalso; exact n1 ⟨(h1eq _).mpr (Or.inr (Or.inr rfl)), (h1eq _).mpr (Or.inl rfl)⟩
    · exfalso; exact n1 ⟨(h1eq _).mpr (Or.inr (Or.inr rfl)), (h1eq _).mpr (Or.inr (Or.inl rfl))⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact absurd rfl hxy
    · exfalso; exact nv ⟨(hveq _).mpr (Or.inl rfl), (hveq _).mpr (Or.inr (Or.inl rfl))⟩
    · exfalso; exact nv ⟨(hveq _).mpr (Or.inl rfl), (hveq _).mpr (Or.inr (Or.inr rfl))⟩
    · exfalso; exact n2 ⟨(h2eq _).mpr (Or.inr (Or.inr rfl)), (h2eq _).mpr (Or.inl rfl)⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exfalso; exact n2 ⟨(h2eq _).mpr (Or.inr (Or.inr rfl)), (h2eq _).mpr (Or.inr (Or.inl rfl))⟩
    · exfalso; exact nv ⟨(hveq _).mpr (Or.inr (Or.inl rfl)), (hveq _).mpr (Or.inl rfl)⟩
    · exact absurd rfl hxy
    · exfalso; exact nv ⟨(hveq _).mpr (Or.inr (Or.inl rfl)), (hveq _).mpr (Or.inr (Or.inr rfl))⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exfalso; exact n3 ⟨(h3eq _).mpr (Or.inr (Or.inr rfl)), (h3eq _).mpr (Or.inl rfl)⟩
    · exfalso; exact n3 ⟨(h3eq _).mpr (Or.inr (Or.inr rfl)), (h3eq _).mpr (Or.inr (Or.inl rfl))⟩
    · exfalso; exact nv ⟨(hveq _).mpr (Or.inr (Or.inr rfl)), (hveq _).mpr (Or.inl rfl)⟩
    · exfalso; exact nv ⟨(hveq _).mpr (Or.inr (Or.inr rfl)), (hveq _).mpr (Or.inr (Or.inl rfl))⟩
    · exact absurd rfl hxy
  rcases w with ⟨w1, w2, w3⟩
  have how := tr.ord2 (w1, w2, w3) hw
  simp only [ordered] at how
  have p12 := hpair w1 w2 (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl))
  have p13 := hpair w1 w3 (by omega) (Or.inl rfl) (Or.inr (Or.inr rfl))
  have p23 := hpair w2 w3 (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  -- Each w1 pairs uniquely with its mate, so p12 and p13 force w2 = w3, contradiction!
  rcases p12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases p13 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  omega

private theorem no_two_one_five (tr : SteinerTrade)
    (t : Triple) (ht : t ∈ tr.T1)
    (a b c d e f : Nat) (x1 x2 x3 v w : Triple)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c)
    (hte : ∀ z, inT t z ↔ z = a ∨ z = b ∨ z = c)
    (hx1 : x1 ∈ tr.T2) (hx2 : x2 ∈ tr.T2) (hx3 : x3 ∈ tr.T2) (hv : v ∈ tr.T2) (hw : w ∈ tr.T2)
    (hvw : v ≠ w) (hv1 : v ≠ x1) (hv2 : v ≠ x2) (hv3 : v ≠ x3)
    (hw1 : w ≠ x1) (hw2 : w ≠ x2) (hw3 : w ≠ x3)
    (hall : ∀ u ∈ tr.T2, u = x1 ∨ u = x2 ∨ u = x3 ∨ u = v ∨ u = w)
    (h1eq : ∀ z, inT x1 z ↔ z = a ∨ z = b ∨ z = d)
    (h2eq : ∀ z, inT x2 z ↔ z = a ∨ z = c ∨ z = e)
    (h3eq : ∀ z, inT x3 z ↔ z = b ∨ z = c ∨ z = f)
    (hvd : inT v d) (hve : inT v e) (hwf : inT w f) : False := by
  obtain ⟨g, hgd, hge, hgv, hveq⟩ := third_of_triple v (tr.ord2 v hv) hvd hve hde
  have hga : g ≠ a := fun h => hv1 (tr.uniq2 v hv x1 hx1 a d ⟨hda.symm, h ▸ hgv, hvd⟩
    ⟨hda.symm, (h1eq a).mpr (Or.inl rfl), (h1eq d).mpr (Or.inr (Or.inr rfl))⟩)
  have hgb : g ≠ b := fun h => hv1 (tr.uniq2 v hv x1 hx1 b d ⟨hdb.symm, h ▸ hgv, hvd⟩
    ⟨hdb.symm, (h1eq b).mpr (Or.inr (Or.inl rfl)), (h1eq d).mpr (Or.inr (Or.inr rfl))⟩)
  have hgc : g ≠ c := fun h => hv2 (tr.uniq2 v hv x2 hx2 c e ⟨hec.symm, h ▸ hgv, hve⟩
    ⟨hec.symm, (h2eq c).mpr (Or.inr (Or.inl rfl)), (h2eq e).mpr (Or.inr (Or.inr rfl))⟩)
  by_cases hgf : g = f
  · subst hgf
    exact no_all_three_five tr a b c d e g x1 x2 x3 v w hab hac hbc hde hdf hef
      hda hdb hdc hea heb hec hfa hfb hfc hx1 hx2 hx3 hv hw hvw hw1 hw2 hw3 hall h1eq h2eq h3eq hveq
  · obtain ⟨wg, hwg, hwg_ne, hgg⟩ := deg_ge_two_left tr.symm hv hgv
    have hgw : inT w g := by
      rcases hall wg hwg with rfl | rfl | rfl | rfl | rfl
      · rcases (h1eq g).mp hgg with h1 | h1 | h1
        · exact absurd h1 hga
        · exact absurd h1 hgb
        · exact absurd h1 hgd
      · rcases (h2eq g).mp hgg with h1 | h1 | h1
        · exact absurd h1 hga
        · exact absurd h1 hgc
        · exact absurd h1 hge
      · rcases (h3eq g).mp hgg with h1 | h1 | h1
        · exact absurd h1 hgb
        · exact absurd h1 hgc
        · exact absurd h1 hgf
      · exact False.elim (hwg_ne rfl)
      · exact hgg
    obtain ⟨h, hhf, hhg, hwh, hweq⟩ := third_of_triple w (tr.ord2 w hw) hwf hgw (Ne.symm hgf)
    obtain ⟨uh, huh, huh_ne, hhu⟩ := deg_ge_two_left tr.symm hw hwh
    have hh_mem : h = a ∨ h = b ∨ h = c ∨ h = d ∨ h = e := by
      rcases hall uh huh with rfl | rfl | rfl | rfl | rfl
      · rcases (h1eq h).mp hhu with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · rcases (h2eq h).mp hhu with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
      · rcases (h3eq h).mp hhu with h1 | h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact absurd h1 hhf
      · rcases (hveq h).mp hhu with h1 | h1 | h1
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
        · exact absurd h1 hhg
      · exact False.elim (huh_ne rfl)
    have hhd : h ≠ d := fun he => hvw (tr.uniq2 v hv w hw d g ⟨hgd.symm, hvd, hgv⟩ ⟨hgd.symm, he ▸ hwh, hgw⟩)
    have hhe : h ≠ e := fun he => hvw (tr.uniq2 v hv w hw e g ⟨hge.symm, hve, hgv⟩ ⟨hge.symm, he ▸ hwh, hgw⟩)
    have hhb : h ≠ b := fun he => hw3 (tr.uniq2 w hw x3 hx3 b f ⟨hfb.symm, he ▸ hwh, hwf⟩
      ⟨hfb.symm, (h3eq b).mpr (Or.inl rfl), (h3eq f).mpr (Or.inr (Or.inr rfl))⟩)
    have hhc : h ≠ c := fun he => hw3 (tr.uniq2 w hw x3 hx3 c f ⟨hfc.symm, he ▸ hwh, hwf⟩
      ⟨hfc.symm, (h3eq c).mpr (Or.inr (Or.inl rfl)), (h3eq f).mpr (Or.inr (Or.inr rfl))⟩)
    have hha : h = a := by
      rcases hh_mem with h1 | h1 | h1 | h1 | h1
      · exact h1
      · exact absurd h1 hhb
      · exact absurd h1 hhc
      · exact absurd h1 hhd
      · exact absurd h1 hhe
    have hwa : inT w a := hha ▸ hwh
    have hweq' : ∀ z, inT w z ↔ z = f ∨ z = g ∨ z = a := fun z => by rw [hweq z, hha]
    obtain ⟨s, hs, hps⟩ := tr.cov21 x1 hx1 b d ⟨hdb.symm, (h1eq b).mpr (Or.inr (Or.inl rfl)), (h1eq d).mpr (Or.inr (Or.inr rfl))⟩
    obtain ⟨z, hzb, hzd, hsz, _⟩ := third_of_triple s (tr.ord1 s hs) hps.2.1 hps.2.2 hdb.symm
    obtain ⟨ubz, hubz, hpubz⟩ := tr.cov12 s hs b z ⟨hzb.symm, hps.2.1, hsz⟩
    have hz_cands : z = a ∨ z = d ∨ z = c ∨ z = f := by
      rcases hall ubz hubz with rfl | rfl | rfl | rfl | rfl
      · rcases (h1eq z).mp hpubz.2.2 with h1 | h1 | h1
        · exact Or.inl h1
        · exact absurd h1 hzb
        · exact Or.inr (Or.inl h1)
      · rcases (h2eq b).mp hpubz.2.1 with h1 | h1 | h1
        · exact absurd h1.symm hab
        · exact absurd h1 hbc
        · exact absurd h1.symm heb
      · rcases (h3eq z).mp hpubz.2.2 with h1 | h1 | h1
        · exact absurd h1 hzb
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h1))
      · rcases (hveq b).mp hpubz.2.1 with h1 | h1 | h1
        · exact absurd h1.symm hdb
        · exact absurd h1.symm heb
        · exact absurd h1.symm hgb
      · rcases (hweq' b).mp hpubz.2.1 with h1 | h1 | h1
        · exact absurd h1.symm hfb
        · exact absurd h1.symm hgb
        · exact absurd h1.symm hab
    have hza : z ≠ a := fun he =>
      tr.disj s hs (by
        have hseq : s = x1 := mem_eq_of_two (tr.ord1 s hs) (tr.ord2 x1 hx1) b d hdb.symm hps.2.1 hps.2.2 a hab hda.symm (he ▸ hsz)
          ((h1eq b).mpr (Or.inr (Or.inl rfl))) ((h1eq d).mpr (Or.inr (Or.inr rfl))) ((h1eq a).mpr (Or.inl rfl))
        exact hseq ▸ hx1)
    have hzc : z ≠ c := fun he => by
      have hst : s = t := tr.uniq1 s hs t ht b c ⟨hbc, hps.2.1, he ▸ hsz⟩
        ⟨hbc, (hte b).mpr (Or.inr (Or.inl rfl)), (hte c).mpr (Or.inr (Or.inr rfl))⟩
      have := (hte d).mp (hst ▸ hps.2.2)
      omega
    have hzf : z = f := by
      rcases hz_cands with h1 | h1 | h1 | h1
      · exact absurd h1 hza
      · exact absurd h1 hzd
      · exact absurd h1 hzc
      · exact h1
    obtain ⟨udf, hudf, hpdf⟩ := tr.cov12 s hs d f ⟨hdf, hps.2.2, hzf ▸ hsz⟩
    rcases hall udf hudf with rfl | rfl | rfl | rfl | rfl
    · rcases (h1eq f).mp hpdf.2.2 with h1 | h1 | h1
      · exact absurd h1 hfa
      · exact absurd h1 hfb
      · exact absurd h1 hdf.symm
    · rcases (h2eq d).mp hpdf.2.1 with h1 | h1 | h1
      · exact absurd h1 hda
      · exact absurd h1 hdc
      · exact absurd h1 hde
    · rcases (h3eq d).mp hpdf.2.1 with h1 | h1 | h1
      · exact absurd h1 hdb
      · exact absurd h1 hdc
      · exact absurd h1 hdf
    · rcases (hveq f).mp hpdf.2.2 with h1 | h1 | h1
      · exact absurd h1 hdf.symm
      · exact absurd h1 hef.symm
      · exact absurd h1 (Ne.symm hgf)
    · rcases (hweq' d).mp hpdf.2.1 with h1 | h1 | h1
      · exact absurd h1 hdf
      · exact absurd h1 hgd.symm
      · exact absurd h1 hda

theorem trade_card_ne_five (tr : SteinerTrade) (hne : tr.T1 ≠ []) : tr.T2.length ≠ 5 := by
  intro h5
  cases hT1 : tr.T1 with
  | nil => exact hne hT1
  | cons t _ =>
    have ht : t ∈ tr.T1 := by simp [hT1]
    rcases t with ⟨a, b, c⟩
    have hord := tr.ord1 (a, b, c) ht
    have hord' : a < b ∧ b < c := hord
    obtain ⟨d, e, f, u1, u2, u3, hde, hdf, hef,
      hda, hdb, hdc, hea, heb, hec, hfa, hfb, hfc,
      hu1, hu2, hu3, h12, h13, h23, hu1eq, hu2eq, hu3eq⟩ := three_distinct_in_T2 tr ht
    dsimp only at hda hdb hdc hea heb hec hfa hfb hfc hu1eq hu2eq hu3eq
    obtain ⟨u4, u5, hu4, hu5, h45, h41, h42, h43, h51, h52, h53, hall⟩ :=
      list_eq_five_rem h5 tr.nodup2 hu1 hu2 hu3 h12 h13 h23
    have hdu1 : inT u1 d := (hu1eq d).mpr (Or.inr (Or.inr rfl))
    have heu2 : inT u2 e := (hu2eq e).mpr (Or.inr (Or.inr rfl))
    have hfu3 : inT u3 f := (hu3eq f).mpr (Or.inr (Or.inr rfl))
    have hd45 : inT u4 d ∨ inT u5 d := by
      obtain ⟨u, hu, hne', h'⟩ := deg_ge_two_left tr.symm hu1 hdu1
      rcases hall u hu with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hne' rfl)
      · have := (hu2eq d).mp h'; omega
      · have := (hu3eq d).mp h'; omega
      · exact Or.inl h'
      · exact Or.inr h'
    have he45 : inT u4 e ∨ inT u5 e := by
      obtain ⟨u, hu, hne', h'⟩ := deg_ge_two_left tr.symm hu2 heu2
      rcases hall u hu with rfl | rfl | rfl | rfl | rfl
      · have := (hu1eq e).mp h'; omega
      · exact False.elim (hne' rfl)
      · have := (hu3eq e).mp h'; omega
      · exact Or.inl h'
      · exact Or.inr h'
    have hf45 : inT u4 f ∨ inT u5 f := by
      obtain ⟨u, hu, hne', h'⟩ := deg_ge_two_left tr.symm hu3 hfu3
      rcases hall u hu with rfl | rfl | rfl | rfl | rfl
      · have := (hu1eq f).mp h'; omega
      · have := (hu2eq f).mp h'; omega
      · exact False.elim (hne' rfl)
      · exact Or.inl h'
      · exact Or.inr h'
    have hte : ∀ z, inT (a, b, c) z ↔ z = a ∨ z = b ∨ z = c := fun z => by simp only [inT]; omega
    have hall_swap : ∀ u ∈ tr.T2, u = u1 ∨ u = u2 ∨ u = u3 ∨ u = u5 ∨ u = u4 := by
      intro u hu; rcases hall u hu with h | h | h | h | h <;> simp [h]
    rcases hd45 with hd4 | hd5 <;> rcases he45 with he4 | he5 <;> rcases hf45 with hf4 | hf5
    · exact no_all_three_five tr a b c d e f u1 u2 u3 u4 u5 (by omega) (by omega) (by omega)
        hde hdf hef hda hdb hdc hea heb hec hfa hfb hfc hu1 hu2 hu3 hu4 hu5 h45 h51 h52 h53 hall
        hu1eq hu2eq hu3eq (inT_iff_three u4 d e f hde hdf hef hd4 he4 hf4)
    · exact no_two_one_five tr (a, b, c) ht a b c d e f u1 u2 u3 u4 u5 (by omega) (by omega) (by omega)
        hde hdf hef hda hdb hdc hea heb hec hfa hfb hfc hte hu1 hu2 hu3 hu4 hu5
        h45 h41 h42 h43 h51 h52 h53 hall hu1eq hu2eq hu3eq hd4 he4 hf5
    · exact no_two_one_five tr (a, b, c) ht b a c d f e u1 u3 u2 u4 u5 (by omega) (by omega) (by omega)
        hdf hde hef.symm hdb hda hdc hfb hfa hfc heb hea hec
        (fun z => by simp only [inT]; omega) hu1 hu3 hu2 hu4 hu5
        h45 h41 h43 h42 h51 h53 h52 (fun u hu => by rcases hall u hu with h|h|h|h|h <;> simp [h])
        (fun z => by rw [hu1eq]; omega) (fun z => by rw [hu3eq]) (fun z => by rw [hu2eq])
        hd4 hf4 he5
    · exact no_two_one_five tr (a, b, c) ht c a b e f d u2 u3 u1 u5 u4 (by omega) (by omega) (by omega)
        hef hde.symm hdf.symm hec hea heb hfc hfa hfb hdc hda hdb
        (fun z => by simp only [inT]; omega) hu2 hu3 hu1 hu5 hu4
        h45.symm h52 h53 h51 h42 h43 h41 (fun u hu => by rcases hall u hu with h|h|h|h|h <;> simp [h])
        (fun z => by rw [hu2eq]; omega) (fun z => by rw [hu3eq]; omega) (fun z => by rw [hu1eq])
        he5 hf5 hd4
    · exact no_two_one_five tr (a, b, c) ht c a b e f d u2 u3 u1 u4 u5 (by omega) (by omega) (by omega)
        hef hde.symm hdf.symm hec hea heb hfc hfa hfb hdc hda hdb
        (fun z => by simp only [inT]; omega) hu2 hu3 hu1 hu4 hu5
        h45 h42 h43 h41 h52 h53 h51 (fun u hu => by rcases hall u hu with h|h|h|h|h <;> simp [h])
        (fun z => by rw [hu2eq]; omega) (fun z => by rw [hu3eq]; omega) (fun z => by rw [hu1eq])
        he4 hf4 hd5
    · exact no_two_one_five tr (a, b, c) ht b a c d f e u1 u3 u2 u5 u4 (by omega) (by omega) (by omega)
        hdf hde hef.symm hdb hda hdc hfb hfa hfc heb hea hec
        (fun z => by simp only [inT]; omega) hu1 hu3 hu2 hu5 hu4
        h45.symm h51 h53 h52 h41 h43 h42 (fun u hu => by rcases hall u hu with h|h|h|h|h <;> simp [h])
        (fun z => by rw [hu1eq]; omega) (fun z => by rw [hu3eq]) (fun z => by rw [hu2eq])
        hd5 hf5 he4
    · exact no_two_one_five tr (a, b, c) ht a b c d e f u1 u2 u3 u5 u4 (by omega) (by omega) (by omega)
        hde hdf hef hda hdb hdc hea heb hec hfa hfb hfc hte hu1 hu2 hu3 hu5 hu4
        h45.symm h51 h52 h53 h41 h42 h43 hall_swap hu1eq hu2eq hu3eq hd5 he5 hf4
    · exact no_all_three_five tr a b c d e f u1 u2 u3 u5 u4 (by omega) (by omega) (by omega)
        hde hdf hef hda hdb hdc hea heb hec hfa hfb hfc hu1 hu2 hu3 hu5 hu4 h45.symm h41 h42 h43 hall_swap
        hu1eq hu2eq hu3eq (inT_iff_three u5 d e f hde hdf hef hd5 he5 hf5)

theorem trade_volume_forbidden (tr : SteinerTrade) (hne : tr.T1 ≠ []) :
    tr.T2.length ≠ 1 ∧ tr.T2.length ≠ 2 ∧ tr.T2.length ≠ 3 ∧ tr.T2.length ≠ 5 :=
  ⟨trade_card_ne_one tr hne, trade_card_ne_two tr hne, trade_card_ne_three tr hne, trade_card_ne_five tr hne⟩

theorem kts15_forbidden_standard (tr : SteinerTrade) (k : Nat)
    (h1 : tr.T1.length = 28 - k) (h2 : tr.T2.length = 28 - k) (hk : k < 28) :
    k ≠ 23 ∧ k ≠ 25 ∧ k ≠ 26 ∧ k ≠ 27 := by
  have hne : tr.T1 ≠ [] := by intro h; rw [h] at h1; simp at h1; omega
  have ⟨n1, n2, n3, n5⟩ := trade_volume_forbidden tr hne
  omega

-- ============================================================

#print axioms trade_volume_forbidden
#print axioms kts15_forbidden_standard

end Kts15TradeBounds
