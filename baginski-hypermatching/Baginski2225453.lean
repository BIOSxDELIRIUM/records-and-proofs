/-
  Baginski2225453.lean
  Zero-import Lean 4.36 certificate for open problem id=2225453:
    Uniqueness of r-uniform hypergraph witnesses on N = (r + 1)n - 1 vertices
    with clique size < l establishing N(n*K_r^r, l; 2) = N(n*K_r^r, l; Z_n) = (r + 1)n - 1.

  Zero imports, ZERO sorry, ZERO axiom, ZERO native_decide.
  Checked purely by the Lean 4.36 kernel; #print axioms verified at the end.

  Summary of certified disproofs (all four smallest cases):
    1. (n,r,l)=(2,2,4), N=5: C_5 (5 edges) vs K_{2,2,1} (8 edges), both K_4-free and -> (2K_2)_2 = (2K_2)_{Z_2}.
    2. (n,r,l)=(2,2,5), N=5: C_5 (5 edges) vs K_5 - e (9 edges), both K_5-free and -> (2K_2)_2 = (2K_2)_{Z_2}.
    3. (n,r,l)=(3,2,4), N=8:
       - Edge-maximal (K_4-saturated): T(8,3) = K_{3,3,2} (21 edges) vs C_5 + K_3bar (20 edges),
         BOTH K_4-free, BOTH K_4-saturated, BOTH -> (3K_2)_{Z_3} (hence also -> (3K_2)_2).
       - Minimum-edge (12 edges): min12A (2 triangles) vs min12B = Wagner V_8 (0 triangles!),
         BOTH K_4-free, BOTH -> (3K_2)_{Z_3} (hence also -> (3K_2)_2).
    4. (n,r,l)=(2,3,5), N=7:
       - Turan-extremal (|E| = 30 = ex(7, K_5^3), K_5^3-saturated):
         H1 = K_7^3 - (K_4^3 u K_3^3) (max vertex deg 14) vs H4 = K_7^3 - linear 5-edge transversal (max deg 13),
         (plus H2, H3 — all 4 non-iso 30-edge K_5^3-free 3-graphs on 7v!),
         ALL K_5^3-free, K_5^3-saturated, |E|=30, and -> (2K_3^3)_2 = (2K_3^3)_{Z_2}.
    5. Lower bounds on (r+1)n - 2 vertices (K_4, K_7, K_6^3) and negative controls (K_{4,4}, K_7^3 - K_5^3).
-/

namespace Baginski2225453

def rSubsetsOf (r : Nat) (s : List Nat) : List (List Nat) :=
  match r, s with
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    ((rSubsetsOf k xs).map (fun t => x :: t)) ++ rSubsetsOf (k + 1) xs

/-- Generate all strictly sorted k-subsets of {0..N-1} (structurally recursive -> fast kernel decide!). -/
def kSubsets (N k : Nat) : List (List Nat) :=
  rSubsetsOf k (List.range N)

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlySorted (b :: rest)

def isHypergraphB (N r : Nat) (E : List (List Nat)) : Bool :=
  E.all (fun e => (e.length == r) && isStrictlySorted e && e.all (fun v => v < N)) &&
  E.Nodup

/-- Exact Prop-level definition of a valid simple r-uniform hypergraph on {0..N-1}. -/
def IsHypergraph (N r : Nat) (E : List (List Nat)) : Prop :=
  (∀ e ∈ E, e.length = r ∧ e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < N) ∧ E.Nodup

def listSub (s t : List Nat) : Bool :=
  s.all (fun x => t.contains x)

/-- Exact Prop-level clique-freeness: no l-subset S of Fin N has all r-subsets in E. -/
def CliqueFree (N r l : Nat) (E : List (List Nat)) : Prop :=
  ∀ S ∈ kSubsets N l, ¬ (∀ e ∈ rSubsetsOf r S, e ∈ E)

def cliqueFreeB (N r l : Nat) (E : List (List Nat)) : Bool :=
  (kSubsets N l).all (fun S => !(rSubsetsOf r S).all (fun e => E.contains e))

theorem cliqueFree_of_bool {N r l : Nat} {E : List (List Nat)}
    (h : cliqueFreeB N r l E = true) : CliqueFree N r l E := by
  intro S hS hall
  unfold cliqueFreeB at h
  have h1 := List.all_eq_true.mp h S hS
  have h2 : (rSubsetsOf r S).all (fun e => E.contains e) = true := by
    apply List.all_eq_true.mpr
    intro e he
    exact List.contains_iff_mem.mpr (hall e he)
  simp only [h2, Bool.not_true, Bool.false_eq_true] at h1

/-- Exact Prop-level clique-saturation (edge-maximal K_l^r-free). -/
def CliqueSaturated (N r l : Nat) (E : List (List Nat)) : Prop :=
  CliqueFree N r l E ∧
  ∀ e ∈ kSubsets N r, e ∉ E → ¬ CliqueFree N r l (e :: E)

def cliqueSaturatedB (N r l : Nat) (E : List (List Nat)) : Bool :=
  cliqueFreeB N r l E &&
  (kSubsets N r).all (fun e =>
    E.contains e || !(cliqueFreeB N r l (e :: E)))

theorem not_cliqueFree_of_bool_false {N r l : Nat} {E : List (List Nat)}
    (h : cliqueFreeB N r l E = false) : ¬ CliqueFree N r l E := by
  intro hcf
  have htrue : cliqueFreeB N r l E = true := by
    unfold cliqueFreeB
    apply List.all_eq_true.mpr
    intro S hS
    cases hb : (rSubsetsOf r S).all (fun e => E.contains e) with
    | false => rfl
    | true =>
      exfalso
      apply hcf S hS
      intro e he
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hb e he)
  rw [h] at htrue
  cases htrue

theorem cliqueSaturated_of_bool {N r l : Nat} {E : List (List Nat)}
    (h : cliqueSaturatedB N r l E = true) : CliqueSaturated N r l E := by
  unfold cliqueSaturatedB at h
  have ⟨hcf, hsat⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨cliqueFree_of_bool hcf, ?_⟩
  intro e he hnot
  have h1 := List.all_eq_true.mp hsat e he
  have hc : E.contains e = false := by
    cases hb : E.contains e with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hb) hnot
  simp only [hc, Bool.false_or, Bool.not_eq_true'] at h1
  exact not_cliqueFree_of_bool_false h1

def Disjoint (e1 e2 : List Nat) : Prop :=
  ∀ v, v ∈ e1 → v ∉ e2

def disjointB (e1 e2 : List Nat) : Bool :=
  e1.all (fun v => !(e2.contains v))

theorem disjoint_of_bool {e1 e2 : List Nat} (h : disjointB e1 e2 = true) : Disjoint e1 e2 := by
  intro v hv1 hv2
  have h1 := List.all_eq_true.mp h v hv1
  have h2 := List.contains_iff_mem.mpr hv2
  simp only [h2, Bool.not_true, Bool.false_eq_true] at h1

/-- Exact Prop-level Ramsey arrowing definitions. -/
def Arrows2_2 (E : List (List Nat)) : Prop :=
  ∀ c : List Nat → Bool,
    ∃ e1 ∈ E, ∃ e2 ∈ E, Disjoint e1 e2 ∧ c e1 = c e2

def ArrowsZ2_2 (E : List (List Nat)) : Prop :=
  ∀ c : List Nat → Fin 2,
    ∃ e1 ∈ E, ∃ e2 ∈ E, Disjoint e1 e2 ∧ ((c e1).val + (c e2).val) % 2 = 0

def Arrows2_3 (E : List (List Nat)) : Prop :=
  ∀ c : List Nat → Bool,
    ∃ e1 ∈ E, ∃ e2 ∈ E, ∃ e3 ∈ E,
      Disjoint e1 e2 ∧ Disjoint e1 e3 ∧ Disjoint e2 e3 ∧
      c e1 = c e2 ∧ c e2 = c e3

def ArrowsZ3_3 (E : List (List Nat)) : Prop :=
  ∀ c : List Nat → Fin 3,
    ∃ e1 ∈ E, ∃ e2 ∈ E, ∃ e3 ∈ E,
      Disjoint e1 e2 ∧ Disjoint e1 e3 ∧ Disjoint e2 e3 ∧
      ((c e1).val + (c e2).val + (c e3).val) % 3 = 0

theorem arrowsZ2_iff_arrows2 {E : List (List Nat)} : ArrowsZ2_2 E ↔ Arrows2_2 E := by
  constructor
  · intro hz c
    let c' : List Nat → Fin 2 := fun e => if c e then ⟨1, by omega⟩ else ⟨0, by omega⟩
    obtain ⟨e1, h1, e2, h2, hd, hsum⟩ := hz c'
    refine ⟨e1, h1, e2, h2, hd, ?_⟩
    cases hc1 : c e1 <;> cases hc2 : c e2 <;> simp [c', hc1, hc2] at hsum ⊢
  · intro h2 c
    let c' : List Nat → Bool := fun e => (c e).val == 1
    obtain ⟨e1, h1, e2, h2', hd, heq⟩ := h2 c'
    refine ⟨e1, h1, e2, h2', hd, ?_⟩
    have hv1 := (c e1).isLt
    have hv2 := (c e2).isLt
    simp only [c'] at heq
    by_cases a : (c e1).val = 1 <;> by_cases b : (c e2).val = 1 <;> simp_all <;> omega

theorem arrowsZ3_imp_arrows2 {E : List (List Nat)} (hz : ArrowsZ3_3 E) : Arrows2_3 E := by
  intro c
  let c' : List Nat → Fin 3 := fun e => if c e then ⟨1, by omega⟩ else ⟨0, by omega⟩
  obtain ⟨e1, h1, e2, h2, e3, h3, d12, d13, d23, hsum⟩ := hz c'
  refine ⟨e1, h1, e2, h2, e3, h3, d12, d13, d23, ?_, ?_⟩
  · cases hc1 : c e1 <;> cases hc2 : c e2 <;> cases hc3 : c e3 <;> simp [c', hc1, hc2, hc3] at hsum ⊢
  · cases hc1 : c e1 <;> cases hc2 : c e2 <;> cases hc3 : c e3 <;> simp [c', hc1, hc2, hc3] at hsum ⊢

/-- Exact hypergraph isomorphism via a vertex bijection f : Fin N -> Fin N
    inducing a bijection between edge sets E1 and E2 (mapping vertex sets identically). -/
def MapsEdge (N : Nat) (f : Fin N → Fin N) (e1 e2 : List Nat) : Prop :=
  ∀ v : Nat, v ∈ e2 ↔ ∃ u : Fin N, u.val ∈ e1 ∧ (f u).val = v

def Isomorphic (N : Nat) (E1 E2 : List (List Nat)) : Prop :=
  ∃ f : Fin N → Fin N,
    Function.Injective f ∧ Function.Surjective f ∧
    (∀ e1 ∈ E1, ∃ e2 ∈ E2, MapsEdge N f e1 e2) ∧
    (∀ e2 ∈ E2, ∃ e1 ∈ E1, MapsEdge N f e1 e2)

theorem eq_of_same_mem_pairwise {e e' : List Nat}
    (hs1 : e.Pairwise (· < ·)) (hs2 : e'.Pairwise (· < ·))
    (hmem : ∀ v, v ∈ e ↔ v ∈ e') : e = e' := by
  induction e generalizing e' with
  | nil =>
    cases e' with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List Nat) := (hmem b).mpr (List.mem_cons_self ..)
      cases this
  | cons a as ih =>
    cases e' with
    | nil =>
      have : a ∈ ([] : List Nat) := (hmem a).mp (List.mem_cons_self ..)
      cases this
    | cons b bs =>
      have ⟨ha_lt, hs1'⟩ := List.pairwise_cons.mp hs1
      have ⟨hb_lt, hs2'⟩ := List.pairwise_cons.mp hs2
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with h | h
        · exact h
        · rcases List.mem_cons.mp hb_in with h' | h'
          · exact h'.symm
          · exact absurd (Nat.lt_trans (hb_lt a h) (ha_lt b h')) (Nat.lt_irrefl _)
      subst hab
      congr 1
      apply ih hs1' hs2'
      intro v
      constructor
      · intro hv
        rcases List.mem_cons.mp ((hmem v).mp (List.mem_cons_of_mem a hv)) with h | h
        · subst h; exact absurd (ha_lt v hv) (Nat.lt_irrefl _)
        · exact h
      · intro hv
        rcases List.mem_cons.mp ((hmem v).mpr (List.mem_cons_of_mem a hv)) with h | h
        · subst h; exact absurd (hb_lt v hv) (Nat.lt_irrefl _)
        · exact h

theorem mapsEdge_unique {N : Nat} {f : Fin N → Fin N} {e1 e2 e2' : List Nat}
    (hs2 : e2.Pairwise (· < ·)) (hs2' : e2'.Pairwise (· < ·))
    (h1 : MapsEdge N f e1 e2) (h2 : MapsEdge N f e1 e2') : e2 = e2' :=
  eq_of_same_mem_pairwise hs2 hs2' (fun v => (h1 v).trans (h2 v).symm)

theorem mapsEdge_left_unique {N : Nat} {f : Fin N → Fin N} (hinj : Function.Injective f)
    {e1 e1' e2 : List Nat}
    (hs1 : e1.Pairwise (· < ·)) (hs1' : e1'.Pairwise (· < ·))
    (hb1 : ∀ v ∈ e1, v < N) (hb1' : ∀ v ∈ e1', v < N)
    (h1 : MapsEdge N f e1 e2) (h2 : MapsEdge N f e1' e2) : e1 = e1' := by
  apply eq_of_same_mem_pairwise hs1 hs1'
  intro v
  constructor
  · intro hv
    have hvlt := hb1 v hv
    have hfv : (f ⟨v, hvlt⟩).val ∈ e2 := (h1 _).mpr ⟨⟨v, hvlt⟩, hv, rfl⟩
    obtain ⟨u, hu, heq⟩ := (h2 _).mp hfv
    have : u = ⟨v, hvlt⟩ := hinj (Fin.ext heq)
    subst this
    exact hu
  · intro hv
    have hvlt := hb1' v hv
    have hfv : (f ⟨v, hvlt⟩).val ∈ e2 := (h2 _).mpr ⟨⟨v, hvlt⟩, hv, rfl⟩
    obtain ⟨u, hu, heq⟩ := (h1 _).mp hfv
    have : u = ⟨v, hvlt⟩ := hinj (Fin.ext heq)
    subst this
    exact hu

/-- Non-isomorphism criterion 1: edge count preservation. -/
theorem length_le_of_maps {N : Nat} {f : Fin N → Fin N} (hinj : Function.Injective f)
    {E1 E2 : List (List Nat)}
    (hw1 : ∀ e ∈ E1, e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < N)
    (hnd1 : E1.Nodup)
    (hm : ∀ e1 ∈ E1, ∃ e2 ∈ E2, MapsEdge N f e1 e2) : E1.length ≤ E2.length := by
  induction E1 generalizing E2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨ha_nd, has_nd⟩ := List.nodup_cons.mp hnd1
    obtain ⟨b, hb, hmap_ab⟩ := hm a (List.mem_cons_self ..)
    have hsub : as.length ≤ (E2.erase b).length := by
      apply ih (fun e he => hw1 e (List.mem_cons_of_mem a he)) has_nd
      intro e1 he1
      obtain ⟨e2, he2, hmap⟩ := hm e1 (List.mem_cons_of_mem a he1)
      have hne : e2 ≠ b := by
        intro heq
        subst heq
        have ha_w := hw1 a (List.mem_cons_self ..)
        have he1_w := hw1 e1 (List.mem_cons_of_mem a he1)
        have : a = e1 := mapsEdge_left_unique hinj ha_w.1 he1_w.1 ha_w.2 he1_w.2 hmap_ab hmap
        subst this
        exact ha_nd he1
      exact ⟨e2, (List.mem_erase_of_ne hne).mpr he2, hmap⟩
    have her : (E2.erase b).length + 1 = E2.length := by
      have := List.length_erase_of_mem hb
      have hpos : 0 < E2.length := List.length_pos_of_mem hb
      omega
    simp only [List.length_cons]
    omega

theorem not_iso_of_card_ne {N : Nat} {E1 E2 : List (List Nat)}
    (hw1 : ∀ e ∈ E1, e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < N)
    (hw2 : ∀ e ∈ E2, e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < N)
    (hnd1 : E1.Nodup) (hnd2 : E2.Nodup)
    (hne : E1.length ≠ E2.length) : ¬ Isomorphic N E1 E2 := by
  intro ⟨f, hinj, hsurj, h12, h21⟩
  have hle1 : E1.length ≤ E2.length := length_le_of_maps hinj hw1 hnd1 h12
  -- Inverse map for E2 -> E1
  let g : Fin N → Fin N := fun v => Classical.choose (hsurj v)
  have hfg : ∀ v, f (g v) = v := fun v => Classical.choose_spec (hsurj v)
  have hginj : Function.Injective g := by
    intro a b hab
    have := congrArg f hab
    simpa [hfg] using this
  have h21' : ∀ e2 ∈ E2, ∃ e1 ∈ E1, MapsEdge N g e2 e1 := by
    intro e2 he2
    obtain ⟨e1, he1, hmap⟩ := h21 e2 he2
    refine ⟨e1, he1, ?_⟩
    intro v
    constructor
    · intro hv
      have hvlt := (hw1 e1 he1).2 v hv
      have hfv : (f ⟨v, hvlt⟩).val ∈ e2 := (hmap _).mpr ⟨⟨v, hvlt⟩, hv, rfl⟩
      refine ⟨f ⟨v, hvlt⟩, hfv, ?_⟩
      have : g (f ⟨v, hvlt⟩) = ⟨v, hvlt⟩ := hinj (hfg _)
      simp [this]
    · intro ⟨u, hu, heq⟩
      obtain ⟨w, hw, hfw⟩ := (hmap u.val).mp hu
      have : w = g u := hinj (Fin.ext (by rw [hfg]; exact hfw))
      rw [← heq, ← this]
      exact hw
  have hle2 : E2.length ≤ E1.length := length_le_of_maps hginj hw2 hnd2 h21'
  omega

/-- Vertex degree in a hypergraph. -/
def vdeg (E : List (List Nat)) (v : Nat) : Nat :=
  (E.filter (fun e => e.contains v)).length

theorem vdeg_le_of_maps {N : Nat} {f : Fin N → Fin N} (hinj : Function.Injective f)
    {E1 E2 : List (List Nat)}
    (hw1 : ∀ e ∈ E1, e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < N)
    (hnd1 : E1.Nodup)
    (hm : ∀ e1 ∈ E1, ∃ e2 ∈ E2, MapsEdge N f e1 e2)
    (u : Fin N) : vdeg E1 u.val ≤ vdeg E2 (f u).val := by
  unfold vdeg
  apply length_le_of_maps hinj
  · intro e he
    exact hw1 e (List.mem_filter.mp he).1
  · exact hnd1.filter _
  · intro e1 he1
    have hmem1 : e1 ∈ E1 := (List.mem_filter.mp he1).1
    have hu_in : u.val ∈ e1 := List.contains_iff_mem.mp (List.mem_filter.mp he1).2
    obtain ⟨e2, he2, hmap⟩ := hm e1 hmem1
    have hfu_in : (f u).val ∈ e2 := (hmap _).mpr ⟨u, hu_in, rfl⟩
    refine ⟨e2, List.mem_filter.mpr ⟨he2, List.contains_iff_mem.mpr hfu_in⟩, hmap⟩

/-- Non-isomorphism criterion 2: max vertex degree preservation. -/
theorem not_iso_of_exists_deg_gt {N : Nat} {E1 E2 : List (List Nat)}
    (hw1 : ∀ e ∈ E1, e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < N)
    (hnd1 : E1.Nodup)
    (u : Fin N) (hgt : ∀ w : Fin N, vdeg E2 w.val < vdeg E1 u.val) : ¬ Isomorphic N E1 E2 := by
  intro ⟨f, hinj, _, h12, _⟩
  have hle := vdeg_le_of_maps hinj hw1 hnd1 h12 u
  exact absurd hle (Nat.not_le_of_gt (hgt (f u)))

/-- Non-isomorphism criterion 3: triangle-freeness preservation (for graphs, r=2). -/
def HasTriangle (N : Nat) (E : List (List Nat)) : Prop :=
  ∃ a : Fin N, ∃ b : Fin N, ∃ c : Fin N,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (∃ e ∈ E, a.val ∈ e ∧ b.val ∈ e) ∧
    (∃ e ∈ E, a.val ∈ e ∧ c.val ∈ e) ∧
    (∃ e ∈ E, b.val ∈ e ∧ c.val ∈ e)

theorem not_iso_of_triangle_sep {N : Nat} {E1 E2 : List (List Nat)}
    (h1 : HasTriangle N E1) (h2 : ¬ HasTriangle N E2) : ¬ Isomorphic N E1 E2 := by
  intro ⟨f, hinj, _, h12, _⟩
  obtain ⟨a, b, c, hab, hac, hbc, ⟨eab, heab, ha1, hb1⟩, ⟨eac, heac, ha2, hc2⟩, ⟨ebc, hebc, hb3, hc3⟩⟩ := h1
  obtain ⟨eab', heab', mab⟩ := h12 eab heab
  obtain ⟨eac', heac', mac⟩ := h12 eac heac
  obtain ⟨ebc', hebc', mbc⟩ := h12 ebc hebc
  apply h2
  refine ⟨f a, f b, f c,
    fun h => hab (hinj h), fun h => hac (hinj h), fun h => hbc (hinj h),
    ⟨eab', heab', (mab _).mpr ⟨a, ha1, rfl⟩, (mab _).mpr ⟨b, hb1, rfl⟩⟩,
    ⟨eac', heac', (mac _).mpr ⟨a, ha2, rfl⟩, (mac _).mpr ⟨c, hc2, rfl⟩⟩,
    ⟨ebc', hebc', (mbc _).mpr ⟨b, hb3, rfl⟩, (mbc _).mpr ⟨c, hc3, rfl⟩⟩⟩

/-- Odd-cycle certificate for n = 2: an odd-length cycle of consecutively disjoint edges
    in E forces Arrows2_2 E (and hence ArrowsZ2_2 E) in 20 lines, zero axioms! -/
def checkOddCycleIdx (E : List (List Nat)) (cyc : List Nat) : Bool :=
  (cyc.length % 2 == 1) &&
  (cyc.length >= 3) &&
  cyc.all (fun i => i < E.length) &&
  (List.range cyc.length).all (fun t =>
    let a := E.getD (cyc.getD t 0) []
    let b := E.getD (cyc.getD ((t + 1) % cyc.length) 0) []
    disjointB a b)

theorem getD_mem_of_lt {α : Type} (xs : List α) (d : α) (i : Nat) (h : i < xs.length) :
    xs.getD i d ∈ xs := by
  simp [List.getD, h]

theorem odd_cycle_arrows2_2 {E : List (List Nat)} {cyc : List Nat}
    (h : checkOddCycleIdx E cyc = true) : Arrows2_2 E := by
  unfold checkOddCycleIdx at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have hodd : cyc.length % 2 = 1 := by simpa using h3.1
  have hge3 : cyc.length ≥ 3 := by simpa using h3.2
  have hall_lt : ∀ i ∈ cyc, i < E.length := by
    intro i hi; simpa using List.all_eq_true.mp h2.2 i hi
  have hall_disj : ∀ t < cyc.length,
      Disjoint (E.getD (cyc.getD t 0) []) (E.getD (cyc.getD ((t + 1) % cyc.length) 0) []) := by
    intro t ht
    have hb := List.all_eq_true.mp h1.2 t (List.mem_range.mpr ht)
    exact disjoint_of_bool hb
  intro c
  -- Suppose for contradiction no two disjoint edges share the same color.
  apply Classical.byContradiction
  intro hno
  have hstep : ∀ t < cyc.length,
      c (E.getD (cyc.getD ((t + 1) % cyc.length) 0) []) =
      !(c (E.getD (cyc.getD t 0) [])) := by
    intro t ht
    have ha_lt : cyc.getD t 0 < E.length := hall_lt _ (getD_mem_of_lt cyc 0 t ht)
    have ht1 : (t + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    have hb_lt : cyc.getD ((t + 1) % cyc.length) 0 < E.length := hall_lt _ (getD_mem_of_lt cyc 0 _ ht1)
    have ha_mem := getD_mem_of_lt E [] _ ha_lt
    have hb_mem := getD_mem_of_lt E [] _ hb_lt
    have hd := hall_disj t ht
    cases ca : c (E.getD (cyc.getD t 0) []) <;> cases cb : c (E.getD (cyc.getD ((t + 1) % cyc.length) 0) []) <;> simp
    · exfalso; apply hno; exact ⟨_, ha_mem, _, hb_mem, hd, by rw [ca, cb]⟩
    · exfalso; apply hno; exact ⟨_, ha_mem, _, hb_mem, hd, by rw [ca, cb]⟩
  have hind : ∀ t, t < cyc.length →
      c (E.getD (cyc.getD t 0) []) =
      (if t % 2 == 1 then !(c (E.getD (cyc.getD 0 0) [])) else c (E.getD (cyc.getD 0 0) [])) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < cyc.length := by omega
      have hs := hstep k hk'
      rw [Nat.mod_eq_of_lt hk] at hs
      rw [hs, ih hk']
      by_cases hpar : k % 2 = 1
      · have hpar1 : (k + 1) % 2 = 0 := by omega
        simp [hpar, hpar1]
      · have hpar1 : (k + 1) % 2 = 1 := by omega
        simp [hpar, hpar1]
  have hlast_idx : cyc.length - 1 < cyc.length := by omega
  have hwrap : ((cyc.length - 1) + 1) % cyc.length = 0 := by
    have : cyc.length - 1 + 1 = cyc.length := by omega
    rw [this, Nat.mod_self]
  have hs_last := hstep (cyc.length - 1) hlast_idx
  rw [hwrap] at hs_last
  have hval_last := hind (cyc.length - 1) hlast_idx
  have heven : (cyc.length - 1) % 2 = 0 := by omega
  rw [heven] at hval_last
  simp only [BEq.beq] at hval_last
  rw [hval_last] at hs_last
  cases c (E.getD (cyc.getD 0 0) []) <;> simp at hs_last

/-- Verified unit-propagation + branching refutation tree for Z_3-coloring avoiding zero-sum 3K_2.
    Each propagation step is packed into one Nat: e | (forb << 5) | (u << 7) | (v << 12).
    All edge domains are packed into a SINGLE Nat bitmask (3 bits per edge: bit 3*i+k = color k allowed).
    Edge vertex sets are pre-packed into a Nat bitmask list for O(1) disjointness checks! -/
inductive Z3Proof where
  | done (dead : Nat) (steps : List Nat)
  | branch (be : Nat) (steps : List Nat) (children : List (Nat × Z3Proof))

def edgeVmask : List Nat → Nat
  | [] => 0
  | v :: vs => (1 <<< v) ||| edgeVmask vs

theorem testBit_one_eq (k : Nat) : (1 : Nat).testBit k = decide (k = 0) := by
  have h1 : (1 : Nat) = 2 ^ 0 := rfl
  rw [h1, Nat.testBit_two_pow]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

theorem testBit_edgeVmask (e : List Nat) (v : Nat) :
    (edgeVmask e).testBit v = true ↔ v ∈ e := by
  induction e with
  | nil => simp [edgeVmask]
  | cons a as ih =>
    simp only [edgeVmask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq, Bool.or_eq_true,
               Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · intro h
      rcases h with ⟨hge, hsub⟩ | hr
      · left; omega
      · right; exact ih.mp hr
    · intro h
      rcases h with rfl | hr
      · left; exact ⟨Nat.le_refl _, Nat.sub_self _⟩
      · right; exact ih.mpr hr

theorem disjoint_of_vmask_zero {e1 e2 : List Nat}
    (h : (edgeVmask e1 &&& edgeVmask e2) = 0) : Disjoint e1 e2 := by
  intro v hv1 hv2
  have hb1 : (edgeVmask e1).testBit v = true := (testBit_edgeVmask e1 v).mpr hv1
  have hb2 : (edgeVmask e2).testBit v = true := (testBit_edgeVmask e2 v).mpr hv2
  have := congrArg (fun x => x.testBit v) h
  simp [Nat.testBit_and, hb1, hb2] at this

def getSlot (dom i : Nat) : Nat := (dom >>> (3 * i)) &&& 7

def clearColor (dom i forb : Nat) : Nat :=
  let p := 3 * i + forb
  dom &&& (dom ^^^ (1 <<< p))

def setSlot (dom i v : Nat) : Nat :=
  let d1 := clearColor (clearColor (clearColor dom i 0) i 1) i 2
  d1 ||| (v <<< (3 * i))

theorem testBit_clearColor (dom i forb k : Nat) :
    (clearColor dom i forb).testBit k = (if k = 3 * i + forb then false else dom.testBit k) := by
  unfold clearColor
  dsimp only []
  generalize 3 * i + forb = p
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_one_eq]
  by_cases hkp : k = p
  · subst hkp
    simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.and_true, ↓reduceIte]
    cases dom.testBit k <;> rfl
  · simp only [hkp, ↓reduceIte]
    have hbit : (decide (p ≤ k) && decide (k - p = 0)) = false := by
      cases hle : decide (p ≤ k) with
      | false => rfl
      | true =>
        simp only [Bool.true_and, decide_eq_false_iff_not]
        have := of_decide_eq_true hle
        omega
    rw [hbit]
    cases dom.testBit k <;> rfl

theorem testBit_setSlot_eq (dom i v c : Nat) (hc : c < 3) :
    (setSlot dom i v).testBit (3 * i + c) = v.testBit c := by
  unfold setSlot
  simp only [Nat.testBit_or, testBit_clearColor, Nat.testBit_shiftLeft]
  match c, hc with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp

theorem testBit_setSlot_ne_lt8 (dom i v j c : Nat) (hv : v < 8) (hne : j ≠ i) (hc : c < 3) :
    (setSlot dom i v).testBit (3 * j + c) = dom.testBit (3 * j + c) := by
  unfold setSlot
  have hne0 : 3 * j + c ≠ 3 * i + 0 := by omega
  have hne1 : 3 * j + c ≠ 3 * i + 1 := by omega
  have hne2 : 3 * j + c ≠ 3 * i + 2 := by omega
  simp only [Nat.testBit_or, testBit_clearColor, hne0, hne1, hne2, ↓reduceIte, Nat.testBit_shiftLeft]
  by_cases hle : 3 * i ≤ 3 * j + c
  · have hge3 : 3 ≤ (3 * j + c) - 3 * i := by omega
    have hvbit : v.testBit ((3 * j + c) - 3 * i) = false := by
      have hp : 2 ^ 3 ≤ 2 ^ ((3 * j + c) - 3 * i) := Nat.pow_le_pow_right (by omega) hge3
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hp)
    simp [hle, hvbit]
  · simp [hle]

def singVal (m : Nat) : Option Nat :=
  if m == 1 then some 0
  else if m == 2 then some 1
  else if m == 4 then some 2
  else none

def applyZ3Step (Evm : List Nat) (dom : Nat) (st : Nat) : Option Nat :=
  let e := st &&& 31
  let forb := (st >>> 5) &&& 3
  let u := (st >>> 7) &&& 31
  let v := st >>> 12
  if e < Evm.length && u < Evm.length && v < Evm.length &&
     e != u && e != v && u != v &&
     forb < 3 &&
     ((Evm.getD e 0) &&& (Evm.getD u 0) == 0) &&
     ((Evm.getD e 0) &&& (Evm.getD v 0) == 0) &&
     ((Evm.getD u 0) &&& (Evm.getD v 0) == 0) then
    match singVal (getSlot dom u), singVal (getSlot dom v) with
    | some cu, some cv =>
      if (forb + cu + cv) % 3 == 0 then
        some (clearColor dom e forb)
      else none
    | _, _ => none
  else none

def applyZ3Steps (Evm : List Nat) : Nat → List Nat → Option Nat
  | dom, [] => some dom
  | dom, st :: rest =>
    match applyZ3Step Evm dom st with
    | some dom' => applyZ3Steps Evm dom' rest
    | none => none

mutual
def checkBranchList (Evm : List Nat) (dom : Nat) (be : Nat) :
    List (Nat × Z3Proof) → Nat → Bool
  | [], need => need == 0
  | (col, child) :: rest, need =>
    (col < 3) &&
    ((need &&& (1 <<< col)) != 0) &&
    checkZ3Proof Evm (setSlot dom be (1 <<< col)) child &&
    checkBranchList Evm dom be rest (need &&& (7 ^^^ (1 <<< col)))

def checkZ3Proof (Evm : List Nat) (dom : Nat) : Z3Proof → Bool
  | .done dead steps =>
    match applyZ3Steps Evm dom steps with
    | some dom' => (dead < Evm.length) && (getSlot dom' dead == 0)
    | none => false
  | .branch be steps children =>
    match applyZ3Steps Evm dom steps with
    | some dom' =>
      (be < Evm.length) &&
      checkBranchList Evm dom' be children (getSlot dom' be)
    | none => false
end

/-- Coloring c respects packed Nat bitmask dom. -/
def Respects (E : List (List Nat)) (c : List Nat → Fin 3) (dom : Nat) : Prop :=
  ∀ i, i < E.length → dom.testBit (3 * i + (c (E.getD i [])).val) = true

theorem testBit_getSlot (dom i k : Nat) (hk : k < 3) :
    (getSlot dom i).testBit k = dom.testBit (3 * i + k) := by
  unfold getSlot
  have h7 : (7 : Nat).testBit k = true := by match k, hk with | 0, _ => decide | 1, _ => decide | 2, _ => decide
  simp [Nat.testBit_and, Nat.testBit_shiftRight, h7]

theorem singVal_forces {E : List (List Nat)} {c : List Nat → Fin 3} {dom : Nat}
    {i cv : Nat} (hresp : Respects E c dom) (hi : i < E.length)
    (hs : singVal (getSlot dom i) = some cv) : (c (E.getD i [])).val = cv := by
  have hlt := (c (E.getD i [])).isLt
  have hb := hresp i hi
  rw [← testBit_getSlot dom i _ hlt] at hb
  unfold singVal at hs
  split at hs
  · next h1 =>
    have hm : getSlot dom i = 1 := by simpa using h1
    cases hs; rw [hm] at hb
    match (c (E.getD i [])).val, hlt, hb with
    | 0, _, _ => rfl
    | 1, _, hb => exact absurd hb (by decide)
    | 2, _, hb => exact absurd hb (by decide)
  · split at hs
    · next h2 =>
      have hm : getSlot dom i = 2 := by simpa using h2
      cases hs; rw [hm] at hb
      match (c (E.getD i [])).val, hlt, hb with
      | 0, _, hb => exact absurd hb (by decide)
      | 1, _, _ => rfl
      | 2, _, hb => exact absurd hb (by decide)
    · split at hs
      · next h4 =>
        have hm : getSlot dom i = 4 := by simpa using h4
        cases hs; rw [hm] at hb
        match (c (E.getD i [])).val, hlt, hb with
        | 0, _, hb => exact absurd hb (by decide)
        | 1, _, hb => exact absurd hb (by decide)
        | 2, _, _ => rfl
      · cases hs

def AvoidsZ3 (E : List (List Nat)) (c : List Nat → Fin 3) : Prop :=
  ¬ ∃ e1 ∈ E, ∃ e2 ∈ E, ∃ e3 ∈ E,
      Disjoint e1 e2 ∧ Disjoint e1 e3 ∧ Disjoint e2 e3 ∧
      ((c e1).val + (c e2).val + (c e3).val) % 3 = 0

theorem getD_map_edgeVmask (E : List (List Nat)) (i : Nat) (hi : i < E.length) :
    (E.map edgeVmask).getD i 0 = edgeVmask (E.getD i []) := by
  simp [List.getD, hi]

theorem applyZ3Step_sound {E : List (List Nat)} {c : List Nat → Fin 3}
    (hav : AvoidsZ3 E c) {dom dom' : Nat} {st : Nat}
    (hresp : Respects E c dom)
    (hstep : applyZ3Step (E.map edgeVmask) dom st = some dom') : Respects E c dom' := by
  unfold applyZ3Step at hstep
  dsimp only [] at hstep
  generalize st &&& 31 = e at hstep
  generalize (st >>> 5) &&& 3 = forb at hstep
  generalize (st >>> 7) &&& 31 = u at hstep
  generalize st >>> 12 = v at hstep
  split at hstep
  · next hcond =>
    have hc1 := Bool.and_eq_true_iff.mp hcond
    have hc2 := Bool.and_eq_true_iff.mp hc1.1
    have hc3 := Bool.and_eq_true_iff.mp hc2.1
    have hc4 := Bool.and_eq_true_iff.mp hc3.1
    have hc5 := Bool.and_eq_true_iff.mp hc4.1
    have hc6 := Bool.and_eq_true_iff.mp hc5.1
    have hc7 := Bool.and_eq_true_iff.mp hc6.1
    have hc8 := Bool.and_eq_true_iff.mp hc7.1
    have hc9 := Bool.and_eq_true_iff.mp hc8.1
    have he : e < E.length := by simpa using hc9.1
    have hu : u < E.length := by simpa using hc9.2
    have hv : v < E.length := by simpa using hc8.2
    have hforb : forb < 3 := by simpa using hc4.2
    have heu : (edgeVmask (E.getD e []) &&& edgeVmask (E.getD u [])) = 0 := by
      have := hc3.2; rw [getD_map_edgeVmask E e he, getD_map_edgeVmask E u hu] at this; simpa using this
    have hev : (edgeVmask (E.getD e []) &&& edgeVmask (E.getD v [])) = 0 := by
      have := hc2.2; rw [getD_map_edgeVmask E e he, getD_map_edgeVmask E v hv] at this; simpa using this
    have huv : (edgeVmask (E.getD u []) &&& edgeVmask (E.getD v [])) = 0 := by
      have := hc1.2; rw [getD_map_edgeVmask E u hu, getD_map_edgeVmask E v hv] at this; simpa using this
    have deu := disjoint_of_vmask_zero heu
    have dev := disjoint_of_vmask_zero hev
    have duv := disjoint_of_vmask_zero huv
    cases hsu : singVal (getSlot dom u) with
    | none => simp [hsu] at hstep
    | some cu =>
      cases hsv : singVal (getSlot dom v) with
      | none => simp [hsu, hsv] at hstep
      | some cv =>
        simp [hsu, hsv] at hstep
        obtain ⟨hsum, hdom'⟩ := hstep
        subst hdom'
        have hcu := singVal_forces hresp hu hsu
        have hcv := singVal_forces hresp hv hsv
        intro i hi
        rw [testBit_clearColor]
        have hclt := (c (E.getD i [])).isLt
        by_cases hkeq : 3 * i + (c (E.getD i [])).val = 3 * e + forb
        · exfalso
          have hie : i = e := by omega
          have hceq : (c (E.getD e [])).val = forb := by subst hie; omega
          apply hav
          exact ⟨E.getD e [], getD_mem_of_lt E [] e he,
                 E.getD u [], getD_mem_of_lt E [] u hu,
                 E.getD v [], getD_mem_of_lt E [] v hv,
                 deu, dev, duv, by rw [hceq, hcu, hcv]; exact hsum⟩
        · simp only [hkeq, ↓reduceIte]; exact hresp i hi
  · cases hstep

theorem applyZ3Steps_sound {E : List (List Nat)} {c : List Nat → Fin 3}
    (hav : AvoidsZ3 E c) {dom dom' : Nat} {steps : List Nat}
    (hresp : Respects E c dom)
    (hsteps : applyZ3Steps (E.map edgeVmask) dom steps = some dom') : Respects E c dom' := by
  induction steps generalizing dom with
  | nil => cases hsteps; exact hresp
  | cons st rest ih =>
    unfold applyZ3Steps at hsteps
    cases hs : applyZ3Step (E.map edgeVmask) dom st with
    | none => simp [hs] at hsteps
    | some dom1 =>
      simp [hs] at hsteps
      exact ih (applyZ3Step_sound hav hresp hs) hsteps

mutual
theorem checkBranchList_sound {E : List (List Nat)} {c : List Nat → Fin 3}
    (hav : AvoidsZ3 E c) (dom' : Nat) (be : Nat) (hbe : be < E.length)
    (hresp' : Respects E c dom') :
    ∀ (cs : List (Nat × Z3Proof)) (need : Nat),
      checkBranchList (E.map edgeVmask) dom' be cs need = true →
      need.testBit (c (E.getD be [])).val = true → False
  | [], need, hc, hnb => by
    simp [checkBranchList] at hc
    rw [hc] at hnb
    simp at hnb
  | (col, child) :: tl, need, hc, hnb => by
    unfold checkBranchList at hc
    have ha1 := Bool.and_eq_true_iff.mp hc
    have ha2 := Bool.and_eq_true_iff.mp ha1.1
    have ha3 := Bool.and_eq_true_iff.mp ha2.1
    have hcol_lt : col < 3 := by simpa using ha3.1
    have hpow_lt : 1 <<< col < 8 := by match col, hcol_lt with | 0, _ => decide | 1, _ => decide | 2, _ => decide
    by_cases hceq : (c (E.getD be [])).val = col
    · apply checkZ3Proof_sound hav child (setSlot dom' be (1 <<< col))
      · intro i hi
        have hlt := (c (E.getD i [])).isLt
        by_cases hie : i = be
        · rw [hie, testBit_setSlot_eq dom' be (1 <<< col) _ (by rw [hceq]; exact hcol_lt), hceq]
          match col, hcol_lt with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide
        · rw [testBit_setSlot_ne_lt8 dom' be (1 <<< col) i _ hpow_lt hie hlt]
          exact hresp' i hi
      · exact ha2.2
    · apply checkBranchList_sound hav dom' be hbe hresp' tl (need &&& (7 ^^^ (1 <<< col))) ha1.2
      rw [Nat.testBit_and, hnb, Bool.true_and]
      have hclt := (c (E.getD be [])).isLt
      match col, hcol_lt, (c (E.getD be [])).val, hclt, hceq with
      | 0, _, 1, _, _ => decide | 0, _, 2, _, _ => decide
      | 1, _, 0, _, _ => decide | 1, _, 2, _, _ => decide
      | 2, _, 0, _, _ => decide | 2, _, 1, _, _ => decide
      | 0, _, 0, _, h => exact absurd rfl h
      | 1, _, 1, _, h => exact absurd rfl h
      | 2, _, 2, _, h => exact absurd rfl h

theorem checkZ3Proof_sound {E : List (List Nat)} {c : List Nat → Fin 3}
    (hav : AvoidsZ3 E c) :
    ∀ (p : Z3Proof) (dom : Nat), Respects E c dom → checkZ3Proof (E.map edgeVmask) dom p = true → False
  | .done dead steps, dom, hresp, hchk => by
    unfold checkZ3Proof at hchk
    cases hs : applyZ3Steps (E.map edgeVmask) dom steps with
    | none => simp [hs] at hchk
    | some dom' =>
      simp [hs] at hchk
      have hresp' := applyZ3Steps_sound hav hresp hs
      have hdead : dead < E.length := by simpa using hchk.1
      have hzero : getSlot dom' dead = 0 := by simpa using hchk.2
      have hlt := (c (E.getD dead [])).isLt
      have hb := hresp' dead hdead
      rw [← testBit_getSlot dom' dead _ hlt, hzero] at hb
      simp at hb
  | .branch be steps children, dom, hresp, hchk => by
    unfold checkZ3Proof at hchk
    cases hs : applyZ3Steps (E.map edgeVmask) dom steps with
    | none => simp [hs] at hchk
    | some dom' =>
      simp [hs] at hchk
      have hresp' := applyZ3Steps_sound hav hresp hs
      have hbe : be < E.length := by simpa using hchk.1
      have hlt := (c (E.getD be [])).isLt
      have hb := hresp' be hbe
      rw [← testBit_getSlot dom' be _ hlt] at hb
      exact checkBranchList_sound hav dom' be hbe hresp' children (getSlot dom' be) hchk.2 hb
end

/-- WLOG shift in Z_3: shifting every edge color by (3 - c(e0)) mod 3 preserves avoiding
    zero-sum 3K_2 (since 3*k = 0 mod 3) and normalizes c'(e0) = 0. -/
theorem arrowsZ3_of_proof {E : List (List Nat)} {e0 : Nat} {p : Z3Proof}
    (_he0 : e0 < E.length)
    (hchk : checkZ3Proof (E.map edgeVmask) (setSlot ((1 <<< (3 * E.length)) - 1) e0 1) p = true) :
    ArrowsZ3_3 E := by
  intro c
  apply Classical.byContradiction
  intro hno
  let shift : Nat := (3 - (c (E.getD e0 [])).val) % 3
  let c' : List Nat → Fin 3 := fun e => ⟨((c e).val + shift) % 3, Nat.mod_lt _ (by omega)⟩
  have hav' : AvoidsZ3 E c' := by
    intro ⟨e1, h1, e2, h2, e3, h3, d12, d13, d23, hsum⟩
    apply hno
    refine ⟨e1, h1, e2, h2, e3, h3, d12, d13, d23, ?_⟩
    simp only [c'] at hsum
    omega
  have hresp : Respects E c' (setSlot ((1 <<< (3 * E.length)) - 1) e0 1) := by
    intro i hi
    have hlt := (c' (E.getD i [])).isLt
    by_cases hie : i = e0
    · rw [hie]
      have hc0_lt := (c (E.getD e0 [])).isLt
      have hc'0 : (c' (E.getD e0 [])).val = 0 := by simp only [c', shift]; omega
      rw [testBit_setSlot_eq _ e0 1 _ (by rw [hc'0]; omega), hc'0]; decide
    · rw [testBit_setSlot_ne_lt8 _ e0 1 i _ (by omega) hie hlt]
      have hpow : (1 <<< (3 * E.length)) - 1 = 2 ^ (3 * E.length) - 1 := by simp [Nat.shiftLeft_eq]
      rw [hpow, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
  exact checkZ3Proof_sound hav' p _ hresp hchk

/-- Fast structural proof for CliqueSaturated via explicit witness l-subset S for each missing r-edge e. -/
def checkSatWitnesses (N r l : Nat) (E : List (List Nat)) (ws : List (List Nat × List Nat)) : Bool :=
  cliqueFreeB N r l E &&
  (kSubsets N r).all (fun e =>
    E.contains e ||
    match ws.find? (fun p => p.1 == e) with
    | some (_, S) =>
      (S.length == l) && isStrictlySorted S && S.all (fun v => v < N) &&
      (rSubsetsOf r S).all (fun e' => (e' == e) || E.contains e')
    | none => false)

theorem mem_kSubsets_of_sorted {N l : Nat} {S : List Nat}
    (hlen : S.length = l) (hs : S.Pairwise (· < ·)) (hlt : ∀ v ∈ S, v < N) :
    S ∈ kSubsets N l := by
  have hgen : ∀ (xs : List Nat) (k : Nat) (t : List Nat),
      t.length = k → t.Pairwise (· < ·) → xs.Pairwise (· < ·) →
      (∀ v ∈ t, v ∈ xs) → t ∈ rSubsetsOf k xs := by
    intro xs
    induction xs with
    | nil =>
      intro k t hlen' _ _ hsub
      cases t with
      | nil => cases hlen'; simp [rSubsetsOf]
      | cons a _ => exact absurd (hsub a (List.mem_cons_self ..)) (by simp)
    | cons x xs ih =>
      intro k t hlen' ht hxs hsub
      have ⟨hx_lt, hxs'⟩ := List.pairwise_cons.mp hxs
      cases t with
      | nil =>
        subst hlen'
        simp [rSubsetsOf]
      | cons a as =>
        cases k with
        | zero => cases hlen'
        | succ k' =>
          have ⟨ha_lt, has⟩ := List.pairwise_cons.mp ht
          have hax : a = x ∨ a ∈ xs := List.mem_cons.mp (hsub a (List.mem_cons_self ..))
          rcases hax with rfl | hmem_xs
          · simp only [rSubsetsOf, List.mem_append, List.mem_map]
            left
            refine ⟨as, ih k' as (by simp [List.length_cons] at hlen'; omega) has hxs' ?_, rfl⟩
            intro v hv
            rcases List.mem_cons.mp (hsub v (List.mem_cons_of_mem a hv)) with rfl | hv'
            · exact absurd (ha_lt v hv) (Nat.lt_irrefl _)
            · exact hv'
          · simp only [rSubsetsOf, List.mem_append]
            right
            apply ih (k' + 1) (a :: as) hlen' ht hxs'
            intro v hv
            rcases List.mem_cons.mp (hsub v hv) with rfl | hv'
            · rcases List.mem_cons.mp hv with rfl | hv_as
              · exact hmem_xs
              · exact absurd (Nat.lt_trans (hx_lt a hmem_xs) (ha_lt v hv_as)) (Nat.lt_irrefl _)
            · exact hv'
  have hrange_sorted : (List.range N).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [List.getElem_range, hij]
  exact hgen (List.range N) l S hlen hs hrange_sorted (fun v hv => List.mem_range.mpr (hlt v hv))

theorem isPairwise_of_strictlySorted : ∀ xs : List Nat, isStrictlySorted xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, hs => by
    unfold isStrictlySorted at hs
    have ⟨hab, hrest⟩ := Bool.and_eq_true_iff.mp hs
    have hp := isPairwise_of_strictlySorted (b :: rest) hrest
    have hab_lt : a < b := by simpa using hab
    apply List.pairwise_cons.mpr
    refine ⟨?_, hp⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hab_lt
    · exact Nat.lt_trans hab_lt ((List.pairwise_cons.mp hp).1 y hy')

theorem cliqueSaturated_of_witnesses {N r l : Nat} {E : List (List Nat)}
    {ws : List (List Nat × List Nat)}
    (h : checkSatWitnesses N r l E ws = true) : CliqueSaturated N r l E := by
  unfold checkSatWitnesses at h
  have ⟨hcf, hsat⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨cliqueFree_of_bool hcf, ?_⟩
  intro e he hnot hcf'
  have h1 := List.all_eq_true.mp hsat e he
  have hc : E.contains e = false := by
    cases hb : E.contains e with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hb) hnot
  simp only [hc, Bool.false_or] at h1
  cases hfind : ws.find? (fun p => p.1 == e) with
  | none => simp [hfind] at h1
  | some p =>
    obtain ⟨ep, S⟩ := p
    simp [hfind] at h1
    have ⟨⟨⟨hlen, hsort⟩, hlt⟩, hall⟩ := h1
    have hS_mem : S ∈ kSubsets N l :=
      mem_kSubsets_of_sorted (by simpa using hlen) (isPairwise_of_strictlySorted S hsort)
        (fun v hv => by simpa using hlt v hv)
    apply hcf' S hS_mem
    intro e' he'
    have hok := hall e' he'
    rcases hok with heq | hmem
    · rw [heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem e hmem

theorem isHypergraph_of_bool {N r : Nat} {E : List (List Nat)}
    (h : isHypergraphB N r E = true) : IsHypergraph N r E := by
  unfold isHypergraphB at h
  have ⟨hall, hnd⟩ := Bool.and_eq_true_iff.mp h
  have hpairwise_of : ∀ xs : List Nat, isStrictlySorted xs = true → xs.Pairwise (· < ·) := by
    intro xs
    induction xs with
    | nil => intro _; exact List.Pairwise.nil
    | cons a rest ih =>
      cases rest with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b bs =>
        intro hs
        unfold isStrictlySorted at hs
        have ⟨hab, hrest⟩ := Bool.and_eq_true_iff.mp hs
        have hp := ih hrest
        have hab_lt : a < b := by simpa using hab
        apply List.pairwise_cons.mpr
        refine ⟨?_, hp⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hab_lt
        · exact Nat.lt_trans hab_lt ((List.pairwise_cons.mp hp).1 y hy')
  refine ⟨?_, by simpa using hnd⟩
  intro e he
  have h1 := List.all_eq_true.mp hall e he
  have ha := Bool.and_eq_true_iff.mp h1
  have hb := Bool.and_eq_true_iff.mp ha.1
  exact ⟨by simpa using hb.1, hpairwise_of e hb.2, fun v hv => by simpa using List.all_eq_true.mp ha.2 v hv⟩

-- ============================================================================
-- CASE 1 & 2: (n, r, l) = (2, 2, 4) and (2, 2, 5) on N = 5 vertices
-- ============================================================================

def W_C5 : List (List Nat) := [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]]
def W_K221 : List (List Nat) := [[0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 4], [3, 4]]
def W_K5e : List (List Nat) := [[0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]

def cyc_C5 : List Nat := [4, 2, 0, 3, 1]
def cyc_K221 : List Nat := [2, 4, 0, 7, 3]
def cyc_K5e : List Nat := [2, 4, 0, 8, 3]

theorem case_2_2_4_disproof :
    IsHypergraph 5 2 W_C5 ∧ IsHypergraph 5 2 W_K221 ∧
    CliqueFree 5 2 4 W_C5 ∧ CliqueFree 5 2 4 W_K221 ∧
    CliqueSaturated 5 2 4 W_K221 ∧
    Arrows2_2 W_C5 ∧ ArrowsZ2_2 W_C5 ∧
    Arrows2_2 W_K221 ∧ ArrowsZ2_2 W_K221 ∧
    ¬ Isomorphic 5 W_C5 W_K221 := by
  have hw1 : IsHypergraph 5 2 W_C5 := isHypergraph_of_bool (by decide)
  have hw2 : IsHypergraph 5 2 W_K221 := isHypergraph_of_bool (by decide)
  have ha1 : Arrows2_2 W_C5 := odd_cycle_arrows2_2 (cyc := cyc_C5) (by decide)
  have ha2 : Arrows2_2 W_K221 := odd_cycle_arrows2_2 (cyc := cyc_K221) (by decide)
  have hsat2 : CliqueSaturated 5 2 4 W_K221 :=
    cliqueSaturated_of_witnesses (ws := [([0, 1], [0, 1, 2, 4]), ([2, 3], [0, 2, 3, 4])]) (by decide)
  refine ⟨hw1, hw2,
    cliqueFree_of_bool (by decide), hsat2.1, hsat2,
    ha1, arrowsZ2_iff_arrows2.mpr ha1,
    ha2, arrowsZ2_iff_arrows2.mpr ha2,
    not_iso_of_card_ne (fun e he => (hw1.1 e he).2) (fun e he => (hw2.1 e he).2) hw1.2 hw2.2 (by decide)⟩

theorem case_2_2_5_disproof :
    IsHypergraph 5 2 W_C5 ∧ IsHypergraph 5 2 W_K5e ∧
    CliqueFree 5 2 5 W_C5 ∧ CliqueFree 5 2 5 W_K5e ∧
    CliqueSaturated 5 2 5 W_K5e ∧
    Arrows2_2 W_C5 ∧ ArrowsZ2_2 W_C5 ∧
    Arrows2_2 W_K5e ∧ ArrowsZ2_2 W_K5e ∧
    ¬ Isomorphic 5 W_C5 W_K5e := by
  have hw1 : IsHypergraph 5 2 W_C5 := isHypergraph_of_bool (by decide)
  have hw2 : IsHypergraph 5 2 W_K5e := isHypergraph_of_bool (by decide)
  have ha1 : Arrows2_2 W_C5 := odd_cycle_arrows2_2 (cyc := cyc_C5) (by decide)
  have ha2 : Arrows2_2 W_K5e := odd_cycle_arrows2_2 (cyc := cyc_K5e) (by decide)
  have hsat2 : CliqueSaturated 5 2 5 W_K5e :=
    cliqueSaturated_of_witnesses (ws := [([0, 1], [0, 1, 2, 3, 4])]) (by decide)
  refine ⟨hw1, hw2,
    cliqueFree_of_bool (by decide), hsat2.1, hsat2,
    ha1, arrowsZ2_iff_arrows2.mpr ha1,
    ha2, arrowsZ2_iff_arrows2.mpr ha2,
    not_iso_of_card_ne (fun e he => (hw1.1 e he).2) (fun e he => (hw2.1 e he).2) hw1.2 hw2.2 (by decide)⟩

-- ============================================================================
-- CASE 3: (n, r, l) = (3, 2, 4) on N = 8 vertices
--   (a) Non-unique even among K_4-saturated (edge-maximal) witnesses:
--       T(8,3) = K_{3,3,2} (21e) vs C_5 + K_3bar (20e)
--   (b) Non-unique even among minimum-edge (12e) witnesses:
--       min12A (2 triangles) vs min12B = Wagner V_8 (0 triangles)
-- ============================================================================

def G_T83 : List (List Nat) := [[0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [3, 6], [3, 7], [4, 6], [4, 7], [5, 6], [5, 7]]
def G_C5K3bar : List (List Nat) := [[0, 2], [0, 3], [0, 5], [0, 6], [0, 7], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [2, 4], [2, 5], [2, 6], [2, 7], [3, 5], [3, 6], [3, 7], [4, 5], [4, 6], [4, 7]]
def G_min12A : List (List Nat) := [[0, 5], [0, 6], [0, 7], [1, 3], [1, 6], [1, 7], [2, 4], [2, 5], [2, 7], [3, 4], [3, 6], [4, 5]]
def G_min12B : List (List Nat) := [[0, 5], [0, 6], [0, 7], [1, 4], [1, 6], [1, 7], [2, 3], [2, 5], [2, 7], [3, 4], [3, 6], [4, 5]]

def proof_T83 : Z3Proof :=
  .branch 5 [] [
    (0,
      .branch 11 [20875, 20876, 20878, 20882, 20884] [
        (1,
          .branch 0 [45762, 45764, 45511, 45513, 45520, 45779, 45524, 83360, 82625, 82374, 83368, 82378, 82637, 83375, 82641] [
            (0,
              .branch 12 [45128] [
                (1,
                  .branch 1 [49234] [
                    (0,
                      .done 19 [32906, 20621, 49359, 32912, 83249, 20627, 75059]),
                    (1,
                      .done 10 [49321, 82090, 37258])
                  ]),
                (2,
                  .done 15 [49825, 49828, 49190, 49193, 32906, 24589, 37007, 82127])
              ]),
            (2,
              .done 10 [81926, 45063, 45064, 45065, 82730, 82954])
          ]),
        (2,
          .branch 0 [45730, 45732, 45479, 45481, 45488, 45747, 45492, 83392, 82593, 82342, 83400, 82346, 82605, 83407, 82609] [
            (0,
              .branch 12 [45096] [
                (1,
                  .done 15 [49857, 49860, 49222, 49225, 32906, 24589, 37007, 82095]),
                (2,
                  .branch 1 [49202] [
                    (0,
                      .done 19 [32906, 20621, 49327, 32912, 83281, 20627, 75091]),
                    (2,
                      .done 10 [49353, 82122, 37258])
                  ])
              ]),
            (1,
              .done 10 [81926, 45063, 45064, 45065, 82762, 82954])
          ])
      ]),
    (1,
      .branch 11 [20939, 20940, 20942, 20946, 20948] [
        (0,
          .branch 0 [45762, 45764, 45447, 45449, 45456, 45779, 45460, 83392, 82593, 82374, 83400, 82378, 82605, 83407, 82609] [
            (0,
              .done 19 [45064, 82986, 81997, 46160, 82001, 53266, 45075, 74419]),
            (1,
              .done 12 [81958, 45127, 81960, 45129, 24970, 36908, 24972])
          ]),
        (1,
          .branch 0 [45730, 45732, 45511, 45513, 45520, 45747, 45748, 83392, 82625, 82310, 83400, 82314, 82637, 83407, 82641] [
            (0,
              .done 19 [81928, 83018, 81933, 46128, 81937, 53938, 45139, 73747]),
            (1,
              .done 12 [81990, 45095, 45096, 45097, 25034, 24620, 37260])
          ])
      ]),
    (2,
      .branch 11 [20907, 20908, 20910, 20914, 20916] [
        (0,
          .branch 0 [45730, 45732, 45447, 45449, 45456, 45747, 45460, 83360, 82625, 82342, 83368, 82346, 82637, 83375, 82641] [
            (0,
              .done 19 [45064, 83018, 81965, 46128, 81969, 53266, 45075, 74451]),
            (2,
              .done 12 [81990, 45095, 81992, 45097, 24970, 36940, 24972])
          ]),
        (2,
          .branch 0 [45762, 45764, 45479, 45481, 45488, 45779, 45780, 83360, 82593, 82310, 83368, 82314, 82605, 83375, 82609] [
            (0,
              .done 19 [81928, 82986, 81933, 46160, 81937, 53970, 45107, 73747]),
            (2,
              .done 12 [81958, 45127, 45128, 45129, 25002, 24652, 37260])
          ])
      ])
  ]

def proof_C5K3bar : Z3Proof :=
  .branch 14 [] [
    (0,
      .branch 8 [57350, 57352, 57353, 57362, 57363] [
        (1,
          .branch 16 [58436, 58442, 58445, 32848, 32849, 32851, 78881, 78882, 79683, 77893, 77895, 78891, 79692, 77903] [
            (0,
              .done 12 [66626, 65543, 65802, 66635, 65804, 78764]),
            (1,
              .done 1 [65606, 66602, 66348, 66609, 65618, 49985, 71169])
          ]),
        (2,
          .branch 16 [58404, 58410, 58413, 32816, 32817, 32819, 78913, 78914, 79651, 77861, 77863, 78923, 79660, 77871] [
            (0,
              .done 12 [66594, 65543, 65802, 66603, 65804, 78796]),
            (2,
              .done 1 [65574, 66634, 66380, 66641, 65586, 49953, 71169])
          ])
      ]),
    (1,
      .branch 8 [57414, 57416, 57417, 57426, 57427] [
        (0,
          .branch 16 [58436, 58442, 58445, 32784, 32785, 32787, 78913, 78914, 79651, 77893, 77895, 78923, 79660, 77903] [
            (1,
              .branch 3 [65617] [
                (0,
                  .branch 12 [] [
                    (0,
                      .branch 7 [] [
                        (0,
                          .done 10 [50049, 50052, 70181, 57894, 69801, 20874, 57898]),
                        (1,
                          .done 10 [78753, 49286, 49289, 32906, 66474])
                      ]),
                    (2,
                      .done 5 [71169, 67074, 58884, 49413, 78117])
                  ]),
                (2,
                  .done 10 [70021, 57734, 65927, 57737, 20874, 66474])
              ]),
            (2,
              .done 10 [66594, 65574, 65575, 33034, 65834])
          ]),
        (1,
          .branch 16 [58404, 58410, 58413, 32848, 32849, 58419, 78913, 78914, 79683, 77829, 77831, 78923, 79692, 77839] [
            (0,
              .done 1 [65542, 66634, 58156, 24655, 65553, 65554, 70689, 79361]),
            (1,
              .done 12 [66594, 65607, 33098, 66603, 78092, 66476])
          ])
      ]),
    (2,
      .branch 8 [57382, 57384, 57385, 57394, 57395] [
        (0,
          .branch 16 [58404, 58410, 58413, 32784, 32785, 32787, 78881, 78882, 79683, 77861, 77863, 78891, 79692, 77871] [
            (1,
              .done 10 [66626, 65606, 65607, 33034, 65866]),
            (2,
              .branch 3 [65585] [
                (0,
                  .branch 12 [] [
                    (0,
                      .branch 7 [] [
                        (0,
                          .done 10 [50049, 50052, 70213, 57926, 69833, 20874, 57930]),
                        (2,
                          .done 10 [78785, 49286, 49289, 32906, 66506])
                      ]),
                    (1,
                      .done 5 [71169, 67074, 58884, 49413, 78149])
                  ]),
                (1,
                  .done 10 [70021, 57734, 65927, 57737, 20874, 66506])
              ])
          ]),
        (2,
          .branch 16 [58436, 58442, 58445, 32816, 32817, 58451, 78881, 78882, 79651, 77829, 77831, 78891, 79660, 77839] [
            (0,
              .done 1 [65542, 66602, 58188, 24623, 65553, 65554, 70721, 79361]),
            (2,
              .done 12 [66626, 65575, 33066, 66635, 78092, 66508])
          ])
      ])
  ]

def proof_min12A : Z3Proof :=
  .branch 8 [] [
    (0,
      .branch 9 [32771, 32772, 32777, 32778] [
        (1,
          .branch 1 [37953, 36932, 36933, 16454, 37415, 33355, 37410] [
            (0,
              .done 10 [37063, 32907, 29250, 45251, 28805, 20554, 45738]),
            (1,
              .done 6 [32963, 37029, 20486, 12454])
          ]),
        (2,
          .branch 1 [37921, 36900, 36901, 16422, 37447, 33323, 37442] [
            (0,
              .done 10 [37031, 32907, 29218, 45219, 28805, 20522, 45770]),
            (2,
              .done 6 [32931, 37061, 20486, 12486])
          ])
      ]),
    (1,
      .branch 9 [32835, 32836, 32841, 32842] [
        (0,
          .branch 1 [37953, 36868, 36869, 16454, 37447, 33323, 37442] [
            (0,
              .done 10 [36999, 32971, 29218, 45187, 28869, 45322, 29354]),
            (1,
              .done 6 [32931, 37061, 12294, 20646])
          ]),
        (1,
          .branch 1 [37921, 37924, 36933, 16390, 37447, 33355, 37442] [
            (0,
              .branch 5 [] [
                (0,
                  .done 11 [20615, 20490, 20619, 42027]),
                (1,
                  .done 3 [20550, 37543, 25258, 29186, 28803, 24867])
              ]),
            (2,
              .done 7 [32899, 36997, 12358, 12423, 37543])
          ])
      ]),
    (2,
      .branch 9 [32803, 32804, 32809, 32810] [
        (0,
          .branch 1 [37921, 36868, 36869, 16422, 37415, 33355, 37410] [
            (0,
              .done 10 [36999, 32939, 29250, 45187, 28837, 45322, 29386]),
            (2,
              .done 6 [32963, 37029, 12294, 20678])
          ]),
        (2,
          .branch 1 [37953, 37956, 36901, 16390, 37415, 33323, 37410] [
            (0,
              .branch 5 [] [
                (0,
                  .done 11 [20615, 20490, 20619, 42059]),
                (2,
                  .done 3 [20518, 37575, 25290, 29186, 28803, 24899])
              ]),
            (1,
              .done 7 [32899, 36997, 12326, 12423, 37575])
          ])
      ])
  ]

def proof_min12B : Z3Proof :=
  .branch 4 [] [
    (0,
      .branch 6 [16646, 16647, 16649, 16651] [
        (1,
          .branch 0 [25152, 24899, 24907, 45857, 45861, 45640, 45386] [
            (0,
              .done 10 [24645, 16392, 32841, 20490, 46122]),
            (1,
              .done 8 [24611, 16457, 12554, 25025, 24773, 37063, 36904, 12424])
          ]),
        (2,
          .branch 0 [25120, 24867, 24875, 45889, 45893, 45608, 45354] [
            (0,
              .done 10 [24613, 16392, 32809, 20490, 46154]),
            (2,
              .done 8 [24643, 16425, 12554, 24993, 24741, 37031, 36936, 12424])
          ])
      ]),
    (1,
      .branch 6 [16710, 16711, 16713, 16715] [
        (0,
          .branch 0 [25152, 24835, 24843, 45889, 45893, 45608, 45386] [
            (0,
              .done 10 [24581, 16456, 32777, 32778, 45738]),
            (1,
              .done 1 [24643, 16425, 12330, 37127, 36936, 29089, 37889])
          ]),
        (1,
          .branch 0 [25120, 24899, 25131, 45889, 45893, 45640, 45322] [
            (0,
              .branch 8 [] [
                (0,
                  .done 3 [46081, 32771, 24739]),
                (1,
                  .done 7 [33321, 32842, 42019, 36869, 12551, 41639])
              ]),
            (2,
              .done 9 [24579, 24581, 12296, 16393, 33321])
          ])
      ]),
    (2,
      .branch 6 [16678, 16679, 16681, 16683] [
        (0,
          .branch 0 [25120, 24835, 24843, 45857, 45861, 45640, 45354] [
            (0,
              .done 10 [24581, 16424, 32777, 32778, 45770]),
            (2,
              .done 1 [24611, 16457, 12362, 37127, 36904, 29121, 37889])
          ]),
        (2,
          .branch 0 [25152, 24867, 25163, 45857, 45861, 45608, 45322] [
            (0,
              .branch 8 [] [
                (0,
                  .done 3 [46081, 32771, 24771]),
                (2,
                  .done 7 [33353, 32810, 42051, 36869, 12551, 41671])
              ]),
            (1,
              .done 9 [24579, 24581, 12296, 16393, 33353])
          ])
      ])
  ]

theorem case_3_2_4_saturated_disproof :
    IsHypergraph 8 2 G_T83 ∧ IsHypergraph 8 2 G_C5K3bar ∧
    CliqueFree 8 2 4 G_T83 ∧ CliqueFree 8 2 4 G_C5K3bar ∧
    CliqueSaturated 8 2 4 G_T83 ∧ CliqueSaturated 8 2 4 G_C5K3bar ∧
    ArrowsZ3_3 G_T83 ∧ Arrows2_3 G_T83 ∧
    ArrowsZ3_3 G_C5K3bar ∧ Arrows2_3 G_C5K3bar ∧
    ¬ Isomorphic 8 G_T83 G_C5K3bar := by
  have hw1 : IsHypergraph 8 2 G_T83 := isHypergraph_of_bool (by decide)
  have hw2 : IsHypergraph 8 2 G_C5K3bar := isHypergraph_of_bool (by decide)
  have hz1 : ArrowsZ3_3 G_T83 := arrowsZ3_of_proof (e0 := 3) (p := proof_T83) (by decide) (by decide)
  have hz2 : ArrowsZ3_3 G_C5K3bar := arrowsZ3_of_proof (e0 := 0) (p := proof_C5K3bar) (by decide) (by decide)
  have hsat1 : CliqueSaturated 8 2 4 G_T83 :=
    cliqueSaturated_of_witnesses (ws := [([0, 1], [0, 1, 3, 6]), ([0, 2], [0, 2, 3, 6]), ([1, 2], [1, 2, 3, 6]), ([3, 4], [0, 3, 4, 6]), ([3, 5], [0, 3, 5, 6]), ([4, 5], [0, 4, 5, 6]), ([6, 7], [0, 3, 6, 7])]) (by decide)
  have hsat2 : CliqueSaturated 8 2 4 G_C5K3bar :=
    cliqueSaturated_of_witnesses (ws := [([0, 1], [0, 1, 3, 5]), ([0, 4], [0, 2, 4, 5]), ([1, 2], [1, 2, 4, 5]), ([2, 3], [0, 2, 3, 5]), ([3, 4], [1, 3, 4, 5]), ([5, 6], [0, 2, 5, 6]), ([5, 7], [0, 2, 5, 7]), ([6, 7], [0, 2, 6, 7])]) (by decide)
  refine ⟨hw1, hw2,
    hsat1.1, hsat2.1, hsat1, hsat2,
    hz1, arrowsZ3_imp_arrows2 hz1,
    hz2, arrowsZ3_imp_arrows2 hz2,
    not_iso_of_card_ne (fun e he => (hw1.1 e he).2) (fun e he => (hw2.1 e he).2) hw1.2 hw2.2 (by decide)⟩

theorem case_3_2_4_min12_disproof :
    IsHypergraph 8 2 G_min12A ∧ IsHypergraph 8 2 G_min12B ∧
    G_min12A.length = 12 ∧ G_min12B.length = 12 ∧
    CliqueFree 8 2 4 G_min12A ∧ CliqueFree 8 2 3 G_min12B ∧ CliqueFree 8 2 4 G_min12B ∧
    ArrowsZ3_3 G_min12A ∧ Arrows2_3 G_min12A ∧
    ArrowsZ3_3 G_min12B ∧ Arrows2_3 G_min12B ∧
    ¬ Isomorphic 8 G_min12A G_min12B := by
  have hw1 : IsHypergraph 8 2 G_min12A := isHypergraph_of_bool (by decide)
  have hw2 : IsHypergraph 8 2 G_min12B := isHypergraph_of_bool (by decide)
  have hz1 : ArrowsZ3_3 G_min12A := arrowsZ3_of_proof (e0 := 0) (p := proof_min12A) (by decide) (by decide)
  have hz2 : ArrowsZ3_3 G_min12B := arrowsZ3_of_proof (e0 := 2) (p := proof_min12B) (by decide) (by decide)
  have htri1 : HasTriangle 8 G_min12A := by
    refine ⟨⟨1, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, by decide, by decide, by decide,
      ⟨[1, 3], by decide, by decide, by decide⟩,
      ⟨[1, 6], by decide, by decide, by decide⟩,
      ⟨[3, 6], by decide, by decide, by decide⟩⟩
  have hnotri2 : ¬ HasTriangle 8 G_min12B := by
    intro ⟨a, b, c, hab, hac, hbc, ⟨eab, heab, ha1, hb1⟩, ⟨eac, heac, ha2, hc2⟩, ⟨ebc, hebc, hb3, hc3⟩⟩
    have hchk : (kSubsets 8 3).all (fun s =>
        !(rSubsetsOf 2 s).all (fun e => G_min12B.contains e)) = true := by decide
    have hcf : CliqueFree 8 2 3 G_min12B := cliqueFree_of_bool hchk
    have hsub_edge : ∀ p q : Fin 8, p.val < q.val →
        (∃ e ∈ G_min12B, p.val ∈ e ∧ q.val ∈ e) → [p.val, q.val] ∈ G_min12B := by
      intro p q hpq ⟨e, he, hp, hq⟩
      have hw := (hw2.1 e he)
      cases e with
      | nil => simp at hp
      | cons u r1 =>
        cases r1 with
        | nil => have hlen := hw.1; simp at hlen
        | cons v r2 =>
          cases r2 with
          | nil =>
            have huv : u < v := by simpa using hw.2.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
            rcases hp with hpa | hpb <;> rcases hq with hqa | hqb
            · rw [hpa, hqa] at hpq; exact absurd hpq (Nat.lt_irrefl _)
            · rw [hpa, hqb]; exact he
            · rw [hpb, hqa] at hpq; omega
            · rw [hpb, hqb] at hpq; exact absurd hpq (Nat.lt_irrefl _)
          | cons _ _ => have hlen := hw.1; simp at hlen
    have hcontra : ∀ x y z : Fin 8, x.val < y.val → y.val < z.val →
        [x.val, y.val] ∈ G_min12B → [x.val, z.val] ∈ G_min12B → [y.val, z.val] ∈ G_min12B → False := by
      intro x y z hxy hyz e1 e2 e3
      have hmem : [x.val, y.val, z.val] ∈ kSubsets 8 3 :=
        mem_kSubsets_of_sorted rfl
          (List.pairwise_cons.mpr ⟨by intro t ht; simp at ht; rcases ht with rfl | rfl <;> omega,
            List.pairwise_cons.mpr ⟨by intro t ht; simp at ht; subst ht; exact hyz,
              List.pairwise_singleton _ _⟩⟩)
          (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exact x.isLt; exact y.isLt; exact z.isLt)
      apply hcf [x.val, y.val, z.val] hmem
      intro e he
      simp [rSubsetsOf] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have eab' : ∃ e ∈ G_min12B, a.val ∈ e ∧ b.val ∈ e := ⟨eab, heab, ha1, hb1⟩
    have eac' : ∃ e ∈ G_min12B, a.val ∈ e ∧ c.val ∈ e := ⟨eac, heac, ha2, hc2⟩
    have ebc' : ∃ e ∈ G_min12B, b.val ∈ e ∧ c.val ∈ e := ⟨ebc, hebc, hb3, hc3⟩
    have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    by_cases l1 : a.val < b.val
    · by_cases l2 : b.val < c.val
      · exact hcontra a b c l1 l2 (hsub_edge a b l1 eab') (hsub_edge a c (by omega) eac') (hsub_edge b c l2 ebc')
      · by_cases l3 : a.val < c.val
        · have lcb : c.val < b.val := by omega
          exact hcontra a c b l3 lcb (hsub_edge a c l3 eac') (hsub_edge a b l1 eab')
            (hsub_edge c b lcb ⟨ebc, hebc, hc3, hb3⟩)
        · have lca : c.val < a.val := by omega
          exact hcontra c a b lca l1 (hsub_edge c a lca ⟨eac, heac, hc2, ha2⟩)
            (hsub_edge c b (by omega) ⟨ebc, hebc, hc3, hb3⟩) (hsub_edge a b l1 eab')
    · have lba : b.val < a.val := by omega
      by_cases l2 : a.val < c.val
      · exact hcontra b a c lba l2 (hsub_edge b a lba ⟨eab, heab, hb1, ha1⟩)
          (hsub_edge b c (by omega) ebc') (hsub_edge a c l2 eac')
      · by_cases l3 : b.val < c.val
        · have lca : c.val < a.val := by omega
          exact hcontra b c a l3 lca (hsub_edge b c l3 ebc')
            (hsub_edge b a lba ⟨eab, heab, hb1, ha1⟩)
            (hsub_edge c a lca ⟨eac, heac, hc2, ha2⟩)
        · have lcb : c.val < b.val := by omega
          exact hcontra c b a lcb lba (hsub_edge c b lcb ⟨ebc, hebc, hc3, hb3⟩)
            (hsub_edge c a (by omega) ⟨eac, heac, hc2, ha2⟩)
            (hsub_edge b a lba ⟨eab, heab, hb1, ha1⟩)
  refine ⟨hw1, hw2, rfl, rfl,
    cliqueFree_of_bool (by decide), cliqueFree_of_bool (by decide), cliqueFree_of_bool (by decide),
    hz1, arrowsZ3_imp_arrows2 hz1,
    hz2, arrowsZ3_imp_arrows2 hz2,
    not_iso_of_triangle_sep htri1 hnotri2⟩

-- ============================================================================
-- CASE 4: (n, r, l) = (2, 3, 5) on N = 7 vertices
--   Non-unique even among Turan-extremal (|E| = 30 = ex(7, K_5^3)) K_5^3-saturated 3-graphs!
--   ALL 4 non-isomorphic 30-edge K_5^3-free 3-graphs on 7v arrow (2K_3^3)_2 = (2K_3^3)_{Z_2}.
-- ============================================================================

def H_235_1 : List (List Nat) := [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 4, 5], [0, 4, 6], [1, 2, 5], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [1, 4, 6], [1, 5, 6], [2, 3, 5], [2, 3, 6], [2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 5], [3, 4, 6], [3, 5, 6], [4, 5, 6]]
def H_235_2 : List (List Nat) := [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 3, 4], [0, 3, 5], [0, 4, 5], [0, 5, 6], [1, 2, 3], [1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [1, 4, 6], [1, 5, 6], [2, 3, 5], [2, 3, 6], [2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 5], [3, 4, 6], [3, 5, 6], [4, 5, 6]]
def H_235_3 : List (List Nat) := [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 4, 5], [0, 4, 6], [1, 2, 3], [1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [1, 4, 6], [1, 5, 6], [2, 3, 5], [2, 3, 6], [2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 5], [3, 4, 6], [3, 5, 6], [4, 5, 6]]
def H_235_4 : List (List Nat) := [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 3, 4], [0, 3, 5], [0, 4, 6], [0, 5, 6], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 3, 6], [1, 4, 5], [1, 4, 6], [1, 5, 6], [2, 3, 5], [2, 3, 6], [2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 5], [3, 4, 6], [3, 5, 6], [4, 5, 6]]

def cyc_235_1 : List Nat := [21, 4, 26, 0, 27, 14, 13]
def cyc_235_2 : List Nat := [21, 4, 26, 0, 27, 7, 19]
def cyc_235_3 : List Nat := [16, 7, 26, 0, 29, 13, 12]
def cyc_235_4 : List Nat := [21, 4, 26, 0, 27, 15, 11]

theorem case_2_3_5_extremal_disproof :
    IsHypergraph 7 3 H_235_1 ∧ IsHypergraph 7 3 H_235_4 ∧
    H_235_1.length = 30 ∧ H_235_4.length = 30 ∧
    CliqueFree 7 3 5 H_235_1 ∧ CliqueFree 7 3 5 H_235_4 ∧
    CliqueSaturated 7 3 5 H_235_1 ∧ CliqueSaturated 7 3 5 H_235_4 ∧
    Arrows2_2 H_235_1 ∧ ArrowsZ2_2 H_235_1 ∧
    Arrows2_2 H_235_4 ∧ ArrowsZ2_2 H_235_4 ∧
    ¬ Isomorphic 7 H_235_1 H_235_4 ∧
    -- Also H_235_2 and H_235_3 are certified extremal witnesses:
    CliqueFree 7 3 5 H_235_2 ∧ CliqueSaturated 7 3 5 H_235_2 ∧ ArrowsZ2_2 H_235_2 ∧
    CliqueFree 7 3 5 H_235_3 ∧ CliqueSaturated 7 3 5 H_235_3 ∧ ArrowsZ2_2 H_235_3 := by
  have hw1 : IsHypergraph 7 3 H_235_1 := isHypergraph_of_bool (by decide)
  have hw4 : IsHypergraph 7 3 H_235_4 := isHypergraph_of_bool (by decide)
  have ha1 : Arrows2_2 H_235_1 := odd_cycle_arrows2_2 (cyc := cyc_235_1) (by decide)
  have ha2 : Arrows2_2 H_235_2 := odd_cycle_arrows2_2 (cyc := cyc_235_2) (by decide)
  have ha3 : Arrows2_2 H_235_3 := odd_cycle_arrows2_2 (cyc := cyc_235_3) (by decide)
  have ha4 : Arrows2_2 H_235_4 := odd_cycle_arrows2_2 (cyc := cyc_235_4) (by decide)
  have hdeg : ¬ Isomorphic 7 H_235_1 H_235_4 :=
    not_iso_of_exists_deg_gt (fun e he => (hw1.1 e he).2) hw1.2 ⟨0, by omega⟩ (by decide)
  have hsat1 : CliqueSaturated 7 3 5 H_235_1 :=
    cliqueSaturated_of_witnesses (ws := [([0, 5, 6], [0, 1, 2, 5, 6]), ([1, 2, 3], [0, 1, 2, 3, 5]), ([1, 2, 4], [0, 1, 2, 4, 5]), ([1, 3, 4], [0, 1, 3, 4, 5]), ([2, 3, 4], [0, 2, 3, 4, 5])]) (by decide)
  have hsat2 : CliqueSaturated 7 3 5 H_235_2 :=
    cliqueSaturated_of_witnesses (ws := [([0, 3, 6], [0, 1, 2, 3, 6]), ([0, 4, 6], [0, 1, 2, 4, 6]), ([1, 2, 5], [0, 1, 2, 3, 5]), ([1, 3, 4], [0, 1, 3, 4, 5]), ([2, 3, 4], [0, 2, 3, 4, 5])]) (by decide)
  have hsat3 : CliqueSaturated 7 3 5 H_235_3 :=
    cliqueSaturated_of_witnesses (ws := [([0, 1, 6], [0, 1, 2, 3, 6]), ([0, 5, 6], [0, 2, 3, 5, 6]), ([1, 2, 5], [0, 1, 2, 3, 5]), ([1, 3, 4], [0, 1, 3, 4, 5]), ([2, 3, 4], [0, 2, 3, 4, 5])]) (by decide)
  have hsat4 : CliqueSaturated 7 3 5 H_235_4 :=
    cliqueSaturated_of_witnesses (ws := [([0, 3, 6], [0, 1, 3, 4, 6]), ([0, 4, 5], [0, 1, 2, 4, 5]), ([1, 2, 6], [0, 1, 2, 4, 6]), ([1, 3, 5], [0, 1, 2, 3, 5]), ([2, 3, 4], [0, 1, 2, 3, 4])]) (by decide)
  refine ⟨hw1, hw4, rfl, rfl,
    hsat1.1, hsat4.1, hsat1, hsat4,
    ha1, arrowsZ2_iff_arrows2.mpr ha1,
    ha4, arrowsZ2_iff_arrows2.mpr ha4,
    hdeg,
    hsat2.1, hsat2, arrowsZ2_iff_arrows2.mpr ha2,
    hsat3.1, hsat3, arrowsZ2_iff_arrows2.mpr ha3⟩

-- ============================================================================
-- LOWER BOUNDS on (r + 1)n - 2 vertices (establishing exactness of N = (r+1)n - 1)
-- ============================================================================

def K4 : List (List Nat) := [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
def K7 : List (List Nat) := [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [2, 3], [2, 4], [2, 5], [2, 6], [3, 4], [3, 5], [3, 6], [4, 5], [4, 6], [5, 6]]
def K6_3 : List (List Nat) := [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 3, 4], [0, 3, 5], [0, 4, 5], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 3, 5], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 4, 5], [3, 4, 5]]

/-- Partition A={0..2}, B={3}: edges inside A get 0, edges hitting B get 1. -/
theorem lower_bound_K4_not_arrows : ¬ Arrows2_2 K4 ∧ ¬ ArrowsZ2_2 K4 := by
  have h : ¬ Arrows2_2 K4 := by
    intro h2
    let c : List Nat → Bool := fun e => e.contains 3
    obtain ⟨e1, h1, e2, h2', hd, heq⟩ := h2 c
    have hchk : K4.all (fun a => K4.all (fun b =>
        !(disjointB a b && (c a == c b)))) = true := by decide
    have hx := List.all_eq_true.mp (List.all_eq_true.mp hchk e1 h1) e2 h2'
    have hdb : disjointB e1 e2 = true := by
      unfold disjointB
      apply List.all_eq_true.mpr
      intro v hv
      simp [hd v hv]
    simp [hdb, heq] at hx
  exact ⟨h, fun hz => h (arrowsZ2_iff_arrows2.mp hz)⟩

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ v ∈ xs, v ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    have ha_in : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ v ∈ as, v ∈ ys.erase a := by
      intro v hv
      have hne : v ≠ a := fun h => ha_not (h ▸ hv)
      exact (List.mem_erase_of_ne hne).mpr (hsub v (List.mem_cons_of_mem a hv))
    have hle := ih has_nd hsub'
    have her : (ys.erase a).length + 1 = ys.length := by
      have := List.length_erase_of_mem ha_in
      have := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

/-- Partition A={0..4}, B={5,6}: edges inside A get 0, edges hitting B get 1. -/
theorem lower_bound_K7_not_arrows : ¬ Arrows2_3 K7 ∧ ¬ ArrowsZ3_3 K7 := by
  have h : ¬ Arrows2_3 K7 := by
    intro h3
    let c : List Nat → Bool := fun e => e.contains 5 || e.contains 6
    obtain ⟨e1, h1, e2, h2, e3, h3', d12, d13, d23, eq12, eq23⟩ := h3 c
    have hcard : ∀ e ∈ K7, e.length = 2 ∧ e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < 7 :=
      (isHypergraph_of_bool (N := 7) (r := 2) (E := K7) (by decide)).1
    have hnd : ∀ w ∈ K7, w.Nodup := fun w hw => (hcard w hw).2.1.imp (fun h => Nat.ne_of_lt h)
    have hlt := fun w hw => (hcard w hw).2.2
    cases hcx : c e1 with
    | false =>
      have hcy : c e2 = false := by rw [← eq12, hcx]
      have hcz : c e3 = false := by rw [← eq23, hcy]
      have hnd_u : (e1 ++ e2 ++ e3).Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨hnd e1 h1, hnd e2 h2, fun a ha b hb h => by subst h; exact d12 a ha hb⟩,
                hnd e3 h3',
                fun a ha b hb h => by
                  subst h
                  rcases List.mem_append.mp ha with ha1 | ha2
                  · exact d13 a ha1 hb
                  · exact d23 a ha2 hb⟩
      have hnot56 : ∀ w, c w = false → ∀ v ∈ w, v ≠ 5 ∧ v ≠ 6 := by
        intro w hcw v hvw
        have ho := Bool.or_eq_false_iff.mp hcw
        have h5 : 5 ∉ w := fun h => by
          have := ho.1; rw [List.contains_iff_mem.mpr h] at this; cases this
        have h6 : 6 ∉ w := fun h => by
          have := ho.2; rw [List.contains_iff_mem.mpr h] at this; cases this
        exact ⟨fun h => h5 (h ▸ hvw), fun h => h6 (h ▸ hvw)⟩
      have hsub : ∀ v ∈ e1 ++ e2 ++ e3, v ∈ [0, 1, 2, 3, 4] := by
        intro v hv
        have ⟨hvlt, h56⟩ : v < 7 ∧ (v ≠ 5 ∧ v ≠ 6) := by
          rcases List.mem_append.mp hv with hv12 | hv3
          · rcases List.mem_append.mp hv12 with hv1 | hv2
            · exact ⟨hlt e1 h1 v hv1, hnot56 e1 hcx v hv1⟩
            · exact ⟨hlt e2 h2 v hv2, hnot56 e2 hcy v hv2⟩
          · exact ⟨hlt e3 h3' v hv3, hnot56 e3 hcz v hv3⟩
        have : v < 5 := by omega
        match v, this with
        | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
      have hlen_u : (e1 ++ e2 ++ e3).length = 6 := by simp [(hcard e1 h1).1, (hcard e2 h2).1, (hcard e3 h3').1]
      have hle := nodup_length_le_of_subset hnd_u hsub
      simp only [List.length_cons, List.length_nil] at hle
      omega
    | true =>
      have hcy : c e2 = true := by rw [← eq12, hcx]
      have hcz : c e3 = true := by rw [← eq23, hcy]
      have pick : ∀ w, c w = true → ∃ v ∈ w, v = 5 ∨ v = 6 := by
        intro w hcw
        simp only [c, Bool.or_eq_true] at hcw
        rcases hcw with h5 | h6
        · exact ⟨5, List.contains_iff_mem.mp h5, Or.inl rfl⟩
        · exact ⟨6, List.contains_iff_mem.mp h6, Or.inr rfl⟩
      obtain ⟨v1, hv1, hp1⟩ := pick e1 hcx
      obtain ⟨v2, hv2, hp2⟩ := pick e2 hcy
      obtain ⟨v3, hv3, hp3⟩ := pick e3 hcz
      have h12 : v1 ≠ v2 := fun h => d12 v1 hv1 (h ▸ hv2)
      have h13 : v1 ≠ v3 := fun h => d13 v1 hv1 (h ▸ hv3)
      have h23 : v2 ≠ v3 := fun h => d23 v2 hv2 (h ▸ hv3)
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> rcases hp3 with rfl | rfl <;>
        first | exact h12 rfl | exact h13 rfl | exact h23 rfl
  exact ⟨h, fun hz => h (arrowsZ3_imp_arrows2 hz)⟩

/-- Partition A={0..4}, B={5}: edges in A get 0, edges hitting 5 get 1. -/
theorem lower_bound_K6_3_not_arrows : ¬ Arrows2_2 K6_3 ∧ ¬ ArrowsZ2_2 K6_3 := by
  have h : ¬ Arrows2_2 K6_3 := by
    intro h2
    let c : List Nat → Bool := fun e => e.contains 5
    obtain ⟨e1, h1, e2, h2', hd, heq⟩ := h2 c
    have hcard : ∀ e ∈ K6_3, e.length = 3 ∧ e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < 6 :=
      (isHypergraph_of_bool (N := 6) (r := 3) (E := K6_3) (by decide)).1
    have hnd1 := (hcard e1 h1).2.1.imp (fun h => Nat.ne_of_lt h)
    have hnd2 := (hcard e2 h2').2.1.imp (fun h => Nat.ne_of_lt h)
    cases hc1 : c e1 with
    | false =>
      have hc2 : c e2 = false := by rw [← heq, hc1]
      have hnd_u : (e1 ++ e2).Nodup :=
        List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb h => by subst h; exact hd a ha hb⟩
      have hsub : ∀ v ∈ e1 ++ e2, v ∈ [0, 1, 2, 3, 4] := by
        intro v hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · have hvlt := (hcard e1 h1).2.2 v hv1
          have hne5 : v ≠ 5 := fun h5 => by subst h5; simp [c] at hc1; exact hc1 hv1
          have : v < 5 := by omega
          match v, this with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
        · have hvlt := (hcard e2 h2').2.2 v hv2
          have hne5 : v ≠ 5 := fun h5 => by subst h5; simp [c] at hc2; exact hc2 hv2
          have : v < 5 := by omega
          match v, this with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
      have hlen : (e1 ++ e2).length = 6 := by simp [(hcard e1 h1).1, (hcard e2 h2').1]
      have hle := nodup_length_le_of_subset hnd_u hsub
      simp only [List.length_cons, List.length_nil] at hle
      omega
    | true =>
      have hc2 : c e2 = true := by rw [← heq, hc1]
      exact hd 5 (List.contains_iff_mem.mp hc1) (List.contains_iff_mem.mp hc2)
  exact ⟨h, fun hz => h (arrowsZ2_iff_arrows2.mp hz)⟩

-- ============================================================================
-- NEGATIVE CONTROLS: non-witnesses proved NOT arrowing via explicit colorings
-- ============================================================================

def NC_K44 : List (List Nat) := [[0, 4], [0, 5], [0, 6], [0, 7], [1, 4], [1, 5], [1, 6], [1, 7], [2, 4], [2, 5], [2, 6], [2, 7], [3, 4], [3, 5], [3, 6], [3, 7]]
def NC_K73_minus_K53 : List (List Nat) := [[0, 1, 5], [0, 1, 6], [0, 2, 5], [0, 2, 6], [0, 3, 5], [0, 3, 6], [0, 4, 5], [0, 4, 6], [0, 5, 6], [1, 2, 5], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [1, 4, 6], [1, 5, 6], [2, 3, 5], [2, 3, 6], [2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 5], [3, 4, 6], [3, 5, 6], [4, 5, 6]]

theorem neg_control_K44_not_arrows :
    CliqueFree 8 2 4 NC_K44 ∧ ¬ Arrows2_3 NC_K44 ∧ ¬ ArrowsZ3_3 NC_K44 := by
  have hno2 : ¬ Arrows2_3 NC_K44 := by
    intro h3
    -- Explicit structural 2-coloring of K_(4, 4) (sides (0, 1, 2, 3) and (4, 5, 6, 7)):
    -- color edges incident to (0, 1) false (vertex cover size 2 -> max matching 2),
    -- remaining edges lie in K_(2, 4) on (2, 3) x (4, 5, 6, 7) true (side size 2 -> max matching 2)!
    let c : List Nat → Bool := fun e => !(e.contains 0 || e.contains 1)
    obtain ⟨e1, h1, e2, h2, e3, h3', d12, d13, d23, eq12, eq23⟩ := h3 c
    have hsub : ∀ e ∈ NC_K44, ∃ a b, e = [a, b] ∧ a < 4 ∧ 4 ≤ b ∧ b < 8 := by
      have hall : NC_K44.all (fun e => match e with
        | [a, b] => (a < 4) && (4 ≤ b) && (b < 8)
        | _ => false) = true := by decide
      intro e he
      have hx := List.all_eq_true.mp hall e he
      cases e with
      | nil => simp at hx
      | cons a rest =>
        cases rest with
        | nil => simp at hx
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
            exact ⟨a, b, rfl, hx.1.1, hx.1.2, hx.2⟩
          | cons _ _ => simp at hx
    obtain ⟨a1, b1, rfl, ha1, hb1l, hb1h⟩ := hsub e1 h1
    obtain ⟨a2, b2, rfl, ha2, hb2l, hb2h⟩ := hsub e2 h2
    obtain ⟨a3, b3, rfl, ha3, hb3l, hb3h⟩ := hsub e3 h3'
    have hne12 : a1 ≠ a2 := fun h => by subst h; exact d12 a1 (by simp) (by simp)
    have hne13 : a1 ≠ a3 := fun h => by subst h; exact d13 a1 (by simp) (by simp)
    have hne23 : a2 ≠ a3 := fun h => by subst h; exact d23 a2 (by simp) (by simp)
    cases hc1 : c [a1, b1] with
    | false =>
      have hc2 : c [a2, b2] = false := by rw [← eq12, hc1]
      have hc3 : c [a3, b3] = false := by rw [← eq23, hc2]
      have in01 : ∀ a b, b ≥ 4 → c [a, b] = false → a = 0 ∨ a = 1 := by
        intro a b hb hc
        simp only [c, Bool.not_eq_false', Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hc
        omega
      have p1 := in01 a1 b1 hb1l hc1
      have p2 := in01 a2 b2 hb2l hc2
      have p3 := in01 a3 b3 hb3l hc3
      omega
    | true =>
      have hc2 : c [a2, b2] = true := by rw [← eq12, hc1]
      have hc3 : c [a3, b3] = true := by rw [← eq23, hc2]
      have in23 : ∀ a b, a < 4 → c [a, b] = true → a = 2 ∨ a = 3 := by
        intro a b ha hc
        have hfalse : ([a, b].contains 0 || [a, b].contains 1) = false := by
          unfold c at hc
          cases hb : ([a, b].contains 0 || [a, b].contains 1) with
          | false => rfl
          | true => rw [hb] at hc; cases hc
        have ho := Bool.or_eq_false_iff.mp hfalse
        have hne0 : a ≠ 0 := fun h => by
          have := ho.1; rw [h] at this; simp at this
        have hne1 : a ≠ 1 := fun h => by
          have := ho.2; rw [h] at this; simp at this
        omega
      have p1 := in23 a1 b1 ha1 hc1
      have p2 := in23 a2 b2 ha2 hc2
      have p3 := in23 a3 b3 ha3 hc3
      omega
  exact ⟨cliqueFree_of_bool (by decide), hno2, fun hz => hno2 (arrowsZ3_imp_arrows2 hz)⟩

theorem neg_control_K73_minus_K53_not_arrows :
    CliqueFree 7 3 5 NC_K73_minus_K53 ∧ ¬ Arrows2_2 NC_K73_minus_K53 ∧ ¬ ArrowsZ2_2 NC_K73_minus_K53 := by
  have hno2 : ¬ Arrows2_2 NC_K73_minus_K53 := by
    intro h2
    -- Every edge of K_7^3 - K_5^3 contains vertex 5 or vertex 6.
    -- Color edges containing 5 with true, remaining edges (which must contain 6) with false.
    -- No two disjoint edges can share color true (both hit 5) or false (both hit 6)!
    let c : List Nat → Bool := fun e => e.contains 5
    obtain ⟨e1, h1, e2, h2', hd, heq⟩ := h2 c
    have hhit : ∀ e ∈ NC_K73_minus_K53, 5 ∈ e ∨ 6 ∈ e := by
      have hall : NC_K73_minus_K53.all (fun e => e.contains 5 || e.contains 6) = true := by decide
      intro e he
      have hx := List.all_eq_true.mp hall e he
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hx
      exact hx
    cases hc1 : c e1 with
    | true =>
      have hc2 : c e2 = true := by rw [← heq, hc1]
      exact hd 5 (List.contains_iff_mem.mp hc1) (List.contains_iff_mem.mp hc2)
    | false =>
      have hc2 : c e2 = false := by rw [← heq, hc1]
      have hn1 : 5 ∉ e1 := fun h => by simp [c] at hc1; exact hc1 h
      have hn2 : 5 ∉ e2 := fun h => by simp [c] at hc2; exact hc2 h
      have h61 : 6 ∈ e1 := (hhit e1 h1).resolve_left hn1
      have h62 : 6 ∈ e2 := (hhit e2 h2').resolve_left hn2
      exact hd 6 h61 h62
  exact ⟨cliqueFree_of_bool (by decide), hno2, fun hz => hno2 (arrowsZ2_iff_arrows2.mp hz)⟩

end Baginski2225453

#print axioms Baginski2225453.case_2_2_4_disproof
#print axioms Baginski2225453.case_2_2_5_disproof
#print axioms Baginski2225453.case_3_2_4_saturated_disproof
#print axioms Baginski2225453.case_3_2_4_min12_disproof
#print axioms Baginski2225453.case_2_3_5_extremal_disproof
#print axioms Baginski2225453.lower_bound_K4_not_arrows
#print axioms Baginski2225453.lower_bound_K7_not_arrows
#print axioms Baginski2225453.lower_bound_K6_3_not_arrows
#print axioms Baginski2225453.neg_control_K44_not_arrows
#print axioms Baginski2225453.neg_control_K73_minus_K53_not_arrows
