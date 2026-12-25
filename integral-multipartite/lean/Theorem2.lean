/-
  Theorem 2 of integral-multipartite/README.md, proved in Lean 4.36.0 without any import, in this form:
  for every s >= 1 there is a complete multipartite graph with s different part sizes (greatest common divisor 1
  if s >= 2) whose distance matrix has n = (number of vertices) nonzero, pairwise orthogonal integer vectors as
  eigenvectors, with integer eigenvalues. Since n such vectors form a basis, these are all eigenvalues.
  `dist_eq_shortestPath` says that `dist` is the distance in the graph. `stepConfig` is the step s -> s + 1.
  That there are infinitely many graphs for each s is proved on the page, not here. Written by Gemini 4.
-/

namespace DistanceIntegral

-- ============================================================
-- Section 1: Pure Int polynomial helpers & inductive extension
-- ============================================================

def prodSub (x : Int) : List Int → Int
  | [] => 1
  | r :: rs => (x - r) * prodSub x rs

def prodP (x : Int) : List (Int × Int) → Int
  | [] => 1
  | (p, _) :: rest => (x - p) * prodP x rest

def sumTerm (x : Int) : List (Int × Int) → Int
  | [] => 0
  | (p, a) :: rest => a * p * prodP x rest + (x - p) * sumTerm x rest

def Phi (x : Int) (pa : List (Int × Int)) : Int :=
  prodP x pa - sumTerm x pa

def prodPExcept (x : Int) : List (Int × Int) → Nat → Int
  | [], _ => 1
  | (_, _) :: rest, 0 => prodP x rest
  | (p, _) :: rest, k + 1 => (x - p) * prodPExcept x rest k

theorem prodSub_append (x : Int) (l1 l2 : List Int) :
    prodSub x (l1 ++ l2) = prodSub x l1 * prodSub x l2 := by
  induction l1 with
  | nil => simp [prodSub]
  | cons a rest ih => simp [prodSub, ih, Int.mul_assoc]

theorem prodP_append (x : Int) (l1 l2 : List (Int × Int)) :
    prodP x (l1 ++ l2) = prodP x l1 * prodP x l2 := by
  induction l1 with
  | nil => simp [prodP]
  | cons pa rest ih =>
    cases pa with
    | mk p a => simp [prodP, ih, Int.mul_assoc]

theorem sumTerm_append_single (x q aq : Int) (pa : List (Int × Int)) :
    sumTerm x (pa ++ [(q, aq)]) = (x - q) * sumTerm x pa + aq * q * prodP x pa := by
  induction pa with
  | nil => simp [sumTerm, prodP]
  | cons h rest ih =>
    cases h with
    | mk p a =>
      simp only [List.cons_append, sumTerm, prodP, prodP_append, Int.mul_one, ih]
      have h1 : a * p * (prodP x rest * (x - q)) = (x - q) * (a * p * prodP x rest) := by
        ac_rfl
      have h2 : (x - p) * ((x - q) * sumTerm x rest + aq * q * prodP x rest) =
          (x - q) * ((x - p) * sumTerm x rest) + aq * q * ((x - p) * prodP x rest) := by
        rw [Int.mul_add]
        congr 1
        · rw [Int.mul_left_comm]
        · rw [Int.mul_left_comm]
      have h3 : (x - q) * (a * p * prodP x rest + (x - p) * sumTerm x rest) =
          (x - q) * (a * p * prodP x rest) + (x - q) * ((x - p) * sumTerm x rest) :=
        Int.mul_add _ _ _
      rw [h1, h2, h3]
      omega

theorem Phi_append_single (x q aq : Int) (pa : List (Int × Int)) :
    Phi x (pa ++ [(q, aq)]) = (x - q) * Phi x pa - aq * q * prodP x pa := by
  simp only [Phi, prodP_append, prodP, Int.mul_one, sumTerm_append_single]
  have h1 : prodP x pa * (x - q) = (x - q) * prodP x pa := Int.mul_comm _ _
  have h2 : (x - q) * (prodP x pa - sumTerm x pa) =
      (x - q) * prodP x pa - (x - q) * sumTerm x pa := Int.mul_sub _ _ _
  rw [h1, h2]
  omega

theorem prodP_mul_except (x : Int) (pa : List (Int × Int)) (k : Nat) (hk : k < pa.length) :
    (x - (pa[k]).1) * prodPExcept x pa k = prodP x pa := by
  induction pa generalizing k with
  | nil => simp at hk
  | cons h rest ih =>
    cases h with
    | mk p a =>
      cases k with
      | zero => simp [prodP, prodPExcept]
      | succ k' =>
        have hk' : k' < rest.length := by simpa using hk
        simp only [List.getElem_cons_succ, prodPExcept, prodP]
        rw [Int.mul_left_comm, ih k' hk']

theorem prodP_at_elem_zero (pa : List (Int × Int)) (k : Nat) (hk : k < pa.length) :
    prodP (pa[k]).1 pa = 0 := by
  induction pa generalizing k with
  | nil => simp at hk
  | cons h rest ih =>
    cases h with
    | mk p a =>
      cases k with
      | zero => simp [prodP]
      | succ k' =>
        have hk' : k' < rest.length := by simpa using hk
        simp only [List.getElem_cons_succ, prodP, ih k' hk', Int.mul_zero]

-- Multiplicative extension operator: multiplies a_k by 1 + q * prod_{j != k} (q - p_j)
def extStep (q : Int) : Int → List (Int × Int) → List (Int × Int)
  | _, [] => []
  | leftP, (p, a) :: rest =>
    let c := q * leftP * prodP q rest
    (p, a * (1 + c)) :: extStep q (leftP * (q - p)) rest

theorem extStep_length (q leftP : Int) (pa : List (Int × Int)) :
    (extStep q leftP pa).length = pa.length := by
  induction pa generalizing leftP with
  | nil => simp [extStep]
  | cons h rest ih => cases h; simp [extStep, ih]

theorem extStep_fst (q leftP : Int) (pa : List (Int × Int)) :
    (extStep q leftP pa).map Prod.fst = pa.map Prod.fst := by
  induction pa generalizing leftP with
  | nil => simp [extStep]
  | cons h rest ih => cases h; simp [extStep, ih]

theorem prodP_extStep (x q leftP : Int) (pa : List (Int × Int)) :
    prodP x (extStep q leftP pa) = prodP x pa := by
  induction pa generalizing leftP with
  | nil => simp [extStep, prodP]
  | cons h rest ih => cases h; simp [extStep, prodP, ih]

theorem extStep_sumTerm (x q leftP : Int) (pa : List (Int × Int)) :
    (x - q) * sumTerm x (extStep q leftP pa) =
      (x - q - q * leftP * prodP q pa) * sumTerm x pa
      + q * leftP * prodP x pa * sumTerm q pa := by
  induction pa generalizing leftP with
  | nil => simp [extStep, sumTerm]
  | cons h rest ih =>
    cases h with
    | mk p a =>
      simp only [extStep, sumTerm, prodP, prodP_extStep]
      rw [Int.mul_add]
      have hleft : (x - q) * ((x - p) * sumTerm x (extStep q (leftP * (q - p)) rest)) =
          (x - p) * ((x - q) * sumTerm x (extStep q (leftP * (q - p)) rest)) :=
        Int.mul_left_comm _ _ _
      rw [hleft, ih (leftP * (q - p))]
      have hd : q * (leftP * (q - p)) * prodP q rest =
          (q * leftP * prodP q rest) * (q - p) := by ac_rfl
      have hD : q * leftP * ((q - p) * prodP q rest) =
          (q * leftP * prodP q rest) * (q - p) := by ac_rfl
      rw [hd, hD]
      let c := q * leftP * prodP q rest
      let D := c * (q - p)
      change (x - q) * (a * (1 + c) * p * prodP x rest) +
            (x - p) * ((x - q - D) * sumTerm x rest +
              q * (leftP * (q - p)) * prodP x rest * sumTerm q rest) =
          (x - q - D) * (a * p * prodP x rest + (x - p) * sumTerm x rest) +
            q * leftP * ((x - p) * prodP x rest) * (a * p * prodP q rest + (q - p) * sumTerm q rest)
      have hkey : (1 + c) * (x - q) = (x - q - D) + c * (x - p) := by
        have hcx : c * (x - q) = c * (x - p) - D := by
          change c * (x - q) = c * (x - p) - c * (q - p)
          rw [← Int.mul_sub]; congr 1; omega
        rw [Int.add_mul, Int.one_mul, hcx]
        omega
      have ht1 : (x - q) * (a * (1 + c) * p * prodP x rest) =
          a * p * prodP x rest * ((1 + c) * (x - q)) := by ac_rfl
      rw [ht1, hkey, Int.mul_add]
      have ht2 : (x - p) * ((x - q - D) * sumTerm x rest +
            q * (leftP * (q - p)) * prodP x rest * sumTerm q rest) =
          (x - q - D) * ((x - p) * sumTerm x rest) +
          q * leftP * ((x - p) * prodP x rest) * ((q - p) * sumTerm q rest) := by
        rw [Int.mul_add]
        congr 1
        · rw [Int.mul_left_comm]
        · ac_rfl
      rw [ht2]
      have hA : a * p * prodP x rest * (x - q - D) = (x - q - D) * (a * p * prodP x rest) :=
        Int.mul_comm _ _
      have hB : a * p * prodP x rest * (c * (x - p)) =
          q * leftP * ((x - p) * prodP x rest) * (a * p * prodP q rest) := by
        change a * p * prodP x rest * (q * leftP * prodP q rest * (x - p)) = _
        ac_rfl
      rw [hA, hB, Int.mul_add, Int.mul_add]
      omega

theorem Phi_step (pa : List (Int × Int)) (rs : List Int) (q : Int)
    (hPhi : ∀ x : Int, Phi x pa = prodSub x rs) :
    ∀ x : Int,
      Phi x (extStep q 1 pa ++ [(q, prodSub q rs)]) =
        prodSub x (rs ++ [q + q * prodP q pa]) := by
  intro x
  rw [Phi_append_single, prodP_extStep, prodSub_append]
  simp only [Phi, prodP_extStep, prodSub, Int.mul_one]
  rw [Int.mul_sub, extStep_sumTerm x q 1 pa]
  have hPq : q * 1 * prodP q pa = q * prodP q pa := by simp
  have hPx : q * 1 * prodP x pa = q * prodP x pa := by simp
  rw [hPq, hPx]
  have hq := hPhi q
  have hx := hPhi x
  simp only [Phi] at hq hx
  rw [← hq, ← hx]
  have e1 : (prodP q pa - sumTerm q pa) * q * prodP x pa =
      q * prodP x pa * prodP q pa - q * prodP x pa * sumTerm q pa := by
    rw [Int.sub_mul, Int.sub_mul]
    congr 1 <;> simp only [Int.mul_comm, Int.mul_left_comm]
  have e2 : (x - q - q * prodP q pa) * (prodP x pa - sumTerm x pa) =
      (x - q) * prodP x pa - q * prodP q pa * prodP x pa -
      (x - q - q * prodP q pa) * sumTerm x pa := by
    rw [Int.mul_sub, Int.sub_mul]
  have e3 : q * prodP x pa * prodP q pa = q * prodP q pa * prodP x pa := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have h2 : x - (q + q * prodP q pa) = x - q - q * prodP q pa := by omega
  rw [Int.mul_comm (prodP x pa - sumTerm x pa), h2, e1, e2, e3]
  omega

theorem sumTerm_at_p (pa : List (Int × Int)) (k : Nat) (hk : k < pa.length) :
    sumTerm (pa[k]).1 pa = (pa[k]).2 * (pa[k]).1 * prodPExcept (pa[k]).1 pa k := by
  induction pa generalizing k with
  | nil => simp at hk
  | cons h rest ih =>
    cases h with
    | mk p a =>
      cases k with
      | zero => simp [sumTerm, prodPExcept]
      | succ k' =>
        have hk' : k' < rest.length := by simpa using hk
        simp only [List.getElem_cons_succ, sumTerm, prodPExcept,
          prodP_at_elem_zero rest k' hk', Int.mul_zero, Int.zero_add, ih k' hk']
        ac_rfl

theorem residue_identity (pa : List (Int × Int)) (rs : List Int)
    (hPhi : ∀ x : Int, Phi x pa = prodSub x rs)
    (k : Nat) (hk : k < pa.length) :
    (pa[k]).2 * (pa[k]).1 * prodPExcept (pa[k]).1 pa k = -prodSub (pa[k]).1 rs := by
  have hx := hPhi (pa[k]).1
  simp only [Phi, prodP_at_elem_zero pa k hk, sumTerm_at_p pa k hk] at hx
  omega

theorem natAbs_residue_identity (pa : List (Int × Int)) (rs : List Int)
    (hPhi : ∀ x : Int, Phi x pa = prodSub x rs)
    (k : Nat) (hk : k < pa.length) :
    ((pa[k]).2 * (pa[k]).1 * prodPExcept (pa[k]).1 pa k).natAbs =
      (prodSub (pa[k]).1 rs).natAbs := by
  rw [residue_identity pa rs hPhi k hk, Int.natAbs_neg]

-- ============================================================
-- Section 2: Strict interlacing & positivity invariants
-- ============================================================

def interlacing : List (Int × Int) → List Int → Prop
  | [], [] => True
  | [(p, _)], [r] => p < r
  | (p1, _) :: (p2, a2) :: ps, r1 :: r2 :: rs =>
    p1 < r1 ∧ r1 < p2 ∧ interlacing ((p2, a2) :: ps) (r2 :: rs)
  | _, _ => False

theorem interlacing_len (pa : List (Int × Int)) (rs : List Int) (h : interlacing pa rs) :
    pa.length = rs.length := by
  match pa, rs with
  | [], [] => rfl
  | [_], [_] => rfl
  | (_, _) :: (_, _) :: ps, _ :: _ :: rs' =>
    have ⟨_, _, h'⟩ := h
    exact congrArg Nat.succ (interlacing_len (_ :: ps) (_ :: rs') h')
  | [], _ :: _ => exact h.elim
  | [_], [] => exact h.elim
  | [_], _ :: _ :: _ => exact h.elim
  | _ :: _ :: _, [] => exact h.elim
  | _ :: _ :: _, [_] => exact h.elim

theorem interlacing_all_p_lt (pa : List (Int × Int)) (rs : List Int) (q : Int)
    (h : interlacing pa rs) (hlast : ∀ r ∈ rs, r < q) :
    ∀ pair ∈ pa, pair.1 < q := by
  match pa, rs with
  | [], [] => intro _ hmem; cases hmem
  | [(p, _)], [r] =>
    intro pair hmem; simp at hmem; subst hmem
    exact Int.lt_trans h (hlast r (by simp))
  | (p1, a1) :: (p2, a2) :: ps, r1 :: r2 :: rs' =>
    have ⟨h1, _, hrest⟩ := h
    intro pair hmem; simp at hmem
    rcases hmem with rfl | hmem'
    · exact Int.lt_trans h1 (hlast r1 (by simp))
    · exact interlacing_all_p_lt ((p2, a2) :: ps) (r2 :: rs') q hrest
        (fun r hr => hlast r (by simp [hr])) pair (by simp at hmem' ⊢; exact hmem')
  | [], _ :: _ => exact h.elim
  | [_], [] => exact h.elim
  | [_], _ :: _ :: _ => exact h.elim
  | _ :: _ :: _, [] => exact h.elim
  | _ :: _ :: _, [_] => exact h.elim

theorem interlacing_all_p_gt_of_head (l : List (Int × Int)) (lrs : List Int) (lo : Int)
    (hi : interlacing l lrs) (hhd : ∀ pr, l.head? = some pr → lo < pr.1) :
    ∀ pair ∈ l, lo < pair.1 := by
  match l, lrs with
  | [], [] => intro _ hm; cases hm
  | [(p, a)], [_] =>
    intro pair hm; simp at hm; subst hm
    exact hhd (p, a) rfl
  | (p1, a1) :: (p2, a2) :: ps, r1 :: r2 :: rxs =>
    have ⟨hx1, hx2, hxrest⟩ := hi
    intro pair hm; simp at hm
    rcases hm with rfl | hmt
    · exact hhd (p1, a1) rfl
    · exact interlacing_all_p_gt_of_head ((p2, a2) :: ps) (r2 :: rxs) lo hxrest
        (fun pr hp => by simp at hp; subst hp; exact Int.lt_trans (hhd (p1, a1) rfl) (Int.lt_trans hx1 hx2))
        pair (by simp at hmt ⊢; exact hmt)
  | [], _ :: _ => exact hi.elim
  | [_], [] => exact hi.elim
  | [_], _ :: _ :: _ => exact hi.elim
  | _ :: _ :: _, [] => exact hi.elim
  | _ :: _ :: _, [_] => exact hi.elim

theorem interlacing_all_r_gt_of_head (l : List (Int × Int)) (lrs : List Int) (lo : Int)
    (hi : interlacing l lrs) (hhd : ∀ pr, l.head? = some pr → lo < pr.1) :
    ∀ r' ∈ lrs, lo < r' := by
  match l, lrs with
  | [], [] => intro _ hm; cases hm
  | [(p, a)], [rx] =>
    intro r' hm; simp at hm; subst hm
    exact Int.lt_trans (hhd (p, a) rfl) hi
  | (p1, a1) :: (p2, a2) :: ps, r1 :: r2 :: rxs =>
    have ⟨hx1, hx2, hxrest⟩ := hi
    intro r' hm; simp at hm
    rcases hm with rfl | hmt
    · exact Int.lt_trans (hhd (p1, a1) rfl) hx1
    · exact interlacing_all_r_gt_of_head ((p2, a2) :: ps) (r2 :: rxs) lo hxrest
        (fun pr hp => by simp at hp; subst hp; exact Int.lt_trans (hhd (p1, a1) rfl) (Int.lt_trans hx1 hx2))
        r' (by simp at hmt ⊢; exact hmt)
  | [], _ :: _ => exact hi.elim
  | [_], [] => exact hi.elim
  | [_], _ :: _ :: _ => exact hi.elim
  | _ :: _ :: _, [] => exact hi.elim
  | _ :: _ :: _, [_] => exact hi.elim

theorem interlacing_r_ne_p (pa : List (Int × Int)) (rs : List Int) (h : interlacing pa rs) :
    ∀ r ∈ rs, ∀ pair ∈ pa, r ≠ pair.1 := by
  match pa, rs with
  | [], [] => intro _ hr; cases hr
  | [(p, _)], [r] =>
    intro r' hr' pair hp'; simp at hr' hp'; subst hr' hp'
    exact Int.ne_of_gt h
  | (p1, a1) :: (p2, a2) :: ps, r1 :: r2 :: rs' =>
    have ⟨h1, h2, hrest⟩ := h
    intro r' hr' pair hp'; simp at hr' hp'
    rcases hr' with rfl | hr2
    · rcases hp' with rfl | hp2
      · exact Int.ne_of_gt h1
      · exact Int.ne_of_lt (interlacing_all_p_gt_of_head ((p2, a2) :: ps) (r2 :: rs') r' hrest
          (fun pr hp => by simp at hp; subst hp; exact h2) pair (by simp at hp2 ⊢; exact hp2))
    · rcases hp' with rfl | hp2
      · exact Int.ne_of_gt (interlacing_all_r_gt_of_head ((p2, a2) :: ps) (r2 :: rs') p1 hrest
          (fun pr hp => by simp at hp; subst hp; exact Int.lt_trans h1 h2) r' (by simp at hr2 ⊢; exact hr2))
      · exact interlacing_r_ne_p ((p2, a2) :: ps) (r2 :: rs') hrest r'
          (by simp at hr2 ⊢; exact hr2) pair (by simp at hp2 ⊢; exact hp2)
  | [], _ :: _ => exact h.elim
  | [_], [] => exact h.elim
  | [_], _ :: _ :: _ => exact h.elim
  | _ :: _ :: _, [] => exact h.elim
  | _ :: _ :: _, [_] => exact h.elim

theorem interlacing_rs_distinct (pa : List (Int × Int)) (rs : List Int) (h : interlacing pa rs) :
    rs.Pairwise (· < ·) := by
  match pa, rs with
  | [], [] => simp
  | [_], [_] => simp
  | (_, _) :: (p2, a2) :: ps, r1 :: r2 :: rs' =>
    have ⟨_, h2, hrest⟩ := h
    refine List.Pairwise.cons ?_ (interlacing_rs_distinct ((p2, a2) :: ps) (r2 :: rs') hrest)
    intro rx hrx
    exact interlacing_all_r_gt_of_head ((p2, a2) :: ps) (r2 :: rs') r1 hrest
      (fun pr hp => by simp at hp; subst hp; exact h2) rx hrx
  | [], _ :: _ => exact h.elim
  | [_], [] => exact h.elim
  | [_], _ :: _ :: _ => exact h.elim
  | _ :: _ :: _, [] => exact h.elim
  | _ :: _ :: _, [_] => exact h.elim

theorem interlacing_ps_inc (pa : List (Int × Int)) (rs : List Int) (h : interlacing pa rs) :
    pa.Pairwise (fun x y => x.1 < y.1) := by
  match pa, rs with
  | [], [] => simp
  | [_], [_] => simp
  | (p1, _) :: (p2, a2) :: ps, _ :: r2 :: rs' =>
    have ⟨h1, h2, hrest⟩ := h
    refine List.Pairwise.cons ?_ (interlacing_ps_inc ((p2, a2) :: ps) (r2 :: rs') hrest)
    intro pr hpr
    exact interlacing_all_p_gt_of_head ((p2, a2) :: ps) (r2 :: rs') p1 hrest
      (fun y hy => by simp at hy; subst hy; exact Int.lt_trans h1 h2) pr hpr
  | [], _ :: _ => exact h.elim
  | [_], [] => exact h.elim
  | [_], _ :: _ :: _ => exact h.elim
  | _ :: _ :: _, [] => exact h.elim
  | _ :: _ :: _, [_] => exact h.elim

theorem interlacing_append_step (pa : List (Int × Int)) (rs : List Int) (q rnew : Int)
    (h : interlacing pa rs)
    (hlast : ∀ r ∈ rs, r < q)
    (hqr : q < rnew)
    (hne : rs ≠ []) :
    interlacing (pa ++ [(q, 0)]) (rs ++ [rnew]) := by
  match pa, rs with
  | [], [] => exact absurd rfl hne
  | [(_, _)], [r] => exact ⟨h, hlast r (by simp), hqr⟩
  | (_, _) :: (p2, a2) :: ps, _ :: r2 :: rs' =>
    have ⟨h1, h2, hrest⟩ := h
    exact ⟨h1, h2, interlacing_append_step ((p2, a2) :: ps) (r2 :: rs') q rnew hrest
      (fun r hr => hlast r (by simp [hr])) hqr (by simp)⟩
  | [], _ :: _ => exact h.elim
  | [_], [] => exact h.elim
  | [_], _ :: _ :: _ => exact h.elim
  | _ :: _ :: _, [] => exact h.elim
  | _ :: _ :: _, [_] => exact h.elim

theorem interlacing_ignore_snd (pa1 pa2 : List (Int × Int)) (rs : List Int)
    (hmap : pa1.map Prod.fst = pa2.map Prod.fst) (h : interlacing pa1 rs) :
    interlacing pa2 rs := by
  match pa1, pa2, rs with
  | [], [], [] => trivial
  | [(_, _)], [(_, _)], [_] =>
    simp at hmap; subst hmap; exact h
  | (_, _) :: (p1', a1') :: ps1, (_, _) :: (p2', a2') :: ps2, _ :: r2 :: rs' =>
    simp at hmap
    have ⟨hp1, hp2, hp3⟩ := hmap
    subst hp1 hp2
    have ⟨h1, h2, hrest⟩ := h
    exact ⟨h1, h2, interlacing_ignore_snd ((p1', a1') :: ps1) ((p1', a2') :: ps2) (r2 :: rs')
      (by simp [hp3]) hrest⟩
  | [], _ :: _, _ => simp at hmap
  | _ :: _, [], _ => simp at hmap
  | [_], _ :: _ :: _, _ => simp at hmap
  | _ :: _ :: _, [_], _ => simp at hmap
  | [], [], _ :: _ => exact h.elim
  | [_], [_], [] => exact h.elim
  | [_], [_], _ :: _ :: _ => exact h.elim
  | _ :: _ :: _, _ :: _ :: _, [] => exact h.elim
  | _ :: _ :: _, _ :: _ :: _, [_] => exact h.elim

theorem prodP_pos (q : Int) (pa : List (Int × Int)) (h : ∀ pr ∈ pa, pr.1 < q) :
    0 < prodP q pa := by
  induction pa with
  | nil => simp [prodP]
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      simp only [prodP]
      exact Int.mul_pos (Int.sub_pos_of_lt (h (p, a) (by simp)))
        (ih (fun pr hp => h pr (by simp [hp])))

theorem prodSub_ge_two (q : Int) (rs : List Int) (h : ∀ r ∈ rs, r + 2 ≤ q) (hne : rs ≠ []) :
    2 ≤ prodSub q rs := by
  induction rs with
  | nil => exact absurd rfl hne
  | cons r rest ih =>
    cases rest with
    | nil =>
      simp only [prodSub, Int.mul_one]
      have := h r (by simp); omega
    | cons r2 rest2 =>
      change 2 ≤ (q - r) * prodSub q (r2 :: rest2)
      have h1 : 2 ≤ q - r := by have := h r (by simp); omega
      have h2 : 2 ≤ prodSub q (r2 :: rest2) :=
        ih (fun rx hr => h rx (by simp [hr])) (by simp)
      have hmul : (2 : Int) * 2 ≤ (q - r) * prodSub q (r2 :: rest2) :=
        Int.mul_le_mul h1 h2 (by decide) (by omega)
      omega

theorem extStep_pos_a (q leftP : Int) (pa : List (Int × Int))
    (hq : 0 < q) (hleft : 0 < leftP)
    (hlt : ∀ pr ∈ pa, pr.1 < q)
    (ha : ∀ pr ∈ pa, 2 ≤ pr.2) :
    ∀ pr ∈ extStep q leftP pa, 2 ≤ pr.2 := by
  induction pa generalizing leftP with
  | nil => intro _ hm; cases hm
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      intro pr hm
      simp [extStep] at hm
      rcases hm with rfl | hm'
      · have hpr : 0 < prodP q rest := prodP_pos q rest (fun x hx => hlt x (by simp [hx]))
        have hc : 0 < q * leftP * prodP q rest := Int.mul_pos (Int.mul_pos hq hleft) hpr
        have ha2 : 2 ≤ a := ha (p, a) (by simp)
        have h1c : 1 ≤ 1 + q * leftP * prodP q rest := by omega
        have hmul : a * 1 ≤ a * (1 + q * leftP * prodP q rest) :=
          Int.mul_le_mul_of_nonneg_left h1c (by omega)
        omega
      · exact ih (leftP * (q - p)) (Int.mul_pos hleft (Int.sub_pos_of_lt (hlt (p, a) (by simp))))
          (fun x hx => hlt x (by simp [hx])) (fun x hx => ha x (by simp [hx])) pr hm'

theorem extStep_p_ge_two (q leftP : Int) (pa : List (Int × Int))
    (hp : ∀ pr ∈ pa, 2 ≤ pr.1) :
    ∀ pr ∈ extStep q leftP pa, 2 ≤ pr.1 := by
  intro pr hpr
  have hm : pr.1 ∈ (extStep q leftP pa).map Prod.fst := List.mem_map_of_mem hpr
  rw [extStep_fst] at hm
  rcases List.mem_map.mp hm with ⟨orig, horig, heq⟩
  rw [← heq]; exact hp orig horig

-- ============================================================
-- Section 3: Distance-integral config & full universal induction
-- ============================================================

structure ValidConfig (s : Nat) where
  pa : List (Int × Int)
  rs : List Int
  hlen : pa.length = s
  hrlen : rs.length = s
  hinter : interlacing pa rs
  hp_ge2 : ∀ pr ∈ pa, 2 ≤ pr.1
  ha_ge2 : ∀ pr ∈ pa, 2 ≤ pr.2
  hPhi : ∀ x : Int, Phi x pa = prodSub x rs

def maxR (rs : List Int) : Int :=
  rs.foldl (fun acc r => if acc ≤ r then r else acc) 0

theorem le_foldl_max (rs : List Int) (init : Int) :
    init ≤ rs.foldl (fun acc r => if acc ≤ r then r else acc) init ∧
    ∀ r ∈ rs, r ≤ rs.foldl (fun acc r => if acc ≤ r then r else acc) init := by
  induction rs generalizing init with
  | nil => exact ⟨Int.le_refl _, fun _ h => nomatch h⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hnext : init ≤ (if init ≤ a then a else init) := by split <;> omega
    have hanext : a ≤ (if init ≤ a then a else init) := by split <;> omega
    have ⟨ih1, ih2⟩ := ih (if init ≤ a then a else init)
    refine ⟨Int.le_trans hnext ih1, ?_⟩
    intro r hr
    simp at hr
    rcases hr with rfl | hr'
    · exact Int.le_trans hanext ih1
    · exact ih2 r hr'

theorem le_maxR (rs : List Int) : ∀ r ∈ rs, r ≤ maxR rs :=
  (le_foldl_max rs 0).2

-- Base case s = 1: K_{2, 2} with p_1 = 2, a_1 = 2, r_1 = 6
def baseConfig1 : ValidConfig 1 where
  pa := [(2, 2)]
  rs := [6]
  hlen := rfl
  hrlen := rfl
  hinter := by show (2 : Int) < 6; omega
  hp_ge2 := by intro pr h; simp at h; subst h; omega
  ha_ge2 := by intro pr h; simp at h; subst h; omega
  hPhi := by
    intro x
    simp [Phi, prodP, sumTerm, prodSub]
    omega

theorem interlacing_first_lt (pa : List (Int × Int)) (rs : List Int)
    (h : interlacing pa rs) (hne : pa ≠ []) :
    ∃ p a r, pa.head? = some (p, a) ∧ rs.head? = some r ∧ p < r := by
  match pa, rs with
  | [], [] => exact absurd rfl hne
  | [(p, a)], [r] => exact ⟨p, a, r, rfl, rfl, h⟩
  | (p1, a1) :: (_, _) :: _, r1 :: _ :: _ => exact ⟨p1, a1, r1, rfl, rfl, h.1⟩
  | [], _ :: _ => exact h.elim
  | [_], [] => exact h.elim
  | [_], _ :: _ :: _ => exact h.elim
  | _ :: _ :: _, [] => exact h.elim
  | _ :: _ :: _, [_] => exact h.elim

def stepConfig {s : Nat} (hs : s ≥ 1) (cfg : ValidConfig s) (q : Int)
    (hq : ∀ r ∈ cfg.rs, r + 2 ≤ q) : ValidConfig (s + 1) :=
  let pa' := extStep q 1 cfg.pa ++ [(q, prodSub q cfg.rs)]
  let rs' := cfg.rs ++ [q + q * prodP q cfg.pa]
  have hrne : cfg.rs ≠ [] := by
    intro he; have hl := cfg.hrlen; rw [he] at hl; simp at hl; omega
  have hpne : cfg.pa ≠ [] := by
    intro he; have hl := cfg.hlen; rw [he] at hl; simp at hl; omega
  have hlt_r : ∀ r ∈ cfg.rs, r < q := fun r hr => by have := hq r hr; omega
  have hlt_p : ∀ pr ∈ cfg.pa, pr.1 < q := interlacing_all_p_lt cfg.pa cfg.rs q cfg.hinter hlt_r
  have hq_ge2 : 2 ≤ q := by
    have ⟨p0, a0, r0, hph, hrh, hlt0⟩ := interlacing_first_lt cfg.pa cfg.rs cfg.hinter hpne
    have hpmem : (p0, a0) ∈ cfg.pa := List.mem_of_mem_head? hph
    have hrmem : r0 ∈ cfg.rs := List.mem_of_mem_head? hrh
    have hpr0 : 2 ≤ p0 := cfg.hp_ge2 (p0, a0) hpmem
    have := hq r0 hrmem
    omega
  have hq_pos : 0 < q := by omega
  have hPq_pos : 0 < prodP q cfg.pa := prodP_pos q cfg.pa hlt_p
  have hD_pos : 0 < q * prodP q cfg.pa := Int.mul_pos hq_pos hPq_pos
  have hqr : q < q + q * prodP q cfg.pa := by omega
  { pa := pa'
    rs := rs'
    hlen := by simp [pa', extStep_length, cfg.hlen]
    hrlen := by simp [rs', cfg.hrlen]
    hinter := by
      have h0 : interlacing (cfg.pa ++ [(q, 0)]) (cfg.rs ++ [q + q * prodP q cfg.pa]) :=
        interlacing_append_step cfg.pa cfg.rs q (q + q * prodP q cfg.pa) cfg.hinter hlt_r hqr hrne
      exact interlacing_ignore_snd (cfg.pa ++ [(q, 0)]) pa' rs'
        (by simp [pa', extStep_fst]) h0
    hp_ge2 := by
      intro pr hpr
      simp [pa'] at hpr
      rcases hpr with h1 | rfl
      · exact extStep_p_ge_two q 1 cfg.pa cfg.hp_ge2 pr h1
      · exact hq_ge2
    ha_ge2 := by
      intro pr hpr
      simp [pa'] at hpr
      rcases hpr with h1 | rfl
      · exact extStep_pos_a q 1 cfg.pa hq_pos (by decide) hlt_p cfg.ha_ge2 pr h1
      · exact prodSub_ge_two q cfg.rs hq hrne
    hPhi := Phi_step cfg.pa cfg.rs q cfg.hPhi }

-- Step 1 -> 2 uses q = 9 (coprime to 2!) so gcd(p_1, ..., p_s) = 1 for ALL s >= 2.
def config2 : ValidConfig 2 :=
  stepConfig (by decide) baseConfig1 9 (by intro r h; simp [baseConfig1] at h; subst h; omega)

def buildConfig : (s : Nat) → s ≥ 1 → ValidConfig s
  | 0, h => absurd h (by decide)
  | 1, _ => baseConfig1
  | 2, _ => config2
  | n + 3, _ =>
    let prev := buildConfig (n + 2) (by omega)
    stepConfig (by omega) prev (maxR prev.rs + 2)
      (fun r hr => by have := le_maxR prev.rs r hr; omega)

def gcdNatList (pa : List (Int × Int)) : Nat :=
  pa.foldl (fun acc pr => Nat.gcd acc pr.1.toNat) 0

theorem foldl_gcd_dvd_init (l : List Nat) (init : Nat) : l.foldl Nat.gcd init ∣ init := by
  induction l generalizing init with
  | nil => exact Nat.dvd_refl init
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact Nat.dvd_trans (ih (Nat.gcd init a)) (Nat.gcd_dvd_left init a)

theorem foldl_gcd_dvd_mem (l : List Nat) (init : Nat) :
    ∀ x ∈ l, l.foldl Nat.gcd init ∣ x := by
  induction l generalizing init with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    simp at hx
    rcases hx with rfl | hx'
    · exact Nat.dvd_trans (foldl_gcd_dvd_init rest (Nat.gcd init x)) (Nat.gcd_dvd_right init x)
    · exact ih (Nat.gcd init a) x hx'

theorem buildConfig_has_two_nine (s : Nat) (hs : s ≥ 2) :
    (2 : Int) ∈ (buildConfig s (by omega)).pa.map Prod.fst ∧
    (9 : Int) ∈ (buildConfig s (by omega)).pa.map Prod.fst := by
  match s with
  | 0 => omega
  | 1 => omega
  | 2 =>
    simp [buildConfig, config2, stepConfig, baseConfig1, extStep]
  | n + 3 =>
    have ⟨h2, h9⟩ := buildConfig_has_two_nine (n + 2) (by omega)
    simp only [buildConfig, stepConfig, List.map_append, extStep_fst, List.mem_append]
    exact ⟨Or.inl h2, Or.inl h9⟩

theorem buildConfig_gcd_one (s : Nat) (hs : s ≥ 2) :
    gcdNatList (buildConfig s (by omega)).pa = 1 := by
  have ⟨h2, h9⟩ := buildConfig_has_two_nine s hs
  have hmap : gcdNatList (buildConfig s (by omega)).pa =
      ((buildConfig s (by omega)).pa.map (fun pr => pr.1.toNat)).foldl Nat.gcd 0 := by
    simp only [gcdNatList, List.foldl_map]
  rw [hmap]
  let ns := (buildConfig s (by omega)).pa.map (fun pr => pr.1.toNat)
  change ns.foldl Nat.gcd 0 = 1
  have hd2 : ns.foldl Nat.gcd 0 ∣ 2 := by
    apply foldl_gcd_dvd_mem ns 0 2
    rcases List.mem_map.mp h2 with ⟨pr, hpr, hfst⟩
    refine List.mem_map.mpr ⟨pr, hpr, ?_⟩
    rw [hfst]; decide
  have hd9 : ns.foldl Nat.gcd 0 ∣ 9 := by
    apply foldl_gcd_dvd_mem ns 0 9
    rcases List.mem_map.mp h9 with ⟨pr, hpr, hfst⟩
    refine List.mem_map.mpr ⟨pr, hpr, ?_⟩
    rw [hfst]; decide
  have hdg : ns.foldl Nat.gcd 0 ∣ Nat.gcd 2 9 := Nat.dvd_gcd hd2 hd9
  have h29 : Nat.gcd 2 9 = 1 := by decide
  rw [h29] at hdg
  exact Nat.dvd_one.mp hdg

-- ============================================================
-- Section 4: Actual complete multipartite graph distance matrix
--            and complete orthogonal integer eigenbasis of size n
-- ============================================================

def totalParts : List (Nat × Nat) → Nat
  | [] => 0
  | (_, a) :: rest => a + totalParts rest

def totalVerts : List (Nat × Nat) → Nat
  | [] => 0
  | (p, a) :: rest => p * a + totalVerts rest

def locate : List (Nat × Nat) → Nat → Nat × Nat × Nat
  | [], _ => (0, 0, 0)
  | (p, a) :: rest, u =>
    if u < p * a then (0, u / p, u % p)
    else
      let t := locate rest (u - p * a)
      (t.1 + 1, t.2.1, t.2.2)

def samePart (pa : List (Nat × Nat)) (u v : Nat) : Bool :=
  let lu := locate pa u
  let lv := locate pa v
  lu.1 == lv.1 && lu.2.1 == lv.2.1

def adj (pa : List (Nat × Nat)) (u v : Nat) : Bool :=
  u < totalVerts pa && v < totalVerts pa && !samePart pa u v

def dist (pa : List (Nat × Nat)) (u v : Nat) : Int :=
  if u == v then 0 else if samePart pa u v then 2 else 1

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

theorem sumRange_const (n : Nat) (c : Int) : sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Int.add_mul]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_append (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih => rw [Nat.add_succ, sumRange, ih, sumRange, Int.add_assoc]

theorem sumRange_single (n k : Nat) (c : Int) (hk : k < n) :
    sumRange n (fun i => if i == k then c else 0) = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases he : n = k
    · subst he
      rw [show (if (n == n) = true then c else 0) = c by simp,
          sumRange_congr n (fun i => if (i == n) = true then c else 0) (fun _ => 0) (fun i hi => by
            simp [Nat.ne_of_lt hi]),
          sumRange_zero, Int.zero_add]
    · have hk' : k < n := by omega
      have hne : (if n = k then c else 0) = 0 := by simp [he]
      rw [show (if (n == k) = true then c else 0) = 0 by simp [he], Int.add_zero]
      exact ih hk'

theorem sumRange_mul_blocks (a p : Nat) (f : Nat → Int) :
    sumRange (p * a) f = sumRange a (fun c => sumRange p (fun l => f (c * p + l))) := by
  induction a with
  | zero => simp [sumRange]
  | succ a ih =>
    rw [Nat.mul_succ, sumRange_append, ih, sumRange]
    congr 1
    apply sumRange_congr
    intro l _
    rw [Nat.mul_comm p a]

theorem sumRange_swap (n : Nat) (f : Nat → Nat → Int) :
    sumRange n (fun u => sumRange n (fun w => f u w)) =
      sumRange n (fun w => sumRange n (fun u => f u w)) := by
  have go : ∀ m k, sumRange m (fun u => sumRange k (fun w => f u w)) =
      sumRange k (fun w => sumRange m (fun u => f u w)) := by
    intro m k
    induction m with
    | zero => simp [sumRange, sumRange_zero]
    | succ m ih =>
      simp only [sumRange]
      rw [ih, ← sumRange_add]
  exact go n n

theorem locate_g_lt (pa : List (Nat × Nat)) (u : Nat)
    (hp : ∀ pr ∈ pa, 1 ≤ pr.1) (hu : u < totalVerts pa) :
    (locate pa u).1 < pa.length := by
  induction pa generalizing u with
  | nil => simp [totalVerts] at hu
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      simp only [totalVerts] at hu
      simp only [locate]
      split
      · simp
      · rename_i hge
        have h1 := ih (u - p * a) (fun pr h => hp pr (by simp [h])) (by omega)
        simp; omega

theorem locate_c_lt (pa : List (Nat × Nat)) (u : Nat)
    (hp : ∀ pr ∈ pa, 1 ≤ pr.1) (hu : u < totalVerts pa) :
    (locate pa u).2.1 < (pa[(locate pa u).1]'(locate_g_lt pa u hp hu)).2 := by
  induction pa generalizing u with
  | nil => simp [totalVerts] at hu
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      simp only [totalVerts] at hu
      have hp0 : 0 < p := hp (p, a) (by simp)
      by_cases hlt : u < p * a
      · simp only [locate, hlt, ↓reduceIte, List.getElem_cons_zero]
        exact Nat.div_lt_of_lt_mul hlt
      · have hsub : u - p * a < totalVerts rest := by omega
        have hpr : ∀ pr ∈ rest, 1 ≤ pr.1 := fun pr h => hp pr (by simp [h])
        have hih := ih (u - p * a) hpr hsub
        simp only [locate, hlt, ↓reduceIte, List.getElem_cons_succ]
        exact hih

theorem exists_vertex_in_group_part (pa : List (Nat × Nat)) (g c l : Nat)
    (hg : g < pa.length)
    (hc : c < (pa[g]'hg).2)
    (hl : l < (pa[g]'hg).1) :
    ∃ u < totalVerts pa, locate pa u = (g, c, l) := by
  induction pa generalizing g with
  | nil => simp at hg
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      cases g with
      | zero =>
        simp only [List.getElem_cons_zero] at hc hl
        have hlt : c * p + l < p * a := by
          have hmul : (c + 1) * p ≤ a * p := Nat.mul_le_mul_right p hc
          rw [Nat.add_mul, Nat.one_mul] at hmul
          rw [Nat.mul_comm p a]
          omega
        refine ⟨c * p + l, by simp only [totalVerts]; omega, ?_⟩
        simp only [locate, hlt, ↓reduceIte]
        have hp0 : 0 < p := by omega
        have hdiv : (c * p + l) / p = c := by
          rw [Nat.mul_comm c p, Nat.mul_add_div hp0, Nat.div_eq_of_lt hl, Nat.add_zero]
        have hmod : (c * p + l) % p = l := by
          rw [Nat.mul_comm c p, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
        simp [hdiv, hmod]
      | succ g' =>
        have hg' : g' < rest.length := by simpa using hg
        simp only [List.getElem_cons_succ] at hc hl
        obtain ⟨u', hu', hloc'⟩ := ih g' hg' hc hl
        refine ⟨p * a + u', by simp only [totalVerts]; omega, ?_⟩
        have hnot : ¬ (p * a + u' < p * a) := by omega
        simp only [locate, hnot, ↓reduceIte, Nat.add_sub_cancel_left, hloc']

theorem exists_other_part_aux (l : List (Nat × Nat)) (gu cu : Nat)
    (htp : 2 ≤ totalParts l) (hpl : ∀ pr ∈ l, 1 ≤ pr.1) :
    ∃ w < totalVerts l, (locate l w).1 ≠ gu ∨ (locate l w).2.1 ≠ cu := by
  induction l generalizing gu cu with
  | nil => simp [totalParts] at htp
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      simp only [totalParts] at htp
      by_cases ha0 : a = 0
      · subst ha0
        simp at htp
        obtain ⟨w', hw', hne⟩ := ih (gu - 1) cu htp (fun pr h => hpl pr (by simp [h]))
        refine ⟨w', by simp [totalVerts]; omega, ?_⟩
        simp only [locate, Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        rcases hne with h1 | h2
        · left
          cases gu with
          | zero => exact Nat.succ_ne_zero _
          | succ g' =>
            simp only [Nat.add_sub_cancel] at h1
            intro he; exact h1 (Nat.succ.inj he)
        · right; exact h2
      · by_cases hgu : gu = 0
        · by_cases ha2 : a ≥ 2
          · have hc_alt : (if cu = 0 then 1 else 0) < a := by split <;> omega
            have hl0 : 0 < p := hpl (p, a) (by simp)
            obtain ⟨w, hw, hloc⟩ := exists_vertex_in_group_part ((p, a) :: rest) 0
              (if cu = 0 then 1 else 0) 0 (by simp) hc_alt hl0
            refine ⟨w, hw, Or.inr ?_⟩
            rw [hloc]; dsimp only; split <;> omega
          · have hrest_pos : 1 ≤ totalParts rest := by omega
            have hex_rest : ∃ pr ∈ rest, 1 ≤ pr.2 := by
              have aux : ∀ r : List (Nat × Nat), 1 ≤ totalParts r → ∃ pr ∈ r, 1 ≤ pr.2 := by
                intro r; induction r with
                | nil => intro h; simp [totalParts] at h
                | cons rh rt rih =>
                  cases rh with
                  | mk rp ra =>
                    intro h; simp [totalParts] at h
                    by_cases hra : 1 ≤ ra
                    · exact ⟨(rp, ra), by simp, hra⟩
                    · obtain ⟨pr, hm, hpr⟩ := rih (by omega)
                      exact ⟨pr, by simp [hm], hpr⟩
              exact aux rest hrest_pos
            obtain ⟨⟨rp, ra⟩, hmem, hra⟩ := hex_rest
            obtain ⟨gidx, hgidx, hget⟩ := List.getElem_of_mem hmem
            have hrp : 1 ≤ rp := hpl (rp, ra) (by simp [hmem])
            obtain ⟨w, hw, hloc⟩ := exists_vertex_in_group_part ((p, a) :: rest)
              (gidx + 1) 0 0 (by simp; exact hgidx)
              (by simp [hget]; omega) (by simp [hget]; omega)
            refine ⟨w, hw, Or.inl ?_⟩
            rw [hloc]; omega
        · have hl0 : 0 < p := hpl (p, a) (by simp)
          obtain ⟨w, hw, hloc⟩ := exists_vertex_in_group_part ((p, a) :: rest) 0 0 0
            (by simp) (by simp; omega) (by simp; omega)
          refine ⟨w, hw, Or.inl ?_⟩
          rw [hloc]; omega

theorem dist_eq_shortestPath (pa : List (Nat × Nat))
    (hp : ∀ pr ∈ pa, 1 ≤ pr.1)
    (hparts : 2 ≤ totalParts pa)
    (u v : Nat) (hu : u < totalVerts pa) (hv : v < totalVerts pa) :
    (dist pa u v = 0 ↔ u = v) ∧
    (dist pa u v = 1 ↔ adj pa u v = true) ∧
    (dist pa u v = 2 ↔ u ≠ v ∧ adj pa u v = false ∧
      ∃ w < totalVerts pa, adj pa u w = true ∧ adj pa w v = true) := by
  have exists_other : ∀ x < totalVerts pa, ∃ w < totalVerts pa, samePart pa x w = false := by
    intro x _
    obtain ⟨w, hw, hne⟩ := exists_other_part_aux pa (locate pa x).1 (locate pa x).2.1 hparts hp
    refine ⟨w, hw, ?_⟩
    simp only [samePart, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    rcases hne with h1 | h2
    · exact Or.inl (fun h => h1 h.symm)
    · exact Or.inr (fun h => h2 h.symm)
  refine ⟨?_, ?_, ?_⟩
  · by_cases huv : u = v
    · subst huv; simp [dist]
    · have hb : (u == v) = false := by simp [huv]
      simp only [dist, hb, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [huv]
  · simp only [dist, adj, hu, hv, decide_true, Bool.true_and]
    constructor
    · intro h
      by_cases huv : u = v
      · subst huv; simp at h
      · have hb : (u == v) = false := by simp [huv]
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · omega
        · rename_i hsp; simp [hsp]
    · intro h
      have hne : u ≠ v := by intro he; subst he; simp [samePart] at h
      have hnb : (u == v) = false := by simp [hne]
      have hsp : samePart pa u v = false := by simpa using h
      simp [hnb, hsp]
  · constructor
    · intro h
      by_cases huv : u = v
      · subst huv; simp [dist] at h
      · have hb : (u == v) = false := by simp [huv]
        simp only [dist, hb, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hsp
          refine ⟨huv, by simp [adj, hu, hv, hsp], ?_⟩
          obtain ⟨w, hw, hnw⟩ := exists_other u hu
          refine ⟨w, hw, by simp [adj, hu, hw, hnw], ?_⟩
          have hsp_eq := hsp
          simp only [samePart, Bool.and_eq_true, beq_iff_eq] at hsp_eq
          simp only [samePart, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnw
          have hsame_wv : samePart pa w v = false := by
            simp only [samePart, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            rcases hnw with h1 | h2
            · exact Or.inl (fun he => h1 (by rw [hsp_eq.1, he]))
            · exact Or.inr (fun he => h2 (by rw [hsp_eq.2, he]))
          simp [adj, hw, hv, hsame_wv]
        · omega
    · rintro ⟨hne, hadj, _⟩
      have hnb : (u == v) = false := by simp [hne]
      simp only [adj, hu, hv, decide_true, Bool.true_and, Bool.not_eq_false'] at hadj
      simp [dist, hnb, hadj]

-- ============================================================
-- Section 5: Matrix-vector product, dot product & 3 eigenvector families
-- ============================================================

def matVec (pa : List (Nat × Nat)) (v : Nat → Int) (u : Nat) : Int :=
  sumRange (totalVerts pa) (fun w => dist pa u w * v w)

def dot (n : Nat) (v w : Nat → Int) : Int :=
  sumRange n (fun u => v u * w u)

theorem matVec_eq (pa : List (Nat × Nat)) (v : Nat → Int) (u : Nat) (hu : u < totalVerts pa) :
    matVec pa v u =
      sumRange (totalVerts pa) v
      + sumRange (totalVerts pa) (fun w => if samePart pa u w then v w else 0)
      - 2 * v u := by
  unfold matVec
  have hrew : ∀ w, w < totalVerts pa →
      dist pa u w * v w =
        v w + (if samePart pa u w then v w else 0) - (if w == u then 2 * v w else 0) := by
    intro w _
    simp only [dist]
    by_cases he : u = w
    · subst he; simp [samePart]; omega
    · have hne1 : (u == w) = false := by simp [he]
      have hne2 : (w == u) = false := by simp [Ne.symm he]
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      by_cases hs : samePart pa u w = true
      · simp [hs]; omega
      · simp [hs]
  rw [sumRange_congr _ _ _ hrew, sumRange_sub, sumRange_add]
  have hsingle : sumRange (totalVerts pa) (fun w => if w == u then 2 * v w else 0) = 2 * v u := by
    rw [sumRange_congr _ _ (fun w => if w == u then 2 * v u else 0) (fun w _ => by
      by_cases hw : w = u
      · subst hw; simp
      · simp [hw])]
    exact sumRange_single (totalVerts pa) u (2 * v u) hu
  rw [hsingle]

theorem samePart_symm (pa : List (Nat × Nat)) (u v : Nat) :
    samePart pa u v = samePart pa v u := by
  simp only [samePart]
  by_cases h1 : (locate pa u).1 = (locate pa v).1
  · by_cases h2 : (locate pa u).2.1 = (locate pa v).2.1
    · simp [h1, h2]
    · have hb1 : ((locate pa u).2.1 == (locate pa v).2.1) = false := by simp [h2]
      have hb2 : ((locate pa v).2.1 == (locate pa u).2.1) = false := by simp [Ne.symm h2]
      rw [h1]
      simp only [beq_self_eq_true, Bool.true_and, hb1, hb2]
  · have hb1 : ((locate pa u).1 == (locate pa v).1) = false := by simp [h1]
    have hb2 : ((locate pa v).1 == (locate pa u).1) = false := by simp [Ne.symm h1]
    simp only [hb1, hb2, Bool.false_and]

theorem dist_symm (pa : List (Nat × Nat)) (u v : Nat) :
    dist pa u v = dist pa v u := by
  simp only [dist, samePart_symm]
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u == v) = false := by simp [h]
    have h2 : (v == u) = false := by simp [Ne.symm h]
    simp [h1, h2]

theorem dot_orth_of_distinct_eigen (pa : List (Nat × Nat))
    (v1 v2 : Nat → Int) (l1 l2 : Int)
    (he1 : ∀ u < totalVerts pa, matVec pa v1 u = l1 * v1 u)
    (he2 : ∀ u < totalVerts pa, matVec pa v2 u = l2 * v2 u)
    (hne : l1 ≠ l2) :
    dot (totalVerts pa) v1 v2 = 0 := by
  let n := totalVerts pa
  have lhs_eq : l1 * dot n v1 v2 = sumRange n (fun u => matVec pa v1 u * v2 u) := by
    unfold dot
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro u hu
    rw [he1 u hu, Int.mul_assoc]
  have rhs_eq : l2 * dot n v1 v2 = sumRange n (fun u => v1 u * matVec pa v2 u) := by
    unfold dot
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro u hu
    rw [he2 u hu, Int.mul_left_comm]
  have sym : sumRange n (fun u => matVec pa v1 u * v2 u) =
      sumRange n (fun u => v1 u * matVec pa v2 u) := by
    simp only [matVec]
    have e1 : ∀ u, sumRange n (fun w => dist pa u w * v1 w) * v2 u =
        sumRange n (fun w => dist pa u w * v1 w * v2 u) := by
      intro u
      rw [Int.mul_comm, ← sumRange_mul_left]
      apply sumRange_congr; intro w _; simp only [Int.mul_comm, Int.mul_left_comm]
    have e2 : ∀ u, v1 u * sumRange n (fun w => dist pa u w * v2 w) =
        sumRange n (fun w => dist pa w u * v1 u * v2 w) := by
      intro u
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro w _
      rw [dist_symm pa u w]
      simp only [Int.mul_comm, Int.mul_left_comm]
    rw [sumRange_congr n _ _ (fun u _ => e1 u),
        sumRange_congr n _ _ (fun u _ => e2 u),
        sumRange_swap]
  have hmul : (l1 - l2) * dot n v1 v2 = 0 := by
    rw [Int.sub_mul, lhs_eq, rhs_eq, sym]; omega
  rcases Int.mul_eq_zero.mp hmul with hsub | hdot
  · exact absurd (by omega) hne
  · exact hdot

def sumByGroup : List (Nat × Nat) → Nat → (Nat → Nat → Nat → Int) → Int
  | [], _, _ => 0
  | (p, a) :: rest, g0, f =>
    sumRange a (fun c => sumRange p (fun l => f g0 c l))
    + sumByGroup rest (g0 + 1) f

theorem sum_locate_eq_sumByGroup (pa : List (Nat × Nat)) (hp : ∀ pr ∈ pa, 1 ≤ pr.1)
    (g0 : Nat) (f : Nat → Nat → Nat → Int) :
    sumRange (totalVerts pa) (fun u =>
      let t := locate pa u; f (g0 + t.1) t.2.1 t.2.2) =
    sumByGroup pa g0 f := by
  induction pa generalizing g0 with
  | nil => simp [totalVerts, sumRange, sumByGroup]
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      simp only [totalVerts, sumByGroup]
      rw [sumRange_append]
      congr 1
      · rw [sumRange_mul_blocks]
        apply sumRange_congr; intro c hc
        apply sumRange_congr; intro l hl
        have hlt : c * p + l < p * a := by
          have hmul : (c + 1) * p ≤ a * p := Nat.mul_le_mul_right p hc
          rw [Nat.add_mul, Nat.one_mul] at hmul
          rw [Nat.mul_comm p a]
          omega
        have hp0 : 0 < p := hp (p, a) (by simp)
        have hdiv : (c * p + l) / p = c := by
          rw [Nat.mul_comm c p, Nat.mul_add_div hp0, Nat.div_eq_of_lt hl, Nat.add_zero]
        have hmod : (c * p + l) % p = l := by
          rw [Nat.mul_comm c p, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
        simp [locate, hlt, hdiv, hmod]
      · have hstep : sumRange (totalVerts rest) (fun u =>
            let t := locate ((p, a) :: rest) (p * a + u); f (g0 + t.1) t.2.1 t.2.2) =
          sumRange (totalVerts rest) (fun u =>
            let t := locate rest u; f ((g0 + 1) + t.1) t.2.1 t.2.2) := by
          apply sumRange_congr; intro u _
          have hnot : ¬ (p * a + u < p * a) := by omega
          simp only [locate, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
          have : g0 + ((locate rest u).1 + 1) = g0 + 1 + (locate rest u).1 := by omega
          rw [this]
        rw [hstep, ih (fun pr h => hp pr (by simp [h])) (g0 + 1)]

def helmert (j i : Nat) : Int :=
  if i < j then 1 else if i == j then -(j : Int) else 0

theorem sumRange_helmert (m j : Nat) (hj : j < m) :
    sumRange m (helmert j) = 0 := by
  have h1 : ∀ k, j < k → sumRange k (helmert j) = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k = j
      · subst he
        simp only [sumRange]
        have hones : ∀ n, n ≤ k → sumRange n (helmert k) = (n : Int) := by
          intro n hn
          induction n with
          | zero => simp [sumRange]
          | succ n ihn =>
            have hlt : n < k := by omega
            simp only [sumRange, ihn (by omega), helmert, hlt, ↓reduceIte]
            omega
        rw [hones k (Nat.le_refl k)]
        simp [helmert]; omega
      · have hlt : ¬ (k < j) := by omega
        have hne : (k == j) = false := by simp [he]
        simp only [sumRange, ih (by omega), helmert, hlt, hne, Bool.false_eq_true, ↓reduceIte]
        omega
  exact h1 m hj

theorem helmert_orth (m j1 j2 : Nat) (h12 : j1 < j2) (h2 : j2 < m) :
    sumRange m (fun i => helmert j1 i * helmert j2 i) = 0 := by
  have hrew : ∀ i, i < m → helmert j1 i * helmert j2 i = helmert j1 i := by
    intro i _
    simp only [helmert]
    by_cases hlt : i < j1
    · simp [hlt, Nat.lt_trans hlt h12]
    · by_cases he : i = j1
      · subst he; simp [h12]
      · have hne : (i == j1) = false := by simp [he]
        simp [hlt, hne]
  rw [sumRange_congr m _ _ hrew, sumRange_helmert m j1 (Nat.lt_trans h12 h2)]

theorem sumByGroup_zero (pa : List (Nat × Nat)) (g0 : Nat)
    (f : Nat → Nat → Nat → Int) (h : ∀ g c l, f g c l = 0) :
    sumByGroup pa g0 f = 0 := by
  induction pa generalizing g0 with
  | nil => rfl
  | cons hd rest ih =>
    cases hd
    simp only [sumByGroup, ih (g0 + 1), Int.add_zero]
    rw [sumRange_congr _ _ (fun _ => 0) (fun c _ => by
      rw [sumRange_congr _ _ (fun _ => 0) (fun l _ => h g0 c l), sumRange_zero]),
      sumRange_zero]

theorem sumByGroup_single_group (pa : List (Nat × Nat)) (g0 g : Nat)
    (hg0 : g0 ≤ g) (hg : g < g0 + pa.length)
    (f : Nat → Nat → Nat → Int)
    (hzero : ∀ gx c l, gx ≠ g → f gx c l = 0) :
    sumByGroup pa g0 f =
      sumRange (pa[g - g0]'(by omega)).2 (fun c =>
        sumRange (pa[g - g0]'(by omega)).1 (fun l => f g c l)) := by
  induction pa generalizing g0 with
  | nil => simp at hg; omega
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      simp only [sumByGroup]
      by_cases he : g0 = g
      · subst he
        have hrest0 : sumByGroup rest (g0 + 1) f = 0 := by
          have aux : ∀ (l : List (Nat × Nat)) (k : Nat), g0 < k → sumByGroup l k f = 0 := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons lh lt lih =>
              intro k hk; cases lh
              simp only [sumByGroup, lih (k + 1) (by omega), Int.add_zero]
              rw [sumRange_congr _ _ (fun _ => 0) (fun c _ => by
                rw [sumRange_congr _ _ (fun _ => 0) (fun l _ => hzero k c l (by omega)), sumRange_zero]),
                sumRange_zero]
          exact aux rest (g0 + 1) (by omega)
        rw [hrest0, Int.add_zero]
        simp
      · have hhead0 : sumRange a (fun c => sumRange p (fun l => f g0 c l)) = 0 := by
          rw [sumRange_congr _ _ (fun _ => 0) (fun c _ => by
            rw [sumRange_congr _ _ (fun _ => 0) (fun l _ => hzero g0 c l he), sumRange_zero]),
            sumRange_zero]
        rw [hhead0, Int.zero_add, ih (g0 + 1) (by omega) (by simp at hg; omega)]
        have hsub : g - g0 = (g - (g0 + 1)) + 1 := by omega
        simp only [hsub, List.getElem_cons_succ]

def intraVec (pa : List (Nat × Nat)) (g c j : Nat) (u : Nat) : Int :=
  let t := locate pa u
  if t.1 == g && t.2.1 == c then helmert j t.2.2 else 0

def interVec (pa : List (Nat × Nat)) (g j : Nat) (u : Nat) : Int :=
  let t := locate pa u
  if t.1 == g then helmert j t.2.1 else 0

def quotVec (paInt : List (Int × Int)) (pa : List (Nat × Nat)) (r : Int) (u : Nat) : Int :=
  prodPExcept r paInt (locate pa u).1

theorem intraVec_isEigen (pa : List (Nat × Nat)) (hp : ∀ pr ∈ pa, 1 ≤ pr.1)
    (g c j : Nat) (hg : g < pa.length) (hc : c < (pa[g]'hg).2) (hj : j < (pa[g]'hg).1) :
    ∀ u < totalVerts pa, matVec pa (intraVec pa g c j) u = (-2) * intraVec pa g c j u := by
  intro u hu
  rw [matVec_eq pa _ u hu]
  have htot : sumRange (totalVerts pa) (intraVec pa g c j) = 0 := by
    have h := sum_locate_eq_sumByGroup pa hp 0
      (fun gx cx lx => if gx == g && cx == c then helmert j lx else 0)
    simp only [Nat.zero_add] at h
    change sumRange (totalVerts pa) (fun u =>
      let t := locate pa u; if t.1 == g && t.2.1 == c then helmert j t.2.2 else 0) = 0
    rw [h, sumByGroup_single_group pa 0 g (Nat.zero_le g) (by omega) _
      (fun gx cx lx hne => by simp [hne])]
    simp only [Nat.sub_zero]
    rw [sumRange_congr _ _ (fun _ => 0) (fun cx _ => by
      by_cases he : cx = c
      · subst he; simp [sumRange_helmert _ j hj]
      · simp [he, sumRange_zero]), sumRange_zero]
  have hpart : sumRange (totalVerts pa)
      (fun w => if samePart pa u w then intraVec pa g c j w else 0) = 0 := by
    let gu := (locate pa u).1
    let cu := (locate pa u).2.1
    have hrew : (fun w => if samePart pa u w then intraVec pa g c j w else 0) =
        (fun w => let t := locate pa w;
          if gu == t.1 && cu == t.2.1 && (t.1 == g && t.2.1 == c) then helmert j t.2.2 else 0) := by
      funext w
      change (if (gu == (locate pa w).1 && cu == (locate pa w).2.1) = true then
          (if (locate pa w).1 == g && (locate pa w).2.1 == c then helmert j (locate pa w).2.2 else 0)
          else 0) = _
      by_cases h1 : (gu == (locate pa w).1 && cu == (locate pa w).2.1) = true
      · simp [h1]
      · simp [h1]
    rw [hrew]
    have h := sum_locate_eq_sumByGroup pa hp 0
      (fun gx cx lx => if gu == gx && cu == cx && (gx == g && cx == c) then helmert j lx else 0)
    simp only [Nat.zero_add] at h
    rw [h]
    by_cases hgc : gu = g ∧ cu = c
    · rcases hgc with ⟨hgu, hcu⟩
      rw [sumByGroup_single_group pa 0 g (Nat.zero_le g) (by omega) _
        (fun gx cx lx hne => by simp [hne])]
      simp only [Nat.sub_zero]
      rw [sumRange_congr _ _ (fun _ => 0) (fun cx _ => by
        by_cases he : cx = c
        · subst he; simp [hgu, hcu, sumRange_helmert _ j hj]
        · simp [hgu, hcu, he, sumRange_zero]), sumRange_zero]
    · rw [sumByGroup_zero pa 0 _ (fun gx cx lx => by
        by_cases h1 : gx = g ∧ cx = c
        · rcases h1 with ⟨hgx, hcx⟩
          subst hgx; subst hcx
          have hf : (gu == gx && cu == cx) = false := by
            by_cases hgu : gu = gx
            · have hcu : cu ≠ cx := fun hh => hgc ⟨hgu, hh⟩
              simp [hgu, hcu]
            · simp [hgu]
          simp [hf]
        · have hf : (gx == g && cx == c) = false := by
            by_cases hgx : gx = g
            · have hcx : cx ≠ c := fun hh => h1 ⟨hgx, hh⟩
              simp [hgx, hcx]
            · simp [hgx]
          simp [hf])]
  rw [htot, hpart]; omega

theorem interVec_isEigen (pa : List (Nat × Nat)) (hp : ∀ pr ∈ pa, 1 ≤ pr.1)
    (g j : Nat) (hg : g < pa.length) (hj : j < (pa[g]'hg).2) :
    ∀ u < totalVerts pa,
      matVec pa (interVec pa g j) u = ((pa[g]'hg).1 : Int) * interVec pa g j u - 2 * interVec pa g j u := by
  intro u hu
  rw [matVec_eq pa _ u hu]
  have htot : sumRange (totalVerts pa) (interVec pa g j) = 0 := by
    have h := sum_locate_eq_sumByGroup pa hp 0
      (fun gx cx _ => if gx == g then helmert j cx else 0)
    simp only [Nat.zero_add] at h
    change sumRange (totalVerts pa) (fun u =>
      let t := locate pa u; if t.1 == g then helmert j t.2.1 else 0) = 0
    rw [h, sumByGroup_single_group pa 0 g (Nat.zero_le g) (by omega) _
      (fun gx cx lx hne => by simp [hne])]
    simp only [Nat.sub_zero]
    rw [sumRange_congr _ _ (fun cx => ((pa[g]'hg).1 : Int) * helmert j cx) (fun cx _ => by
      simp [sumRange_const])]
    rw [sumRange_mul_left, sumRange_helmert _ j hj, Int.mul_zero]
  have hpart : sumRange (totalVerts pa)
      (fun w => if samePart pa u w then interVec pa g j w else 0) =
      ((pa[g]'hg).1 : Int) * interVec pa g j u := by
    let gu := (locate pa u).1
    let cu := (locate pa u).2.1
    have hgu_lt : gu < pa.length := locate_g_lt pa u hp hu
    have hcu_lt : cu < (pa[gu]'hgu_lt).2 := locate_c_lt pa u hp hu
    have hrew : (fun w => if samePart pa u w then interVec pa g j w else 0) =
        (fun w => let t := locate pa w;
          if gu == t.1 && cu == t.2.1 then (if t.1 == g then helmert j t.2.1 else 0) else 0) := by
      funext w
      change (if (gu == (locate pa w).1 && cu == (locate pa w).2.1) = true then
          (if (locate pa w).1 == g then helmert j (locate pa w).2.1 else 0) else 0) =
        (if (gu == (locate pa w).1 && cu == (locate pa w).2.1) = true then
          (if (locate pa w).1 == g then helmert j (locate pa w).2.1 else 0) else 0)
      rfl
    rw [hrew]
    have h := sum_locate_eq_sumByGroup pa hp 0
      (fun gx cx _ => if gu == gx && cu == cx then (if gx == g then helmert j cx else 0) else 0)
    simp only [Nat.zero_add] at h
    rw [h, sumByGroup_single_group pa 0 gu (Nat.zero_le gu) (by omega) _
      (fun gx cx lx hne => by simp [show (gu == gx) = false by simp [Ne.symm hne]])]
    simp only [Nat.sub_zero]
    by_cases he : gu = g
    · subst he
      change sumRange (pa[gu]'hgu_lt).2 (fun c =>
          sumRange (pa[gu]'hgu_lt).1 (fun _ => if (gu == gu && cu == c) = true then
            (if (gu == gu) = true then helmert j c else 0) else 0)) =
          ((pa[gu]'hgu_lt).1 : Int) * (if (gu == gu) = true then helmert j cu else 0)
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
      rw [sumRange_congr _ _ (fun c => if c == cu then ((pa[gu]'hgu_lt).1 : Int) * helmert j cu else 0)
        (fun c _ => by
          by_cases hc : c = cu
          · subst hc; simp [sumRange_const]
          · have h1 : (cu == c) = false := by simp [Ne.symm hc]
            have h2 : (c == cu) = false := by simp [hc]
            simp [h1, h2, sumRange_zero])]
      exact sumRange_single _ cu _ hcu_lt
    · have hf : (gu == g) = false := by simp [he]
      change sumRange (pa[gu]'hgu_lt).2 (fun c =>
          sumRange (pa[gu]'hgu_lt).1 (fun _ => if (gu == gu && cu == c) = true then
            (if (gu == g) = true then helmert j c else 0) else 0)) =
          ((pa[g]'hg).1 : Int) * (if (gu == g) = true then helmert j cu else 0)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      rw [sumRange_congr _ _ (fun _ => 0) (fun c _ => by
        rw [sumRange_congr _ _ (fun _ => 0) (fun _ _ => by simp), sumRange_zero]), sumRange_zero]
  rw [htot, hpart]; omega

def toNatPA (pa : List (Int × Int)) : List (Nat × Nat) :=
  pa.map (fun (p, a) => (p.toNat, a.toNat))

theorem sumByGroup_toNatPA_quot (pa : List (Int × Int)) (g0 : Nat) (r : Int)
    (hpos : ∀ pr ∈ pa, 0 ≤ pr.1 ∧ 0 ≤ pr.2) :
    sumByGroup (toNatPA pa) g0 (fun g _ _ => prodPExcept r pa (g - g0)) = sumTerm r pa := by
  induction pa generalizing g0 with
  | nil => simp [toNatPA, sumByGroup, sumTerm]
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      have ⟨hp0, ha0⟩ := hpos (p, a) (by simp)
      simp only [toNatPA, List.map_cons, sumByGroup, sumRange_const, sumTerm]
      have hfst : ((p.toNat : Int)) = p := Int.toNat_of_nonneg hp0
      have hsnd : ((a.toNat : Int)) = a := Int.toNat_of_nonneg ha0
      simp only [Nat.sub_self, prodPExcept, hfst, hsnd]
      have hrest : sumByGroup (toNatPA rest) (g0 + 1)
          (fun g _ _ => prodPExcept r ((p, a) :: rest) (g - g0)) =
          (r - p) * sumTerm r rest := by
        have hrew : ∀ (l : List (Nat × Nat)) (k : Nat), g0 + 1 ≤ k →
            sumByGroup l k (fun g _ _ => prodPExcept r ((p, a) :: rest) (g - g0)) =
            (r - p) * sumByGroup l k (fun g _ _ => prodPExcept r rest (g - (g0 + 1))) := by
          intro l; induction l with
          | nil => intro _ _; simp [sumByGroup]
          | cons lh lt lih =>
            cases lh with
            | mk lp la =>
              intro k hk
              simp only [sumByGroup, sumRange_const, Int.mul_add]
              congr 1
              · have hsub : k - g0 = (k - (g0 + 1)) + 1 := by omega
                rw [hsub, prodPExcept]
                ac_rfl
              · exact lih (k + 1) (by omega)
        change sumByGroup (toNatPA rest) (g0 + 1)
            (fun g _ _ => prodPExcept r ((p, a) :: rest) (g - g0)) = (r - p) * sumTerm r rest
        rw [hrew (toNatPA rest) (g0 + 1) (Nat.le_refl _),
            ih (g0 + 1) (fun pr h => hpos pr (by simp [h]))]
      change a * (p * prodP r rest) +
          sumByGroup (toNatPA rest) (g0 + 1) (fun g _ _ => prodPExcept r ((p, a) :: rest) (g - g0)) =
        a * p * prodP r rest + (r - p) * sumTerm r rest
      rw [hrest, ← Int.mul_assoc]

theorem quotVec_isEigen (pa : List (Int × Int)) (rs : List Int)
    (hpos : ∀ pr ∈ pa, 1 ≤ pr.1 ∧ 1 ≤ pr.2)
    (hPhi : ∀ x : Int, Phi x pa = prodSub x rs)
    (r : Int) (hr : r ∈ rs) :
    ∀ u < totalVerts (toNatPA pa),
      matVec (toNatPA pa) (quotVec pa (toNatPA pa) r) u =
        (r - 2) * quotVec pa (toNatPA pa) r u := by
  intro u hu
  let paN := toNatPA pa
  have hpN : ∀ pr ∈ paN, 1 ≤ pr.1 := by
    intro pr hpr; rcases List.mem_map.mp hpr with ⟨o, ho, he⟩; rw [← he]; dsimp only
    have := (hpos o ho).1; omega
  rw [matVec_eq paN _ u hu]
  have htot : sumRange (totalVerts paN) (quotVec pa paN r) = prodP r pa := by
    have h := sum_locate_eq_sumByGroup paN hpN 0 (fun g _ _ => prodPExcept r pa (g - 0))
    simp only [Nat.zero_add, Nat.sub_zero] at h
    change sumRange (totalVerts paN) (fun u =>
      let t := locate paN u; prodPExcept r pa t.1) = prodP r pa
    rw [h]
    have hq := sumByGroup_toNatPA_quot pa 0 r (fun pr hpr =>
      let ⟨h1, h2⟩ := hpos pr hpr; ⟨by omega, by omega⟩)
    simp only [Nat.sub_zero] at hq
    rw [show paN = toNatPA pa from rfl, hq]
    have hroot : prodSub r rs = 0 := by
      have aux : ∀ l : List Int, r ∈ l → prodSub r l = 0 := by
        intro l hm; induction l with
        | nil => cases hm
        | cons x xs ih =>
          simp at hm
          rcases hm with rfl | hm'
          · simp [prodSub]
          · simp [prodSub, ih hm']
      exact aux rs hr
    have hph := hPhi r
    simp only [Phi, hroot] at hph
    omega
  let gu := (locate paN u).1
  let cu := (locate paN u).2.1
  have hgu_lt : gu < paN.length := locate_g_lt paN u hpN hu
  have hgu_lt' : gu < pa.length := by simpa [paN, toNatPA] using hgu_lt
  have hcu_lt : cu < (paN[gu]'hgu_lt).2 := locate_c_lt paN u hpN hu
  have hpart : sumRange (totalVerts paN)
      (fun w => if samePart paN u w then quotVec pa paN r w else 0) =
      (pa[gu]'hgu_lt').1 * prodPExcept r pa gu := by
    have hrew : (fun w => if samePart paN u w then quotVec pa paN r w else 0) =
        (fun w => let t := locate paN w;
          if gu == t.1 && cu == t.2.1 then prodPExcept r pa t.1 else 0) := by
      funext w
      change (if (gu == (locate paN w).1 && cu == (locate paN w).2.1) = true then
          prodPExcept r pa (locate paN w).1 else 0) =
        (if (gu == (locate paN w).1 && cu == (locate paN w).2.1) = true then
          prodPExcept r pa (locate paN w).1 else 0)
      rfl
    rw [hrew]
    have h := sum_locate_eq_sumByGroup paN hpN 0
      (fun gx cx _ => if gu == gx && cu == cx then prodPExcept r pa gx else 0)
    simp only [Nat.zero_add] at h
    rw [h, sumByGroup_single_group paN 0 gu (Nat.zero_le gu) (by omega) _
      (fun gx cx lx hne => by simp [show (gu == gx) = false by simp [Ne.symm hne]])]
    simp only [Nat.sub_zero]
    rw [sumRange_congr _ _ (fun cx => if cx == cu then ((paN[gu]'hgu_lt).1 : Int) * prodPExcept r pa gu else 0)
      (fun cx _ => by
        by_cases hc : cx = cu
        · subst hc; simp [sumRange_const]
        · have h1 : (cu == cx) = false := by simp [Ne.symm hc]
          have h2 : (cx == cu) = false := by simp [hc]
          simp [h1, h2, sumRange_zero])]
    rw [sumRange_single _ cu _ hcu_lt]
    have hgetp : ((paN[gu]'hgu_lt).1 : Int) = (pa[gu]'hgu_lt').1 := by
      have hp1 : 0 ≤ (pa[gu]'hgu_lt').1 := by
        have := (hpos (pa[gu]'hgu_lt') (List.getElem_mem hgu_lt')).1; omega
      simpa [paN, toNatPA] using Int.toNat_of_nonneg hp1
    rw [hgetp]
  rw [htot, hpart]
  change prodP r pa + (pa[gu]'hgu_lt').1 * prodPExcept r pa gu - 2 * prodPExcept r pa gu =
    (r - 2) * prodPExcept r pa gu
  rw [(prodP_mul_except r pa gu hgu_lt').symm, ← Int.add_mul, ← Int.sub_mul]
  congr 1; omega

-- Assemble the complete list of n = totalVerts (toNatPA pa) eigenpairs
def intraListForPart (paN : List (Nat × Nat)) (g c p : Nat) : List (Int × (Nat → Int)) :=
  (List.range (p - 1)).map (fun i => (-2, intraVec paN g c (i + 1)))

def intraListForGroup (paN : List (Nat × Nat)) (g p a : Nat) : List (Int × (Nat → Int)) :=
  (List.range a).flatMap (fun c => intraListForPart paN g c p)

def intraListAux (paN : List (Nat × Nat)) (g0 : Nat) : List (Nat × Nat) → List (Int × (Nat → Int))
  | [] => []
  | (p, a) :: rest => intraListForGroup paN g0 p a ++ intraListAux paN (g0 + 1) rest

def interListForGroup (paN : List (Nat × Nat)) (g p a : Nat) : List (Int × (Nat → Int)) :=
  (List.range (a - 1)).map (fun i => ((p : Int) - 2, interVec paN g (i + 1)))

def interListAux (paN : List (Nat × Nat)) (g0 : Nat) : List (Nat × Nat) → List (Int × (Nat → Int))
  | [] => []
  | (p, a) :: rest => interListForGroup paN g0 p a ++ interListAux paN (g0 + 1) rest

def quotList (pa : List (Int × Int)) (paN : List (Nat × Nat)) (rs : List Int) : List (Int × (Nat → Int)) :=
  rs.map (fun r => (r - 2, quotVec pa paN r))

def eigenList (pa : List (Int × Int)) (rs : List Int) : List (Int × (Nat → Int)) :=
  let paN := toNatPA pa
  intraListAux paN 0 paN ++ interListAux paN 0 paN ++ quotList pa paN rs

theorem intraListAux_length (paN : List (Nat × Nat)) (g0 : Nat) (l : List (Nat × Nat))
    (hp : ∀ pr ∈ l, 1 ≤ pr.1) :
    (intraListAux paN g0 l).length + totalParts l = totalVerts l := by
  induction l generalizing g0 with
  | nil => simp [intraListAux, totalParts, totalVerts]
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      have hp1 : 1 ≤ p := hp (p, a) (by simp)
      simp only [intraListAux, List.length_append, totalParts, totalVerts]
      have hgrp : (intraListForGroup paN g0 p a).length = (p - 1) * a := by
        simp only [intraListForGroup, intraListForPart, List.length_flatMap,
          List.length_map, List.length_range]
        have hsum_const : ∀ xs : List Nat, (xs.map (fun _ => p - 1)).sum = (p - 1) * xs.length := by
          intro xs; induction xs with
          | nil => simp
          | cons _ xr xih => simp [xih, Nat.mul_succ, Nat.add_comm]
        change ((List.range a).map (fun _ => p - 1)).sum = (p - 1) * a
        rw [hsum_const, List.length_range]
      rw [hgrp]
      have hih := ih (g0 + 1) (fun pr h => hp pr (by simp [h]))
      have hp_eq : (p - 1) * a + a = p * a := by
        calc (p - 1) * a + a = (p - 1 + 1) * a := by rw [Nat.add_mul, Nat.one_mul]
          _ = p * a := by congr 1; omega
      omega

theorem interListAux_length (paN : List (Nat × Nat)) (g0 : Nat) (l : List (Nat × Nat))
    (ha : ∀ pr ∈ l, 1 ≤ pr.2) :
    (interListAux paN g0 l).length + l.length = totalParts l := by
  induction l generalizing g0 with
  | nil => simp [interListAux, totalParts]
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      have ha1 : 1 ≤ a := ha (p, a) (by simp)
      simp only [interListAux, interListForGroup, List.length_append, List.length_map,
        List.length_range, List.length_cons, totalParts]
      have hih := ih (g0 + 1) (fun pr h => ha pr (by simp [h]))
      omega

theorem eigenList_length (pa : List (Int × Int)) (rs : List Int)
    (hpos : ∀ pr ∈ pa, 1 ≤ pr.1 ∧ 1 ≤ pr.2)
    (hrlen : rs.length = pa.length) :
    (eigenList pa rs).length = totalVerts (toNatPA pa) := by
  let paN := toNatPA pa
  have hpN : ∀ pr ∈ paN, 1 ≤ pr.1 := by
    intro pr hpr; rcases List.mem_map.mp hpr with ⟨o, ho, he⟩; rw [← he]; dsimp only
    have := (hpos o ho).1; omega
  have haN : ∀ pr ∈ paN, 1 ≤ pr.2 := by
    intro pr hpr; rcases List.mem_map.mp hpr with ⟨o, ho, he⟩; rw [← he]; dsimp only
    have := (hpos o ho).2; omega
  have h1 := intraListAux_length paN 0 paN hpN
  have h2 := interListAux_length paN 0 paN haN
  simp only [eigenList, List.length_append, quotList, List.length_map, hrlen]
  have hplen : paN.length = pa.length := by simp [paN, toNatPA]
  change (intraListAux paN 0 paN).length + (interListAux paN 0 paN).length + pa.length = totalVerts paN
  omega

theorem mem_intraListAux (paN : List (Nat × Nat)) (g0 : Nat) (l : List (Nat × Nat))
    (e : Int × (Nat → Int)) (h : e ∈ intraListAux paN g0 l) :
    ∃ (g c j : Nat) (hg : g - g0 < l.length),
      g0 ≤ g ∧ c < (l[g - g0]'hg).2 ∧ 1 ≤ j ∧ j < (l[g - g0]'hg).1 ∧
      e = (-2, intraVec paN g c j) := by
  induction l generalizing g0 with
  | nil => simp [intraListAux] at h
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      simp only [intraListAux, List.mem_append] at h
      rcases h with hhead | htail
      · simp only [intraListForGroup, intraListForPart, List.mem_flatMap, List.mem_range,
          List.mem_map] at hhead
        rcases hhead with ⟨c, hc, i, hi, he⟩
        exact ⟨g0, c, i + 1, by simp, Nat.le_refl _, by simpa using hc,
          by omega, by simp; omega, he.symm⟩
      · obtain ⟨g, c, j, hg, hge, hc, hj1, hjp, he⟩ := ih (g0 + 1) htail
        have hg' : g - g0 < ((p, a) :: rest).length := by simp; omega
        have hstep : g - g0 = (g - (g0 + 1)) + 1 := by omega
        refine ⟨g, c, j, hg', by omega, ?_, hj1, ?_, he⟩
        · simp [hstep]; exact hc
        · simp [hstep]; exact hjp

theorem mem_interListAux (paN : List (Nat × Nat)) (g0 : Nat) (l : List (Nat × Nat))
    (e : Int × (Nat → Int)) (h : e ∈ interListAux paN g0 l) :
    ∃ (g j : Nat) (hg : g - g0 < l.length),
      g0 ≤ g ∧ 1 ≤ j ∧ j < (l[g - g0]'hg).2 ∧
      e = (((l[g - g0]'hg).1 : Int) - 2, interVec paN g j) := by
  induction l generalizing g0 with
  | nil => simp [interListAux] at h
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      simp only [interListAux, List.mem_append] at h
      rcases h with hhead | htail
      · simp only [interListForGroup, List.mem_map, List.mem_range] at hhead
        rcases hhead with ⟨i, hi, he⟩
        exact ⟨g0, i + 1, by simp, Nat.le_refl _, by omega, by simp; omega, by simpa using he.symm⟩
      · obtain ⟨g, j, hg, hge, hj1, hja, he⟩ := ih (g0 + 1) htail
        have hg' : g - g0 < ((p, a) :: rest).length := by simp; omega
        have hstep : g - g0 = (g - (g0 + 1)) + 1 := by omega
        refine ⟨g, j, hg', by omega, hj1, ?_, ?_⟩
        · simp [hstep]; exact hja
        · simp [hstep]; exact he

theorem eigenList_isEigen (pa : List (Int × Int)) (rs : List Int)
    (hpos : ∀ pr ∈ pa, 1 ≤ pr.1 ∧ 1 ≤ pr.2)
    (hPhi : ∀ x : Int, Phi x pa = prodSub x rs) :
    ∀ e ∈ eigenList pa rs,
      ∀ u < totalVerts (toNatPA pa), matVec (toNatPA pa) e.2 u = e.1 * e.2 u := by
  let paN := toNatPA pa
  have hpN : ∀ pr ∈ paN, 1 ≤ pr.1 := by
    intro pr hpr; rcases List.mem_map.mp hpr with ⟨o, ho, he⟩; rw [← he]; dsimp only
    have := (hpos o ho).1; omega
  intro e he u hu
  simp only [eigenList, List.mem_append] at he
  rcases he with (h1 | h2) | h3
  · obtain ⟨g, c, j, hg, _, hc, _, hjp, rfl⟩ := mem_intraListAux paN 0 paN e h1
    exact intraVec_isEigen paN hpN g c j (by simpa using hg) (by simpa using hc) (by simpa using hjp) u hu
  · obtain ⟨g, j, hg, _, _, hja, rfl⟩ := mem_interListAux paN 0 paN e h2
    have := interVec_isEigen paN hpN g j (by simpa using hg) (by simpa using hja) u hu
    rw [Int.sub_mul]
    simpa using this
  · simp only [quotList, List.mem_map] at h3
    rcases h3 with ⟨r, hr, rfl⟩
    exact quotVec_isEigen pa rs hpos hPhi r hr u hu

theorem prodPExcept_ne_zero (r : Int) (pa : List (Int × Int)) (g : Nat)
    (hne : ∀ pr ∈ pa, r ≠ pr.1) : prodPExcept r pa g ≠ 0 := by
  have hprod : ∀ l : List (Int × Int), (∀ pr ∈ l, r ≠ pr.1) → prodP r l ≠ 0 := by
    intro l hl; induction l with
    | nil => simp [prodP]
    | cons hd rest ih =>
      cases hd with
      | mk p a =>
        simp only [prodP]
        exact Int.mul_ne_zero (fun h0 => hl (p, a) (by simp) (by omega))
          (ih (fun pr h => hl pr (by simp [h])))
  induction pa generalizing g with
  | nil => simp [prodPExcept]
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      cases g with
      | zero => exact hprod rest (fun pr h => hne pr (by simp [h]))
      | succ g' =>
        simp only [prodPExcept]
        exact Int.mul_ne_zero (fun h0 => hne (p, a) (by simp) (by omega))
          (ih g' (fun pr h => hne pr (by simp [h])))

theorem eigenList_nonzero (pa : List (Int × Int)) (rs : List Int)
    (hpos : ∀ pr ∈ pa, 1 ≤ pr.1 ∧ 1 ≤ pr.2)
    (hinter : interlacing pa rs) :
    ∀ e ∈ eigenList pa rs, ∃ u < totalVerts (toNatPA pa), e.2 u ≠ 0 := by
  let paN := toNatPA pa
  intro e he
  simp only [eigenList, List.mem_append] at he
  rcases he with (h1 | h2) | h3
  · obtain ⟨g, c, j, hg, _, hc, hj1, hjp, rfl⟩ := mem_intraListAux paN 0 paN e h1
    obtain ⟨u, hu, hloc⟩ := exists_vertex_in_group_part paN g c j
      (by simpa using hg) (by simpa using hc) (by simpa using hjp)
    refine ⟨u, hu, ?_⟩
    simp [intraVec, hloc, helmert]; omega
  · obtain ⟨g, j, hg, _, hj1, hja, rfl⟩ := mem_interListAux paN 0 paN e h2
    have hg' : g < paN.length := by simpa using hg
    have hp1 : 0 < (paN[g]'hg').1 := by
      have hm := List.getElem_mem hg'
      rcases List.mem_map.mp hm with ⟨o, ho, heq⟩
      have h1 := (hpos o ho).1
      rw [← heq]; dsimp only; omega
    obtain ⟨u, hu, hloc⟩ := exists_vertex_in_group_part paN g j 0 hg' (by simpa using hja) hp1
    refine ⟨u, hu, ?_⟩
    simp [interVec, hloc, helmert]; omega
  · simp only [quotList, List.mem_map] at h3
    rcases h3 with ⟨r, hr, rfl⟩
    have hlen : 0 < paN.length := by
      cases pa with
      | nil =>
        cases rs with
        | nil => cases hr
        | cons _ _ => exact hinter.elim
      | cons _ _ => simp [paN, toNatPA]
    have h0 := List.getElem_mem hlen
    rcases List.mem_map.mp h0 with ⟨o, ho, heq⟩
    have ⟨hp1, ha1⟩ := hpos o ho
    obtain ⟨u, hu, hloc⟩ := exists_vertex_in_group_part paN 0 0 0 hlen
      (by rw [← heq]; dsimp only; omega) (by rw [← heq]; dsimp only; omega)
    refine ⟨u, hu, ?_⟩
    change prodPExcept r pa (locate paN u).1 ≠ 0
    rw [hloc]
    exact prodPExcept_ne_zero r pa 0 (interlacing_r_ne_p pa rs hinter r hr)

theorem dot_intra_intra (paN : List (Nat × Nat)) (hp : ∀ pr ∈ paN, 1 ≤ pr.1)
    (g1 c1 j1 g2 c2 j2 : Nat)
    (hg1 : g1 < paN.length) (hc1 : c1 < (paN[g1]'hg1).2) (hj1 : j1 < (paN[g1]'hg1).1)
    (hg2 : g2 < paN.length) (hc2 : c2 < (paN[g2]'hg2).2) (hj2 : j2 < (paN[g2]'hg2).1)
    (hne : g1 ≠ g2 ∨ c1 ≠ c2 ∨ j1 ≠ j2) :
    dot (totalVerts paN) (intraVec paN g1 c1 j1) (intraVec paN g2 c2 j2) = 0 := by
  unfold dot
  have h := sum_locate_eq_sumByGroup paN hp 0 (fun gx cx lx =>
    (if gx == g1 && cx == c1 then helmert j1 lx else 0) *
    (if gx == g2 && cx == c2 then helmert j2 lx else 0))
  simp only [Nat.zero_add] at h
  change sumRange (totalVerts paN) (fun u =>
    let t := locate paN u;
    (if t.1 == g1 && t.2.1 == c1 then helmert j1 t.2.2 else 0) *
    (if t.1 == g2 && t.2.1 == c2 then helmert j2 t.2.2 else 0)) = 0
  rw [h]
  by_cases hgg : g1 = g2
  · subst hgg
    by_cases hcc : c1 = c2
    · subst hcc
      have hjj : j1 ≠ j2 := by rcases hne with h' | h' | h' <;> first | exact h' | exact absurd rfl h'
      rw [sumByGroup_single_group paN 0 g1 (Nat.zero_le _) (by omega) _
        (fun gx _ _ hne' => by simp [hne'])]
      simp only [Nat.sub_zero]
      rw [sumRange_congr _ _ (fun _ => 0) (fun cx _ => by
        by_cases he : cx = c1
        · subst he; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          by_cases hlt : j1 < j2
          · exact helmert_orth _ j1 j2 hlt hj2
          · have hgt : j2 < j1 := by omega
            rw [sumRange_congr _ _ (fun i => helmert j2 i * helmert j1 i)
              (fun i _ => Int.mul_comm _ _)]
            exact helmert_orth _ j2 j1 hgt hj1
        · simp [he, sumRange_zero]), sumRange_zero]
    · exact sumByGroup_zero paN 0 _ (fun gx cx _ => by
        by_cases h1 : gx = g1 ∧ cx = c1
        · rcases h1 with ⟨rfl, rfl⟩; simp [hcc]
        · have hf : (gx == g1 && cx == c1) = false := by
            by_cases hgx : gx = g1
            · have hcx : cx ≠ c1 := fun hh => h1 ⟨hgx, hh⟩
              simp [hgx, hcx]
            · simp [hgx]
          simp [hf])
  · exact sumByGroup_zero paN 0 _ (fun gx _ _ => by
      by_cases h1 : gx = g1
      · subst h1; simp [hgg]
      · simp [h1])

theorem dot_intra_const_on_parts (paN : List (Nat × Nat)) (hp : ∀ pr ∈ paN, 1 ≤ pr.1)
    (g c j : Nat) (hg : g < paN.length) (hc : c < (paN[g]'hg).2)
    (hj : j < (paN[g]'hg).1) (f : Nat → Nat → Int) :
    dot (totalVerts paN) (intraVec paN g c j) (fun u => let t := locate paN u; f t.1 t.2.1) = 0 := by
  unfold dot
  have h := sum_locate_eq_sumByGroup paN hp 0 (fun gx cx lx =>
    (if gx == g && cx == c then helmert j lx else 0) * f gx cx)
  simp only [Nat.zero_add] at h
  change sumRange (totalVerts paN) (fun u =>
    let t := locate paN u;
    (if t.1 == g && t.2.1 == c then helmert j t.2.2 else 0) * f t.1 t.2.1) = 0
  rw [h, sumByGroup_single_group paN 0 g (Nat.zero_le _) (by omega) _
    (fun gx _ _ hne' => by simp [hne'])]
  simp only [Nat.sub_zero]
  rw [sumRange_congr _ _ (fun _ => 0) (fun cx _ => by
    by_cases he : cx = c
    · subst he
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hcomm : sumRange (paN[g]'hg).1 (fun l => helmert j l * f g cx) =
          f g cx * sumRange (paN[g]'hg).1 (helmert j) := by
        rw [← sumRange_mul_left]; apply sumRange_congr; intro l _; exact Int.mul_comm _ _
      rw [hcomm, sumRange_helmert _ j hj, Int.mul_zero]
    · simp [he, sumRange_zero]), sumRange_zero]

theorem dot_inter_inter (paN : List (Nat × Nat)) (hp : ∀ pr ∈ paN, 1 ≤ pr.1)
    (g1 j1 g2 j2 : Nat)
    (hg1 : g1 < paN.length) (hj1 : j1 < (paN[g1]'hg1).2)
    (hg2 : g2 < paN.length) (hj2 : j2 < (paN[g2]'hg2).2)
    (hne : g1 ≠ g2 ∨ j1 ≠ j2) :
    dot (totalVerts paN) (interVec paN g1 j1) (interVec paN g2 j2) = 0 := by
  unfold dot
  have h := sum_locate_eq_sumByGroup paN hp 0 (fun gx cx _ =>
    (if gx == g1 then helmert j1 cx else 0) * (if gx == g2 then helmert j2 cx else 0))
  simp only [Nat.zero_add] at h
  change sumRange (totalVerts paN) (fun u =>
    let t := locate paN u;
    (if t.1 == g1 then helmert j1 t.2.1 else 0) *
    (if t.1 == g2 then helmert j2 t.2.1 else 0)) = 0
  rw [h]
  by_cases hgg : g1 = g2
  · subst hgg
    have hjj : j1 ≠ j2 := by rcases hne with h' | h' <;> first | exact h' | exact absurd rfl h'
    rw [sumByGroup_single_group paN 0 g1 (Nat.zero_le _) (by omega) _
      (fun gx _ _ hne' => by simp [hne'])]
    simp only [Nat.sub_zero]
    rw [sumRange_congr _ _ (fun cx => ((paN[g1]'hg1).1 : Int) * (helmert j1 cx * helmert j2 cx))
      (fun cx _ => by simp [sumRange_const])]
    rw [sumRange_mul_left]
    have h0 : sumRange (paN[g1]'hg1).2 (fun cx => helmert j1 cx * helmert j2 cx) = 0 := by
      by_cases hlt : j1 < j2
      · exact helmert_orth _ j1 j2 hlt hj2
      · have hgt : j2 < j1 := by omega
        rw [sumRange_congr _ _ (fun i => helmert j2 i * helmert j1 i)
          (fun i _ => Int.mul_comm _ _)]
        exact helmert_orth _ j2 j1 hgt hj1
    rw [h0, Int.mul_zero]
  · exact sumByGroup_zero paN 0 _ (fun gx _ _ => by
      by_cases h1 : gx = g1
      · subst h1; simp [hgg]
      · simp [h1])

theorem dot_inter_quot (pa : List (Int × Int)) (paN : List (Nat × Nat))
    (hp : ∀ pr ∈ paN, 1 ≤ pr.1) (g j : Nat) (hg : g < paN.length)
    (hj : j < (paN[g]'hg).2) (r : Int) :
    dot (totalVerts paN) (interVec paN g j) (quotVec pa paN r) = 0 := by
  unfold dot
  have h := sum_locate_eq_sumByGroup paN hp 0 (fun gx cx _ =>
    (if gx == g then helmert j cx else 0) * prodPExcept r pa gx)
  simp only [Nat.zero_add] at h
  change sumRange (totalVerts paN) (fun u =>
    let t := locate paN u;
    (if t.1 == g then helmert j t.2.1 else 0) * prodPExcept r pa t.1) = 0
  rw [h, sumByGroup_single_group paN 0 g (Nat.zero_le _) (by omega) _
    (fun gx _ _ hne' => by simp [hne'])]
  simp only [Nat.sub_zero]
  rw [sumRange_congr _ _ (fun cx => ((paN[g]'hg).1 : Int) * prodPExcept r pa g * helmert j cx)
    (fun cx _ => by
      simp only [beq_self_eq_true, ↓reduceIte, sumRange_const]
      ac_rfl)]
  rw [sumRange_mul_left, sumRange_helmert _ j hj, Int.mul_zero]

theorem pairwise_intraListForPart (paN : List (Nat × Nat)) (hp : ∀ pr ∈ paN, 1 ≤ pr.1)
    (g c p : Nat) (hg : g < paN.length) (hc : c < (paN[g]'hg).2)
    (hpeq : p = (paN[g]'hg).1) :
    (intraListForPart paN g c p).Pairwise (fun e1 e2 => dot (totalVerts paN) e1.2 e2.2 = 0) := by
  unfold intraListForPart
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem (fun {i1 i2} hi1 hi2 hlt => by
    have h1 := List.mem_range.mp hi1
    have h2 := List.mem_range.mp hi2
    exact dot_intra_intra paN hp g c (i1 + 1) g c (i2 + 1)
      hg hc (by omega) hg hc (by omega) (Or.inr (Or.inr (by omega))))

theorem pairwise_intraListForGroup (paN : List (Nat × Nat)) (hp : ∀ pr ∈ paN, 1 ≤ pr.1)
    (g p a : Nat) (hg : g < paN.length)
    (hpeq : p = (paN[g]'hg).1) (haeq : a = (paN[g]'hg).2) :
    (intraListForGroup paN g p a).Pairwise (fun e1 e2 => dot (totalVerts paN) e1.2 e2.2 = 0) := by
  unfold intraListForGroup
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro c hc
    have hc' := List.mem_range.mp hc
    exact pairwise_intraListForPart paN hp g c p hg (by omega) hpeq
  · exact (List.pairwise_lt_range.imp (fun h => Nat.ne_of_lt h)).imp_of_mem
      (fun {c1 c2} hc1 hc2 hne e1 he1 e2 he2 => by
        have h1 := List.mem_range.mp hc1
        have h2 := List.mem_range.mp hc2
        simp only [intraListForPart, List.mem_map, List.mem_range] at he1 he2
        rcases he1 with ⟨i1, hi1, rfl⟩
        rcases he2 with ⟨i2, hi2, rfl⟩
        exact dot_intra_intra paN hp g c1 (i1 + 1) g c2 (i2 + 1)
          hg (by omega) (by omega) hg (by omega) (by omega) (Or.inr (Or.inl hne)))

theorem pairwise_intraListAux (paN : List (Nat × Nat)) (hp : ∀ pr ∈ paN, 1 ≤ pr.1)
    (g0 : Nat) (l : List (Nat × Nat))
    (hmatch : ∀ g (hg : g < l.length),
      ∃ hlt : g0 + g < paN.length, paN[g0 + g]'hlt = l[g]'hg) :
    (intraListAux paN g0 l).Pairwise (fun e1 e2 => dot (totalVerts paN) e1.2 e2.2 = 0) := by
  induction l generalizing g0 with
  | nil => simp [intraListAux]
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      have ⟨h0lt, h0eq⟩ := hmatch 0 (by simp)
      have h0lt' : g0 < paN.length := by omega
      have h0eq' : paN[g0]'h0lt' = (p, a) := by simpa using h0eq
      simp only [intraListAux]
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact pairwise_intraListForGroup paN hp g0 p a h0lt'
          (congrArg Prod.fst h0eq').symm (congrArg Prod.snd h0eq').symm
      · exact ih (g0 + 1) (fun g hg => by
          have ⟨hlt, heq⟩ := hmatch (g + 1) (by simp [hg])
          refine ⟨by omega, ?_⟩
          have : (g0 + 1) + g = g0 + (g + 1) := by omega
          simpa [this] using heq)
      · intro e1 he1 e2 he2
        simp only [intraListForGroup, intraListForPart, List.mem_flatMap, List.mem_range,
          List.mem_map] at he1
        rcases he1 with ⟨c1, hc1, i1, hi1, rfl⟩
        obtain ⟨g2, c2, j2, hg2, hge2, hc2, _, hjp2, rfl⟩ := mem_intraListAux paN (g0 + 1) rest e2 he2
        have ⟨h2lt, h2eq⟩ := hmatch (g2 - (g0 + 1) + 1) (by simp; exact hg2)
        have hidx : g0 + (g2 - (g0 + 1) + 1) = g2 := by omega
        have h2lt' : g2 < paN.length := by omega
        have h2eq' : paN[g2]'h2lt' = rest[g2 - (g0 + 1)]'hg2 := by simpa [hidx] using h2eq
        exact dot_intra_intra paN hp g0 c1 (i1 + 1) g2 c2 j2
          h0lt' (by rw [h0eq']; exact hc1) (by rw [h0eq']; omega)
          h2lt' (by rw [h2eq']; exact hc2) (by rw [h2eq']; exact hjp2)
          (Or.inl (by omega))

theorem pairwise_interListForGroup (paN : List (Nat × Nat)) (hp : ∀ pr ∈ paN, 1 ≤ pr.1)
    (g p a : Nat) (hg : g < paN.length) (haeq : a = (paN[g]'hg).2) :
    (interListForGroup paN g p a).Pairwise (fun e1 e2 => dot (totalVerts paN) e1.2 e2.2 = 0) := by
  unfold interListForGroup
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem (fun {i1 i2} hi1 hi2 hlt => by
    have h1 := List.mem_range.mp hi1
    have h2 := List.mem_range.mp hi2
    exact dot_inter_inter paN hp g (i1 + 1) g (i2 + 1) hg (by omega) hg (by omega)
      (Or.inr (by omega)))

theorem pairwise_interListAux (paN : List (Nat × Nat)) (hp : ∀ pr ∈ paN, 1 ≤ pr.1)
    (g0 : Nat) (l : List (Nat × Nat))
    (hmatch : ∀ g (hg : g < l.length),
      ∃ hlt : g0 + g < paN.length, paN[g0 + g]'hlt = l[g]'hg) :
    (interListAux paN g0 l).Pairwise (fun e1 e2 => dot (totalVerts paN) e1.2 e2.2 = 0) := by
  induction l generalizing g0 with
  | nil => simp [interListAux]
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      have ⟨h0lt, h0eq⟩ := hmatch 0 (by simp)
      have h0lt' : g0 < paN.length := by omega
      have h0eq' : paN[g0]'h0lt' = (p, a) := by simpa using h0eq
      simp only [interListAux]
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact pairwise_interListForGroup paN hp g0 p a h0lt' (congrArg Prod.snd h0eq').symm
      · exact ih (g0 + 1) (fun g hg => by
          have ⟨hlt, heq⟩ := hmatch (g + 1) (by simp [hg])
          refine ⟨by omega, ?_⟩
          have : (g0 + 1) + g = g0 + (g + 1) := by omega
          simpa [this] using heq)
      · intro e1 he1 e2 he2
        simp only [interListForGroup, List.mem_map, List.mem_range] at he1
        rcases he1 with ⟨i1, hi1, rfl⟩
        obtain ⟨g2, j2, hg2, hge2, _, hja2, rfl⟩ := mem_interListAux paN (g0 + 1) rest e2 he2
        have ⟨h2lt, h2eq⟩ := hmatch (g2 - (g0 + 1) + 1) (by simp; exact hg2)
        have hidx : g0 + (g2 - (g0 + 1) + 1) = g2 := by omega
        have h2lt' : g2 < paN.length := by omega
        have h2eq' : paN[g2]'h2lt' = rest[g2 - (g0 + 1)]'hg2 := by simpa [hidx] using h2eq
        exact dot_inter_inter paN hp g0 (i1 + 1) g2 j2
          h0lt' (by rw [h0eq']; omega)
          h2lt' (by rw [h2eq']; exact hja2)
          (Or.inl (by omega))

theorem eigenList_pairwise_orth (pa : List (Int × Int)) (rs : List Int)
    (hpos : ∀ pr ∈ pa, 1 ≤ pr.1 ∧ 1 ≤ pr.2)
    (hinter : interlacing pa rs)
    (hPhi : ∀ x : Int, Phi x pa = prodSub x rs) :
    (eigenList pa rs).Pairwise (fun e1 e2 => dot (totalVerts (toNatPA pa)) e1.2 e2.2 = 0) := by
  let paN := toNatPA pa
  have hpN : ∀ pr ∈ paN, 1 ≤ pr.1 := by
    intro pr hpr; rcases List.mem_map.mp hpr with ⟨o, ho, he⟩; rw [← he]; dsimp only
    have := (hpos o ho).1; omega
  have hmatch : ∀ g (hg : g < paN.length), ∃ hlt : 0 + g < paN.length, paN[0 + g]'hlt = paN[g]'hg :=
    fun g hg => ⟨by omega, by simp⟩
  unfold eigenList
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨pairwise_intraListAux paN hpN 0 paN hmatch,
            pairwise_interListAux paN hpN 0 paN hmatch, ?_⟩
    intro e1 he1 e2 he2
    obtain ⟨g1, c1, j1, hg1, _, hc1, _, hjp1, rfl⟩ := mem_intraListAux paN 0 paN e1 he1
    obtain ⟨g2, j2, _, _, _, _, rfl⟩ := mem_interListAux paN 0 paN e2 he2
    exact dot_intra_const_on_parts paN hpN g1 c1 j1
      (by simpa using hg1) (by simpa using hc1) (by simpa using hjp1)
      (fun gx cx => if gx == g2 then helmert j2 cx else 0)
  · unfold quotList
    rw [List.pairwise_map]
    exact (interlacing_rs_distinct pa rs hinter).imp_of_mem (fun {r1 r2} hr1 hr2 hlt =>
      dot_orth_of_distinct_eigen paN (quotVec pa paN r1) (quotVec pa paN r2) (r1 - 2) (r2 - 2)
        (quotVec_isEigen pa rs hpos hPhi r1 hr1)
        (quotVec_isEigen pa rs hpos hPhi r2 hr2)
        (by omega))
  · intro e1 he1 e2 he2
    simp only [quotList, List.mem_map] at he2
    rcases he2 with ⟨r, _, rfl⟩
    simp only [List.mem_append] at he1
    rcases he1 with h1 | h2
    · obtain ⟨g1, c1, j1, hg1, _, hc1, _, hjp1, rfl⟩ := mem_intraListAux paN 0 paN e1 h1
      exact dot_intra_const_on_parts paN hpN g1 c1 j1
        (by simpa using hg1) (by simpa using hc1) (by simpa using hjp1)
        (fun gx _ => prodPExcept r pa gx)
    · obtain ⟨g1, j1, hg1, _, _, hja1, rfl⟩ := mem_interListAux paN 0 paN e1 h2
      exact dot_inter_quot pa paN hpN g1 j1 (by simpa using hg1) (by simpa using hja1) r

-- ============================================================
-- Section 6: The main theorem
-- ============================================================

theorem distance_integral_all_s (s : Nat) (hs : s ≥ 1) :
    ∃ (pa : List (Int × Int)) (rs : List Int),
      let paN := toNatPA pa
      let n := totalVerts paN
      pa.length = s ∧
      rs.length = s ∧
      pa.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ pr ∈ pa, 2 ≤ pr.1 ∧ 2 ≤ pr.2) ∧
      (s ≥ 2 → gcdNatList pa = 1) ∧
      2 ≤ totalParts paN ∧
      interlacing pa rs ∧
      (∀ (k : Nat) (hk : k < pa.length),
        ((pa[k]'hk).2 * (pa[k]'hk).1 * prodPExcept (pa[k]'hk).1 pa k).natAbs =
          (prodSub (pa[k]'hk).1 rs).natAbs) ∧
      -- Exact shortest-path distance matrix equivalence (diameter = 2)
      (∀ u v, u < n → v < n →
        (dist paN u v = 0 ↔ u = v) ∧
        (dist paN u v = 1 ↔ adj paN u v = true) ∧
        (dist paN u v = 2 ↔ u ≠ v ∧ adj paN u v = false ∧
          ∃ w < n, adj paN u w = true ∧ adj paN w v = true)) ∧
      -- Exact orthogonal integer eigenbasis of size n for dist paN
      (∃ eigs : List (Int × (Nat → Int)),
        eigs.length = n ∧
        (∀ e ∈ eigs, ∃ u < n, e.2 u ≠ 0) ∧
        (∀ e ∈ eigs, ∀ u < n, matVec paN e.2 u = e.1 * e.2 u) ∧
        eigs.Pairwise (fun e1 e2 => dot n e1.2 e2.2 = 0)) := by
  let cfg := buildConfig s hs
  have hpos : ∀ pr ∈ cfg.pa, 1 ≤ pr.1 ∧ 1 ≤ pr.2 := fun pr h =>
    ⟨by have := cfg.hp_ge2 pr h; omega, by have := cfg.ha_ge2 pr h; omega⟩
  have hpN : ∀ pr ∈ toNatPA cfg.pa, 1 ≤ pr.1 := by
    intro pr hpr; rcases List.mem_map.mp hpr with ⟨o, ho, he⟩; rw [← he]; dsimp only
    have := (hpos o ho).1; omega
  have hparts : 2 ≤ totalParts (toNatPA cfg.pa) := by
    have haux : ∀ l : List (Int × Int), l ≠ [] → (∀ pr ∈ l, 2 ≤ pr.2) →
        2 ≤ totalParts (toNatPA l) := by
      intro l hne ha
      cases l with
      | nil => exact absurd rfl hne
      | cons hd _ =>
        cases hd with
        | mk p a =>
          simp only [toNatPA, List.map_cons, totalParts]
          have := ha (p, a) (by simp)
          omega
    exact haux cfg.pa (by intro h; have hl := cfg.hlen; rw [h] at hl; simp at hl; omega) cfg.ha_ge2
  exact ⟨cfg.pa, cfg.rs, cfg.hlen, cfg.hrlen,
    interlacing_ps_inc cfg.pa cfg.rs cfg.hinter,
    fun pr h => ⟨cfg.hp_ge2 pr h, cfg.ha_ge2 pr h⟩,
    fun hs2 => buildConfig_gcd_one s hs2,
    hparts,
    cfg.hinter,
    fun k hk => natAbs_residue_identity cfg.pa cfg.rs cfg.hPhi k hk,
    fun u v hu hv => dist_eq_shortestPath (toNatPA cfg.pa) hpN hparts u v hu hv,
    eigenList cfg.pa cfg.rs,
    eigenList_length cfg.pa cfg.rs hpos (by rw [cfg.hrlen, cfg.hlen]),
    eigenList_nonzero cfg.pa cfg.rs hpos cfg.hinter,
    eigenList_isEigen cfg.pa cfg.rs hpos cfg.hPhi,
    eigenList_pairwise_orth cfg.pa cfg.rs hpos cfg.hinter cfg.hPhi⟩

-- ============================================================
-- Section 7: From adjacency to distance
-- ============================================================

def PhiAdj (x : Int) (pa : List (Int × Int)) : Int :=
  prodP x pa + sumTerm x pa

theorem adj_transfer_residue (pa : List (Int × Int)) (u0 : Int) (us_tail : List Int)
    (hAdj : ∀ x : Int, PhiAdj x pa = (x - u0) * prodSub x us_tail)
    (k : Nat) (hk : k < pa.length) :
    ((pa[k]'hk).1 * prodPExcept (pa[k]'hk).1 pa k) ∣
      (((pa[k]'hk).1 - u0) * prodSub (pa[k]'hk).1 us_tail) := by
  have hx := hAdj (pa[k]'hk).1
  simp only [PhiAdj, prodP_at_elem_zero pa k hk, Int.zero_add, sumTerm_at_p pa k hk] at hx
  refine ⟨(pa[k]'hk).2, ?_⟩
  rw [← hx]
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem adj_to_dist_infinite_step (pa : List (Int × Int)) (u0 : Int) (us_tail : List Int)
    (hAdj : ∀ x : Int, PhiAdj x pa = (x - u0) * prodSub x us_tail)
    (k : Nat) (hk : k < pa.length) (L : Int)
    (hL : ∀ (j : Nat) (hj : j < pa.length),
      ((pa[j]'hj).1 * prodPExcept (pa[j]'hj).1 pa j) ∣ L)
    (t : Int) :
    ((pa[k]'hk).1 * prodPExcept (pa[k]'hk).1 pa k) ∣
      prodSub (pa[k]'hk).1 (us_tail ++ [u0 + t * L]) := by
  have h1 := adj_transfer_residue pa u0 us_tail hAdj k hk
  have h2 := hL k hk
  rw [prodSub_append]
  simp only [prodSub, Int.mul_one]
  have hsplit : (pa[k]'hk).1 - (u0 + t * L) = ((pa[k]'hk).1 - u0) - t * L := by omega
  rw [hsplit, Int.mul_comm (prodSub (pa[k]'hk).1 us_tail), Int.sub_mul]
  apply Int.dvd_sub h1
  rcases h2 with ⟨c, hc⟩
  refine ⟨t * c * prodSub (pa[k]'hk).1 us_tail, ?_⟩
  rw [hc]
  ac_rfl

-- ============================================================
-- Section 8: Kernel-verified compact witnesses for s = 5, 6, 7
--            (found by a search; also covered by the check of Phi)
-- ============================================================

def checkWitnessBool (pa : List (Int × Int)) (rs : List Int) : Bool :=
  let s := pa.length
  let okLen := rs.length == s && s >= 1
  let okRes := (List.range s).all (fun k =>
    match pa[k]? with
    | none => false
    | some (p, a) =>
      p >= 2 && a >= 2 &&
      (a * p * prodPExcept p pa k).natAbs == (prodSub p rs).natAbs)
  let okRoots := rs.all (fun r => Phi r pa == 0)
  okLen && okRes && okRoots

def witness_s5_pa : List (Int × Int) :=
  [(5, 15956), (15, 4835), (23, 991), (30, 3039), (37, 1428)]
def witness_s5_rs : List Int := [9, 20, 25, 35, 319125]

def witness_s6_pa : List (Int × Int) :=
  [(10, 7013736), (17, 4790139), (25, 3567513), (32, 1040169), (40, 3166814), (51, 4384299)]
def witness_s6_rs : List Int := [12, 20, 29, 34, 45, 624314800]

def witness_s7_pa : List (Int × Int) :=
  [(2, 264046507569064), (10, 53122731554438), (14, 9884970893184),
   (19, 8825796947212), (29, 15404528143280), (37, 3694083216672), (41, 17162310471096)]
def witness_s7_rs : List Int := [5, 13, 17, 23, 34, 38, 2652467189671054]

theorem witness_s5_valid :
    interlacing witness_s5_pa witness_s5_rs ∧
    gcdNatList witness_s5_pa = 1 ∧
    checkWitnessBool witness_s5_pa witness_s5_rs = true := by
  refine ⟨by simp [interlacing, witness_s5_pa, witness_s5_rs], by decide, by decide⟩

theorem witness_s6_valid :
    interlacing witness_s6_pa witness_s6_rs ∧
    gcdNatList witness_s6_pa = 1 ∧
    checkWitnessBool witness_s6_pa witness_s6_rs = true := by
  refine ⟨by simp [interlacing, witness_s6_pa, witness_s6_rs], by decide, by decide⟩

theorem witness_s7_valid :
    interlacing witness_s7_pa witness_s7_rs ∧
    gcdNatList witness_s7_pa = 1 ∧
    checkWitnessBool witness_s7_pa witness_s7_rs = true := by
  refine ⟨by simp [interlacing, witness_s7_pa, witness_s7_rs], by decide, by decide⟩

-- Check exact axioms (expect ONLY propext / Classical.choice / Quot.sound or subset!)
#print axioms distance_integral_all_s
#print axioms adj_to_dist_infinite_step
#print axioms witness_s5_valid
#print axioms witness_s6_valid
#print axioms witness_s7_valid

end DistanceIntegral
