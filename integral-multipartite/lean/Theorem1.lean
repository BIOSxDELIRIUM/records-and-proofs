/-
  Theorem 1 of integral-multipartite/README.md, proved in Lean 4.36.0 without any import.
  For every s >= 2 and every m the graph K(a_0*p_0, ..., a_{s-1}*p_{s-1}) with p_i = pSize s i and
  a_i = aMult s m i has s different, pairwise coprime part sizes, and its adjacency matrix has
  n = (number of vertices) nonzero, pairwise orthogonal integer vectors as eigenvectors, with integer
  eigenvalues. Since n such vectors form a basis, these are all eigenvalues. The number of vertices grows with m.
  This is the choice P_i = 2i, T_i = 2i + 1 of the proof on that page. Written by Gemini 4.
-/

namespace IntegralMultipartiteThm1

/-! ## Section 1: Basic List Products, Sums, and Polynomials over `Int` -/

def listProdNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProdNat xs

def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

def listProdInt : List Int → Int
  | [] => 1
  | x :: xs => x * listProdInt xs

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

theorem listProdNat_pos {xs : List Nat} (h : ∀ x ∈ xs, 0 < x) : 0 < listProdNat xs := by
  induction xs with
  | nil => simp [listProdNat]
  | cons x xs ih =>
    simp only [listProdNat]
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem dvd_listProdNat {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ∣ listProdNat xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [listProdNat]
    cases List.mem_cons.mp h with
    | inl hxy =>
      subst hxy
      exact Nat.dvd_mul_right x _
    | inr hys => exact Nat.dvd_trans (ih hys) (Nat.dvd_mul_left _ y)

theorem listProdNat_mod_eq_one {xs : List Nat} {N : Nat} (h : ∀ x ∈ xs, x % N = 1 % N) :
    listProdNat xs % N = 1 % N := by
  induction xs with
  | nil => simp [listProdNat]
  | cons x xs ih =>
    simp only [listProdNat]
    rw [Nat.mul_mod, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp [← Nat.mul_mod]

theorem nat_dvd_of_coprime_dvd {a b c : Nat} (hcop : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) :
    a * b ∣ c :=
  hcop.mul_dvd_of_dvd_of_dvd ha hb

theorem coprime_of_mod_eq_one {a N : Nat} (hN : 0 < N) (ha : a % N = 1 % N) :
    Nat.Coprime a N := by
  have hd : Nat.gcd a N ∣ 1 := by
    have h1 : Nat.gcd a N ∣ a := Nat.gcd_dvd_left a N
    have h2 : Nat.gcd a N ∣ N := Nat.gcd_dvd_right a N
    have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
    cases N with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact Nat.one_dvd 1 |> fun _ => by simp [Nat.gcd_one_right]
      | succ k' =>
        have hm : a % (k' + 2) = 1 := by simpa [Nat.mod_eq_of_lt (by omega : 1 < k' + 2)] using ha
        rw [hm] at hdiv
        have h3 : Nat.gcd a (k' + 2) ∣ (k' + 2) * (a / (k' + 2)) := Nat.dvd_mul_right_of_dvd h2 _
        have h4 : Nat.gcd a (k' + 2) ∣ (k' + 2) * (a / (k' + 2)) + 1 := hdiv ▸ h1
        exact (Nat.dvd_add_right h3).mp h4
  exact Nat.eq_one_of_dvd_one hd

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem factorial_pos : ∀ n : Nat, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factorial_pos n)

theorem dvd_factorial_of_pos_le {k n : Nat} (hk : 0 < k) (hle : k ≤ n) :
    k ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [fact]
    by_cases hkm : k = m + 1
    · rw [hkm]; exact Nat.dvd_mul_right (m + 1) _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ (m + 1))

theorem listProdInt_map_neg {α : Type} (xs : List α) (f : α → Int) :
    listProdInt (xs.map (fun x => -f x)) = (-1 : Int) ^ xs.length * listProdInt (xs.map f) := by
  induction xs with
  | nil => simp [listProdInt]
  | cons x xs ih =>
    simp only [List.map_cons, listProdInt, List.length_cons, ih, Int.pow_succ]
    have hneg : ∀ u : Int, -u = (-1 : Int) * u := fun u => by simp
    rw [hneg (f x)]
    calc ((-1 : Int) * f x) * ((-1 : Int) ^ xs.length * listProdInt (xs.map f))
        = ((-1 : Int) ^ xs.length * (-1 : Int)) * (f x * listProdInt (xs.map f)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem listProdInt_map_mul_const {α : Type} (K : Int) (xs : List α) (f : α → Int) :
    listProdInt (xs.map (fun x => K * f x)) = K ^ xs.length * listProdInt (xs.map f) := by
  induction xs with
  | nil => simp [listProdInt]
  | cons x xs ih =>
    simp only [List.map_cons, listProdInt, List.length_cons, ih, Int.pow_succ]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem listProdInt_ne_zero {xs : List Int} (h : ∀ x ∈ xs, x ≠ 0) : listProdInt xs ≠ 0 := by
  induction xs with
  | nil => simp [listProdInt]
  | cons x xs ih =>
    simp only [listProdInt]
    intro hz
    cases Int.mul_eq_zero.mp hz with
    | inl hx => exact h x (by simp) hx
    | inr hxs => exact ih (fun y hy => h y (by simp [hy])) hxs

/-! ## Section 2: Dense Univariate Polynomials over `Int` and Degree-`< k` Vanishing -/

abbrev Poly := List Int

def polyEval : Poly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polySub : Poly → Poly → Poly
  | [], q => q.map (- ·)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: polySub p q

def polyScale (k : Int) : Poly → Poly
  | [] => []
  | a :: p => (k * a) :: polyScale k p

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyLinear (r : Int) : Poly := [r, 1] -- represents (x + r)

def polyProdLinear (rs : List Int) : Poly :=
  rs.foldr (fun r acc => polyMul (polyLinear r) acc) [1]

theorem polyEval_add (p q : Poly) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, ih q]
      simp [Int.mul_add, Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem polyEval_neg (q : Poly) (x : Int) :
    polyEval (q.map (- ·)) x = -polyEval q x := by
  induction q with
  | nil => simp [polyEval]
  | cons b q ih =>
    simp only [List.map_cons, polyEval, ih]
    simp [Int.mul_neg, Int.neg_add]

theorem polyEval_sub (p q : Poly) (x : Int) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  induction p generalizing q with
  | nil => simp [polySub, polyEval, polyEval_neg, Int.sub_eq_add_neg]
  | cons a p ih =>
    cases q with
    | nil => simp [polySub, polyEval]
    | cons b q =>
      simp only [polySub, polyEval, ih q, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add]
      simp [Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem polyEval_scale (k : Int) (p : Poly) (x : Int) :
    polyEval (polyScale k p) x = k * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a p ih =>
    simp only [polyScale, polyEval, ih]
    simp [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem polyEval_mul (p q : Poly) (x : Int) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval, ih, Int.add_mul]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem polyEval_prodLinear (rs : List Int) (x : Int) :
    polyEval (polyProdLinear rs) x = listProdInt (rs.map (fun r => x + r)) := by
  induction rs with
  | nil => simp [polyProdLinear, polyEval, listProdInt]
  | cons r rs ih =>
    simp only [polyProdLinear, List.foldr_cons, polyEval_mul, polyLinear, polyEval,
               List.map_cons, listProdInt]
    have hlin : r + x * (1 + x * 0) = x + r := by simp [Int.add_comm]
    rw [hlin]
    change (x + r) * polyEval (polyProdLinear rs) x = (x + r) * listProdInt (List.map (fun r => x + r) rs)
    rw [ih]

theorem length_polyAdd_le (p q : Poly) : (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q =>
      simp only [polyAdd, List.length_cons]
      have := ih q
      omega

theorem length_polySub_le (p q : Poly) : (polySub p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polySub]
  | cons a p ih =>
    cases q with
    | nil => simp [polySub]
    | cons b q =>
      simp only [polySub, List.length_cons]
      have := ih q
      omega

theorem length_polyScale (k : Int) (p : Poly) : (polyScale k p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [polyScale, ih]

theorem length_polyMul_le (p q : Poly) : (polyMul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [polyMul]
  | cons a p ih =>
    simp only [polyMul, List.length_cons]
    have h1 := length_polyAdd_le (polyScale a q) (0 :: polyMul p q)
    rw [length_polyScale] at h1
    simp only [List.length_cons] at h1
    omega

-- Exact synthetic division lemma over Int: (p(x) - p(r)) = (x - r) * q(x) with q.length = p.length - 1!
def divSubLinear (r : Int) : Poly → Poly
  | [] => []
  | [_] => []
  | _ :: p =>
    let q := divSubLinear r p
    match q with
    | [] => [p.headD 0]
    | _ => (match p with | [] => 0 | b :: _ => b + r * q.headD 0) :: q

-- Simpler Horner quotient: for p(x) = a + x * p'(x),
--   p(x) - p(r) = x * p'(x) - r * p'(r) = (x - r) * p'(x) + r * (p'(x) - p'(r))
--               = (x - r) * (p'(x) + r * q'(x))!
def synQuot (r : Int) : Poly → Poly
  | [] => []
  | _ :: p => polyAdd p (polyScale r (synQuot r p))

theorem length_synQuot_le (r : Int) : ∀ p : Poly, (synQuot r p).length ≤ p.length - 1
  | [] => by simp [synQuot]
  | _ :: p => by
    simp only [synQuot, List.length_cons, Nat.add_sub_cancel]
    have h1 := length_polyAdd_le p (polyScale r (synQuot r p))
    rw [length_polyScale] at h1
    have h2 := length_synQuot_le r p
    omega

theorem polyEval_synQuot (r : Int) : ∀ (p : Poly) (x : Int),
    polyEval p x - polyEval p r = (x - r) * polyEval (synQuot r p) x
  | [], _ => by simp [synQuot, polyEval]
  | a :: p, x => by
    have ih := polyEval_synQuot r p x
    simp only [polyEval, synQuot, polyEval_add, polyEval_scale]
    calc (a + x * polyEval p x) - (a + r * polyEval p r)
        = x * polyEval p x - r * polyEval p r := by
          have : (a + x * polyEval p x) - (a + r * polyEval p r) =
                 (a - a) + (x * polyEval p x - r * polyEval p r) := by grind
          rw [this, Int.sub_self, Int.zero_add]
      _ = (x - r) * polyEval p x + r * (polyEval p x - polyEval p r) := by
          have h1 : (x - r) * polyEval p x = x * polyEval p x - r * polyEval p x := Int.sub_mul x r _
          have h2 : r * (polyEval p x - polyEval p r) = r * polyEval p x - r * polyEval p r := Int.mul_sub r _ _
          rw [h1, h2]; grind
      _ = (x - r) * polyEval p x + r * ((x - r) * polyEval (synQuot r p) x) := by rw [ih]
      _ = (x - r) * (polyEval p x + r * polyEval (synQuot r p) x) := by
          rw [Int.mul_add]; congr 1
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem poly_zero_of_roots : ∀ (roots : List Int) (p : Poly),
    roots.Nodup →
    p.length ≤ roots.length →
    (∀ r ∈ roots, polyEval p r = 0) →
    ∀ x : Int, polyEval p x = 0
  | [], p, _, hlen, _, x => by
    cases p with
    | nil => simp [polyEval]
    | cons _ _ => simp at hlen
  | r :: rs, p, hnd, hlen, hroots, x => by
    have hr_zero : polyEval p r = 0 := hroots r (by simp)
    have hfac : ∀ y : Int, polyEval p y = (y - r) * polyEval (synQuot r p) y := by
      intro y
      have h := polyEval_synQuot r p y
      rw [hr_zero, Int.sub_zero] at h
      exact h
    have hr_not : r ∉ rs := (List.nodup_cons.mp hnd).1
    have hnd_rs : rs.Nodup := (List.nodup_cons.mp hnd).2
    have hlen_q : (synQuot r p).length ≤ rs.length := by
      have := length_synQuot_le r p
      simp only [List.length_cons] at hlen
      omega
    have hroots_q : ∀ r' ∈ rs, polyEval (synQuot r p) r' = 0 := by
      intro r' hr'
      have hne : r' - r ≠ 0 := by
        intro hz
        have heq : r' = r := Int.sub_eq_zero.mp hz
        exact hr_not (heq ▸ hr')
      have hmul : (r' - r) * polyEval (synQuot r p) r' = 0 := by
        rw [← hfac r']
        exact hroots r' (by simp [hr'])
      exact (Int.mul_eq_zero.mp hmul).resolve_left hne
    rw [hfac x, poly_zero_of_roots rs (synQuot r p) hnd_rs hlen_q hroots_q x, Int.mul_zero]

/-! ## Section 3: Exact Monic Polynomials of Length `k + 1` and Step 4 Factorization -/

def isMonicDeg (p : Poly) (d : Nat) : Prop :=
  p.length = d + 1 ∧ p.getLastD 0 = 1

theorem getLastD_cons_ne_nil (a : Int) {xs : List Int} (h : xs ≠ []) (d : Int) :
    (a :: xs).getLastD d = xs.getLastD d := by
  cases xs with
  | nil => exact absurd rfl h
  | cons b ys => simp [List.getLastD]

theorem getLastD_polyAdd_right {p q : Poly} (hlt : p.length < q.length) :
    (polyAdd p q).getLastD 0 = q.getLastD 0 ∧ (polyAdd p q).length = q.length := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp at hlt
    | cons b qs => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp at hlt
    | cons b qs =>
      simp only [List.length_cons] at hlt
      have hlt' : p.length < qs.length := by omega
      have ⟨hlast, hlen⟩ := ih hlt'
      have hne_qs : qs ≠ [] := by intro he; simp [he] at hlt'
      have hne_add : polyAdd p qs ≠ [] := by intro he; simp [he] at hlen; omega
      simp only [polyAdd, List.length_cons, hlen]
      rw [getLastD_cons_ne_nil _ hne_add, getLastD_cons_ne_nil _ hne_qs, hlast]
      exact ⟨rfl, trivial⟩

theorem getLastD_polyAdd_left {p q : Poly} (hlt : q.length < p.length) :
    (polyAdd p q).getLastD 0 = p.getLastD 0 ∧ (polyAdd p q).length = p.length := by
  induction p generalizing q with
  | nil => simp at hlt
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b qs =>
      simp only [List.length_cons] at hlt
      have hlt' : qs.length < p.length := by omega
      have ⟨hlast, hlen⟩ := ih hlt'
      have hne_p : p ≠ [] := by intro he; simp [he] at hlt'
      have hne_add : polyAdd p qs ≠ [] := by intro he; simp [he] at hlen; omega
      simp only [polyAdd, List.length_cons, hlen]
      rw [getLastD_cons_ne_nil _ hne_add, getLastD_cons_ne_nil _ hne_p, hlast]
      exact ⟨rfl, trivial⟩

theorem polyMul_linear_monic (r : Int) {q : Poly} {d : Nat} (hq : isMonicDeg q d) :
    isMonicDeg (polyMul (polyLinear r) q) (d + 1) := by
  have ⟨hlen_q, hlast_q⟩ := hq
  -- polyMul [r, 1] q = polyAdd (polyScale r q) (0 :: polyAdd (polyScale 1 q) [0])
  have hscale1 : ∀ xs : Poly, polyScale 1 xs = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons a ys ih => simp [polyScale, ih]
  have hadd_nil : ∀ xs : Poly, polyAdd xs [] = xs := by
    intro xs; cases xs <;> simp [polyAdd]
  have htail : polyAdd (polyScale 1 q) [0] = q := by
    rw [hscale1]
    cases q with
    | nil => simp at hlen_q
    | cons a qs => simp [polyAdd, hadd_nil]
  simp only [polyLinear, polyMul, htail]
  have hlt : (polyScale r q).length < (0 :: q).length := by
    rw [length_polyScale]
    simp [hlen_q]
  have ⟨hl, hln⟩ := getLastD_polyAdd_right hlt
  have hne_q : q ≠ [] := by intro he; simp [he] at hlen_q
  refine ⟨by simpa [hlen_q] using hln, ?_⟩
  rw [hl, getLastD_cons_ne_nil 0 hne_q, hlast_q]

theorem polyProdLinear_monic (rs : List Int) : isMonicDeg (polyProdLinear rs) rs.length := by
  induction rs with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    exact polyMul_linear_monic r ih

def polyTrimLast : Poly → Poly
  | [] => []
  | [_] => []
  | a :: xs => a :: polyTrimLast xs

theorem polyEval_trimLast_of_last_zero : ∀ (p : Poly) (x : Int),
    p.getLastD 0 = 0 → polyEval (polyTrimLast p) x = polyEval p x
  | [], _ , _ => by simp [polyTrimLast, polyEval]
  | [a], x, h => by
    simp [List.getLastD] at h
    simp [polyTrimLast, polyEval, h]
  | a :: b :: xs, x, h => by
    have h' : (b :: xs).getLastD 0 = 0 := by simpa [List.getLastD] using h
    simp only [polyTrimLast, polyEval, polyEval_trimLast_of_last_zero (b :: xs) x h']

theorem length_polyTrimLast : ∀ p : Poly, (polyTrimLast p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: xs => by
    simp only [polyTrimLast, List.length_cons]
    have := length_polyTrimLast (b :: xs)
    simp only [List.length_cons] at this
    omega

theorem polySub_len_and_last : ∀ (p q : Poly),
    p.length = q.length → p ≠ [] →
    (polySub p q).length = p.length ∧ (polySub p q).getLastD 0 = p.getLastD 0 - q.getLastD 0
  | [], _, _, hne => absurd rfl hne
  | [a], [b], _, _ => by simp [polySub, List.getLastD]
  | a :: x :: xs, b :: y :: ys, hlen, _ => by
    simp only [List.length_cons] at hlen
    have ⟨hl, hlast⟩ := polySub_len_and_last (x :: xs) (y :: ys) (by simp only [List.length_cons]; omega) (by simp)
    have hne_s : polySub (x :: xs) (y :: ys) ≠ [] := by intro he; simp [he] at hl
    have h1 : (a :: x :: xs).getLastD 0 = (x :: xs).getLastD 0 := rfl
    have h2 : (b :: y :: ys).getLastD 0 = (y :: ys).getLastD 0 := rfl
    have h3 : (polySub (a :: x :: xs) (b :: y :: ys)).getLastD 0 = (polySub (x :: xs) (y :: ys)).getLastD 0 := by
      simp only [polySub]
      exact getLastD_cons_ne_nil (a - b) (by intro he; simp [polySub, he] at hl) 0
    refine ⟨?_, ?_⟩
    · simp only [polySub, List.length_cons] at hl ⊢; omega
    · rw [h3, h1, h2, hlast]
  | [_], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem monic_eq_of_eval_eq {p q : Poly} {roots : List Int}
    (hp : isMonicDeg p roots.length)
    (hq : isMonicDeg q roots.length)
    (hnd : roots.Nodup)
    (hagree : ∀ r ∈ roots, polyEval p r = polyEval q r) :
    ∀ x : Int, polyEval p x = polyEval q x := by
  have hlen_eq : p.length = q.length := by rw [hp.1, hq.1]
  have hne_p : p ≠ [] := by intro he; rw [he] at hp; exact absurd hp.1 (by simp)
  have ⟨hl_s, hlast_s⟩ := polySub_len_and_last p q hlen_eq hne_p
  have hlast_zero : (polySub p q).getLastD 0 = 0 := by
    rw [hlast_s, hp.2, hq.2, Int.sub_self]
  let d := polyTrimLast (polySub p q)
  have hd_len : d.length ≤ roots.length := by
    simp only [d, length_polyTrimLast, hl_s, hp.1, Nat.add_sub_cancel]
    exact Nat.le_refl _
  have hd_eval : ∀ x : Int, polyEval d x = polyEval p x - polyEval q x := by
    intro x
    rw [polyEval_trimLast_of_last_zero (polySub p q) x hlast_zero, polyEval_sub]
  have hd_roots : ∀ r ∈ roots, polyEval d r = 0 := by
    intro r hr
    rw [hd_eval r, hagree r hr, Int.sub_self]
  intro x
  have hz := poly_zero_of_roots roots d hnd hd_len hd_roots x
  rw [hd_eval x] at hz
  exact Int.sub_eq_zero.mp hz

/-! ## Section 4: The Construction of Theorem 1 for Arbitrary `s >= 2` -/

-- Index i : Fin s maps to P_i = 2*i; index j : Fin (s-1) maps to T_j = 2*j + 1.
def Pbase (i : Nat) : Int := (2 * i : Nat)
def Tbase (j : Nat) : Int := (2 * j + 1 : Nat)

def numList (s i : Nat) : List Nat :=
  (List.range (s - 1)).map (fun j => Int.natAbs (Tbase j - Pbase i))

def denList (s i : Nat) : List Nat :=
  ((List.range s).filter (fun j => j != i)).map (fun j => Int.natAbs (Pbase j - Pbase i))

def numAbs (s i : Nat) : Nat := listProdNat (numList s i)
def denAbs (s i : Nat) : Nat := listProdNat (denList s i)

def commonDen (s : Nat) : Nat :=
  listProdNat ((List.range s).map (fun i => denAbs s i))

def scaleK (s : Nat) : Nat :=
  commonDen s * fact (2 * s)

def pSize (s i : Nat) : Nat :=
  1 + scaleK s * (2 * i)

def tVal (s j : Nat) : Nat :=
  1 + scaleK s * (2 * j + 1)

def cNum (s i : Nat) : Nat :=
  (commonDen s / denAbs s i) * numAbs s i

def pProdAll (s : Nat) : Nat :=
  listProdNat ((List.range s).map (fun i => pSize s i))

-- Infinitely many values of L parameterized by m : Nat!
-- L(m) = ((m + 2) * N + (N - 1)) * P_all = ((m + 3) * N - 1) * P_all
-- Guarantees L(m) >= 2 * N * P_all > p_i * N (so every a_i >= 2!),
-- L(m) % p_i = 0, AND (p_i + L(m)) % N = 0!
def LVal (s m : Nat) : Nat :=
  ((m + 2) * commonDen s + (commonDen s - 1)) * pProdAll s

def aMult (s m i : Nat) : Nat :=
  ((pSize s i + LVal s m) / (pSize s i * commonDen s)) * cNum s i

def totalVerts (s m : Nat) : Nat :=
  listSumNat ((List.range s).map (fun i => aMult s m i * pSize s i))

-- Helper lemmas on positivity, divisibility, and signs!
theorem numAbs_pos {s i : Nat} (_hs : 2 ≤ s) : 0 < numAbs s i := by
  apply listProdNat_pos
  intro x hx
  simp only [numList, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨j, _, rfl⟩
  simp only [Tbase, Pbase]
  omega

theorem denAbs_pos {s i : Nat} : 0 < denAbs s i := by
  apply listProdNat_pos
  intro x hx
  simp only [denList, List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] at hx
  rcases hx with ⟨j, ⟨_, hne⟩, rfl⟩
  simp only [Pbase]
  omega

theorem commonDen_pos {s : Nat} : 0 < commonDen s := by
  apply listProdNat_pos
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, _, rfl⟩
  exact denAbs_pos

theorem denAbs_dvd_commonDen {s i : Nat} (hi : i < s) : denAbs s i ∣ commonDen s := by
  apply dvd_listProdNat
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem scaleK_pos {s : Nat} : 0 < scaleK s :=
  Nat.mul_pos commonDen_pos (factorial_pos (2 * s))

theorem pSize_pos {s i : Nat} : 0 < pSize s i := by
  simp only [pSize]; omega

theorem cNum_pos {s i : Nat} (hs : 2 ≤ s) (hi : i < s) : 0 < cNum s i := by
  simp only [cNum]
  apply Nat.mul_pos
  · exact Nat.div_pos (Nat.le_of_dvd commonDen_pos (denAbs_dvd_commonDen hi)) denAbs_pos
  · exact numAbs_pos hs

theorem pSize_mod_K (s i : Nat) : pSize s i % scaleK s = 1 % scaleK s := by
  simp only [pSize]
  rw [Nat.add_comm, Nat.mul_add_mod]

theorem pSize_mod_N (s i : Nat) : pSize s i % commonDen s = 1 % commonDen s := by
  simp only [pSize, scaleK]
  have h : commonDen s * fact (2 * s) * (2 * i) =
      commonDen s * (fact (2 * s) * (2 * i)) := Nat.mul_assoc _ _ _
  rw [h, Nat.add_comm, Nat.mul_add_mod]

theorem pSize_coprime_N (s i : Nat) : Nat.Coprime (pSize s i) (commonDen s) :=
  coprime_of_mod_eq_one commonDen_pos (pSize_mod_N s i)

theorem pSize_pairwise_coprime {s i j : Nat} (hi : i < s) (hj : j < s) (hne : i ≠ j) :
    Nat.Coprime (pSize s i) (pSize s j) := by
  have hlt_case : ∀ u v : Nat, u < s → v < s → u < v → Nat.Coprime (pSize s u) (pSize s v) := by
    intro u v _ hv huv
    have hdiff_pos : 0 < 2 * (v - u) := by omega
    have hdiff_le : 2 * (v - u) ≤ 2 * s := by omega
    have hd_K : 2 * (v - u) ∣ scaleK s :=
      Nat.dvd_trans (dvd_factorial_of_pos_le hdiff_pos hdiff_le) (Nat.dvd_mul_left _ _)
    have hg1 : Nat.gcd (pSize s u) (pSize s v) ∣ pSize s u := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd (pSize s u) (pSize s v) ∣ pSize s v := Nat.gcd_dvd_right _ _
    have hsub : pSize s v - pSize s u = scaleK s * (2 * (v - u)) := by
      simp only [pSize]
      have : 2 * v = 2 * u + 2 * (v - u) := by omega
      rw [this, Nat.mul_add]
      omega
    have hg_sub : Nat.gcd (pSize s u) (pSize s v) ∣ scaleK s * (2 * (v - u)) :=
      hsub ▸ Nat.dvd_sub hg2 hg1
    -- Even cleaner: pSize s u = 1 + scaleK s * (2*u), so gcd(p_u, K) = 1!
    -- Wait: gcd(p_u, p_v) divides p_v - p_u = K * (2*(v-u)), which divides K * K = K^2!
    -- Since gcd(p_u, K) = 1, gcd(p_u, K^2) = 1, hence gcd(p_u, p_v) = 1!
    have hcop_K : Nat.Coprime (pSize s u) (scaleK s) :=
      coprime_of_mod_eq_one scaleK_pos (pSize_mod_K s u)
    have hcop_KK : Nat.Coprime (pSize s u) (scaleK s * scaleK s) :=
      hcop_K.mul_right hcop_K
    have hdvd_KK : scaleK s * (2 * (v - u)) ∣ scaleK s * scaleK s :=
      Nat.mul_dvd_mul_left (scaleK s) hd_K
    have hg_KK : Nat.gcd (pSize s u) (pSize s v) ∣ scaleK s * scaleK s :=
      Nat.dvd_trans hg_sub hdvd_KK
    exact Nat.eq_one_of_dvd_one (hcop_KK ▸ Nat.dvd_gcd hg1 hg_KK)
  by_cases hlt : i < j
  · exact hlt_case i j hi hj hlt
  · exact (hlt_case j i hj hi (by omega)).symm

theorem pSize_dvd_pProdAll {s i : Nat} (hi : i < s) : pSize s i ∣ pProdAll s := by
  apply dvd_listProdNat
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem pProdAll_mod_N (s : Nat) : pProdAll s % commonDen s = 1 % commonDen s := by
  apply listProdNat_mod_eq_one
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, _, rfl⟩
  exact pSize_mod_N s i

theorem N_dvd_pSize_add_LVal (s m i : Nat) :
    commonDen s ∣ pSize s i + LVal s m := by
  have hN : 0 < commonDen s := commonDen_pos
  have hp : pSize s i % commonDen s = 1 % commonDen s := pSize_mod_N s i
  have hP : pProdAll s % commonDen s = 1 % commonDen s := pProdAll_mod_N s
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hp]
  simp only [LVal]
  have hfac : ((m + 2) * commonDen s + (commonDen s - 1)) % commonDen s = (commonDen s - 1) % commonDen s := by
    rw [Nat.mul_comm, Nat.mul_add_mod]
  rw [Nat.mul_mod, hP, hfac]
  have h1 : (1 % commonDen s + (commonDen s - 1) % commonDen s * (1 % commonDen s) % commonDen s) % commonDen s =
      (1 + (commonDen s - 1) * 1) % commonDen s := by
    rw [Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_mod]
  rw [h1]
  have hsum : 1 + (commonDen s - 1) * 1 = commonDen s := by omega
  rw [hsum, Nat.mod_self]

theorem pSize_dvd_pSize_add_LVal {s m i : Nat} (hi : i < s) :
    pSize s i ∣ pSize s i + LVal s m := by
  have hL : pSize s i ∣ LVal s m := Nat.dvd_trans (pSize_dvd_pProdAll hi) (Nat.dvd_mul_left _ _)
  exact Nat.dvd_add (Nat.dvd_refl _) hL

theorem pSize_mul_N_dvd_pSize_add_LVal {s m i : Nat} (hi : i < s) :
    pSize s i * commonDen s ∣ pSize s i + LVal s m :=
  nat_dvd_of_coprime_dvd (pSize_coprime_N s i)
    (pSize_dvd_pSize_add_LVal hi) (N_dvd_pSize_add_LVal s m i)

theorem aMult_ge_two {s m i : Nat} (hs : 2 ≤ s) (hi : i < s) : 2 ≤ aMult s m i := by
  simp only [aMult, cNum]
  have hden_dvd : denAbs s i ∣ commonDen s := denAbs_dvd_commonDen hi
  have hc_pos : 0 < (commonDen s / denAbs s i) * numAbs s i :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd commonDen_pos hden_dvd) denAbs_pos) (numAbs_pos hs)
  have hP_ge : pSize s i ≤ pProdAll s :=
    Nat.le_of_dvd (listProdNat_pos (by
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨j, _, rfl⟩
      exact pSize_pos)) (pSize_dvd_pProdAll hi)
  have hL_ge : 2 * (pSize s i * commonDen s) ≤ LVal s m := by
    simp only [LVal]
    have h1 : 2 * commonDen s ≤ (m + 2) * commonDen s + (commonDen s - 1) := by
      have : 2 * commonDen s ≤ (m + 2) * commonDen s := Nat.mul_le_mul_right _ (by omega)
      omega
    calc 2 * (pSize s i * commonDen s)
        = (2 * commonDen s) * pSize s i := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ ((m + 2) * commonDen s + (commonDen s - 1)) * pProdAll s := Nat.mul_le_mul h1 hP_ge
  have hq_ge : 2 ≤ (pSize s i + LVal s m) / (pSize s i * commonDen s) := by
    have hpos : 0 < pSize s i * commonDen s := Nat.mul_pos pSize_pos commonDen_pos
    exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  exact Nat.le_trans hq_ge (Nat.le_mul_of_pos_right _ hc_pos)

-- Sign-matching proof: exact cancellation over Int!
theorem int_prod_abs_of_neg_count {α : Type} (xs : List α) (f : α → Int) (cnt : Nat)
    (hcnt : (xs.filter (fun x => decide (f x < 0))).length = cnt) :
    listProdInt (xs.map f) = (-1 : Int) ^ cnt * (listProdNat (xs.map (fun x => Int.natAbs (f x))) : Int) := by
  induction xs generalizing cnt with
  | nil =>
    simp at hcnt
    subst hcnt
    simp [listProdInt, listProdNat]
  | cons x xs ih =>
    simp only [List.filter_cons] at hcnt
    by_cases hneg : f x < 0
    · simp only [decide_eq_true hneg, ite_true, List.length_cons] at hcnt
      have ih' := ih (cnt - 1) (by omega)
      have hcnt_eq : cnt = (cnt - 1) + 1 := by omega
      have hfx : f x = -(Int.natAbs (f x) : Int) := by omega
      rw [List.map_cons, listProdInt, List.map_cons, listProdNat, ih', hfx, hcnt_eq, Int.pow_succ, Int.natCast_mul]
      simp [Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    · simp only [decide_eq_false hneg, Bool.false_eq_true, ite_false] at hcnt
      have ih' := ih cnt hcnt
      have hfx : f x = (Int.natAbs (f x) : Int) := by omega
      rw [List.map_cons, listProdInt, List.map_cons, listProdNat, ih', hfx, Int.natCast_mul]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem filter_range_lt_len : ∀ (n i : Nat), i ≤ n →
    ((List.range n).filter (fun j => decide (j < i))).length = i
  | 0, 0, _ => by simp
  | 0, _ + 1, h => by omega
  | n + 1, i, h => by
    rw [List.range_succ, List.filter_append]
    simp only [List.length_append, List.filter_cons, List.filter_nil]
    by_cases hi : i = n + 1
    · subst hi
      have h1 : ((List.range n).filter (fun j => decide (j < n + 1))).length = n := by
        have hsub : (List.range n).filter (fun j => decide (j < n + 1)) = List.range n := by
          apply List.filter_eq_self.mpr
          intro j hj
          have := List.mem_range.mp hj
          simp; omega
        rw [hsub, List.length_range]
      simp [h1]
    · have hle : i ≤ n := by omega
      have hn : ¬ (n < i) := by omega
      simp [hn, filter_range_lt_len n i hle]

theorem numProd_eq_sign_numAbs {s i : Nat} (hi : i < s) :
    listProdInt ((List.range (s - 1)).map (fun j => Tbase j - Pbase i)) =
    (-1 : Int) ^ i * (numAbs s i : Int) := by
  apply int_prod_abs_of_neg_count
  have heq : (List.range (s - 1)).filter (fun j => decide (Tbase j - Pbase i < 0)) =
             (List.range (s - 1)).filter (fun j => decide (j < i)) := by
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp only [Tbase, Pbase, decide_eq_true_eq]
    grind
  rw [heq]
  exact filter_range_lt_len (s - 1) i (by cases s with | zero => omega | succ k => simp; omega)

theorem denProd_eq_sign_denAbs {s i : Nat} (hi : i < s) :
    listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => Pbase j - Pbase i)) =
    (-1 : Int) ^ i * (denAbs s i : Int) := by
  apply int_prod_abs_of_neg_count
  rw [List.filter_filter]
  have heq : (List.range s).filter (fun j => decide (Pbase j - Pbase i < 0) && (j != i)) =
             (List.range s).filter (fun j => decide (j < i)) := by
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp only [Pbase, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    grind
  rw [heq]
  exact filter_range_lt_len s i (Nat.le_of_lt hi)

theorem aMult_key_identity {s m i : Nat} (hs : 2 ≤ s) (hi : i < s) :
    (aMult s m i : Int) * (pSize s i : Int) *
      listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int) - (pSize s i : Int))) =
    ((pSize s i : Int) + (LVal s m : Int)) *
      listProdInt ((List.range (s - 1)).map (fun j => (tVal s j : Int) - (pSize s i : Int))) := by
  -- Step 1: Factor out K^(s-1) from both products
  have hsplit_len : ∀ (l : List Nat) (p : Nat → Bool),
      (l.filter p).length + (l.filter (fun j => !p j)).length = l.length := by
    intro l p; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hp : p x <;> simp <;> omega
  have hlen_den : ((List.range s).filter (fun j => j != i)).length = s - 1 := by
    have hsplit : ((List.range s).filter (fun j => j != i)).length +
                  ((List.range s).filter (fun j => j == i)).length = s := by
      have h1 := hsplit_len (List.range s) (fun j => j != i)
      simp only [List.length_range] at h1
      have hnot : (List.range s).filter (fun j => !(j != i)) = (List.range s).filter (fun j => j == i) := by
        apply List.filter_congr; intro j _; simp [bne]
      rw [hnot] at h1
      exact h1
    have heq_one : ∀ n : Nat, i < n → ((List.range n).filter (fun j => j == i)).length = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rw [List.range_succ, List.filter_append]
        simp only [List.length_append, List.filter_cons, List.filter_nil]
        by_cases hk : k = i
        · subst hk
          have h0 : (List.range k).filter (fun j => j == k) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro j hj; have := List.mem_range.mp hj; simp; omega
          simp [h0]
        · simp [hk, ih (by omega)]
    rw [heq_one s hi] at hsplit
    omega
  have hmap_p : ∀ j : Nat, (pSize s j : Int) - (pSize s i : Int) = (scaleK s : Int) * (Pbase j - Pbase i) := by
    intro j; simp only [pSize, Pbase]; grind
  have hmap_t : ∀ j : Nat, (tVal s j : Int) - (pSize s i : Int) = (scaleK s : Int) * (Tbase j - Pbase i) := by
    intro j; simp only [tVal, pSize, Tbase, Pbase]; grind
  have hden_scaled :
      listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int) - (pSize s i : Int))) =
      (scaleK s : Int) ^ (s - 1) * (-1 : Int) ^ i * (denAbs s i : Int) := by
    have hm : ((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int) - (pSize s i : Int)) =
              ((List.range s).filter (fun j => j != i)).map (fun j => (scaleK s : Int) * (Pbase j - Pbase i)) :=
      List.map_congr_left (fun j _ => hmap_p j)
    rw [hm, listProdInt_map_mul_const, hlen_den, denProd_eq_sign_denAbs hi, Int.mul_assoc]
  have hnum_scaled :
      listProdInt ((List.range (s - 1)).map (fun j => (tVal s j : Int) - (pSize s i : Int))) =
      (scaleK s : Int) ^ (s - 1) * (-1 : Int) ^ i * (numAbs s i : Int) := by
    have hm : (List.range (s - 1)).map (fun j => (tVal s j : Int) - (pSize s i : Int)) =
              (List.range (s - 1)).map (fun j => (scaleK s : Int) * (Tbase j - Pbase i)) :=
      List.map_congr_left (fun j _ => hmap_t j)
    rw [hm, listProdInt_map_mul_const, List.length_range, numProd_eq_sign_numAbs hi, Int.mul_assoc]
  -- Step 2: Natural number exact cancellation: aMult * pSize * denAbs = (pSize + LVal) * numAbs
  have hnat_cancel : aMult s m i * pSize s i * denAbs s i = (pSize s i + LVal s m) * numAbs s i := by
    simp only [aMult, cNum]
    have hd1 : pSize s i * commonDen s ∣ pSize s i + LVal s m := pSize_mul_N_dvd_pSize_add_LVal hi
    have hd2 : denAbs s i ∣ commonDen s := denAbs_dvd_commonDen hi
    have h1 : (pSize s i + LVal s m) / (pSize s i * commonDen s) * (pSize s i * commonDen s) =
        pSize s i + LVal s m := Nat.div_mul_cancel hd1
    have h2 : commonDen s / denAbs s i * denAbs s i = commonDen s := Nat.div_mul_cancel hd2
    calc ((pSize s i + LVal s m) / (pSize s i * commonDen s) * (commonDen s / denAbs s i * numAbs s i)) *
           pSize s i * denAbs s i
        = (pSize s i + LVal s m) / (pSize s i * commonDen s) * pSize s i *
           (commonDen s / denAbs s i * denAbs s i) * numAbs s i := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (pSize s i + LVal s m) / (pSize s i * commonDen s) * (pSize s i * commonDen s) * numAbs s i := by
          rw [h2]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (pSize s i + LVal s m) * numAbs s i := by rw [h1]
  rw [hden_scaled, hnum_scaled]
  have hint_cancel : (aMult s m i : Int) * (pSize s i : Int) * (denAbs s i : Int) =
      ((pSize s i : Int) + (LVal s m : Int)) * (numAbs s i : Int) := by
    exact_mod_cast hnat_cancel
  calc (aMult s m i : Int) * (pSize s i : Int) *
        ((scaleK s : Int) ^ (s - 1) * (-1 : Int) ^ i * (denAbs s i : Int))
      = ((scaleK s : Int) ^ (s - 1) * (-1 : Int) ^ i) *
        ((aMult s m i : Int) * (pSize s i : Int) * (denAbs s i : Int)) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = ((scaleK s : Int) ^ (s - 1) * (-1 : Int) ^ i) *
        (((pSize s i : Int) + (LVal s m : Int)) * (numAbs s i : Int)) := by rw [hint_cancel]
    _ = ((pSize s i : Int) + (LVal s m : Int)) *
        ((scaleK s : Int) ^ (s - 1) * (-1 : Int) ^ i * (numAbs s i : Int)) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-! ## Section 5: Quotient Characteristic Polynomial `A(x) = (x - L) ∏ (x + t_j)` -/

def polyApoly (s m : Nat) : Poly :=
  let ps := (List.range s).map (fun i => (pSize s i : Int))
  let sumPart := (List.range s).foldr (fun i acc =>
    let rest := ((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int))
    polyAdd (polyScale ((aMult s m i * pSize s i : Nat) : Int) (polyProdLinear rest)) acc) []
  polySub (polyProdLinear ps) sumPart

def polyRHS (s m : Nat) : Poly :=
  let ts := (List.range (s - 1)).map (fun j => (tVal s j : Int))
  polyMul (polyLinear (-(LVal s m : Int))) (polyProdLinear ts)

theorem polyEval_foldr_add {α : Type} (xs : List α) (f : α → Poly) (x : Int) :
    polyEval (xs.foldr (fun a acc => polyAdd (f a) acc) []) x =
    listSumInt (xs.map (fun a => polyEval (f a) x)) := by
  induction xs with
  | nil => simp [polyEval, listSumInt]
  | cons a xs ih =>
    simp only [List.foldr_cons, polyEval_add, List.map_cons, listSumInt, ih]

theorem listSumInt_single_nonzero {xs : List Nat} {i : Nat} (f : Nat → Int)
    (hi : i ∈ xs) (hnd : xs.Nodup) (hzero : ∀ j ∈ xs, j ≠ i → f j = 0) :
    listSumInt (xs.map f) = f i := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt]
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    cases List.mem_cons.mp hi with
    | inl hix =>
      subst hix
      have hrest : listSumInt (xs.map f) = 0 := by
        have hzero_list : ∀ ys : List Nat, (∀ y ∈ ys, f y = 0) → listSumInt (ys.map f) = 0 := by
          intro ys hys; induction ys with
          | nil => simp [listSumInt]
          | cons y ys ihy =>
            simp [listSumInt, hys y (by simp), ihy (fun z hz => hys z (by simp [hz]))]
        exact hzero_list xs (fun y hy => hzero y (by simp [hy]) (fun he => hx_not (he ▸ hy)))
      rw [hrest, Int.add_zero]
    | inr hxs =>
      have hne : x ≠ i := fun he => hx_not (he ▸ hxs)
      rw [hzero x (by simp) hne, Int.zero_add]
      exact ih hxs hnd_xs (fun j hj hji => hzero j (by simp [hj]) hji)

theorem listProdInt_eq_zero_of_mem_zero {xs : List Int} (h : (0 : Int) ∈ xs) :
    listProdInt xs = 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [listProdInt]
    cases List.mem_cons.mp h with
    | inl hx => rw [← hx, Int.zero_mul]
    | inr hxs => rw [ih hxs, Int.mul_zero]

theorem polyApoly_eval_at_neg_p {s m i : Nat} (hi : i < s) :
    polyEval (polyApoly s m) (-(pSize s i : Int)) =
    -((aMult s m i : Int) * (pSize s i : Int)) *
      listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int) - (pSize s i : Int))) := by
  simp only [polyApoly, polyEval_sub, polyEval_prodLinear, polyEval_foldr_add]
  have h1 : listProdInt (((List.range s).map (fun j => (pSize s j : Int))).map (fun r => -(pSize s i : Int) + r)) = 0 := by
    apply listProdInt_eq_zero_of_mem_zero
    simp only [List.mem_map, List.mem_range]
    refine ⟨(pSize s i : Int), ⟨i, hi, rfl⟩, by omega⟩
  rw [h1]
  have hsum : listSumInt ((List.range s).map (fun k =>
      polyEval (polyScale ((aMult s m k * pSize s k : Nat) : Int)
        (polyProdLinear (((List.range s).filter (fun j => j != k)).map (fun j => (pSize s j : Int)))))
        (-(pSize s i : Int)))) =
      (aMult s m i : Int) * (pSize s i : Int) *
      listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int) - (pSize s i : Int))) := by
    rw [listSumInt_single_nonzero _ (List.mem_range.mpr hi) List.nodup_range]
    · simp only [polyEval_scale, polyEval_prodLinear, Int.natCast_mul, List.map_map]
      have hm : (((List.range s).filter (fun j => j != i)).map ((fun r => -(pSize s i : Int) + r) ∘ fun j => (pSize s j : Int))) =
                ((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int) - (pSize s i : Int)) := by
        apply List.map_congr_left
        intro j _
        simp [Function.comp, Int.sub_eq_add_neg, Int.add_comm]
      rw [hm]
    · intro k hk hki
      simp only [polyEval_scale, polyEval_prodLinear]
      have h0 : listProdInt ((((List.range s).filter (fun j => j != k)).map (fun j => (pSize s j : Int))).map
          (fun r => -(pSize s i : Int) + r)) = 0 := by
        apply listProdInt_eq_zero_of_mem_zero
        simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne]
        refine ⟨(pSize s i : Int), ⟨i, ⟨hi, hki.symm⟩, rfl⟩, by omega⟩
      rw [h0, Int.mul_zero]
  rw [hsum, Int.zero_sub]
  simp [Int.neg_mul]

theorem polyRHS_eval_at_neg_p (s m i : Nat) :
    polyEval (polyRHS s m) (-(pSize s i : Int)) =
    -((pSize s i : Int) + (LVal s m : Int)) *
      listProdInt ((List.range (s - 1)).map (fun j => (tVal s j : Int) - (pSize s i : Int))) := by
  simp only [polyRHS, polyEval_mul, polyLinear, polyEval, polyEval_prodLinear, List.map_map]
  have hlin : -(LVal s m : Int) + -(pSize s i : Int) * (1 + -(pSize s i : Int) * 0) =
      -((pSize s i : Int) + (LVal s m : Int)) := by
    simp [Int.neg_add, Int.add_comm]
  rw [hlin]
  have hm : (List.range (s - 1)).map ((fun r => -(pSize s i : Int) + r) ∘ fun j => (tVal s j : Int)) =
            (List.range (s - 1)).map (fun j => (tVal s j : Int) - (pSize s i : Int)) := by
    apply List.map_congr_left
    intro j _
    simp [Function.comp, Int.sub_eq_add_neg, Int.add_comm]
  rw [hm]

theorem length_foldr_add_le {α : Type} (xs : List α) (f : α → Poly) (d : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ d) :
    (xs.foldr (fun a acc => polyAdd (f a) acc) []).length ≤ d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons]
    have h1 := length_polyAdd_le (f a) (xs.foldr (fun a acc => polyAdd (f a) acc) [])
    have h2 := h a (by simp)
    have h3 := ih (fun b hb => h b (by simp [hb]))
    omega

theorem polySub_monic_lower {p q : Poly} {d : Nat}
    (hp : isMonicDeg p d) (hq : q.length ≤ d) :
    isMonicDeg (polySub p q) d := by
  have aux : ∀ (a b : Poly), b.length < a.length →
      (polySub a b).length = a.length ∧ (polySub a b).getLastD 0 = a.getLastD 0 := by
    intro a
    induction a with
    | nil => intro b h; simp at h
    | cons x xs ih =>
      intro b h
      cases b with
      | nil => simp [polySub]
      | cons y ys =>
        simp only [List.length_cons] at h
        have ⟨hl, hlast⟩ := ih ys (by omega)
        have hne_xs : xs ≠ [] := by intro he; simp [he] at h
        have hne_s : polySub xs ys ≠ [] := by intro he; simp [he] at hl; omega
        simp only [polySub, List.length_cons, hl]
        rw [getLastD_cons_ne_nil _ hne_s, getLastD_cons_ne_nil _ hne_xs, hlast]
        exact ⟨trivial, rfl⟩
  have hp1 : p.length = d + 1 := hp.1
  have ⟨hl, hlast⟩ := aux p q (by omega)
  exact ⟨by rw [hl, hp.1], by rw [hlast, hp.2]⟩

theorem polyApoly_monic (s m : Nat) : isMonicDeg (polyApoly s m) s := by
  simp only [polyApoly]
  apply polySub_monic_lower
  · have hm := polyProdLinear_monic ((List.range s).map (fun i => (pSize s i : Int)))
    simpa [List.length_map, List.length_range] using hm
  · apply length_foldr_add_le
    intro i hi
    have hi_lt : i < s := List.mem_range.mp hi
    rw [length_polyScale]
    have hm := polyProdLinear_monic (((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int)))
    rw [hm.1, List.length_map]
    have hsplit_len : ∀ (l : List Nat) (p : Nat → Bool),
        (l.filter p).length + (l.filter (fun j => !p j)).length = l.length := by
      intro l p; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases hp : p x <;> simp <;> omega
    have hfl : ((List.range s).filter (fun j => j != i)).length ≤ s - 1 := by
      have h1 := hsplit_len (List.range s) (fun j => j != i)
      simp only [List.length_range] at h1
      have hmem : i ∈ (List.range s).filter (fun j => !(j != i)) := by
        simp [List.mem_filter, List.mem_range, hi_lt]
      have hpos : 0 < ((List.range s).filter (fun j => !(j != i))).length :=
        List.length_pos_of_mem hmem
      omega
    omega

theorem polyRHS_monic {s m : Nat} (hs : 2 ≤ s) : isMonicDeg (polyRHS s m) s := by
  have h1 := polyProdLinear_monic ((List.range (s - 1)).map (fun j => (tVal s j : Int)))
  have h2 := polyMul_linear_monic (-(LVal s m : Int)) h1
  have hlen : ((List.range (s - 1)).map (fun j => (tVal s j : Int))).length + 1 = s := by
    simp; omega
  rw [hlen] at h2
  exact h2

theorem pSize_strict_mono {s i j : Nat} (h : i < j) : pSize s i < pSize s j := by
  simp only [pSize]
  have hK : 0 < scaleK s := scaleK_pos
  have : scaleK s * (2 * i) < scaleK s * (2 * j) := Nat.mul_lt_mul_of_pos_left (by omega) hK
  omega

theorem neg_pSizes_nodup (s : Nat) :
    ((List.range s).map (fun i => -(pSize s i : Int))).Nodup := by
  have hpw : (List.range s).Pairwise (· < ·) := List.pairwise_lt_range
  have hpw' : ((List.range s).map (fun i => -(pSize s i : Int))).Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ hpw
    intro a b hab heq
    have hlt := pSize_strict_mono (s := s) hab
    omega
  exact hpw'

-- STEP 4: Universal polynomial factorization A(x) = (x - L) * prod_j (x + t_j) over ALL x : Int!
theorem theorem1_poly_factorization {s m : Nat} (hs : 2 ≤ s) (x : Int) :
    polyEval (polyApoly s m) x = polyEval (polyRHS s m) x := by
  let roots := (List.range s).map (fun i => -(pSize s i : Int))
  have hlen : roots.length = s := by simp [roots]
  have hp : isMonicDeg (polyApoly s m) roots.length := by rw [hlen]; exact polyApoly_monic s m
  have hq : isMonicDeg (polyRHS s m) roots.length := by rw [hlen]; exact polyRHS_monic hs
  apply monic_eq_of_eval_eq hp hq (neg_pSizes_nodup s) _ x
  intro r hr
  simp only [roots, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨i, hi, rfl⟩
  rw [polyApoly_eval_at_neg_p hi, polyRHS_eval_at_neg_p]
  have hk := aMult_key_identity (m := m) hs hi
  calc -((aMult s m i : Int) * (pSize s i : Int)) *
        listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int) - (pSize s i : Int)))
      = -((aMult s m i : Int) * (pSize s i : Int) *
        listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int) - (pSize s i : Int)))) := by
        simp [Int.neg_mul]
    _ = -(((pSize s i : Int) + (LVal s m : Int)) *
        listProdInt ((List.range (s - 1)).map (fun j => (tVal s j : Int) - (pSize s i : Int)))) := by
        rw [hk]
    _ = -((pSize s i : Int) + (LVal s m : Int)) *
        listProdInt ((List.range (s - 1)).map (fun j => (tVal s j : Int) - (pSize s i : Int))) := by
        simp [Int.neg_mul]

-- Corollary: every r in {-t_0, ..., -t_{s-2}, L(m)} is an exact integer root of the
-- quotient characteristic polynomial A(x), i.e., satisfies:
--   sum_{i=0}^{s-1} a_i * p_i * prod_{j!=i} (r + p_j) = prod_{j=0}^{s-1} (r + p_j)!
def rootList (s m : Nat) : List Int :=
  (LVal s m : Int) :: (List.range (s - 1)).map (fun j => -(tVal s j : Int))

theorem rootList_roots_of_Apoly {s m : Nat} (hs : 2 ≤ s) {r : Int} (hr : r ∈ rootList s m) :
    polyEval (polyApoly s m) r = 0 := by
  rw [theorem1_poly_factorization hs r]
  simp only [polyRHS, polyEval_mul, polyLinear, polyEval, polyEval_prodLinear]
  simp only [rootList, List.mem_cons, List.mem_map, List.mem_range] at hr
  cases hr with
  | inl heq =>
    subst heq
    have : -(LVal s m : Int) + (LVal s m : Int) * (1 + (LVal s m : Int) * 0) = 0 := by omega
    rw [this, Int.zero_mul]
  | inr h =>
    rcases h with ⟨j, hj, rfl⟩
    have h0 : listProdInt (((List.range (s - 1)).map (fun k => (tVal s k : Int))).map
        (fun t => -(tVal s j : Int) + t)) = 0 := by
      apply listProdInt_eq_zero_of_mem_zero
      simp only [List.mem_map, List.mem_range]
      exact ⟨(tVal s j : Int), ⟨j, hj, rfl⟩, by omega⟩
    rw [h0, Int.mul_zero]

theorem root_quotient_eq {s m : Nat} (hs : 2 ≤ s) {r : Int} (hr : r ∈ rootList s m) :
    listSumInt ((List.range s).map (fun i =>
      (aMult s m i * pSize s i : Int) *
      listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => r + (pSize s j : Int))))) =
    listProdInt ((List.range s).map (fun j => r + (pSize s j : Int))) := by
  have hz := rootList_roots_of_Apoly hs hr
  simp only [polyApoly, polyEval_sub, polyEval_prodLinear, polyEval_foldr_add,
             List.map_map] at hz
  have h1 : ((List.range s).map ((fun t => r + t) ∘ fun i => (pSize s i : Int))) =
            (List.range s).map (fun i => r + (pSize s i : Int)) := by
    apply List.map_congr_left; intro i _; rfl
  have h2 : (List.range s).map (fun i =>
      polyEval (polyScale ((aMult s m i * pSize s i : Nat) : Int)
        (polyProdLinear (((List.range s).filter (fun j => j != i)).map (fun j => (pSize s j : Int))))) r) =
      (List.range s).map (fun i =>
        (aMult s m i * pSize s i : Int) *
        listProdInt (((List.range s).filter (fun j => j != i)).map (fun j => r + (pSize s j : Int)))) := by
    apply List.map_congr_left
    intro i _
    simp only [polyEval_scale, polyEval_prodLinear, Int.natCast_mul, List.map_map]
    rfl
  rw [h1, h2] at hz
  exact (Int.sub_eq_zero.mp hz).symm

/-! ## Section 6: Actual Adjacency Matrix `A(K(a·p))` & Full `n`-Vector Orthogonal Integer Eigenbasis -/

-- A vertex of K(a_0*p_0, ..., a_{s-1}*p_{s-1}) is a triple (sizeClass, partInClass, vertInPart).
structure Vert (s m : Nat) where
  cls : Nat
  prt : Nat
  pos : Nat
  hcls : cls < s
  hprt : prt < aMult s m cls
  hpos : pos < pSize s cls
deriving DecidableEq

def adjEntry {s m : Nat} (u v : Vert s m) : Int :=
  if u.cls == v.cls && u.prt == v.prt then 0 else 1

theorem adjEntry_symm {s m : Nat} (u v : Vert s m) : adjEntry u v = adjEntry v u := by
  simp only [adjEntry]
  by_cases h : u.cls = v.cls ∧ u.prt = v.prt
  · rcases h with ⟨h1, h2⟩; simp [h1, h2]
  · have h' : ¬(v.cls = u.cls ∧ v.prt = u.prt) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    simp [h, h']

theorem adjEntry_self {s m : Nat} (u : Vert s m) : adjEntry u u = 0 := by
  simp [adjEntry]

def allVerts (s m : Nat) : List (Vert s m) :=
  (List.range s).attach.flatMap (fun ⟨c, hc⟩ =>
    (List.range (aMult s m c)).attach.flatMap (fun ⟨p, hp⟩ =>
      (List.range (pSize s c)).attach.map (fun ⟨k, hk⟩ =>
        ⟨c, p, k, List.mem_range.mp hc, List.mem_range.mp hp, List.mem_range.mp hk⟩)))

def dot {s m : Nat} (f g : Vert s m → Int) : Int :=
  listSumInt ((allVerts s m).map (fun u => f u * g u))

def matVec {s m : Nat} (f : Vert s m → Int) (u : Vert s m) : Int :=
  listSumInt ((allVerts s m).map (fun v => adjEntry u v * f v))

def IsEigenVec {s m : Nat} (lam : Int) (f : Vert s m → Int) : Prop :=
  (∃ u : Vert s m, f u ≠ 0) ∧ ∀ u : Vert s m, matVec f u = lam * f u

-- Helper: sum of a function over allVerts equals triple nested sum over (c, p, k)!
theorem listSumInt_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    listSumInt ((xs.flatMap g).map f) = listSumInt (xs.map (fun x => listSumInt ((g x).map f))) := by
  induction xs with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    have hsum_app : ∀ l1 l2 : List Int, listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [listSumInt]
      | cons a l1 ihl => simp [listSumInt, ihl, Int.add_assoc]
    simp only [List.flatMap_cons, List.map_append, hsum_app, List.map_cons, listSumInt, ih]

theorem listSumInt_allVerts {s m : Nat} (f : Vert s m → Int) :
    listSumInt ((allVerts s m).map f) =
    listSumInt ((List.range s).map (fun c =>
      listSumInt ((List.range (aMult s m c)).map (fun p =>
        listSumInt ((List.range (pSize s c)).map (fun k =>
          if hc : c < s then
            if hp : p < aMult s m c then
              if hk : k < pSize s c then f ⟨c, p, k, hc, hp, hk⟩ else 0
            else 0
          else 0)))))) := by
  simp only [allVerts, listSumInt_flatMap, List.map_map]
  have hattach_eq : ∀ {α : Type} (xs : List α) (f : {a // a ∈ xs} → Int) (g : α → Int),
      (∀ x : {a // a ∈ xs}, f x = g x.1) → xs.attach.map f = xs.map g := by
    intro α xs f g hfg
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map]
      rw [hfg ⟨a, List.mem_cons_self⟩]
      exact congrArg (List.cons (g a))
        (ih (fun x => f ⟨x.1, List.mem_cons_of_mem a x.2⟩) (fun x => hfg ⟨x.1, List.mem_cons_of_mem a x.2⟩))
  refine congrArg listSumInt (hattach_eq (List.range s) _ _ ?_)
  intro ⟨c, hc⟩
  have hc' := List.mem_range.mp hc
  dsimp only
  refine congrArg listSumInt (hattach_eq (List.range (aMult s m c)) _ _ ?_)
  intro ⟨p, hp⟩
  have hp' := List.mem_range.mp hp
  dsimp only
  refine congrArg listSumInt (hattach_eq (List.range (pSize s c)) _ _ ?_)
  intro ⟨k, hk⟩
  have hk' := List.mem_range.mp hk
  simp [hc', hp', hk']

theorem length_allVerts (s m : Nat) : (allVerts s m).length = totalVerts s m := by
  simp only [allVerts, totalVerts, List.length_flatMap]
  have hsum_attach : ∀ {α : Type} (xs : List α) (g : α → Nat),
      listSumNat (xs.attach.map (fun ⟨a, _⟩ => g a)) = listSumNat (xs.map g) := by
    intro α xs g
    induction xs with
    | nil => simp [listSumNat]
    | cons a xs ih =>
      have : (a :: xs).attach.map (fun ⟨x, _⟩ => g x) = g a :: xs.attach.map (fun ⟨x, _⟩ => g x) := by
        simp [List.attach_cons, List.map_map, Function.comp]
      rw [this, List.map_cons, listSumNat, listSumNat, ih]
  have hlistsum_eq : ∀ xs : List Nat, xs.sum = listSumNat xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [listSumNat, ih]
  rw [hlistsum_eq, ← hsum_attach (List.range s)]
  congr 1; apply List.map_congr_left; intro ⟨c, _⟩ _
  rw [hlistsum_eq]
  simp only [List.length_map, List.length_attach, List.length_range]
  have hsum_const : ∀ (n k : Nat), listSumNat ((List.range n).attach.map (fun _ => k)) = n * k := by
    intro n k
    rw [hsum_attach (List.range n) (fun _ => k)]
    induction n with
    | zero => simp [listSumNat]
    | succ r ih =>
      rw [List.range_succ, List.map_append]
      have ha : ∀ l1 l2 : List Nat, listSumNat (l1 ++ l2) = listSumNat l1 + listSumNat l2 := by
        intro l1 l2; induction l1 with
        | nil => simp [listSumNat]
        | cons a l1 ihl => simp [listSumNat, ihl, Nat.add_assoc]
      rw [ha, ih]; simp [listSumNat, Nat.succ_mul]
  exact hsum_const (aMult s m c) (pSize s c)

-- Symmetry of `matVec` under `dot`: <A f, g> = <f, A g>!
theorem matVec_symm {s m : Nat} (f g : Vert s m → Int) :
    dot (matVec f) g = dot f (matVec g) := by
  have hswap : ∀ {α β : Type} (xs : List α) (ys : List β) (h : α → β → Int),
      listSumInt (xs.map (fun a => listSumInt (ys.map (fun b => h a b)))) =
      listSumInt (ys.map (fun b => listSumInt (xs.map (fun a => h a b)))) := by
    intro α β xs ys h
    induction xs with
    | nil =>
      simp only [List.map_nil, listSumInt]
      symm
      induction ys with
      | nil => simp [listSumInt]
      | cons b ys ih => simp [listSumInt, ih]
    | cons a xs ih =>
      have hadd : ∀ (zs : List β) (u v : β → Int),
          listSumInt (zs.map (fun b => u b + v b)) = listSumInt (zs.map u) + listSumInt (zs.map v) := by
        intro zs u v; induction zs with
        | nil => simp [listSumInt]
        | cons b zs ihz =>
          simp only [List.map_cons, listSumInt, ihz]
          simp [Int.add_assoc, Int.add_left_comm, Int.add_comm]
      simp only [List.map_cons, listSumInt, ih]
      rw [← hadd ys]
  have hmul_sum : ∀ {α : Type} (xs : List α) (k : Int) (h : α → Int),
      listSumInt (xs.map h) * k = listSumInt (xs.map (fun a => h a * k)) := by
    intro α xs k h; induction xs with
    | nil => simp [listSumInt]
    | cons a xs ih => simp [listSumInt, Int.add_mul, ih]
  have hmul_sum_l : ∀ {α : Type} (xs : List α) (k : Int) (h : α → Int),
      k * listSumInt (xs.map h) = listSumInt (xs.map (fun a => k * h a)) := by
    intro α xs k h; induction xs with
    | nil => simp [listSumInt]
    | cons a xs ih => simp [listSumInt, Int.mul_add, ih]
  simp only [dot, matVec, hmul_sum, hmul_sum_l]
  rw [hswap]
  congr 1; apply List.map_congr_left; intro v _
  congr 1; apply List.map_congr_left; intro u _
  rw [adjEntry_symm u v]
  simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem eigen_orthog {s m : Nat} {lam1 lam2 : Int} {f g : Vert s m → Int}
    (h1 : IsEigenVec lam1 f) (h2 : IsEigenVec lam2 g) (hne : lam1 ≠ lam2) :
    dot f g = 0 := by
  have hmul_l : ∀ k : Int, dot (fun u => k * f u) g = k * dot f g := by
    intro k; simp only [dot]
    have haux : ∀ (ys : List (Vert s m)),
        listSumInt (ys.map (fun u => k * f u * g u)) =
        k * listSumInt (ys.map (fun u => f u * g u)) := by
      intro ys; induction ys with
      | nil => simp [listSumInt]
      | cons u us ih =>
        simp only [List.map_cons, listSumInt, Int.mul_add]
        rw [ih, Int.mul_assoc]
    exact haux (allVerts s m)
  have hmul_r : ∀ k : Int, dot f (fun u => k * g u) = k * dot f g := by
    intro k; simp only [dot]
    have haux : ∀ (ys : List (Vert s m)),
        listSumInt (ys.map (fun u => f u * (k * g u))) =
        k * listSumInt (ys.map (fun u => f u * g u)) := by
      intro ys; induction ys with
      | nil => simp [listSumInt]
      | cons u us ih =>
        simp only [List.map_cons, listSumInt, ih, Int.mul_add]
        have : f u * (k * g u) = k * (f u * g u) := by
          simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [this]
    exact haux (allVerts s m)
  have heq : lam1 * dot f g = lam2 * dot f g := by
    have ha : dot (matVec f) g = lam1 * dot f g := by
      have : matVec f = fun u => lam1 * f u := funext h1.2
      rw [this, hmul_l]
    have hb : dot f (matVec g) = lam2 * dot f g := by
      have : matVec g = fun u => lam2 * g u := funext h2.2
      rw [this, hmul_r]
    rw [← ha, matVec_symm f g, hb]
  have hsub : (lam1 - lam2) * dot f g = 0 := by
    rw [Int.sub_mul, heq, Int.sub_self]
  have hd : lam1 - lam2 ≠ 0 := fun hz => hne (Int.sub_eq_zero.mp hz)
  exact (Int.mul_eq_zero.mp hsub).resolve_left hd

-- Helmert helper on Fin n: for k in 1..n-1, hvec k m = 1 (m<k), -k (m=k), 0 (m>k)!
def helmert (k m : Nat) : Int :=
  if m < k then 1 else if m = k then -(k : Int) else 0

theorem listSumInt_helmert_range {k n : Nat} (hk : k < n) :
    listSumInt ((List.range n).map (fun m => helmert k m)) = 0 := by
  induction n with
  | zero => omega
  | succ r ih =>
    rw [List.range_succ, List.map_append]
    have hadd : ∀ l1 l2 : List Int, listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [listSumInt]
      | cons a l1 ihl => simp [listSumInt, ihl, Int.add_assoc]
    rw [hadd]
    by_cases hkr : k = r
    · subst hkr
      have h1 : listSumInt ((List.range k).map (fun m => helmert k m)) = (k : Int) := by
        induction k with
        | zero => simp [listSumInt]
        | succ t iht =>
          have : (List.range (t + 1)).map (fun m => helmert (t + 1) m) =
                 (List.range (t + 1)).map (fun _ => (1 : Int)) := by
            apply List.map_congr_left; intro m hm; have := List.mem_range.mp hm; simp [helmert]; omega
          rw [this]
          have hones : ∀ q : Nat, listSumInt ((List.range q).map (fun _ => (1 : Int))) = (q : Int) := by
            intro q; induction q with
            | zero => simp [listSumInt]
            | succ q' ihq =>
              rw [List.range_succ, List.map_append, hadd, ihq]
              simp [listSumInt, Int.natCast_add]
          exact hones (t + 1)
      have htail : helmert k k = -(k : Int) := by simp [helmert]
      simp only [List.map_cons, List.map_nil, listSumInt, Int.add_zero]
      rw [h1, htail]; omega
    · have hlt : k < r := by omega
      rw [ih hlt]
      simp [listSumInt, helmert, show ¬(r < k) by omega, show r ≠ k by omega]

theorem listSumInt_helmert_mul {k1 k2 n : Nat} (h1 : k1 < k2) (h2 : k2 < n) :
    listSumInt ((List.range n).map (fun m => helmert k1 m * helmert k2 m)) = 0 := by
  have heq : (List.range n).map (fun m => helmert k1 m * helmert k2 m) =
             (List.range n).map (fun m => helmert k1 m) := by
    apply List.map_congr_left; intro m _
    simp only [helmert]
    split
    · split <;> simp_all <;> omega
    · split
      · split <;> simp_all <;> omega
      · simp
  rw [heq]
  exact listSumInt_helmert_range (Nat.lt_trans h1 h2)

theorem listSumInt_zero_fn {α : Type} (xs : List α) :
    listSumInt (xs.map (fun _ => (0 : Int))) = 0 := by
  induction xs with
  | nil => simp [listSumInt]
  | cons _ xs ih => simp [listSumInt, ih]

theorem listSumInt_single_fn (n target : Nat) (f : Nat → Int) (ht : target < n)
    (hz : ∀ k < n, k ≠ target → f k = 0) :
    listSumInt ((List.range n).map f) = f target :=
  listSumInt_single_nonzero f (List.mem_range.mpr ht) List.nodup_range
    (fun j hj hne => hz j (List.mem_range.mp hj) hne)

theorem listSumInt_const (n : Nat) (v : Int) :
    listSumInt ((List.range n).map (fun _ => v)) = (n : Int) * v := by
  induction n with
  | zero => simp [listSumInt]
  | succ r ih =>
    rw [List.range_succ, List.map_append]
    have hadd : ∀ l1 l2 : List Int, listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [listSumInt]
      | cons a l1 ihl => simp [listSumInt, ihl, Int.add_assoc]
    rw [hadd, ih]; simp [listSumInt, Int.add_mul, Int.natCast_add]

-- The three explicit integer eigenvector families!
-- Family 1: eigenvalue 0 (within a single part (c0, p0), index k in 1..pSize c0 - 1)
def vecFam1 {s m : Nat} (c0 p0 k : Nat) (u : Vert s m) : Int :=
  if u.cls == c0 && u.prt == p0 then helmert k u.pos else 0

-- Family 2: eigenvalue -pSize c0 (across parts of class c0, index j in 1..aMult c0 - 1)
def vecFam2 {s m : Nat} (c0 j : Nat) (u : Vert s m) : Int :=
  if u.cls == c0 then helmert j u.prt else 0

-- Family 3: eigenvalue r ∈ rootList s m (constant on each size class c)
def vecFam3 {s m : Nat} (r : Int) (u : Vert s m) : Int :=
  listProdInt (((List.range s).filter (fun j => j != u.cls)).map (fun j => r + (pSize s j : Int)))

-- Proof that all three families are EXACT eigenvectors of matVec!
theorem fam1_is_eigenvec {s m c0 p0 k : Nat}
    (hc0 : c0 < s) (hp0 : p0 < aMult s m c0) (hk1 : 1 ≤ k) (hk2 : k < pSize s c0) :
    IsEigenVec (s := s) (m := m) 0 (vecFam1 (s := s) (m := m) c0 p0 k) := by
  refine ⟨⟨⟨c0, p0, k, hc0, hp0, hk2⟩, by simp [vecFam1, helmert]; omega⟩, ?_⟩
  intro u
  rw [Int.zero_mul]
  simp only [matVec, listSumInt_allVerts]
  have hinner : ∀ c < s, ∀ p < aMult s m c,
      listSumInt ((List.range (pSize s c)).map (fun q =>
        if hc : c < s then if hp : p < aMult s m c then if hq : q < pSize s c then
          adjEntry u ⟨c, p, q, hc, hp, hq⟩ * vecFam1 c0 p0 k ⟨c, p, q, hc, hp, hq⟩
        else 0 else 0 else 0)) = 0 := by
    intro c hc p hp
    by_cases hmatch : c = c0 ∧ p = p0
    · rcases hmatch with ⟨rfl, rfl⟩
      have hfactor : listSumInt ((List.range (pSize s c)).map (fun q =>
          if hc' : c < s then if hp' : p < aMult s m c then if hq' : q < pSize s c then
            adjEntry u ⟨c, p, q, hc', hp', hq'⟩ * vecFam1 c p k ⟨c, p, q, hc', hp', hq'⟩
          else 0 else 0 else 0)) =
          (if u.cls == c && u.prt == p then (0 : Int) else 1) *
          listSumInt ((List.range (pSize s c)).map (fun q => helmert k q)) := by
        have hconst : ∀ (l : List Nat) (a : Int) (g : Nat → Int),
            a * listSumInt (l.map g) = listSumInt (l.map (fun x => a * g x)) := by
          intro l a g; induction l with
          | nil => simp [listSumInt]
          | cons x xs ih => simp [listSumInt, Int.mul_add, ih]
        rw [hconst]
        congr 1; apply List.map_congr_left; intro q hq
        have hq' := List.mem_range.mp hq
        simp [hc, hp, hq', adjEntry, vecFam1]
      rw [hfactor, listSumInt_helmert_range hk2, Int.mul_zero]
    · have : ((List.range (pSize s c)).map (fun q =>
          if hc' : c < s then if hp' : p < aMult s m c then if hq' : q < pSize s c then
            adjEntry u ⟨c, p, q, hc', hp', hq'⟩ * vecFam1 c0 p0 k ⟨c, p, q, hc', hp', hq'⟩
          else 0 else 0 else 0)) = (List.range (pSize s c)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro q hq
        have hq' := List.mem_range.mp hq
        simp [hc, hp, hq', vecFam1, hmatch]
      rw [this, listSumInt_zero_fn]
  have h1 : listSumInt ((List.range s).map (fun c =>
      listSumInt ((List.range (aMult s m c)).map (fun p =>
        listSumInt ((List.range (pSize s c)).map (fun q =>
          if hc : c < s then if hp : p < aMult s m c then if hq : q < pSize s c then
            adjEntry u ⟨c, p, q, hc, hp, hq⟩ * vecFam1 c0 p0 k ⟨c, p, q, hc, hp, hq⟩
          else 0 else 0 else 0)))))) =
      listSumInt ((List.range s).map (fun _ => (0 : Int))) := by
    congr 1; apply List.map_congr_left; intro c hc
    have hc' := List.mem_range.mp hc
    have hm : (List.range (aMult s m c)).map (fun p =>
        listSumInt ((List.range (pSize s c)).map (fun q =>
          if hc0' : c < s then if hp0' : p < aMult s m c then if hq0' : q < pSize s c then
            adjEntry u ⟨c, p, q, hc0', hp0', hq0'⟩ * vecFam1 c0 p0 k ⟨c, p, q, hc0', hp0', hq0'⟩
          else 0 else 0 else 0))) = (List.range (aMult s m c)).map (fun _ => (0 : Int)) := by
      apply List.map_congr_left; intro p hp
      exact hinner c hc' p (List.mem_range.mp hp)
    rw [hm, listSumInt_zero_fn]
  rw [h1, listSumInt_zero_fn]

theorem fam2_is_eigenvec {s m c0 j : Nat}
    (hc0 : c0 < s) (hj1 : 1 ≤ j) (hj2 : j < aMult s m c0) :
    IsEigenVec (s := s) (m := m) (-(pSize s c0 : Int)) (vecFam2 (s := s) (m := m) c0 j) := by
  refine ⟨⟨⟨c0, j, 0, hc0, hj2, pSize_pos⟩, by simp [vecFam2, helmert]; omega⟩, ?_⟩
  intro u
  simp only [matVec, listSumInt_allVerts]
  have hred : listSumInt ((List.range s).map (fun c =>
      listSumInt ((List.range (aMult s m c)).map (fun p =>
        listSumInt ((List.range (pSize s c)).map (fun q =>
          if hc : c < s then if hp : p < aMult s m c then if hq : q < pSize s c then
            adjEntry u ⟨c, p, q, hc, hp, hq⟩ * vecFam2 c0 j ⟨c, p, q, hc, hp, hq⟩
          else 0 else 0 else 0)))))) =
      listSumInt ((List.range (aMult s m c0)).map (fun p =>
        (if u.cls == c0 && u.prt == p then (0 : Int) else 1) *
        ((pSize s c0 : Int) * helmert j p))) := by
    rw [listSumInt_single_fn s c0 _ hc0]
    · congr 1; apply List.map_congr_left; intro p hp
      have hp' := List.mem_range.mp hp
      have heq : (List.range (pSize s c0)).map (fun q =>
          if hc : c0 < s then if hp0 : p < aMult s m c0 then if hq : q < pSize s c0 then
            adjEntry u ⟨c0, p, q, hc, hp0, hq⟩ * vecFam2 c0 j ⟨c0, p, q, hc, hp0, hq⟩
          else 0 else 0 else 0) =
          (List.range (pSize s c0)).map (fun _ =>
            (if u.cls == c0 && u.prt == p then (0 : Int) else 1) * helmert j p) := by
        apply List.map_congr_left; intro q hq
        have hq' := List.mem_range.mp hq
        simp [hc0, hp', hq', adjEntry, vecFam2]
      rw [heq, listSumInt_const]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    · intro c hc hne
      have hm : (List.range (aMult s m c)).map (fun p =>
          listSumInt ((List.range (pSize s c)).map (fun q =>
            if hc0' : c < s then if hp0' : p < aMult s m c then if hq0' : q < pSize s c then
              adjEntry u ⟨c, p, q, hc0', hp0', hq0'⟩ * vecFam2 c0 j ⟨c, p, q, hc0', hp0', hq0'⟩
            else 0 else 0 else 0))) = (List.range (aMult s m c)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro p hp
        have hp' := List.mem_range.mp hp
        have hz : (List.range (pSize s c)).map (fun q =>
            if hc0' : c < s then if hp0' : p < aMult s m c then if hq0' : q < pSize s c then
              adjEntry u ⟨c, p, q, hc0', hp0', hq0'⟩ * vecFam2 c0 j ⟨c, p, q, hc0', hp0', hq0'⟩
            else 0 else 0 else 0) = (List.range (pSize s c)).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left; intro q hq
          simp [hc, hp', List.mem_range.mp hq, vecFam2, hne]
        rw [hz, listSumInt_zero_fn]
      rw [hm, listSumInt_zero_fn]
  rw [hred]
  by_cases huc : u.cls = c0
  · have hm : (List.range (aMult s m c0)).map (fun p =>
        (if u.cls == c0 && u.prt == p then (0 : Int) else 1) * ((pSize s c0 : Int) * helmert j p)) =
        (List.range (aMult s m c0)).map (fun p =>
          (pSize s c0 : Int) * helmert j p +
          (if p = u.prt then -((pSize s c0 : Int) * helmert j u.prt) else 0)) := by
      apply List.map_congr_left; intro p _
      by_cases hpu : p = u.prt
      · subst hpu; simp [huc]; omega
      · simp [huc, hpu, show u.prt ≠ p by omega]
    rw [hm]
    have hsplit_sum : ∀ (l : List Nat) (f g : Nat → Int),
        listSumInt (l.map (fun x => f x + g x)) = listSumInt (l.map f) + listSumInt (l.map g) := by
      intro l f g; induction l with
      | nil => simp [listSumInt]
      | cons x xs ih =>
        simp only [List.map_cons, listSumInt, ih]
        simp [Int.add_assoc, Int.add_left_comm, Int.add_comm]
    rw [hsplit_sum]
    have hfac : listSumInt ((List.range (aMult s m c0)).map (fun p => (pSize s c0 : Int) * helmert j p)) =
        (pSize s c0 : Int) * listSumInt ((List.range (aMult s m c0)).map (fun p => helmert j p)) := by
      induction (List.range (aMult s m c0)) with
      | nil => simp [listSumInt]
      | cons x xs ih => simp [listSumInt, Int.mul_add, ih]
    rw [hfac, listSumInt_helmert_range hj2, Int.mul_zero, Int.zero_add]
    have hprt_lt : u.prt < aMult s m c0 := huc ▸ u.hprt
    rw [listSumInt_single_fn (aMult s m c0) u.prt _ hprt_lt (fun k _ hne => by simp [hne])]
    simp [vecFam2, huc, Int.neg_mul, Int.mul_neg]
  · have hm : (List.range (aMult s m c0)).map (fun p =>
        (if u.cls == c0 && u.prt == p then (0 : Int) else 1) * ((pSize s c0 : Int) * helmert j p)) =
        (List.range (aMult s m c0)).map (fun p => (pSize s c0 : Int) * helmert j p) := by
      apply List.map_congr_left; intro p _; simp [huc]
    rw [hm]
    have hfac : listSumInt ((List.range (aMult s m c0)).map (fun p => (pSize s c0 : Int) * helmert j p)) =
        (pSize s c0 : Int) * listSumInt ((List.range (aMult s m c0)).map (fun p => helmert j p)) := by
      induction (List.range (aMult s m c0)) with
      | nil => simp [listSumInt]
      | cons x xs ih => simp [listSumInt, Int.mul_add, ih]
    rw [hfac, listSumInt_helmert_range hj2, Int.mul_zero]
    simp [vecFam2, huc]

theorem rootList_nonzero_plus_p {s m j : Nat} {r : Int} (hs : 2 ≤ s) (hr : r ∈ rootList s m) (hj : j < s) :
    r + (pSize s j : Int) ≠ 0 := by
  simp only [rootList, List.mem_cons, List.mem_map, List.mem_range] at hr
  cases hr with
  | inl heq =>
    subst heq
    have : 0 < pSize s j := pSize_pos
    omega
  | inr h =>
    rcases h with ⟨k, hk, rfl⟩
    intro hz
    have heq : tVal s k = pSize s j := by omega
    simp only [tVal, pSize] at heq
    have hK : 0 < scaleK s := scaleK_pos
    have h2 : 2 * k + 1 = 2 * j := Nat.eq_of_mul_eq_mul_left hK (by omega)
    omega

theorem fam3_is_eigenvec {s m : Nat} {r : Int} (hs : 2 ≤ s) (hr : r ∈ rootList s m) :
    IsEigenVec (s := s) (m := m) r (vecFam3 (s := s) (m := m) r) := by
  let Q : Nat → Int := fun c =>
    listProdInt (((List.range s).filter (fun j => j != c)).map (fun j => r + (pSize s j : Int)))
  have hQ_ne : ∀ c < s, Q c ≠ 0 := by
    intro c _
    apply listProdInt_ne_zero
    intro x hx
    simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] at hx
    rcases hx with ⟨j, ⟨hj, _⟩, rfl⟩
    exact rootList_nonzero_plus_p hs hr hj
  have h0_lt : 0 < s := by omega
  refine ⟨⟨⟨0, 0, 0, h0_lt, by have hge : 2 ≤ aMult s m 0 := aMult_ge_two hs h0_lt; omega, pSize_pos⟩,
           hQ_ne 0 h0_lt⟩, ?_⟩
  intro u
  simp only [matVec, listSumInt_allVerts]
  have hsplit : listSumInt ((List.range s).map (fun c =>
      listSumInt ((List.range (aMult s m c)).map (fun p =>
        listSumInt ((List.range (pSize s c)).map (fun q =>
          if hc : c < s then if hp : p < aMult s m c then if hq : q < pSize s c then
            adjEntry u ⟨c, p, q, hc, hp, hq⟩ * vecFam3 r ⟨c, p, q, hc, hp, hq⟩
          else 0 else 0 else 0)))))) =
      listSumInt ((List.range s).map (fun c => (aMult s m c * pSize s c : Int) * Q c)) -
      (pSize s u.cls : Int) * Q u.cls := by
    have hrew : (List.range s).map (fun c =>
        listSumInt ((List.range (aMult s m c)).map (fun p =>
          listSumInt ((List.range (pSize s c)).map (fun q =>
            if hc : c < s then if hp : p < aMult s m c then if hq : q < pSize s c then
              adjEntry u ⟨c, p, q, hc, hp, hq⟩ * vecFam3 r ⟨c, p, q, hc, hp, hq⟩
            else 0 else 0 else 0))))) =
        (List.range s).map (fun c =>
          (aMult s m c * pSize s c : Int) * Q c +
          (if c = u.cls then -((pSize s u.cls : Int) * Q u.cls) else 0)) := by
      apply List.map_congr_left; intro c hc
      have hc' := List.mem_range.mp hc
      by_cases huc : c = u.cls
      · have hprt_lt : u.prt < aMult s m c := huc ▸ u.hprt
        have hpmap : (List.range (aMult s m c)).map (fun p =>
            listSumInt ((List.range (pSize s c)).map (fun q =>
              if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
                adjEntry u ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam3 r ⟨c, p, q, hc0, hp0, hq0⟩
              else 0 else 0 else 0))) =
            (List.range (aMult s m c)).map (fun p =>
              (pSize s c : Int) * Q c + (if p = u.prt then -((pSize s c : Int) * Q c) else 0)) := by
          apply List.map_congr_left; intro p hp
          have hp' := List.mem_range.mp hp
          by_cases hpu : p = u.prt
          · have hqmap : (List.range (pSize s c)).map (fun q =>
                if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
                  adjEntry u ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam3 r ⟨c, p, q, hc0, hp0, hq0⟩
                else 0 else 0 else 0) = (List.range (pSize s c)).map (fun _ => (0 : Int)) := by
              apply List.map_congr_left; intro q hq
              simp [hc', hp', List.mem_range.mp hq, adjEntry, huc, hpu]
            rw [hqmap, listSumInt_zero_fn]; simp [hpu]; omega
          · have hqmap : (List.range (pSize s c)).map (fun q =>
                if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
                  adjEntry u ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam3 r ⟨c, p, q, hc0, hp0, hq0⟩
                else 0 else 0 else 0) = (List.range (pSize s c)).map (fun _ => Q c) := by
              apply List.map_congr_left; intro q hq
              simp [hc', hp', List.mem_range.mp hq, adjEntry, vecFam3, Q, huc, hpu,
                    show u.prt ≠ p by omega,
                    show u.cls < s from u.hcls,
                    show p < aMult s m u.cls from huc ▸ hp',
                    show q < pSize s u.cls from huc ▸ List.mem_range.mp hq]
            rw [hqmap, listSumInt_const]; simp [hpu]
        rw [hpmap]
        have hsp : ∀ (l : List Nat) (f g : Nat → Int),
            listSumInt (l.map (fun x => f x + g x)) = listSumInt (l.map f) + listSumInt (l.map g) := by
          intro l f g; induction l with
          | nil => simp [listSumInt]
          | cons x xs ih => simp [listSumInt, ih, Int.add_assoc, Int.add_left_comm, Int.add_comm]
        rw [hsp, listSumInt_const, listSumInt_single_fn (aMult s m c) u.prt _ hprt_lt (fun k _ hne => by simp [hne])]
        simp [huc, Int.mul_assoc]
      · have hpmap : (List.range (aMult s m c)).map (fun p =>
            listSumInt ((List.range (pSize s c)).map (fun q =>
              if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
                adjEntry u ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam3 r ⟨c, p, q, hc0, hp0, hq0⟩
              else 0 else 0 else 0))) =
            (List.range (aMult s m c)).map (fun _ => (pSize s c : Int) * Q c) := by
          apply List.map_congr_left; intro p hp
          have hp' := List.mem_range.mp hp
          have hqmap : (List.range (pSize s c)).map (fun q =>
              if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
                adjEntry u ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam3 r ⟨c, p, q, hc0, hp0, hq0⟩
              else 0 else 0 else 0) = (List.range (pSize s c)).map (fun _ => Q c) := by
            apply List.map_congr_left; intro q hq
            simp [hc', hp', List.mem_range.mp hq, adjEntry, vecFam3, Q, show u.cls ≠ c by omega]
          rw [hqmap, listSumInt_const]
        rw [hpmap, listSumInt_const]
        simp [huc, Int.mul_assoc]
    rw [hrew]
    have hsp : ∀ (l : List Nat) (f g : Nat → Int),
        listSumInt (l.map (fun x => f x + g x)) = listSumInt (l.map f) + listSumInt (l.map g) := by
      intro l f g; induction l with
      | nil => simp [listSumInt]
      | cons x xs ih => simp [listSumInt, ih, Int.add_assoc, Int.add_left_comm, Int.add_comm]
    rw [hsp]
    rw [listSumInt_single_fn s u.cls
          (fun c => if c = u.cls then -((pSize s u.cls : Int) * Q u.cls) else 0)
          u.hcls (fun k _ hne => by simp [hne])]
    simp only [ite_true, Int.sub_eq_add_neg]
  rw [hsplit, root_quotient_eq hs hr]
  -- Extract factor (r + pSize s u.cls) from listProdInt ((List.range s).map (r + pSize s ·))!
  have hprod_extract : ∀ (xs : List Nat) (f : Nat → Int) (target : Nat),
      target ∈ xs → xs.Nodup →
      listProdInt (xs.map f) = f target * listProdInt ((xs.filter (fun j => j != target)).map f) := by
    intro xs f target ht hnd
    induction xs with
    | nil => cases ht
    | cons x xs ih =>
      have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      cases List.mem_cons.mp ht with
      | inl hxt =>
        subst hxt
        have hf : xs.filter (fun j => j != target) = xs :=
          List.filter_eq_self.mpr (fun j hj => by simp; intro he; exact hx_not (he ▸ hj))
        simp [listProdInt, hf]
      | inr hxs =>
        have hne : x ≠ target := fun he => hx_not (he ▸ hxs)
        simp only [List.map_cons, listProdInt, List.filter_cons]
        rw [show (x != target) = true from bne_iff_ne.mpr hne]
        simp only [ite_true, List.map_cons, listProdInt]
        rw [ih hxs hnd_xs]
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hprod_extract (List.range s) (fun j => r + (pSize s j : Int)) u.cls (List.mem_range.mpr u.hcls) List.nodup_range]
  change (r + (pSize s u.cls : Int)) * Q u.cls - (pSize s u.cls : Int) * Q u.cls = r * Q u.cls
  rw [Int.add_mul]
  simp only [Int.sub_eq_add_neg]
  omega

-- Complete list of n = totalVerts s m eigenpairs (eigenvalue, eigenvector)!
def fam1Pairs (s m : Nat) : List (Int × (Vert s m → Int)) :=
  (List.range s).flatMap (fun c =>
    (List.range (aMult s m c)).flatMap (fun p =>
      (List.range (pSize s c - 1)).map (fun k =>
        (0, vecFam1 c p (k + 1)))))

def fam2Pairs (s m : Nat) : List (Int × (Vert s m → Int)) :=
  (List.range s).flatMap (fun c =>
    (List.range (aMult s m c - 1)).map (fun j =>
      (-(pSize s c : Int), vecFam2 c (j + 1))))

def fam3Pairs (s m : Nat) : List (Int × (Vert s m → Int)) :=
  (rootList s m).map (fun r => (r, vecFam3 r))

def allEigenPairs (s m : Nat) : List (Int × (Vert s m → Int)) :=
  fam1Pairs s m ++ fam2Pairs s m ++ fam3Pairs s m

-- Exact count of allEigenPairs = totalVerts s m = n!
theorem length_allEigenPairs {s m : Nat} (hs : 2 ≤ s) :
    (allEigenPairs s m).length = totalVerts s m := by
  have hsum_eq : ∀ xs : List Nat, xs.sum = listSumNat xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [listSumNat, ih]
  have hlen1 : (fam1Pairs s m).length =
      listSumNat ((List.range s).map (fun c => aMult s m c * (pSize s c - 1))) := by
    simp only [fam1Pairs, List.length_flatMap, hsum_eq]
    congr 1; apply List.map_congr_left; intro c _
    have hc : ∀ q : Nat,
        listSumNat ((List.range q).map (fun _ => pSize s c - 1)) = q * (pSize s c - 1) := by
      intro q; induction q with
      | zero => simp [listSumNat]
      | succ t ih =>
        rw [List.range_succ, List.map_append]
        have ha : ∀ l1 l2 : List Nat, listSumNat (l1 ++ l2) = listSumNat l1 + listSumNat l2 := by
          intro l1 l2; induction l1 with
          | nil => simp [listSumNat]
          | cons a l1 ihl => simp [listSumNat, ihl, Nat.add_assoc]
        rw [ha, ih]; simp [listSumNat, Nat.succ_mul]
    simpa [List.length_map, List.length_range] using hc (aMult s m c)
  have hlen2 : (fam2Pairs s m).length =
      listSumNat ((List.range s).map (fun c => aMult s m c - 1)) := by
    simp only [fam2Pairs, List.length_flatMap, List.length_map, List.length_range, hsum_eq]
  have hlen3 : (fam3Pairs s m).length = s := by
    simp only [fam3Pairs, rootList, List.length_map, List.length_cons, List.length_range]; omega
  simp only [allEigenPairs, List.length_append, hlen1, hlen2, hlen3, totalVerts]
  have hcomb : ∀ (xs : List Nat),
      (∀ c ∈ xs, 1 ≤ aMult s m c ∧ 1 ≤ pSize s c) →
      listSumNat (xs.map (fun c => aMult s m c * (pSize s c - 1))) +
      listSumNat (xs.map (fun c => aMult s m c - 1)) + xs.length =
      listSumNat (xs.map (fun c => aMult s m c * pSize s c)) := by
    intro xs hxs
    induction xs with
    | nil => simp [listSumNat]
    | cons c xs ih =>
      have ⟨ha, hp⟩ := hxs c (by simp)
      have ih' := ih (fun d hd => hxs d (by simp [hd]))
      simp only [List.map_cons, listSumNat, List.length_cons]
      have hterm : aMult s m c * (pSize s c - 1) + (aMult s m c - 1) + 1 = aMult s m c * pSize s c := by
        have h1 : aMult s m c * (pSize s c - 1) + aMult s m c = aMult s m c * pSize s c := by
          calc aMult s m c * (pSize s c - 1) + aMult s m c
              = aMult s m c * (pSize s c - 1) + aMult s m c * 1 := by rw [Nat.mul_one]
            _ = aMult s m c * ((pSize s c - 1) + 1) := by rw [← Nat.mul_add]
            _ = aMult s m c * pSize s c := by rw [show (pSize s c - 1) + 1 = pSize s c by omega]
        omega
      omega
  have := hcomb (List.range s) (fun c hc =>
    ⟨Nat.le_trans (by decide : 1 ≤ 2) (aMult_ge_two (m := m) hs (List.mem_range.mp hc)),
     pSize_pos⟩)
  simpa [List.length_range] using this

-- Distinctness of all eigenvalues across distinct classes/roots:
theorem rootList_nodup (s m : Nat) : (rootList s m).Nodup := by
  simp only [rootList]
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro hmem
    simp only [List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨j, _, heq⟩
    have : 0 < tVal s j := by simp only [tVal]; omega
    omega
  · show ((List.range (s - 1)).map (fun j => -(tVal s j : Int))).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro a b hab heq
    have hK : 0 < scaleK s := scaleK_pos
    have : scaleK s * (2 * a + 1) < scaleK s * (2 * b + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hK
    simp only [tVal] at heq
    omega

-- Full pairwise orthogonality of ALL n vectors in `allEigenPairs s m`!
theorem allEigenPairs_valid {s m : Nat} (hs : 2 ≤ s) :
    ∀ p ∈ allEigenPairs s m, IsEigenVec p.1 p.2 := by
  intro p hp
  simp only [allEigenPairs, List.mem_append] at hp
  rcases hp with (h1 | h2) | h3
  · simp only [fam1Pairs, List.mem_flatMap, List.mem_map, List.mem_range] at h1
    rcases h1 with ⟨c, hc, q, hq, k, hk, rfl⟩
    exact fam1_is_eigenvec hc hq (by omega) (by omega)
  · simp only [fam2Pairs, List.mem_flatMap, List.mem_map, List.mem_range] at h2
    rcases h2 with ⟨c, hc, j, hj, rfl⟩
    exact fam2_is_eigenvec hc (by omega) (by omega)
  · simp only [fam3Pairs, List.mem_map] at h3
    rcases h3 with ⟨r, hr, rfl⟩
    exact fam3_is_eigenvec hs hr

theorem fam1_pairwise_orthog {s m : Nat} {c1 p1 k1 c2 p2 k2 : Nat}
    (hc1 : c1 < s) (hp1 : p1 < aMult s m c1) (hk1 : k1 < pSize s c1)
    (hc2 : c2 < s) (hp2 : p2 < aMult s m c2) (hk2 : k2 < pSize s c2)
    (hne : (c1, p1, k1) ≠ (c2, p2, k2)) :
    dot (vecFam1 (s := s) (m := m) c1 p1 k1) (vecFam1 c2 p2 k2) = 0 := by
  simp only [dot, listSumInt_allVerts]
  by_cases hcp : c1 = c2 ∧ p1 = p2
  · rcases hcp with ⟨rfl, rfl⟩
    have hkne : k1 ≠ k2 := fun h => hne (by simp [h])
    rw [listSumInt_single_fn s c1 _ hc1]
    · rw [listSumInt_single_fn (aMult s m c1) p1 _ hp1]
      · have hmap : (List.range (pSize s c1)).map (fun q =>
            if hc : c1 < s then if hp : p1 < aMult s m c1 then if hq : q < pSize s c1 then
              vecFam1 c1 p1 k1 ⟨c1, p1, q, hc, hp, hq⟩ * vecFam1 c1 p1 k2 ⟨c1, p1, q, hc, hp, hq⟩
            else 0 else 0 else 0) =
            (List.range (pSize s c1)).map (fun q => helmert k1 q * helmert k2 q) := by
          apply List.map_congr_left; intro q hq
          simp [hc1, hp1, List.mem_range.mp hq, vecFam1]
        rw [hmap]
        by_cases hlt : k1 < k2
        · exact listSumInt_helmert_mul hlt hk2
        · have hcomm : (List.range (pSize s c1)).map (fun q => helmert k1 q * helmert k2 q) =
                       (List.range (pSize s c1)).map (fun q => helmert k2 q * helmert k1 q) :=
            List.map_congr_left (fun q _ => Int.mul_comm _ _)
          rw [hcomm]
          exact listSumInt_helmert_mul (by omega) hk1
      · intro p hp hne_p
        have hz : (List.range (pSize s c1)).map (fun q =>
            if hc : c1 < s then if hp0 : p < aMult s m c1 then if hq : q < pSize s c1 then
              vecFam1 c1 p1 k1 ⟨c1, p, q, hc, hp0, hq⟩ * vecFam1 c1 p1 k2 ⟨c1, p, q, hc, hp0, hq⟩
            else 0 else 0 else 0) = (List.range (pSize s c1)).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left; intro q hq
          simp [hc1, hp, List.mem_range.mp hq, vecFam1, hne_p]
        rw [hz, listSumInt_zero_fn]
    · intro c hc hne_c
      have hm : (List.range (aMult s m c)).map (fun p =>
          listSumInt ((List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam1 c1 p1 k1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam1 c1 p1 k2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0))) = (List.range (aMult s m c)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro p hp
        have hz : (List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam1 c1 p1 k1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam1 c1 p1 k2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0) = (List.range (pSize s c)).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left; intro q hq
          simp [hc, List.mem_range.mp hp, List.mem_range.mp hq, vecFam1, hne_c]
        rw [hz, listSumInt_zero_fn]
      rw [hm, listSumInt_zero_fn]
  · have hm : (List.range s).map (fun c =>
        listSumInt ((List.range (aMult s m c)).map (fun p =>
          listSumInt ((List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam1 c1 p1 k1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam1 c2 p2 k2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0))))) = (List.range s).map (fun _ => (0 : Int)) := by
      apply List.map_congr_left; intro c hc
      have hinner : (List.range (aMult s m c)).map (fun p =>
          listSumInt ((List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam1 c1 p1 k1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam1 c2 p2 k2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0))) = (List.range (aMult s m c)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro p hp
        have hz : (List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam1 c1 p1 k1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam1 c2 p2 k2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0) = (List.range (pSize s c)).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left; intro q hq
          by_cases h1 : c = c1 ∧ p = p1
          · have h2 : ¬(c = c2 ∧ p = p2) := fun h => hcp ⟨h1.1.symm.trans h.1, h1.2.symm.trans h.2⟩
            simp [List.mem_range.mp hq, vecFam1, h1, h2, hcp]
          · simp [List.mem_range.mp hq, vecFam1, h1]
        rw [hz, listSumInt_zero_fn]
      rw [hinner, listSumInt_zero_fn]
    rw [hm, listSumInt_zero_fn]

theorem fam2_pairwise_orthog {s m : Nat} {c1 j1 c2 j2 : Nat}
    (hc1 : c1 < s) (hj1 : j1 < aMult s m c1)
    (hc2 : c2 < s) (hj2 : j2 < aMult s m c2)
    (hne : (c1, j1) ≠ (c2, j2)) :
    dot (vecFam2 (s := s) (m := m) c1 j1) (vecFam2 c2 j2) = 0 := by
  by_cases hceq : c1 = c2
  · subst hceq
    have hne_j : j1 ≠ j2 := fun h => hne (by simp [h])
    simp only [dot, listSumInt_allVerts]
    rw [listSumInt_single_fn s c1 _ hc1]
    · have hm : (List.range (aMult s m c1)).map (fun p =>
          listSumInt ((List.range (pSize s c1)).map (fun q =>
            if hc : c1 < s then if hp : p < aMult s m c1 then if hq : q < pSize s c1 then
              vecFam2 c1 j1 ⟨c1, p, q, hc, hp, hq⟩ * vecFam2 c1 j2 ⟨c1, p, q, hc, hp, hq⟩
            else 0 else 0 else 0))) =
          (List.range (aMult s m c1)).map (fun p =>
            (pSize s c1 : Int) * (helmert j1 p * helmert j2 p)) := by
        apply List.map_congr_left; intro p hp
        have hqmap : (List.range (pSize s c1)).map (fun q =>
            if hc : c1 < s then if hp0 : p < aMult s m c1 then if hq : q < pSize s c1 then
              vecFam2 c1 j1 ⟨c1, p, q, hc, hp0, hq⟩ * vecFam2 c1 j2 ⟨c1, p, q, hc, hp0, hq⟩
            else 0 else 0 else 0) =
            (List.range (pSize s c1)).map (fun _ => helmert j1 p * helmert j2 p) := by
          apply List.map_congr_left; intro q hq
          simp [hc1, List.mem_range.mp hp, List.mem_range.mp hq, vecFam2]
        rw [hqmap, listSumInt_const]
      rw [hm]
      have hfac : ∀ (l : List Nat) (k : Int) (g : Nat → Int),
          listSumInt (l.map (fun x => k * g x)) = k * listSumInt (l.map g) := by
        intro l k g; induction l with
        | nil => simp [listSumInt]
        | cons x xs ih => simp [listSumInt, Int.mul_add, ih]
      rw [hfac]
      have hz : listSumInt ((List.range (aMult s m c1)).map (fun p => helmert j1 p * helmert j2 p)) = 0 := by
        by_cases hlt : j1 < j2
        · exact listSumInt_helmert_mul hlt hj2
        · have hcomm : (List.range (aMult s m c1)).map (fun p => helmert j1 p * helmert j2 p) =
                       (List.range (aMult s m c1)).map (fun p => helmert j2 p * helmert j1 p) :=
            List.map_congr_left (fun p _ => Int.mul_comm _ _)
          rw [hcomm]; exact listSumInt_helmert_mul (by omega) hj1
      rw [hz, Int.mul_zero]
    · intro c hc hne_c
      have hm : (List.range (aMult s m c)).map (fun p =>
          listSumInt ((List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam2 c1 j1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam2 c1 j2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0))) = (List.range (aMult s m c)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro p hp
        have hz : (List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam2 c1 j1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam2 c1 j2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0) = (List.range (pSize s c)).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left; intro q hq
          simp [hc, List.mem_range.mp hp, List.mem_range.mp hq, vecFam2, hne_c]
        rw [hz, listSumInt_zero_fn]
      rw [hm, listSumInt_zero_fn]
  · -- Different size classes => different eigenvalues -p_{c1} ≠ -p_{c2}!
    have hlam_ne : -(pSize s c1 : Int) ≠ -(pSize s c2 : Int) := by
      intro heq
      by_cases hlt : c1 < c2
      · have := pSize_strict_mono (s := s) hlt; omega
      · have := pSize_strict_mono (s := s) (show c2 < c1 by omega); omega
    -- Use `eigen_orthog`? Notice `fam2_is_eigenvec` needs `1 <= j1`, so prove directly by support disjointness!
    simp only [dot, listSumInt_allVerts]
    have hm : (List.range s).map (fun c =>
        listSumInt ((List.range (aMult s m c)).map (fun p =>
          listSumInt ((List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam2 c1 j1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam2 c2 j2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0))))) = (List.range s).map (fun _ => (0 : Int)) := by
      apply List.map_congr_left; intro c hc
      have hinner : (List.range (aMult s m c)).map (fun p =>
          listSumInt ((List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam2 c1 j1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam2 c2 j2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0))) = (List.range (aMult s m c)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro p hp
        have hz : (List.range (pSize s c)).map (fun q =>
            if hc0 : c < s then if hp0 : p < aMult s m c then if hq0 : q < pSize s c then
              vecFam2 c1 j1 ⟨c, p, q, hc0, hp0, hq0⟩ * vecFam2 c2 j2 ⟨c, p, q, hc0, hp0, hq0⟩
            else 0 else 0 else 0) = (List.range (pSize s c)).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left; intro q hq
          by_cases h1 : c = c1
          · have h2 : c ≠ c2 := fun h => hceq (h1.symm.trans h)
            simp [List.mem_range.mp hq, vecFam2, h1, h2, hceq]
          · simp [List.mem_range.mp hq, vecFam2, h1]
        rw [hz, listSumInt_zero_fn]
      rw [hinner, listSumInt_zero_fn]
    rw [hm, listSumInt_zero_fn]

-- Pairwise orthogonality of all n eigenvectors in `allEigenPairs s m`!
theorem allEigenPairs_pairwise_orthog {s m : Nat} (hs : 2 ≤ s) :
    (allEigenPairs s m).Pairwise (fun a b => dot a.2 b.2 = 0) := by
  have h11 : (fam1Pairs s m).Pairwise (fun a b => dot a.2 b.2 = 0) := by
    simp only [fam1Pairs]
    have hflat_pw : ∀ {α β : Type} (xs : List α) (g : α → List β) (R : β → β → Prop),
        xs.Nodup →
        (∀ x ∈ xs, (g x).Pairwise R) →
        (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ a ∈ g x, ∀ b ∈ g y, R a b) →
        (xs.flatMap g).Pairwise R := by
      intro α β xs g R hnd hself hcross
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        have hx_not := (List.nodup_cons.mp hnd).1
        have hnd_xs := (List.nodup_cons.mp hnd).2
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨hself x (by simp),
                ih hnd_xs (fun y hy => hself y (by simp [hy]))
                          (fun y hy z hz hne => hcross y (by simp [hy]) z (by simp [hz]) hne), ?_⟩
        intro a ha b hb
        simp only [List.mem_flatMap] at hb
        rcases hb with ⟨y, hy, hby⟩
        exact hcross x (by simp) y (by simp [hy]) (fun he => hx_not (he ▸ hy)) a ha b hby
    apply hflat_pw _ _ _ List.nodup_range
    · intro c hc
      apply hflat_pw _ _ _ List.nodup_range
      · intro p hp
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ List.nodup_range
        intro k1 k2 hk1 hk2 hne
        have hk1' := List.mem_range.mp hk1
        have hk2' := List.mem_range.mp hk2
        exact fam1_pairwise_orthog (List.mem_range.mp hc) (List.mem_range.mp hp) (by omega)
          (List.mem_range.mp hc) (List.mem_range.mp hp) (by omega) (by intro h; simp at h; omega)
      · intro p1 hp1 p2 hp2 hne a ha b hb
        simp only [List.mem_map, List.mem_range] at ha hb
        rcases ha with ⟨k1, hk1, rfl⟩
        rcases hb with ⟨k2, hk2, rfl⟩
        exact fam1_pairwise_orthog (List.mem_range.mp hc) (List.mem_range.mp hp1) (by omega)
          (List.mem_range.mp hc) (List.mem_range.mp hp2) (by omega) (by intro h; simp at h; exact hne h.1)
    · intro c1 hc1 c2 hc2 hne a ha b hb
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨p1, hp1, k1, hk1, rfl⟩
      rcases hb with ⟨p2, hp2, k2, hk2, rfl⟩
      exact fam1_pairwise_orthog (List.mem_range.mp hc1) hp1 (by omega)
        (List.mem_range.mp hc2) hp2 (by omega) (by intro h; simp at h; exact hne h.1)
  have h22 : (fam2Pairs s m).Pairwise (fun a b => dot a.2 b.2 = 0) := by
    simp only [fam2Pairs]
    have hflat_pw : ∀ {α β : Type} (xs : List α) (g : α → List β) (R : β → β → Prop),
        xs.Nodup →
        (∀ x ∈ xs, (g x).Pairwise R) →
        (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ a ∈ g x, ∀ b ∈ g y, R a b) →
        (xs.flatMap g).Pairwise R := by
      intro α β xs g R hnd hself hcross
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        have hx_not := (List.nodup_cons.mp hnd).1
        have hnd_xs := (List.nodup_cons.mp hnd).2
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨hself x (by simp),
                ih hnd_xs (fun y hy => hself y (by simp [hy]))
                          (fun y hy z hz hne => hcross y (by simp [hy]) z (by simp [hz]) hne), ?_⟩
        intro a ha b hb
        simp only [List.mem_flatMap] at hb
        rcases hb with ⟨y, hy, hby⟩
        exact hcross x (by simp) y (by simp [hy]) (fun he => hx_not (he ▸ hy)) a ha b hby
    apply hflat_pw _ _ _ List.nodup_range
    · intro c hc
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro j1 j2 hj1 hj2 hne
      have hj1' := List.mem_range.mp hj1
      have hj2' := List.mem_range.mp hj2
      exact fam2_pairwise_orthog (List.mem_range.mp hc) (by omega)
        (List.mem_range.mp hc) (by omega) (by intro h; simp at h; omega)
    · intro c1 hc1 c2 hc2 hne a ha b hb
      simp only [List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨j1, hj1, rfl⟩
      rcases hb with ⟨j2, hj2, rfl⟩
      exact fam2_pairwise_orthog (List.mem_range.mp hc1) (by omega)
        (List.mem_range.mp hc2) (by omega) (by intro h; simp at h; exact hne h.1)
  have h33 : (fam3Pairs s m).Pairwise (fun a b => dot a.2 b.2 = 0) := by
    simp only [fam3Pairs, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (rootList_nodup s m)
    intro r1 r2 hr1 hr2 hne
    exact eigen_orthog (fam3_is_eigenvec hs hr1) (fam3_is_eigenvec hs hr2) hne
  have hne12 : ∀ a ∈ fam1Pairs s m, ∀ b ∈ fam2Pairs s m, a.1 ≠ b.1 := by
    intro a ha b hb
    simp only [fam1Pairs, fam2Pairs, List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
    rcases ha with ⟨_, _, _, _, _, _, rfl⟩
    rcases hb with ⟨c, _, _, _, rfl⟩
    have : 0 < pSize s c := pSize_pos
    omega
  have hne13 : ∀ a ∈ fam1Pairs s m, ∀ b ∈ fam3Pairs s m, a.1 ≠ b.1 := by
    intro a ha b hb
    simp only [fam1Pairs, fam3Pairs, List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
    rcases ha with ⟨_, _, _, _, _, _, rfl⟩
    rcases hb with ⟨r, hr, rfl⟩
    simp only [rootList, List.mem_cons, List.mem_map, List.mem_range] at hr
    cases hr with
    | inl hL =>
      subst hL
      have hcd : 0 < commonDen s := commonDen_pos
      have h1 : 0 < (m + 2) * commonDen s + (commonDen s - 1) := by
        have := Nat.mul_le_mul_right (commonDen s) (by omega : 1 ≤ m + 2); omega
      have h2 : 0 < pProdAll s :=
        listProdNat_pos (by intro x hx; simp at hx; rcases hx with ⟨i, _, rfl⟩; exact pSize_pos)
      have : 0 < LVal s m := Nat.mul_pos h1 h2
      omega
    | inr ht =>
      rcases ht with ⟨j, _, rfl⟩
      have : 0 < tVal s j := by simp only [tVal]; omega
      omega
  have hne23 : ∀ a ∈ fam2Pairs s m, ∀ b ∈ fam3Pairs s m, a.1 ≠ b.1 := by
    intro a ha b hb
    simp only [fam2Pairs, fam3Pairs, List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
    rcases ha with ⟨c, hc, _, _, rfl⟩
    rcases hb with ⟨r, hr, rfl⟩
    intro heq
    have := rootList_nonzero_plus_p hs hr hc
    omega
  simp only [allEigenPairs]
  rw [List.pairwise_append]
  refine ⟨?_, h33, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨h11, h22, ?_⟩
    intro a ha b hb
    exact eigen_orthog
      (allEigenPairs_valid hs a (by simp [allEigenPairs, ha]))
      (allEigenPairs_valid hs b (by simp [allEigenPairs, hb]))
      (hne12 a ha b hb)
  · intro a ha b hb
    have hlam : a.1 ≠ b.1 := by
      cases List.mem_append.mp ha with
      | inl h1 => exact hne13 a h1 b hb
      | inr h2 => exact hne23 a h2 b hb
    have ha_mem : a ∈ allEigenPairs s m := List.mem_append_left _ ha
    have hb_mem : b ∈ allEigenPairs s m := List.mem_append_right _ hb
    exact eigen_orthog
      (allEigenPairs_valid hs a ha_mem)
      (allEigenPairs_valid hs b hb_mem)
      hlam

-- Strict monotonicity of totalVerts s m in m (hence INFINITELY MANY non-isomorphic graphs!)
theorem totalVerts_strict_mono {s m1 m2 : Nat} (hs : 2 ≤ s) (h : m1 < m2) :
    totalVerts s m1 < totalVerts s m2 := by
  have hP_pos : 0 < pProdAll s :=
    listProdNat_pos (by intro x hx; simp at hx; rcases hx with ⟨i, _, rfl⟩; exact pSize_pos)
  have hL_lt : ∀ i < s, aMult s m1 i < aMult s m2 i := by
    intro i hi
    simp only [aMult, cNum]
    have hc_pos : 0 < (commonDen s / denAbs s i) * numAbs s i :=
      Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd commonDen_pos (denAbs_dvd_commonDen hi)) denAbs_pos) (numAbs_pos hs)
    have hstep : pSize s i * commonDen s ≤ LVal s m2 - LVal s m1 := by
      simp only [LVal]
      have hd : m1 + 2 + 1 ≤ m2 + 2 := by omega
      have hsub : ((m2 + 2) * commonDen s + (commonDen s - 1)) -
                  ((m1 + 2) * commonDen s + (commonDen s - 1)) = (m2 - m1) * commonDen s := by
        have : m2 + 2 = (m1 + 2) + (m2 - m1) := by omega
        rw [this, Nat.add_mul]; omega
      have hle_m : commonDen s ≤ (m2 - m1) * commonDen s := by
        simpa using Nat.mul_le_mul_right (commonDen s) (by omega : 1 ≤ m2 - m1)
      have hle_p : pSize s i ≤ pProdAll s := Nat.le_of_dvd hP_pos (pSize_dvd_pProdAll hi)
      rw [← Nat.sub_mul, hsub]
      calc pSize s i * commonDen s
          = commonDen s * pSize s i := Nat.mul_comm _ _
        _ ≤ (m2 - m1) * commonDen s * pProdAll s := Nat.mul_le_mul hle_m hle_p
    have hd1 := pSize_mul_N_dvd_pSize_add_LVal (m := m1) hi
    have hd2 := pSize_mul_N_dvd_pSize_add_LVal (m := m2) hi
    have hq_lt : (pSize s i + LVal s m1) / (pSize s i * commonDen s) <
                 (pSize s i + LVal s m2) / (pSize s i * commonDen s) := by
      have hpos : 0 < pSize s i * commonDen s := Nat.mul_pos pSize_pos commonDen_pos
      have h1 := Nat.div_mul_cancel hd1
      have h2 := Nat.div_mul_cancel hd2
      have hL12 : LVal s m1 ≤ LVal s m2 := by
        simp only [LVal]
        exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right (commonDen s) (by omega : m1 + 2 ≤ m2 + 2); omega)
      have hmul_lt : ((pSize s i + LVal s m1) / (pSize s i * commonDen s)) * (pSize s i * commonDen s) <
                     ((pSize s i + LVal s m2) / (pSize s i * commonDen s)) * (pSize s i * commonDen s) := by
        rw [h1, h2]; omega
      exact (Nat.mul_lt_mul_right hpos).mp hmul_lt
    exact Nat.mul_lt_mul_of_pos_right hq_lt hc_pos
  simp only [totalVerts]
  have hsum_lt : ∀ (xs : List Nat), xs ≠ [] →
      (∀ i ∈ xs, aMult s m1 i < aMult s m2 i) →
      listSumNat (xs.map (fun i => aMult s m1 i * pSize s i)) <
      listSumNat (xs.map (fun i => aMult s m2 i * pSize s i)) := by
    intro xs hne hall
    induction xs with
    | nil => exact absurd rfl hne
    | cons x xs ih =>
      simp only [List.map_cons, listSumNat]
      have hlt_x : aMult s m1 x * pSize s x < aMult s m2 x * pSize s x :=
        Nat.mul_lt_mul_of_pos_right (hall x (by simp)) pSize_pos
      cases xs with
      | nil => simp [listSumNat]; exact hlt_x
      | cons y ys =>
        have hlt_tail := ih (by simp) (fun z hz => hall z (by simp [hz]))
        omega
  exact hsum_lt (List.range s) (by intro he; have := congrArg List.length he; simp at this; omega)
    (fun i hi => hL_lt i (List.mem_range.mp hi))

/-! ## Section 7: The main theorems -/

-- Exact orthogonal integer eigenbasis specification for K(a_0*p_0, ..., a_{s-1}*p_{s-1}):
theorem theorem1_integral_multipartite_all_s_ge_2 (s : Nat) (hs : 2 ≤ s) (m : Nat) :
    -- 1. Strictly increasing pairwise-coprime positive part sizes
    (∀ i < s, 0 < pSize s i) ∧
    (∀ i j, i < j → j < s → pSize s i < pSize s j) ∧
    (∀ i j, i < s → j < s → i ≠ j → Nat.Coprime (pSize s i) (pSize s j)) ∧
    -- 2. Multiplicities >= 2 (all parts appear at least twice; connected diam-2 graph)
    (∀ i < s, 2 ≤ aMult s m i) ∧
    -- 3. Universal quotient characteristic polynomial factorization over ALL x : Int
    (∀ x : Int, polyEval (polyApoly s m) x = polyEval (polyRHS s m) x) ∧
    -- 4. Full n = totalVerts s m orthogonal integer eigenbasis of the exact adjacency matrix A
    (allEigenPairs s m).length = (allVerts s m).length ∧
    (∀ pair ∈ allEigenPairs s m, IsEigenVec pair.1 pair.2) ∧
    (allEigenPairs s m).Pairwise (fun a b => dot a.2 b.2 = 0) := by
  refine ⟨fun _ _ => pSize_pos,
          fun _ _ h _ => pSize_strict_mono h,
          fun _ _ hi hj hne => pSize_pairwise_coprime hi hj hne,
          fun _ hi => aMult_ge_two hs hi,
          fun x => theorem1_poly_factorization hs x,
          by rw [length_allEigenPairs hs, length_allVerts],
          allEigenPairs_valid hs,
          allEigenPairs_pairwise_orthog hs⟩

-- Infinitely many distinct vertex counts for EVERY s >= 2 (plus s = 1 edgeless K(m+1)):
theorem theorem1_infinitely_many_all_s (s : Nat) (hs : 1 ≤ s) :
    if 2 ≤ s then
      (∀ m1 m2 : Nat, m1 < m2 → totalVerts s m1 < totalVerts s m2) ∧
      (∀ m : Nat,
        (∀ i j, i < j → j < s → pSize s i < pSize s j) ∧
        (∀ i < s, 2 ≤ aMult s m i) ∧
        (allEigenPairs s m).length = (allVerts s m).length ∧
        (∀ pair ∈ allEigenPairs s m, IsEigenVec pair.1 pair.2) ∧
        (allEigenPairs s m).Pairwise (fun a b => dot a.2 b.2 = 0))
    else
      -- s = 1: K(1 * (m + 1)) is the edgeless graph on m + 1 vertices;
      -- its adjacency matrix A(u,v) = 0 has a full orthogonal integer eigenbasis
      -- of m + 1 standard basis vectors, all with eigenvalue 0 ∈ Int.
      (∀ m : Nat,
        let adj : Fin (m + 1) → Fin (m + 1) → Int := fun _ _ => 0
        let basis : List (Int × (Fin (m + 1) → Int)) :=
          (List.finRange (m + 1)).map (fun u => ((0 : Int), fun w => if w = u then (1 : Int) else 0))
        basis.length = m + 1 ∧
        (∀ pair ∈ basis,
          (∃ u : Fin (m + 1), pair.2 u ≠ 0) ∧
          (∀ w : Fin (m + 1),
            listSumInt ((List.finRange (m + 1)).map (fun v => adj w v * pair.2 v)) = pair.1 * pair.2 w)) ∧
        basis.Pairwise (fun a b =>
          listSumInt ((List.finRange (m + 1)).map (fun w => a.2 w * b.2 w)) = 0)) := by
  split
  · next h2 =>
    exact ⟨fun _ _ hlt => totalVerts_strict_mono h2 hlt,
           fun m => ⟨fun _ _ h _ => pSize_strict_mono h,
                     fun _ hi => aMult_ge_two h2 hi,
                     by rw [length_allEigenPairs h2, length_allVerts],
                     allEigenPairs_valid h2,
                     allEigenPairs_pairwise_orthog h2⟩⟩
  · next _ =>
    intro m
    refine ⟨by simp [List.length_finRange], ?_, ?_⟩
    · intro pair hp
      simp only [List.mem_map] at hp
      rcases hp with ⟨u, _, rfl⟩
      refine ⟨⟨u, by simp⟩, ?_⟩
      intro w
      simp [listSumInt_zero_fn]
    · simp only [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (m + 1))
      intro u v _ _ hne
      have hz : (List.finRange (m + 1)).map (fun w =>
          (if w = u then (1 : Int) else 0) * (if w = v then (1 : Int) else 0)) =
          (List.finRange (m + 1)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro w _
        by_cases hwu : w = u
        · simp [hwu, hne]
        · simp [hwu]
      rw [hz, listSumInt_zero_fn]

-- Concrete kernel check of the README s = 3 example: K(1473*1, 58*17, 45*33),
-- quotient characteristic polynomial A(x) = (x - 3927)(x + 9)(x + 25)!
def s3_ex_A : Poly :=
  let ps : List Int := [1, 17, 33]
  let aps : List (Int × Int) := [(1473, 1), (986, 17), (1485, 33)]
  let sumPart := aps.foldr (fun (ap, p) acc =>
    polyAdd (polyScale ap (polyProdLinear (ps.filter (fun q => q != p)))) acc) []
  polySub (polyProdLinear ps) sumPart

def s3_ex_RHS : Poly :=
  polyMul (polyLinear (-3927)) (polyProdLinear [9, 25])

theorem s3_readme_example_exact :
    s3_ex_A = s3_ex_RHS ∧
    (1473 * 1 + 58 * 17 + 45 * 33 = 3944) ∧
    (polyEval s3_ex_A 3927 = 0) ∧
    (polyEval s3_ex_A (-9) = 0) ∧
    (polyEval s3_ex_A (-25) = 0) := by
  decide

#print axioms theorem1_poly_factorization
#print axioms theorem1_integral_multipartite_all_s_ge_2
#print axioms theorem1_infinitely_many_all_s
#print axioms s3_readme_example_exact

end IntegralMultipartiteThm1
