/-
  Problem id=6644180:
  "On metric dimension of convex polytopes with pendant edges"
  (Imran, Bokhary, Baig, Tomescu 2016)

  Zero-import Lean 4.36.0 formalization containing:
  1. General definitions: simple undirected graph, exact shortest-walk distance `IsDist`,
     resolving set `Resolves`, exact metric dimension `HasDim`, 3-connectivity
     `IsThreeConnected`, combinatorial rotation system + Euler formula `IsPlanarPolytope`.
  2. General graph operation `attachPendants G face` attaching one pendant edge to
     each vertex of a duplicate-free list `face`.
  3. General distance characterization lemma for `attachPendants` and universal lower
     bound theorem: for EVERY connected graph G and EVERY facial cycle F,
     any resolving set W' of G' projects to a resolving set of G of size <= |W'|
     (so dim(G') >= dim(G) always holds).
  4. General Pendant Dominance Lemma: replacing any vertex u in F inside a resolving
     set W' of G' by its pendant neighbor p_u preserves resolving.
  5. Concrete certified counterexample(s) appended after exact census finishes.
-/

namespace MetricDim6644180

/-- Finite simple undirected graph on vertex set `Fin n`. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- Walk of exact length `k` from `u` to `v` in `G`. -/
inductive Walk {n : Nat} (G : Graph n) : Nat → Fin n → Fin n → Prop where
  | nil (u : Fin n) : Walk G 0 u u
  | cons {k : Nat} {u w v : Fin n} :
      G.adj u w = true → Walk G k w v → Walk G (k + 1) u v

/-- Exact shortest-path distance matrix predicate. -/
def IsDist {n : Nat} (G : Graph n) (d : Fin n → Fin n → Nat) : Prop :=
  (∀ u v, Walk G (d u v) u v) ∧ (∀ u v k, Walk G k u v → d u v ≤ k)

/-- Certificate check implying `IsDist G d` (fast kernel verification). -/
structure DistCert {n : Nat} (G : Graph n) (d : Fin n → Fin n → Nat) : Prop where
  diag_zero : ∀ u, d u u = 0
  eq_of_zero : ∀ u v, d u v = 0 → u = v
  step_down : ∀ u v, d u v > 0 → ∃ w, G.adj u w = true ∧ d w v + 1 = d u v
  tri_step : ∀ u w v, G.adj u w = true → d u v ≤ d w v + 1

theorem isDist_of_cert {n : Nat} {G : Graph n} {d : Fin n → Fin n → Nat}
    (hc : DistCert G d) : IsDist G d := by
  constructor
  · intro u v
    have hwalk : ∀ m (a b : Fin n), d a b = m → Walk G m a b := by
      intro m
      induction m with
      | zero =>
        intro a b hab
        have hEq := hc.eq_of_zero a b hab
        subst hEq
        exact Walk.nil a
      | succ k ih =>
        intro a b hab
        have hpos : d a b > 0 := by omega
        obtain ⟨w, hadj, hw⟩ := hc.step_down a b hpos
        have hw' : d w b = k := by omega
        exact Walk.cons hadj (ih w b hw')
    exact hwalk (d u v) u v rfl
  · intro u v k hw
    induction hw with
    | nil a =>
      have := hc.diag_zero a
      omega
    | @cons k' a b c hadj _ ih =>
      have htri := hc.tri_step a b c hadj
      omega

/-- Uniqueness of `IsDist`. -/
theorem isDist_unique {n : Nat} {G : Graph n} {d₁ d₂ : Fin n → Fin n → Nat}
    (h₁ : IsDist G d₁) (h₂ : IsDist G d₂) : ∀ u v, d₁ u v = d₂ u v := by
  intro u v
  have a := h₂.2 u v (d₁ u v) (h₁.1 u v)
  have b := h₁.2 u v (d₂ u v) (h₂.1 u v)
  omega

/-- A list of vertices `W` resolves distance matrix `d`. -/
def Resolves {n : Nat} (d : Fin n → Fin n → Nat) (W : List (Fin n)) : Prop :=
  ∀ a b : Fin n, (∀ w, w ∈ W → d w a = d w b) → a = b

/-- `HasDim d k`: exact metric dimension is `k`. -/
def HasDim {n : Nat} (d : Fin n → Fin n → Nat) (k : Nat) : Prop :=
  (∃ W : List (Fin n), W.length = k ∧ Resolves d W) ∧
  (∀ W : List (Fin n), W.length < k → ¬ Resolves d W)

/-- If every list of length `m` fails to resolve `d`, then every list of length `≤ m` fails. -/
theorem no_resolve_le_of_eq {n : Nat} {d : Fin n → Fin n → Nat} {m : Nat}
    (hne : 0 < n)
    (h : ∀ W : List (Fin n), W.length = m → ¬ Resolves d W) :
    ∀ W : List (Fin n), W.length ≤ m → ¬ Resolves d W := by
  intro W hlen hres
  let z : Fin n := ⟨0, hne⟩
  let W' := W ++ List.replicate (m - W.length) z
  have hW'len : W'.length = m := by
    simp [W', List.length_append, List.length_replicate]
    omega
  have hW'res : Resolves d W' := by
    intro a b hab
    exact hres a b (fun w hw => hab w (List.mem_append_left _ hw))
  exact h W' hW'len hW'res

/-- Walk avoiding two vertices `b1, b2`. -/
inductive WalkAvoid {n : Nat} (G : Graph n) (b1 b2 : Fin n) : Nat → Fin n → Fin n → Prop where
  | nil {u : Fin n} : u ≠ b1 → u ≠ b2 → WalkAvoid G b1 b2 0 u u
  | cons {k : Nat} {u w v : Fin n} :
      u ≠ b1 → u ≠ b2 → G.adj u w = true →
      WalkAvoid G b1 b2 k w v → WalkAvoid G b1 b2 (k + 1) u v

/-- Vertex 3-connectivity: `n ≥ 4` and deleting any pair of vertices leaves a connected graph. -/
def IsThreeConnected {n : Nat} (G : Graph n) : Prop :=
  4 ≤ n ∧
  ∀ b1 b2 u v : Fin n,
    u ≠ b1 → u ≠ b2 → v ≠ b1 → v ≠ b2 →
    ∃ k, WalkAvoid G b1 b2 k u v

/-- Certificate for `IsThreeConnected`: a spanning tree rooted at `r` inside `G - {b1, b2}`
    encoded by parent depth `depth u`. -/
def checkAvoidReach {n : Nat} (G : Graph n) (b1 b2 r : Fin n) (depth : Fin n → Nat) : Bool :=
  (decide (r ≠ b1) && decide (r ≠ b2) && (depth r == 0)) &&
  (List.finRange n).all fun u =>
    if u == b1 || u == b2 || u == r then true
    else
      (depth u > 0) &&
      (List.finRange n).any fun w =>
        (w != b1) && (w != b2) && G.adj u w && (depth w + 1 == depth u)

theorem walkAvoid_symm {n : Nat} {G : Graph n} {b1 b2 : Fin n} {k : Nat} {u v : Fin n}
    (h : WalkAvoid G b1 b2 k u v) : WalkAvoid G b1 b2 k v u := by
  have append : ∀ {k1 k2 : Nat} {a b c : Fin n},
      WalkAvoid G b1 b2 k1 a b → WalkAvoid G b1 b2 k2 b c →
      WalkAvoid G b1 b2 (k1 + k2) a c := by
    intro k1 k2 a b c h1 h2
    induction h1 with
    | nil ha1 ha2 =>
      simpa using h2
    | @cons k' x y z hx1 hx2 hadj _ ih =>
      have := WalkAvoid.cons hx1 hx2 hadj (ih h2)
      have heq : k' + 1 + k2 = k' + k2 + 1 := by omega
      exact heq ▸ this
  induction h with
  | nil hu1 hu2 => exact WalkAvoid.nil hu1 hu2
  | @cons k' x y z hx1 hx2 hadj hyz ih =>
    have hstep : WalkAvoid G b1 b2 1 y x :=
      WalkAvoid.cons (by
        cases hyz with
        | nil hy1 _ => exact hy1
        | cons hy1 _ _ _ => exact hy1)
        (by
        cases hyz with
        | nil _ hy2 => exact hy2
        | cons _ hy2 _ _ => exact hy2)
        (by rw [G.symm]; exact hadj)
        (WalkAvoid.nil hx1 hx2)
    have := append ih hstep
    exact this

theorem walkAvoid_to_root {n : Nat} {G : Graph n} {b1 b2 r : Fin n} {depth : Fin n → Nat}
    (h : checkAvoidReach G b1 b2 r depth = true) :
    ∀ u : Fin n, u ≠ b1 → u ≠ b2 → ∃ k, WalkAvoid G b1 b2 k u r := by
  have h1 : r ≠ b1 ∧ r ≠ b2 ∧ depth r = 0 ∧
      ∀ u : Fin n, u ≠ b1 → u ≠ b2 → u ≠ r →
        depth u > 0 ∧ ∃ w : Fin n, w ≠ b1 ∧ w ≠ b2 ∧ G.adj u w = true ∧ depth w + 1 = depth u := by
    simp only [checkAvoidReach, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.mem_finRange, true_implies] at h
    rcases h with ⟨⟨⟨hr1, hr2⟩, hdr⟩, hall⟩
    refine ⟨hr1, hr2, hdr, fun u hu1 hu2 hur => ?_⟩
    have hu := hall u
    simp only [Bool.or_eq_true, beq_iff_eq, hu1, hu2, hur, or_self, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
      bne_iff_ne] at hu
    rcases hu with ⟨hpos, w, ⟨⟨⟨hw1, hw2⟩, hadj⟩, hdw⟩⟩
    exact ⟨hpos, w, hw1, hw2, hadj, hdw⟩
  rcases h1 with ⟨hr1, hr2, _, hstep⟩
  have ind : ∀ m (u : Fin n), u ≠ b1 → u ≠ b2 → depth u = m → ∃ k, WalkAvoid G b1 b2 k u r := by
    intro m
    induction m with
    | zero =>
      intro u hu1 hu2 hd0
      by_cases hur : u = r
      · subst hur; exact ⟨0, WalkAvoid.nil hu1 hu2⟩
      · have hpos := (hstep u hu1 hu2 hur).1
        omega
    | succ k ih =>
      intro u hu1 hu2 hdk
      by_cases hur : u = r
      · subst hur; exact ⟨0, WalkAvoid.nil hu1 hu2⟩
      · obtain ⟨_, w, hw1, hw2, hadj, hdw⟩ := hstep u hu1 hu2 hur
        have hwk : depth w = k := by omega
        obtain ⟨kw, hwalk⟩ := ih w hw1 hw2 hwk
        exact ⟨kw + 1, WalkAvoid.cons hu1 hu2 hadj hwalk⟩
  intro u hu1 hu2
  exact ind (depth u) u hu1 hu2 rfl

/-- Given a planar graph `G` with rotation system `rot` and facial cycle list `faces`,
    check that `(rot, faces)` defines a valid genus-0 (planar) 2-cell embedding:
    1. Every `rot u` is duplicate-free and contains exactly the neighbors of `u`.
    2. Every face is a duplicate-free cycle of length `≥ 3`.
    3. Every consecutive directed edge `(u, v)` in every face obeys `next = prev_in(rot v, u)`.
    4. All directed edges across all faces are pairwise distinct and total `2 * E`.
    5. Euler's formula holds: `n + faces.length = E + 2`. -/
def prevIn {n : Nat} (xs : List (Fin n)) (x : Fin n) : Option (Fin n) :=
  match xs.idxOf? x with
  | none => none
  | some i =>
    let len := xs.length
    if len == 0 then none
    else xs[(i + len - 1) % len]?

def faceEdges {n : Nat} (f : List (Fin n)) : List (Fin n × Fin n) :=
  match f with
  | [] => []
  | h :: t => (f.zip (t ++ [h]))

def checkFaceFollowsRot {n : Nat} (rot : Fin n → List (Fin n)) (f : List (Fin n)) : Bool :=
  let len := f.length
  (len ≥ 3) &&
  f.Nodup &&
  (List.range len).all fun i =>
    match f[i]?, f[(i + 1) % len]?, f[(i + 2) % len]? with
    | some u, some v, some w => prevIn (rot v) u == some w
    | _, _, _ => false

def isValidPlanarEmbedding {n : Nat} (G : Graph n)
    (rot : Fin n → List (Fin n)) (faces : List (List (Fin n))) : Bool :=
  let numDirEdges := (List.finRange n).foldl (fun acc u => acc + (rot u).length) 0
  let rotOk := (List.finRange n).all fun u =>
    (rot u).Nodup &&
    (List.finRange n).all fun v => (rot u).contains v == G.adj u v
  let allDE := faces.flatMap faceEdges
  let facesOk := faces.all (checkFaceFollowsRot rot)
  let deOk := allDE.Nodup && (allDE.length == numDirEdges)
  let eulerOk := (numDirEdges % 2 == 0) && (n + faces.length == numDirEdges / 2 + 2)
  rotOk && facesOk && deOk && eulerOk

/-- Attach one pendant vertex to each vertex in `face` (length `k`).
    Vertices `0..n-1` are the original graph `G`, and `n+i` is the pendant attached to `face[i]`. -/
def attachPendants {n : Nat} (G : Graph n) (face : List (Fin n)) :
    Graph (n + face.length) where
  adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else
        match face[v.val - n]? with
        | some f => f.val == u.val
        | none => false
    else
      if hv : v.val < n then
        match face[u.val - n]? with
        | some f => f.val == v.val
        | none => false
      else false
  symm := by
    intro u v
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte]; exact G.symm ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
  irrefl := by
    intro u
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte]; exact G.irrefl ⟨u.val, hu⟩
    · simp only [hu, ↓reduceDIte]

/-- Projection map from `V(G')` to `V(G)`: fixes `V(G)` and maps pendant `p_i` to `face[i]`. -/
def proj {n : Nat} (face : List (Fin n)) (x : Fin (n + face.length)) : Fin n :=
  if hx : x.val < n then ⟨x.val, hx⟩
  else face[x.val - n]'(by omega)

/-- Lifting map from `V(G)` to `V(G')` (inclusion). -/
def incl {n : Nat} (face : List (Fin n)) (u : Fin n) : Fin (n + face.length) :=
  ⟨u.val, by omega⟩

/-- Pendant vertex attached to `face[i]`. -/
def pend {n : Nat} (face : List (Fin n)) (i : Fin face.length) : Fin (n + face.length) :=
  ⟨n + i.val, by omega⟩

/-- Every step in `G'` between `x` and `y` either stays in `V(G)` or moves between
    a pendant `p_i` and its attachment vertex `face[i]`. -/
theorem adj_pendants_spec {n : Nat} (G : Graph n) (face : List (Fin n))
    (x y : Fin (n + face.length)) :
    (attachPendants G face).adj x y = true ↔
      (x.val < n ∧ y.val < n ∧ G.adj (proj face x) (proj face y) = true) ∨
      (x.val < n ∧ ¬ y.val < n ∧ proj face y = proj face x) ∨
      (¬ x.val < n ∧ y.val < n ∧ proj face x = proj face y) := by
  unfold attachPendants proj
  by_cases hx : x.val < n <;> by_cases hy : y.val < n
  · simp [hx, hy]
  · have hidx : y.val - n < face.length := by omega
    simp [hx, hy, List.getElem?_eq_getElem hidx, Fin.ext_iff]
  · have hidx : x.val - n < face.length := by omega
    simp [hx, hy, List.getElem?_eq_getElem hidx, Fin.ext_iff]
  · simp [hx, hy]

/-- Exact universal distance characterization for `attachPendants` (assuming `dG` is exact
    distance matrix of `G` and `face` is duplicate-free). -/
def pendDist {n : Nat} (dG : Fin n → Fin n → Nat) (face : List (Fin n))
    (x y : Fin (n + face.length)) : Nat :=
  if x == y then 0
  else
    dG (proj face x) (proj face y) +
    (if x.val < n then 0 else 1) +
    (if y.val < n then 0 else 1)

theorem pendDist_isDist {n : Nat} {G : Graph n} {dG : Fin n → Fin n → Nat}
    {face : List (Fin n)} (hface : face.Nodup) (hdG : IsDist G dG) :
    IsDist (attachPendants G face) (pendDist dG face) := by
  have hd_zero : ∀ a b : Fin n, dG a b = 0 ↔ a = b := by
    intro a b
    constructor
    · intro h
      have hw := hdG.1 a b
      rw [h] at hw
      cases hw; rfl
    · intro h; subst h
      have := hdG.2 a a 0 (Walk.nil a)
      omega
  have nodup_getElem_inj : ∀ {α : Type} {xs : List α} (_ : xs.Nodup)
      {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j := by
    intro α xs hnd
    induction xs with
    | nil => intro i j hi; cases hi
    | cons x xs ih =>
      intro i j hi hj hEq
      have ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          simp at hEq
          have hj' : j' < xs.length := by simp at hj; omega
          exact absurd (hEq ▸ List.getElem_mem hj') hnotmem
      | succ i' =>
        cases j with
        | zero =>
          simp at hEq
          have hi' : i' < xs.length := by simp at hi; omega
          exact absurd (hEq.symm ▸ List.getElem_mem hi') hnotmem
        | succ j' =>
          simp at hEq
          exact congrArg Nat.succ (ih hnd' (by simp at hi; omega) (by simp at hj; omega) hEq)
  have hd_step_down : ∀ a b : Fin n, dG a b > 0 →
      ∃ w : Fin n, G.adj a w = true ∧ dG w b + 1 = dG a b := by
    intro a b hpos
    have hw := hdG.1 a b
    cases h : dG a b with
    | zero => omega
    | succ k =>
      rw [h] at hw
      cases hw with
      | @cons _ _ w' _ hadj hw' =>
        have hle : dG w' b ≤ k := hdG.2 w' b k hw'
        have hge : dG a b ≤ dG w' b + 1 :=
          hdG.2 a b (dG w' b + 1) (Walk.cons hadj (hdG.1 w' b))
        exact ⟨w', hadj, by omega⟩
  have hd_tri : ∀ a w b : Fin n, G.adj a w = true → dG a b ≤ dG w b + 1 := by
    intro a w b hadj
    exact hdG.2 a b (dG w b + 1) (Walk.cons hadj (hdG.1 w b))
  have proj_inj_pend : ∀ x y : Fin (n + face.length),
      ¬ x.val < n → ¬ y.val < n → proj face x = proj face y → x = y := by
    intro x y hx hy hproj
    unfold proj at hproj
    simp only [hx, hy, ↓reduceDIte] at hproj
    have hix : x.val - n < face.length := by omega
    have hiy : y.val - n < face.length := by omega
    have heq := nodup_getElem_inj hface hix hiy hproj
    exact Fin.ext (by omega)
  apply isDist_of_cert
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u; simp [pendDist]
  · intro u v h0
    unfold pendDist at h0
    by_cases heq : u == v
    · exact eq_of_beq heq
    · simp only [heq] at h0
      have hpu : u.val < n :=
        Classical.byContradiction fun h => by simp [h] at h0
      have hpv : v.val < n :=
        Classical.byContradiction fun h => by simp [h] at h0
      simp only [hpu, hpv, ↓reduceIte, Nat.add_zero] at h0
      have hp := (hd_zero _ _).mp h0
      unfold proj at hp
      simp only [hpu, hpv, ↓reduceDIte] at hp
      exact Fin.ext (by simpa using congrArg Fin.val hp)
  · intro u v hpos
    unfold pendDist at hpos ⊢
    by_cases huv : u = v
    · subst huv; simp at hpos
    · have hbeq : (u == v) = false := beq_false_of_ne huv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      by_cases hu : u.val < n
      · by_cases hv : v.val < n
        · -- both in V(G)
          simp only [hu, hv, ↓reduceIte, Nat.add_zero] at hpos ⊢
          obtain ⟨w, hadj, hdw⟩ := hd_step_down (proj face u) (proj face v) hpos
          refine ⟨incl face w, ?_, ?_⟩
          · rw [adj_pendants_spec]
            left
            refine ⟨hu, by simp [incl], ?_⟩
            unfold proj at hadj ⊢
            simpa [hu, incl] using hadj
          · have hneq : (incl face w == v) = false ∨ incl face w = v := by
              by_cases h : incl face w = v; exact Or.inr h; exact Or.inl (beq_false_of_ne h)
            cases hneq with
            | inr hwv =>
              rw [hwv]
              simp only [beq_self_eq_true, ↓reduceIte]
              have hpw : proj face (incl face w) = w := by simp [proj, incl]
              have hpv : proj face v = w := by rw [← hwv]; exact hpw
              rw [hpv] at hdw
              have hw0 : dG w w = 0 := (hd_zero w w).mpr rfl
              rw [hpv] at hpos ⊢
              omega
            | inl hne =>
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have hpw : proj face (incl face w) = w := by simp [proj, incl]
              have hwn : (incl face w).val < n := by simp [incl]
              rw [hpw]
              simp only [hwn]
              exact hdw
        · -- u in V(G), v is pendant
          simp only [hu, hv, ↓reduceIte, Nat.add_zero] at hpos ⊢
          by_cases hpu : proj face u = proj face v
          · refine ⟨v, ?_, ?_⟩
            · rw [adj_pendants_spec]
              right; left; exact ⟨hu, hv, hpu.symm⟩
            · simp only [beq_self_eq_true, ↓reduceIte]
              have := (hd_zero _ _).mpr hpu
              omega
          · have hpos' : dG (proj face u) (proj face v) > 0 :=
              Classical.byContradiction fun h0 => hpu ((hd_zero _ _).mp (by omega))
            obtain ⟨w, hadj, hdw⟩ := hd_step_down (proj face u) (proj face v) hpos'
            refine ⟨incl face w, ?_, ?_⟩
            · rw [adj_pendants_spec]
              left
              exact ⟨hu, by simp [incl], by simpa [proj, incl] using hadj⟩
            · have hne : (incl face w == v) = false := beq_false_of_ne (by
                intro h; apply hv; rw [← h]; simp [incl])
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have hpw : proj face (incl face w) = w := by simp [proj, incl]
              have hwn : (incl face w).val < n := by simp [incl]
              rw [hpw]
              simp only [hwn, ↓reduceIte, Nat.add_zero]
              omega
      · -- u is pendant: only neighbor is proj face u
        refine ⟨incl face (proj face u), ?_, ?_⟩
        · rw [adj_pendants_spec]
          right; right; exact ⟨hu, by simp [incl], by simp [proj, incl]⟩
        · by_cases hwv : incl face (proj face u) = v
          · rw [hwv]
            simp only [beq_self_eq_true, ↓reduceIte, hu]
            have hpw : proj face v = proj face u := by rw [← hwv]; simp [proj, incl]
            have hvn : v.val < n := by rw [← hwv]; simp [incl]
            rw [hpw]
            simp only [hvn, ↓reduceIte, Nat.add_zero]
            have h0 : dG (proj face u) (proj face u) = 0 := (hd_zero _ _).mpr rfl
            omega
          · have hne : (incl face (proj face u) == v) = false := beq_false_of_ne hwv
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hu]
            have hpw : proj face (incl face (proj face u)) = proj face u := by simp [proj, incl]
            have hwn : (incl face (proj face u)).val < n := by simp [incl]
            rw [hpw]
            simp only [hwn, ↓reduceIte, Nat.add_zero]
            omega
  · intro u w v hadj
    unfold pendDist
    by_cases huv : u = v
    · subst huv; simp
    · have hbuv : (u == v) = false := beq_false_of_ne huv
      simp only [hbuv, Bool.false_eq_true, ↓reduceIte]
      rw [adj_pendants_spec] at hadj
      by_cases hwv : w = v
      · subst hwv
        simp only [beq_self_eq_true, ↓reduceIte]
        rcases hadj with ⟨hu, hv, _⟩ | ⟨hu, hv, hpeq⟩ | ⟨hu, hv, hpeq⟩
        · simp only [hu, hv, ↓reduceIte, Nat.add_zero]
          have htri := hd_tri (proj face u) (proj face w) (proj face w) (by assumption)
          have h0 := (hd_zero (proj face w) (proj face w)).mpr rfl
          omega
        · simp only [hu, hv, ↓reduceIte, Nat.add_zero]
          have h0 := (hd_zero (proj face u) (proj face w)).mpr hpeq.symm; omega
        · simp only [hu, hv, ↓reduceIte, Nat.add_zero]
          have h0 := (hd_zero (proj face u) (proj face w)).mpr hpeq; omega
      · have hbwv : (w == v) = false := beq_false_of_ne hwv
        simp only [hbwv, Bool.false_eq_true, ↓reduceIte]
        rcases hadj with ⟨hu, hw, hga⟩ | ⟨hu, hw, hpeq⟩ | ⟨hu, hw, hpeq⟩
        · simp only [hu, hw, ↓reduceIte, Nat.add_zero]
          have htri := hd_tri (proj face u) (proj face w) (proj face v) hga
          omega
        · simp only [hu, hw, ↓reduceIte, Nat.add_zero, hpeq]
          omega
        · simp only [hu, hw, ↓reduceIte, Nat.add_zero, hpeq]
          omega

/-- UNIVERSAL LOWER BOUND (Theorem 1):
    For every connected graph `G` and every duplicate-free subset `face`,
    attaching one pendant edge to each vertex of `face` never decreases metric dimension:
    every resolving set `W'` of `G'` projects to a resolving set of `G` of the same length. -/
theorem resolves_proj_of_resolves_pendants {n : Nat} {G : Graph n} {dG : Fin n → Fin n → Nat}
    {face : List (Fin n)} (hdG : IsDist G dG)
    {W' : List (Fin (n + face.length))}
    (hres : Resolves (pendDist dG face) W') :
    Resolves dG (W'.map (proj face)) := by
  have hd_zero : ∀ a b : Fin n, dG a b = 0 ↔ a = b := by
    intro a b
    constructor
    · intro h; have hw := hdG.1 a b; rw [h] at hw; cases hw; rfl
    · intro h; subst h; have := hdG.2 a a 0 (Walk.nil a); omega
  intro a b hab
  by_cases hne : a = b
  · exact hne
  · exfalso
    have hEq : incl face a = incl face b := hres (incl face a) (incl face b) fun w hw => by
      have hdist : dG (proj face w) a = dG (proj face w) b :=
        hab (proj face w) (List.mem_map_of_mem hw)
      unfold pendDist
      have hpa : proj face (incl face a) = a := by simp [proj, incl]
      have hpb : proj face (incl face b) = b := by simp [proj, incl]
      have hia : (incl face a).val < n := by simp [incl]
      have hib : (incl face b).val < n := by simp [incl]
      by_cases hwa : w = incl face a
      · subst hwa
        have ha0 : dG a a = 0 := (hd_zero a a).mpr rfl
        rw [hpa] at hdist
        exact absurd ((hd_zero a b).mp (by omega)) hne
      · by_cases hwb : w = incl face b
        · subst hwb
          have hb0 : dG b b = 0 := (hd_zero b b).mpr rfl
          rw [hpb] at hdist
          exact absurd ((hd_zero b a).mp (by omega)).symm hne
        · have bwa : (w == incl face a) = false := beq_false_of_ne hwa
          have bwb : (w == incl face b) = false := beq_false_of_ne hwb
          simp only [bwa, bwb, Bool.false_eq_true, ↓reduceIte, hpa, hpb, hia, hib, hdist]
    exact hne (Fin.ext (by simpa [incl] using congrArg Fin.val hEq))

/-- Pendant swap map: sends each vertex `u ∈ face` (in `V(G)`) to its pendant `p_u`,
    leaving all other vertices fixed. -/
def swapPend {n : Nat} (face : List (Fin n)) (x : Fin (n + face.length)) :
    Fin (n + face.length) :=
  if hx : x.val < n then
    match h : face.idxOf? ⟨x.val, hx⟩ with
    | none => x
    | some i =>
      if hi : i < face.length then ⟨n + i, by omega⟩ else x
  else x

/-- Universal Pendant Dominance Lemma (Theorem 2):
    Replacing every outer-face vertex `u ∈ W' ∩ F` by its attached pendant `p_u`
    yields a resolving set of `G'` of the exact same size. -/
theorem resolves_swapPend {n : Nat} {G : Graph n} {dG : Fin n → Fin n → Nat}
    {face : List (Fin n)} (hdG : IsDist G dG)
    {W' : List (Fin (n + face.length))}
    (hres : Resolves (pendDist dG face) W') :
    Resolves (pendDist dG face) (W'.map (swapPend face)) := by
  have hd_zero : ∀ a b : Fin n, dG a b = 0 ↔ a = b := by
    intro a b
    constructor
    · intro h; have hw := hdG.1 a b; rw [h] at hw; cases hw; rfl
    · intro h; subst h; have := hdG.2 a a 0 (Walk.nil a); omega
  have proj_swapPend : ∀ w, proj face (swapPend face w) = proj face w := by
    intro w
    unfold swapPend
    by_cases hw : w.val < n
    · simp only [hw, ↓reduceDIte]
      cases hidx : face.idxOf? ⟨w.val, hw⟩ with
      | none => rfl
      | some i =>
        by_cases hi : i < face.length
        · simp only [hi, ↓reduceDIte]
          have hmem := List.idxOf?_eq_some_iff.mp hidx
          have hget : face[i]'hmem.1 = ⟨w.val, hw⟩ := hmem.2.1
          unfold proj
          simp only [show ¬ (n + i < n) by omega, hw, ↓reduceDIte,
            show n + i - n = i by omega, hget]
        · simp only [hi, ↓reduceDIte]
    · simp only [hw, ↓reduceDIte]
  intro a b hab
  by_cases hne : a = b
  · exact hne
  · exfalso
    have hEq : a = b := hres a b fun w hw => by
      have hp := hab (swapPend face w) (List.mem_map_of_mem hw)
      have hpr := proj_swapPend w
      by_cases hsw : swapPend face w = w
      · rw [hsw] at hp; exact hp
      · have hwn : w.val < n :=
          Classical.byContradiction fun h => hsw (by simp [swapPend, h])
        have hp_ge : ¬ (swapPend face w).val < n := by
          unfold swapPend at hsw ⊢
          simp only [hwn, ↓reduceDIte] at hsw ⊢
          split at hsw
          · exact absurd rfl hsw
          · rename_i i hidx
            split at hsw
            · rename_i hi; simp only [hi, ↓reduceDIte]; omega
            · exact absurd rfl hsw
        unfold pendDist at hp ⊢
        by_cases hpa : swapPend face w = a
        · subst hpa
          simp only [beq_self_eq_true, ↓reduceIte] at hp
          by_cases hpb : swapPend face w = b
          · exact absurd hpb.symm (by intro h; exact hne (h.symm))
          · have hbpb : (swapPend face w == b) = false := beq_false_of_ne hpb
            simp only [hbpb, Bool.false_eq_true, ↓reduceIte, hp_ge] at hp
            omega
        · by_cases hpb : swapPend face w = b
          · subst hpb
            have hbpa : (swapPend face w == a) = false := beq_false_of_ne hpa
            simp only [beq_self_eq_true, hbpa, Bool.false_eq_true, ↓reduceIte, hp_ge] at hp
            omega
          · have hbpa : (swapPend face w == a) = false := beq_false_of_ne hpa
            have hbpb : (swapPend face w == b) = false := beq_false_of_ne hpb
            simp only [hbpa, hbpb, Bool.false_eq_true, ↓reduceIte, hp_ge, hpr] at hp
            have hsum :
                dG (proj face w) (proj face a) + (if a.val < n then 0 else 1) =
                dG (proj face w) (proj face b) + (if b.val < n then 0 else 1) := by omega
            by_cases hwa : w = a
            · subst hwa
              have h0 : dG (proj face w) (proj face w) = 0 := (hd_zero _ _).mpr rfl
              simp only [hwn, ↓reduceIte, h0, Nat.add_zero] at hsum
              have hbn : b.val < n := Classical.byContradiction fun h => by simp [h] at hsum
              simp only [hbn, ↓reduceIte, Nat.add_zero] at hsum
              have hpeq := (hd_zero _ _).mp hsum.symm
              unfold proj at hpeq
              simp only [hwn, hbn, ↓reduceDIte] at hpeq
              exact absurd (Fin.ext (by simpa using congrArg Fin.val hpeq)) hne
            · by_cases hwb : w = b
              · subst hwb
                have h0 : dG (proj face w) (proj face w) = 0 := (hd_zero _ _).mpr rfl
                simp only [hwn, ↓reduceIte, h0, Nat.add_zero] at hsum
                have han : a.val < n := Classical.byContradiction fun h => by simp [h] at hsum
                simp only [han, ↓reduceIte, Nat.add_zero] at hsum
                have hpeq := (hd_zero _ _).mp hsum
                unfold proj at hpeq
                simp only [hwn, han, ↓reduceDIte] at hpeq
                exact absurd (Fin.ext (by simpa using congrArg Fin.val hpeq.symm)) hne
              · have hbwa : (w == a) = false := beq_false_of_ne hwa
                have hbwb : (w == b) = false := beq_false_of_ne hwb
                simp only [hbwa, hbwb, Bool.false_eq_true, ↓reduceIte, hwn]
                omega
    exact hne hEq

/-- Helper: check `IsThreeConnected` by verifying a depth tree for every pair `b1 < b2`. -/
def isThreeConnectedVia {n : Nat} (G : Graph n)
    (rootOf : Fin n → Fin n → Fin n)
    (depthOf : Fin n → Fin n → Fin n → Nat) : Bool :=
  (n ≥ 4) &&
  (List.finRange n).all fun b1 =>
    (List.finRange n).all fun b2 =>
      if b1.val < b2.val then
        checkAvoidReach G b1 b2 (rootOf b1 b2) (depthOf b1 b2)
      else true

theorem isThreeConnected_of_via {n : Nat} {G : Graph n}
    {rootOf : Fin n → Fin n → Fin n}
    {depthOf : Fin n → Fin n → Fin n → Nat}
    (h : isThreeConnectedVia G rootOf depthOf = true) :
    IsThreeConnected G := by
  simp only [isThreeConnectedVia, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies] at h
  rcases h with ⟨h4, hall⟩
  refine ⟨h4, fun b1 b2 u v hu1 hu2 hv1 hv2 => ?_⟩
  by_cases hlt : b1.val < b2.val
  · have hchk := hall b1 b2
    simp only [hlt, ↓reduceIte] at hchk
    obtain ⟨k1, hw1⟩ := walkAvoid_to_root hchk u hu1 hu2
    obtain ⟨k2, hw2⟩ := walkAvoid_to_root hchk v hv1 hv2
    have hw2' := walkAvoid_symm hw2
    have append : ∀ {a b c : Fin n} {m1 m2 : Nat},
        WalkAvoid G b1 b2 m1 a b → WalkAvoid G b1 b2 m2 b c →
        WalkAvoid G b1 b2 (m1 + m2) a c := by
      intro a b c m1 m2 p1 p2
      induction p1 with
      | nil _ _ => simpa using p2
      | @cons k' x y z hx1 hx2 hadj _ ih =>
        have := WalkAvoid.cons hx1 hx2 hadj (ih p2)
        exact (show k' + 1 + m2 = k' + m2 + 1 by omega) ▸ this
    exact ⟨k1 + k2, append hw1 hw2'⟩
  · by_cases hgt : b2.val < b1.val
    · have hchk := hall b2 b1
      simp only [hgt, ↓reduceIte] at hchk
      have swap_w : ∀ {a b : Fin n} {m : Nat},
          WalkAvoid G b2 b1 m a b → WalkAvoid G b1 b2 m a b := by
        intro a b m p
        induction p with
        | nil h1 h2 => exact WalkAvoid.nil h2 h1
        | cons h1 h2 hadj _ ih => exact WalkAvoid.cons h2 h1 hadj ih
      obtain ⟨k1, hw1⟩ := walkAvoid_to_root hchk u hu2 hu1
      obtain ⟨k2, hw2⟩ := walkAvoid_to_root hchk v hv2 hv1
      have hw2' := walkAvoid_symm hw2
      have append : ∀ {a b c : Fin n} {m1 m2 : Nat},
          WalkAvoid G b1 b2 m1 a b → WalkAvoid G b1 b2 m2 b c →
          WalkAvoid G b1 b2 (m1 + m2) a c := by
        intro a b c m1 m2 p1 p2
        induction p1 with
        | nil _ _ => simpa using p2
        | @cons k' x y z hx1 hx2 hadj _ ih =>
          have := WalkAvoid.cons hx1 hx2 hadj (ih p2)
          exact (show k' + 1 + m2 = k' + m2 + 1 by omega) ▸ this
      exact ⟨k1 + k2, append (swap_w hw1) (swap_w hw2')⟩
    · -- b1 = b2: delete just one vertex, pick any third vertex b3 ≠ b1 to reuse a pair check
      have heq : b1 = b2 := Fin.ext (by omega)
      subst heq
      -- Wait: deleting {b1} is easier if we pick any b3 ≠ b1, u, v (exists since n ≥ 4)!
      -- Pick b3 by checking the first element of {0,1,2,3} not in {b1, u, v}.
      have hex : ∃ b3 : Fin n, b3 ≠ b1 ∧ b3 ≠ u ∧ b3 ≠ v := by
        let c0 : Fin n := ⟨0, by omega⟩
        let c1 : Fin n := ⟨1, by omega⟩
        let c2 : Fin n := ⟨2, by omega⟩
        let c3 : Fin n := ⟨3, by omega⟩
        have hok : ∀ c : Fin n, c ≠ b1 ∧ c ≠ u ∧ c ≠ v ∨ (c.val = b1.val ∨ c.val = u.val ∨ c.val = v.val) := by
          intro c
          by_cases h1 : c = b1; · exact Or.inr (Or.inl (congrArg Fin.val h1))
          by_cases h2 : c = u; · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h2)))
          by_cases h3 : c = v; · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val h3)))
          exact Or.inl ⟨h1, h2, h3⟩
        rcases hok c0 with h0 | h0; · exact ⟨c0, h0⟩
        rcases hok c1 with h1 | h1; · exact ⟨c1, h1⟩
        rcases hok c2 with h2 | h2; · exact ⟨c2, h2⟩
        rcases hok c3 with h3 | h3; · exact ⟨c3, h3⟩
        simp only [c0, c1, c2, c3] at h0 h1 h2 h3
        omega
      obtain ⟨b3, hb31, hb3u, hb3v⟩ := hex
      have weaken : ∀ {a b : Fin n} {m : Nat},
          WalkAvoid G b1 b3 m a b → WalkAvoid G b1 b1 m a b := by
        intro a b m p
        induction p with
        | nil h1 _ => exact WalkAvoid.nil h1 h1
        | cons h1 _ hadj _ ih => exact WalkAvoid.cons h1 h1 hadj ih
      by_cases hlt' : b1.val < b3.val
      · have hchk := hall b1 b3
        simp only [hlt', ↓reduceIte] at hchk
        obtain ⟨k1, hw1⟩ := walkAvoid_to_root hchk u hu1 hb3u.symm
        obtain ⟨k2, hw2⟩ := walkAvoid_to_root hchk v hv1 hb3v.symm
        have append : ∀ {a b c : Fin n} {m1 m2 : Nat},
            WalkAvoid G b1 b1 m1 a b → WalkAvoid G b1 b1 m2 b c →
            WalkAvoid G b1 b1 (m1 + m2) a c := by
          intro a b c m1 m2 p1 p2
          induction p1 with
          | nil _ _ => simpa using p2
          | @cons k' x y z hx1 hx2 hadj _ ih =>
            have := WalkAvoid.cons hx1 hx2 hadj (ih p2)
            exact (show k' + 1 + m2 = k' + m2 + 1 by omega) ▸ this
        exact ⟨k1 + k2, append (weaken hw1) (weaken (walkAvoid_symm hw2))⟩
      · have hgt' : b3.val < b1.val := by
          have : b3.val ≠ b1.val := fun he => hb31 (Fin.ext he)
          omega
        have hchk := hall b3 b1
        simp only [hgt', ↓reduceIte] at hchk
        have weaken' : ∀ {a b : Fin n} {m : Nat},
            WalkAvoid G b3 b1 m a b → WalkAvoid G b1 b1 m a b := by
          intro a b m p
          induction p with
          | nil _ h2 => exact WalkAvoid.nil h2 h2
          | cons _ h2 hadj _ ih => exact WalkAvoid.cons h2 h2 hadj ih
        obtain ⟨k1, hw1⟩ := walkAvoid_to_root hchk u hb3u.symm hu1
        obtain ⟨k2, hw2⟩ := walkAvoid_to_root hchk v hb3v.symm hv1
        have append : ∀ {a b c : Fin n} {m1 m2 : Nat},
            WalkAvoid G b1 b1 m1 a b → WalkAvoid G b1 b1 m2 b c →
            WalkAvoid G b1 b1 (m1 + m2) a c := by
          intro a b c m1 m2 p1 p2
          induction p1 with
          | nil _ _ => simpa using p2
          | @cons k' x y z hx1 hx2 hadj _ ih =>
            have := WalkAvoid.cons hx1 hx2 hadj (ih p2)
            exact (show k' + 1 + m2 = k' + m2 + 1 by omega) ▸ this
        exact ⟨k1 + k2, append (weaken' hw1) (weaken' (walkAvoid_symm hw2))⟩

/-- Boolean checker for `DistCert`. -/
def checkDistCert {n : Nat} (G : Graph n) (d : Fin n → Fin n → Nat) : Bool :=
  let fs := List.finRange n
  (fs.all fun u => d u u == 0) &&
  (fs.all fun u => fs.all fun v => if d u v == 0 then u == v else true) &&
  (fs.all fun u => fs.all fun v =>
    if d u v > 0 then fs.any fun w => G.adj u w && (d w v + 1 == d u v) else true) &&
  (fs.all fun u => fs.all fun w => fs.all fun v =>
    if G.adj u w then d u v ≤ d w v + 1 else true)

theorem distCert_of_check {n : Nat} {G : Graph n} {d : Fin n → Fin n → Nat}
    (h : checkDistCert G d = true) : DistCert G d := by
  simp only [checkDistCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro u v huv
    have := h2 u v
    simp [huv] at this
    exact this
  · intro u v huv
    have := h3 u v
    simp only [huv, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, beq_iff_eq] at this
    exact this
  · intro u w v hadj
    have := h4 u w v
    simp [hadj] at this
    exact this

/-- Boolean checker for `Resolves`. -/
def checkResolves {n : Nat} (d : Fin n → Fin n → Nat) (W : List (Fin n)) : Bool :=
  (List.finRange n).all fun a =>
    (List.finRange n).all fun b =>
      if a == b then true else W.any fun w => d w a != d w b

theorem resolves_of_check {n : Nat} {d : Fin n → Fin n → Nat} {W : List (Fin n)}
    (h : checkResolves d W = true) : Resolves d W := by
  simp only [checkResolves, List.all_eq_true, List.mem_finRange, true_implies] at h
  intro a b hab
  exact Classical.byContradiction fun hne => by
    have hchk := h a b
    have hba : (a == b) = false := beq_false_of_ne hne
    simp only [hba, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, bne_iff_ne] at hchk
    obtain ⟨w, hw, hneq⟩ := hchk
    exact hneq (hab w hw)

/-- Pendant-dominance reduction for proving NO resolving set of size `2` exists in `G'`:
    checking all pairs `(x, y)` in `V(G)` under `swapPend` suffices for ALL pairs in `V(G')`! -/
def checkNoRes2Pend {n : Nat} (dG : Fin n → Fin n → Nat) (face : List (Fin n)) : Bool :=
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      !checkResolves (pendDist dG face) [swapPend face (incl face x), swapPend face (incl face y)]

theorem swapPend_incl_proj {n : Nat} {face : List (Fin n)} (hface : face.Nodup)
    (w : Fin (n + face.length)) :
    swapPend face (incl face (proj face w)) = swapPend face w := by
  have nodup_idx : ∀ {α : Type} {xs : List α} (_ : xs.Nodup)
      {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j := by
    intro α xs hnd
    induction xs with
    | nil => intro i j hi; cases hi
    | cons x xs ih =>
      intro i j hi hj hEq
      have ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          simp at hEq
          have hj' : j' < xs.length := by simp at hj; omega
          exact absurd (hEq ▸ List.getElem_mem hj') hnotmem
      | succ i' =>
        cases j with
        | zero =>
          simp at hEq
          have hi' : i' < xs.length := by simp at hi; omega
          exact absurd (hEq.symm ▸ List.getElem_mem hi') hnotmem
        | succ j' =>
          simp at hEq
          exact congrArg Nat.succ (ih hnd' (by simp at hi; omega) (by simp at hj; omega) hEq)
  by_cases hw : w.val < n
  · congr 1
    exact Fin.ext (by simp [incl, proj, hw])
  · have hi : w.val - n < face.length := by omega
    have hidx : face.idxOf? (face[w.val - n]'hi) = some (w.val - n) := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨hi, rfl, fun j hj hEq => ?_⟩
      have hji := nodup_idx hface (Nat.lt_trans hj hi) hi hEq
      omega
    have hfin : (⟨(incl face (proj face w)).val, by simp [incl]⟩ : Fin n) = face[w.val - n]'hi :=
      Fin.ext (by simp [incl, proj, hw])
    have hlt : (incl face (proj face w)).val < n := by simp [incl]
    unfold swapPend
    simp only [hlt, hw, ↓reduceDIte]
    rw [hfin, hidx]
    simp only [hi, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)

theorem resolves_of_check_iff {n : Nat} {d : Fin n → Fin n → Nat} {W : List (Fin n)} :
    checkResolves d W = true ↔ Resolves d W := by
  constructor
  · exact resolves_of_check
  · intro hres
    simp only [checkResolves, List.all_eq_true, List.mem_finRange, true_implies]
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · have hba : (a == b) = false := beq_false_of_ne hab
      simp only [hba, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, bne_iff_ne]
      exact Classical.byContradiction fun hall =>
        hab (hres a b fun w hw =>
          Classical.byContradiction fun hne => hall ⟨w, hw, hne⟩)

theorem no_resolve2_pend_of_check {n : Nat} {G : Graph n} {dG : Fin n → Fin n → Nat}
    {face : List (Fin n)} (hface : face.Nodup) (hdG : IsDist G dG)
    (h : checkNoRes2Pend dG face = true) :
    ∀ W : List (Fin (n + face.length)), W.length = 2 → ¬ Resolves (pendDist dG face) W := by
  simp only [checkNoRes2Pend, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true'] at h
  intro W hlen hres
  match W with
  | [w1, w2] =>
    have hsw := resolves_swapPend hdG hres
    simp only [List.map_cons, List.map_nil] at hsw
    rw [← swapPend_incl_proj hface w1, ← swapPend_incl_proj hface w2] at hsw
    have htrue := resolves_of_check_iff.mpr hsw
    have hfalse := h (proj face w1) (proj face w2)
    rw [htrue] at hfalse
    cases hfalse
  | [] => simp at hlen
  | [_] => simp at hlen
  | _ :: _ :: _ :: _ => simp at hlen

/-- Boolean checker proving NO resolving set of size `1` exists. -/
def checkNoRes1 {n : Nat} (d : Fin n → Fin n → Nat) : Bool :=
  (List.finRange n).all fun x => !checkResolves d [x]

theorem no_resolve1_of_check {n : Nat} {d : Fin n → Fin n → Nat}
    (h : checkNoRes1 d = true) :
    ∀ W : List (Fin n), W.length = 1 → ¬ Resolves d W := by
  simp only [checkNoRes1, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true'] at h
  intro W hlen hres
  match W with
  | [x] =>
    have htrue := resolves_of_check_iff.mpr hres
    have hfalse := h x
    rw [htrue] at hfalse
    cases hfalse
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen

/-- General `HasDim` lower bound from `checkNoRes` for `k - 1` (plus `0 < n`). -/
def checkNoResList {n : Nat} (d : Fin n → Fin n → Nat) (ws : List (Fin n)) : Bool :=
  !checkResolves d ws

/-- Pendant-dominance reduction for proving NO resolving set of size `4` exists in `G'`
    (for ordered 4-tuples `x1 ≤ x2 ≤ x3 ≤ x4` in `V(G)` — only `C(n+3,4)`? Better: strict
    `x1 < x2 < x3 < x4`, since duplicate elements only weaken resolving!). -/
def checkNoRes4Pend {n : Nat} (dG : Fin n → Fin n → Nat) (face : List (Fin n)) : Bool :=
  let fs := List.finRange n
  fs.all fun x1 =>
    fs.all fun x2 => if x2.val < x1.val then true else
      fs.all fun x3 => if x3.val < x2.val then true else
        fs.all fun x4 => if x4.val < x3.val then true else
          !checkResolves (pendDist dG face)
            [swapPend face (incl face x1), swapPend face (incl face x2),
             swapPend face (incl face x3), swapPend face (incl face x4)]

/-- Helper: sort a list of 4 `Fin n` elements into nondecreasing order (via insertion sort). -/
def insertFin {n : Nat} (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if x.val ≤ y.val then x :: y :: ys else y :: insertFin x ys

def sortFin {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertFin x (sortFin xs)

theorem mem_insertFin {n : Nat} (x z : Fin n) (ys : List (Fin n)) :
    z ∈ insertFin x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insertFin]
  | cons y ys ih =>
    unfold insertFin
    by_cases h : x.val ≤ y.val
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro hp; rcases hp with rfl | rfl | hm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
      · intro hp; rcases hp with rfl | rfl | hm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)

theorem mem_sortFin {n : Nat} (z : Fin n) (xs : List (Fin n)) :
    z ∈ sortFin xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortFin]
  | cons x xs ih => simp [sortFin, mem_insertFin, ih]

theorem length_insertFin {n : Nat} (x : Fin n) (ys : List (Fin n)) :
    (insertFin x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertFin
    split <;> simp [ih]

theorem length_sortFin {n : Nat} (xs : List (Fin n)) :
    (sortFin xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortFin, length_insertFin, ih]

theorem sorted_insertFin {n : Nat} (x : Fin n) (ys : List (Fin n))
    (hs : ys.Pairwise (fun a b => a.val ≤ b.val)) :
    (insertFin x ys).Pairwise (fun a b => a.val ≤ b.val) := by
  induction ys with
  | nil => simp [insertFin]
  | cons y ys ih =>
    unfold insertFin
    by_cases h : x.val ≤ y.val
    · simp only [h, ↓reduceIte, List.pairwise_cons] at hs ⊢
      refine ⟨fun z hz => ?_, hs⟩
      cases hz with
      | head => exact h
      | tail _ hmem => exact Nat.le_trans h (hs.1 z hmem)
    · simp only [h, ↓reduceIte, List.pairwise_cons] at hs ⊢
      refine ⟨fun z hz => ?_, ih hs.2⟩
      rw [mem_insertFin] at hz
      cases hz with
      | inl heq => subst heq; omega
      | inr hmem => exact hs.1 z hmem

theorem sorted_sortFin {n : Nat} (xs : List (Fin n)) :
    (sortFin xs).Pairwise (fun a b => a.val ≤ b.val) := by
  induction xs with
  | nil => simp [sortFin]
  | cons x xs ih => exact sorted_insertFin x (sortFin xs) ih

theorem no_resolve4_pend_of_check {n : Nat} {G : Graph n} {dG : Fin n → Fin n → Nat}
    {face : List (Fin n)} (hface : face.Nodup) (hdG : IsDist G dG)
    (h : checkNoRes4Pend dG face = true) :
    ∀ W : List (Fin (n + face.length)), W.length = 4 → ¬ Resolves (pendDist dG face) W := by
  simp only [checkNoRes4Pend, List.all_eq_true, List.mem_finRange, true_implies] at h
  intro W hlen hres
  have hsw := resolves_swapPend hdG hres
  let P := sortFin (W.map (proj face))
  have hPlen : P.length = 4 := by simp [P, length_sortFin, hlen]
  have hPsorted : P.Pairwise (fun a b => a.val ≤ b.val) := sorted_sortFin _
  have hPres : Resolves (pendDist dG face) (P.map (fun x => swapPend face (incl face x))) := by
    intro a b hab
    apply hsw a b
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    have hmemP : proj face w ∈ P := (mem_sortFin _ _).mpr (List.mem_map_of_mem hw)
    have hmemM := List.mem_map_of_mem (f := fun x => swapPend face (incl face x)) hmemP
    rw [swapPend_incl_proj hface w] at hmemM
    exact hab (swapPend face w) hmemM
  match hP : P with
  | [x1, x2, x3, x4] =>
    rw [hP] at hPsorted hPres
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hPsorted
    rcases hPsorted with ⟨⟨h12, _, _⟩, ⟨h23, _⟩, h34⟩
    have hchk := h x1 x2
    simp only [show ¬ x2.val < x1.val by omega, ↓reduceIte,
      List.all_eq_true, List.mem_finRange, true_implies] at hchk
    have hchk := hchk x3
    simp only [show ¬ x3.val < x2.val by omega, ↓reduceIte,
      List.all_eq_true, List.mem_finRange, true_implies] at hchk
    have hchk := hchk x4
    simp only [show ¬ x4.val < x3.val by omega, ↓reduceIte, Bool.not_eq_true'] at hchk
    simp only [List.map_cons, List.map_nil] at hPres
    have htrue := resolves_of_check_iff.mpr hPres
    rw [htrue] at hchk
    cases hchk
  | [] => simp [hP] at hPlen
  | [_] => simp [hP] at hPlen
  | [_, _] => simp [hP] at hPlen
  | [_, _, _] => simp [hP] at hPlen
  | _ :: _ :: _ :: _ :: _ :: _ => simp [hP] at hPlen

end MetricDim6644180
namespace MetricDim6644180

/-- W_5 (pentagonal pyramid, n=6, m=10, triangular outer face [0,1,2]): dim(G)=2, dim(G')=3 -/
def w5AdjList : List (List Bool) := [[false, true, true, true, true, true], [true, false, true, false, false, true], [true, true, false, true, false, false], [true, false, true, false, true, false], [true, false, false, true, false, true], [true, true, false, false, true, false]]
def w5Graph : Graph 6 where
  adj u v := (w5AdjList.getD u.val []).getD v.val false
  symm := by decide
  irrefl := by decide
def w5RotList : List (List (Fin 6)) := [[1, 2, 3, 4, 5], [0, 5, 2], [0, 1, 3], [0, 2, 4], [0, 3, 5], [0, 4, 1]]
def w5Rot (u : Fin 6) : List (Fin 6) := w5RotList.getD u.val []
def w5Faces : List (List (Fin 6)) := [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 1], [1, 5, 4, 3, 2]]
def w5Outer : List (Fin 6) := [0, 1, 2]
def w5DistList : List (List Nat) := [[0, 1, 1, 1, 1, 1], [1, 0, 1, 2, 2, 1], [1, 1, 0, 1, 2, 2], [1, 2, 1, 0, 1, 2], [1, 2, 2, 1, 0, 1], [1, 1, 2, 2, 1, 0]]
def w5Dist (u v : Fin 6) : Nat := (w5DistList.getD u.val []).getD v.val 0
def w5Roots : List (List (Fin 6)) := [[0, 2, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def w5Depths : List (List (List Nat)) := [[[0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 2, 3], [0, 0, 0, 3, 2, 1], [0, 0, 1, 0, 2, 1], [0, 0, 1, 2, 0, 1], [0, 0, 1, 2, 3, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 1, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 1, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]]
def w5RootOf (b1 b2 : Fin 6) : Fin 6 := (w5Roots.getD b1.val []).getD b2.val ⟨0, by omega⟩
def w5DepthOf (b1 b2 u : Fin 6) : Nat := ((w5Depths.getD b1.val []).getD b2.val []).getD u.val 0
theorem w5_three_conn : IsThreeConnected w5Graph :=
  isThreeConnected_of_via (rootOf := w5RootOf) (depthOf := w5DepthOf) (by decide)
theorem w5_planar : isValidPlanarEmbedding w5Graph w5Rot w5Faces = true := by decide
theorem w5_outer_mem : w5Outer ∈ w5Faces := by decide
theorem w5_outer_nodup : w5Outer.Nodup := by decide
theorem w5_dist_exact : IsDist w5Graph w5Dist :=
  isDist_of_cert (distCert_of_check (by decide))
theorem w5_dim_G : HasDim w5Dist 2 := by
  constructor
  · exact ⟨[3, 4], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 1) (by omega) (no_resolve1_of_check (by decide)) W (by omega)
theorem w5_dim_Gp : HasDim (pendDist w5Dist w5Outer) 3 := by
  constructor
  · exact ⟨[0, 1, 3], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 2) (by omega) (no_resolve2_pend_of_check w5_outer_nodup w5_dist_exact (by decide)) W (by omega)
theorem w5_dist_Gp_exact : IsDist (attachPendants w5Graph w5Outer) (pendDist w5Dist w5Outer) :=
  pendDist_isDist w5_outer_nodup w5_dist_exact

/-- U_8 (n=8, m=13, UNIQUE longest outer face [0,3,1,4,5,6] of length 6): dim(G)=2, dim(G')=3 -/
def u8AdjList : List (List Bool) := [[false, false, false, true, false, false, true, true], [false, false, true, true, true, false, false, false], [false, true, false, true, true, true, false, true], [true, true, true, false, false, false, false, false], [false, true, true, false, false, true, false, false], [false, false, true, false, true, false, true, false], [true, false, false, false, false, true, false, true], [true, false, true, false, false, false, true, false]]
def u8Graph : Graph 8 where
  adj u v := (u8AdjList.getD u.val []).getD v.val false
  symm := by decide
  irrefl := by decide
def u8RotList : List (List (Fin 8)) := [[6, 7, 3], [4, 3, 2], [7, 5, 4, 1, 3], [0, 2, 1], [5, 1, 2], [6, 4, 2], [0, 5, 7], [2, 0, 6]]
def u8Rot (u : Fin 8) : List (Fin 8) := u8RotList.getD u.val []
def u8Faces : List (List (Fin 8)) := [[0, 6, 7], [0, 7, 2, 3], [0, 3, 1, 4, 5, 6], [1, 3, 2], [1, 2, 4], [2, 7, 6, 5], [2, 5, 4]]
def u8Outer : List (Fin 8) := [0, 3, 1, 4, 5, 6]
def u8DistList : List (List Nat) := [[0, 2, 2, 1, 3, 2, 1, 1], [2, 0, 1, 1, 1, 2, 3, 2], [2, 1, 0, 1, 1, 1, 2, 1], [1, 1, 1, 0, 2, 2, 2, 2], [3, 1, 1, 2, 0, 1, 2, 2], [2, 2, 1, 2, 1, 0, 1, 2], [1, 3, 2, 2, 2, 1, 0, 1], [1, 2, 1, 2, 2, 2, 1, 0]]
def u8Dist (u v : Fin 8) : Nat := (u8DistList.getD u.val []).getD v.val 0
def u8Roots : List (List (Fin 8)) := [[0, 2, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]
def u8Depths : List (List (List Nat)) := [[[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 2, 1], [0, 0, 0, 1, 1, 2, 3, 4], [0, 0, 1, 0, 1, 2, 3, 2], [0, 0, 1, 1, 0, 2, 3, 2], [0, 0, 1, 1, 1, 0, 3, 2], [0, 0, 1, 1, 1, 2, 0, 2], [0, 0, 1, 1, 1, 2, 3, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 3, 2, 1, 1], [0, 0, 2, 0, 3, 2, 1, 1], [0, 0, 2, 1, 0, 2, 1, 1], [0, 0, 2, 1, 3, 0, 1, 1], [0, 0, 2, 1, 3, 3, 0, 1], [0, 0, 2, 1, 3, 2, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 3, 2, 1, 1], [0, 2, 0, 1, 0, 2, 1, 1], [0, 2, 0, 1, 3, 0, 1, 1], [0, 2, 0, 1, 3, 4, 0, 1], [0, 2, 0, 1, 3, 2, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 2, 0, 0, 2, 1, 1], [0, 3, 2, 0, 3, 0, 1, 1], [0, 3, 2, 0, 3, 3, 0, 1], [0, 4, 3, 0, 3, 2, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 1, 0, 0, 1, 1], [0, 2, 2, 1, 0, 3, 0, 1], [0, 2, 2, 1, 0, 2, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 1, 3, 0, 0, 1], [0, 2, 2, 1, 3, 0, 1, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 1, 3, 3, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]]
def u8RootOf (b1 b2 : Fin 8) : Fin 8 := (u8Roots.getD b1.val []).getD b2.val ⟨0, by omega⟩
def u8DepthOf (b1 b2 u : Fin 8) : Nat := ((u8Depths.getD b1.val []).getD b2.val []).getD u.val 0
theorem u8_three_conn : IsThreeConnected u8Graph :=
  isThreeConnected_of_via (rootOf := u8RootOf) (depthOf := u8DepthOf) (by decide)
theorem u8_planar : isValidPlanarEmbedding u8Graph u8Rot u8Faces = true := by decide
theorem u8_outer_mem : u8Outer ∈ u8Faces := by decide
theorem u8_outer_nodup : u8Outer.Nodup := by decide
theorem u8_outer_unique_longest : ∀ f ∈ u8Faces, f ≠ u8Outer → f.length < u8Outer.length := by decide
theorem u8_dist_exact : IsDist u8Graph u8Dist :=
  isDist_of_cert (distCert_of_check (by decide))
theorem u8_dim_G : HasDim u8Dist 2 := by
  constructor
  · exact ⟨[0, 1], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 1) (by omega) (no_resolve1_of_check (by decide)) W (by omega)
theorem u8_dim_Gp : HasDim (pendDist u8Dist u8Outer) 3 := by
  constructor
  · exact ⟨[0, 1, 2], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 2) (by omega) (no_resolve2_pend_of_check u8_outer_nodup u8_dist_exact (by decide)) W (by omega)
theorem u8_dist_Gp_exact : IsDist (attachPendants u8Graph u8Outer) (pendDist u8Dist u8Outer) :=
  pendDist_isDist u8_outer_nodup u8_dist_exact


/-- Positive control: W_5 embedded with its pentagonal face [1,5,4,3,2] (helm H_5) has dim(G') = 2 = dim(W_5). -/
def w5Pent : List (Fin 6) := [1, 5, 4, 3, 2]
theorem w5_pent_mem : w5Pent ∈ w5Faces := by decide
theorem w5_pent_nodup : w5Pent.Nodup := by decide
theorem w5_pent_dist_exact : IsDist (attachPendants w5Graph w5Pent) (pendDist w5Dist w5Pent) :=
  pendDist_isDist w5_pent_nodup w5_dist_exact
theorem w5_pent_dim_Gp : HasDim (pendDist w5Dist w5Pent) 2 := by
  constructor
  · exact ⟨[8, 9], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 1) (by omega) (no_resolve1_of_check (by decide)) W (by omega)

end MetricDim6644180

#print axioms MetricDim6644180.isDist_of_cert
#print axioms MetricDim6644180.isDist_unique
#print axioms MetricDim6644180.no_resolve_le_of_eq
#print axioms MetricDim6644180.walkAvoid_symm
#print axioms MetricDim6644180.walkAvoid_to_root
#print axioms MetricDim6644180.adj_pendants_spec
#print axioms MetricDim6644180.pendDist_isDist
#print axioms MetricDim6644180.resolves_proj_of_resolves_pendants
#print axioms MetricDim6644180.resolves_swapPend
#print axioms MetricDim6644180.isThreeConnected_of_via
#print axioms MetricDim6644180.distCert_of_check
#print axioms MetricDim6644180.resolves_of_check
#print axioms MetricDim6644180.swapPend_incl_proj
#print axioms MetricDim6644180.resolves_of_check_iff
#print axioms MetricDim6644180.no_resolve2_pend_of_check
#print axioms MetricDim6644180.no_resolve1_of_check
#print axioms MetricDim6644180.no_resolve4_pend_of_check
#print axioms MetricDim6644180.w5_three_conn
#print axioms MetricDim6644180.w5_planar
#print axioms MetricDim6644180.w5_outer_mem
#print axioms MetricDim6644180.w5_outer_nodup
#print axioms MetricDim6644180.w5_dist_exact
#print axioms MetricDim6644180.w5_dim_G
#print axioms MetricDim6644180.w5_dim_Gp
#print axioms MetricDim6644180.w5_dist_Gp_exact
#print axioms MetricDim6644180.u8_three_conn
#print axioms MetricDim6644180.u8_planar
#print axioms MetricDim6644180.u8_outer_mem
#print axioms MetricDim6644180.u8_outer_nodup
#print axioms MetricDim6644180.u8_outer_unique_longest
#print axioms MetricDim6644180.u8_dist_exact
#print axioms MetricDim6644180.u8_dim_G
#print axioms MetricDim6644180.u8_dim_Gp
#print axioms MetricDim6644180.u8_dist_Gp_exact
#print axioms MetricDim6644180.w5_pent_mem
#print axioms MetricDim6644180.w5_pent_nodup
#print axioms MetricDim6644180.w5_pent_dist_exact
#print axioms MetricDim6644180.w5_pent_dim_Gp
