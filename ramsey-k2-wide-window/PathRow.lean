import Quotient
namespace BiRamsey.Adaptive.World
variable {V : Type} [DecidableEq V] {W : World V}

theorem propagate {r s l x e : V} {xs : List V} {v : Int}
    (hr : r ∈ W.L) (hs : s ∈ W.L) (hl : l ∈ W.L) (sub : x::(xs++[e]) ⊆ W.L)
    (entry : W.Edge r r s) (h : W.Chain l x (xs++[e]) e)
    (prev : W.h r l = v) (cur : W.h r x = v)
    (signs : ∀ z ∈ x::xs, W.h s z = v) :
    ∀ z ∈ x::(xs++[e]), W.h r z = v := by
  have hx := sub (show x ∈ x::(xs++[e]) by simp)
  induction xs generalizing l x with
  | nil =>
    have he := sub (show e ∈ [x,e] by simp)
    have hc := W.edgeComm entry h.1 hr hr hs hl hx he
    have hz := signs x (by simp)
    have endv : W.h r e = v := by omega
    intro i hi
    simp at hi
    rcases hi with h|h <;> subst i <;> assumption
  | cons y ys ih =>
    have hy := sub (show y ∈ x::((y::ys)++[e]) by simp)
    rw [List.cons_append,Chain] at h
    have hc := W.edgeComm entry h.1 hr hr hs hl hx hy
    have hz := signs x (by simp)
    have ny : W.h r y = v := by omega
    have st : y::(ys++[e]) ⊆ W.L := fun _ hi => sub (List.mem_cons.mpr (Or.inr hi))
    have ts : ∀ z ∈ y::ys, W.h s z = v := fun _ hi => signs _ (List.mem_cons.mpr (Or.inr hi))
    intro z hz'
    rcases List.mem_cons.mp hz' with he|he
    · subst z; exact cur
    exact ih hx st h.2 cur ny ts hy z he

theorem firstStep {r s t : V} {v : Int}
    (hr : r ∈ W.L) (hs : s ∈ W.L) (ht : t ∈ W.L)
    (rs : r ≠ s) (rt : r ≠ t)
    (entry : W.Edge r r s) (next : W.Edge r s t)
    (si : W.s s = v) (hv : sign v) :
    W.h r s = -v ∧ W.h r t = v := by
  have h := W.edgeComm entry next hr hr hs hr hs ht
  have h0 := W.edgeLoop entry hr (Or.inl rfl)
  have h1 := W.hoff rs
  have h2 := W.hoff rt
  rw [W.hd,W.hd,h0,si] at h
  unfold sign at *
  omega

theorem secondStep {r s x y : V} {v : Int}
    (hr : r ∈ W.L) (hs : s ∈ W.L) (hx : x ∈ W.L) (hy : y ∈ W.L)
    (sx : s ≠ x) (ry : r ≠ y)
    (entry : W.Edge r r s) (next : W.Edge s x y)
    (hv : sign v) (h1 : W.h r s = -v) (h2 : W.h r x = v) :
    W.h r y = v := by
  have h := W.edgeComm entry next hr hr hs hs hx hy
  have h3 := W.hoff sx
  have h4 := W.hoff ry
  unfold sign at *
  omega

theorem farSame {r s x e : V} {v : Int} {t : List V}
    (hr : r ∈ W.L) (hs : s ∈ W.L) (sub : x::(t++[e]) ⊆ W.L)
    (nr : r ∉ x::(t++[e])) (ns : s ∉ x::(t++[e])) (nd : (x::(t++[e])).Nodup)
    (entry : W.Edge r r s) (es : W.Edge r s x)
    (h : W.Chain s x (t++[e]) e) (si : W.s s = v)
    (sv : sign v) (all : ∀ i ∈ t, W.s i = v)
    (h1 : W.h r s = -v) (h2 : W.h r x = v) :
    ∀ y ∈ x::(t++[e]), W.h r y = v := by
  have hx := sub (show x ∈ x::(t++[e]) by simp)
  have sx : s ≠ x := fun he => ns (by simp [he])
  intro z hz
  rcases List.mem_cons.mp hz with he|he
  · subst z; exact h2
  cases t with
  | nil =>
    have hz' : z=e := by simpa using he
    subst z
    have hy := sub (show e ∈ [x,e] by simp)
    have ry : r ≠ e := fun h => nr (by simp [h])
    exact secondStep hr hs hx hy sx ry entry h.1 sv h1 h2
  | cons y ys =>
    rw [List.cons_append,Chain] at h
    have sub' : y::(ys++[e]) ⊆ W.L := fun _ hz => sub (List.mem_cons.mpr (Or.inr hz))
    have hy := sub' (show y ∈ y::(ys++[e]) by simp)
    have ry : r ≠ y := fun h => nr (by simp [h])
    have h3 := secondStep hr hs hx hy sx ry entry h.1 sv h1 h2
    have ha : ∀ i ∈ y::ys, W.h s i = v := by
      intro i hi
      have hmem : i ∈ y::(ys++[e]) := by
        rcases List.mem_cons.mp hi with he|he
        · subst i;simp
        · simp [he]
      have hL := sub' hmem
      have ne : s ≠ i := fun h => ns (List.mem_cons.mpr (Or.inr (h.symm ▸ hmem)))
      have rn : r ≠ i := fun h => nr (List.mem_cons.mpr (Or.inr (h.symm ▸ hmem)))
      have xn : x ≠ i := fun h => (List.nodup_cons.mp nd).1 (h.symm ▸ hmem)
      apply W.equalSign sv hs hL si (all i hi) ne
      rw [es i hL,ine rn,ine xn];rfl
    exact propagate hr hs hx sub' entry h.2 h2 h3 ha z he

theorem firstPattern {r s e : V} {v : Int} {t : List V}
    (nd : (r::s::(t++[e])).Nodup) (sub : r::s::(t++[e]) ⊆ W.L)
    (h : W.Chain r r (s::(t++[e])) e)
    (sv : sign v) (all : ∀ i ∈ s::t, W.s i = v) :
    ∀ z ∈ r::s::(t++[e]), W.h r z = v + v*I r z - 2*v*W.p r z := by
  have hs := sub (show s ∈ r::s::(t++[e]) by simp)
  have hr := sub (show r ∈ r::s::(t++[e]) by simp)
  have ⟨nr,nd'⟩ := List.nodup_cons.mp nd
  have ns := (List.nodup_cons.mp nd').1
  have sub' : t++[e] ⊆ W.L := fun _ h => sub (List.mem_cons.mpr
        (Or.inr (List.mem_cons.mpr (Or.inr h))))
  have nr' : r ∉ t++[e] := fun h => nr (List.mem_cons.mpr (Or.inr h))
  have ne : r ≠ s := fun h => nr (by simp [h])
  have se := all s (by simp)
  rw [Chain] at h
  have second : W.h r s = -v ∧ ∀ y ∈ t++[e], W.h r y = v := by
    cases t with
    | nil =>
      have re : r ≠ e := fun h => nr' (by simp [h])
      have h1 := firstStep hr hs (sub' (show e ∈ [e] by simp)) ne re h.1 h.2.1 se sv
      exact ⟨h1.1,by simpa using h1.2⟩
    | cons x xs =>
      rw [List.cons_append,Chain] at h
      have re : r ≠ x := fun h => nr' (by simp [h])
      have h1 := firstStep hr hs (sub' (show x ∈ (x::xs)++[e] by simp)) ne re h.1 h.2.1 se sv
      exact ⟨h1.1,farSame hr hs sub' nr' ns (List.nodup_cons.mp nd').2 h.1 h.2.1 h.2.2
        se sv (fun i hi => all i (by simp [hi])) h1.1 h1.2⟩
  intro z hz
  rw [h.1 z (sub hz)]
  rcases List.mem_cons.mp hz with he|he
  · subst z
    rw [W.hd,W.edgeLoop h.1 hr (Or.inl rfl),ieq,ine (Ne.symm ne)]
    grind
  rcases List.mem_cons.mp he with he|he
  · subst z
    rw [second.1,ine ne,ieq]
    grind
  have rn : r ≠ z := fun h => nr' (h.symm ▸ he)
  have sn : s ≠ z := fun h => ns (h.symm ▸ he)
  rw [second.2 z he,ine rn,ine sn];grind

theorem Good.pathPattern {b : Block V} (g : W.Good b)
    (path : b.path = true) (long : 3 ≤ b.size) :
    ∀ z ∈ b.nodes, W.h b.first z =
      W.tint b + W.tint b * I b.first z - 2*W.tint b * W.p b.first z := by
  have e := g.rows
  simp only [Block.left,Block.right,path,ite_true] at e
  have bd : b.body = b.inner := by simp [Block.body,path]
  have hne : b.body ≠ [] := by
    intro h
    rw [bd] at h
    rw [b.nsize,h] at long;simp at long
  have st := g.tintBody hne
  rw [bd] at st
  have n := g.closed.nd
  have sub := g.closed.sub
  unfold Block.nodes at *
  cases he : b.inner with
  | nil => rw [b.nsize,he] at long;simp at long
  | cons x xs =>
    rw [he] at n sub e st
    exact firstPattern n sub e st.1 st.2

theorem Good.pathDiagonal {b : Block V} (g : W.Good b)
    (path : b.path = true) (long : 3 ≤ b.size) :
    W.q b b = W.tint b * ((b.size:Int)-3) := by
  unfold q part
  rw [zcongr (g.pathPattern path long),zsub,zadd,zscale,zscale,zconst,
    eye g.closed.nd b.hfirst,g.internalSum b.hfirst]
  unfold Block.size
  grind

end BiRamsey.Adaptive.World

#print axioms BiRamsey.Adaptive.World.propagate
#print axioms BiRamsey.Adaptive.World.firstStep
#print axioms BiRamsey.Adaptive.World.secondStep
#print axioms BiRamsey.Adaptive.World.farSame
#print axioms BiRamsey.Adaptive.World.firstPattern
#print axioms BiRamsey.Adaptive.World.Good.pathPattern
#print axioms BiRamsey.Adaptive.World.Good.pathDiagonal
