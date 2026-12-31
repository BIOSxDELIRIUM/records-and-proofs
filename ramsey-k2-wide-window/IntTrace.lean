import Core
/- A trace lemma over the integers. Quotient by the span of e_i and M e_i,
   retaining integer entries by multiplying the quotient matrix by its pivot. -/
namespace BiRamsey.Adaptive

def Nonsquare (c : Int) : Prop :=
  ∀ x y : Int, y ≠ 0 → x*x ≠ c*(y*y)

theorem scaleNonsquare {c b : Int} (hn : Nonsquare c) (nz : b ≠ 0) :
    Nonsquare (b*b*c) := by
  intro x y hy h
  apply hn x (b*y) (Int.mul_ne_zero nz hy)
  rw [h]; grind

theorem absoluteSquare (x : Int) : (x.natAbs:Int)*x.natAbs = x*x := by
  by_cases h : 0 ≤ x
  · rw [Int.natAbs_of_nonneg h]
  · have he := Int.eq_neg_natAbs_of_nonpos (show x ≤ 0 by omega)
    have hz : (x.natAbs:Int) = -x := by omega
    rw [hz,Int.neg_mul_neg]

theorem squareOrder {x y : Int} (h : 0≤x) (le : x≤y) : x*x ≤ y*y := by
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left le h)
    (Int.mul_le_mul_of_nonneg_right le (Int.le_trans h le))

theorem strictSquareRoot {a b x y : Int} (ha : 0≤a)
    (lower : a*a < b) (upper : b < (a+1)*(a+1)) (hx : 0 ≤ x) (hy : 0 < y)
    (eq : x*x = b*(y*y)) : a*y < x ∧ x < (a+1)*y := by
  have hs := Int.mul_pos hy hy
  have hl := Int.mul_lt_mul_of_pos_right lower hs
  have hu := Int.mul_lt_mul_of_pos_right upper hs
  have h1 : a*a*(y*y)=a*y*(a*y) := by grind
  have h2 : (a+1)*(a+1)*(y*y)=((a+1)*y)*((a+1)*y) := by grind
  constructor
  · apply Int.lt_of_not_ge;intro h
    have h0 := squareOrder hx h
    omega
  · apply Int.lt_of_not_ge;intro h
    have hpos := Int.mul_nonneg (show 0≤a+1 by omega) (Int.le_of_lt hy)
    have h0 := squareOrder hpos h
    omega

theorem betweenSquares {a b : Int} (ha : 0≤a)
    (lower : a*a < b) (upper : b < (a+1)*(a+1)) : Nonsquare b := by
  have no (n : Nat) : ∀ x y : Int, y.natAbs ≤ n → x*x = b*(y*y) → y=0 := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro x y h eq
      by_cases z : y=0
      · exact z
      let X : Int := x.natAbs
      let Y : Int := y.natAbs
      have hx : 0 ≤ X := by unfold X;omega
      have hy : 0 < Y := by unfold Y;omega
      have he : X*X=b*(Y*Y) := by unfold X Y;rw [absoluteSquare,absoluteSquare,eq]
      have hr := strictSquareRoot ha lower upper hx hy he
      have hs : 0 < X-a*Y ∧ X-a*Y<Y := by rw [Int.add_mul,Int.one_mul] at hr;omega
      have he' : (b*Y-a*X)*(b*Y-a*X)=b*((X-a*Y)*(X-a*Y)) := by
        have hi : (b*Y-a*X)*(b*Y-a*X)-b*((X-a*Y)*(X-a*Y)) =
            (a*a-b)*(X*X-b*(Y*Y)) := by grind
        rw [he,Int.sub_self,Int.mul_zero] at hi
        omega
      have hm : (X-a*Y).natAbs ≤ n := by
        have hh : Y ≤ (n:Int)+1 := by unfold Y;omega
        omega
      have h0 := ih (b*Y-a*X) (X-a*Y) hm he'
      omega
  exact fun x y h e => h (no _ x y (Nat.le_refl _) e)

theorem adjacentSquares (n : Nat) :
    ∃ a : Nat, a*a ≤ n ∧ n < (a+1)*(a+1) := by
  induction n with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨a,ha,hn⟩ := ih
    by_cases he : n+1 < (a+1)*(a+1)
    · exact ⟨a,by omega,he⟩
    · refine ⟨a+1,by omega,?_⟩
      have eq : (a+1+1)*(a+1+1)=(a+1)*(a+1)+2*a+3 := by grind
      omega

theorem nonsquareAlternative (u : Param) :
    Nonsquare (residual u) ∨ Nonsquare (energy u) := by
  have low : 16 ≤ residual u := by unfold residual;have := u.hr;have := u.ht;omega
  obtain ⟨a,lo,hi⟩ := adjacentSquares (residual u).toNat
  have l : (a:Int)*a ≤ residual u := by
    have h : ((a*a:Nat):Int) = (a:Int)*a := by simp
    omega
  have h : residual u < ((a:Int)+1)*((a:Int)+1) := by
    have h : (((a+1)*(a+1):Nat):Int) = ((a:Int)+1)*((a:Int)+1) := by simp
    omega
  by_cases eq : (a:Int)*a = residual u
  · have ge : 4≤a := by
      by_cases e : 4≤a
      · exact e
      have le := Nat.mul_le_mul (show a≤3 by omega) (show a≤3 by omega)
      have t : ((a*a:Nat):Int)=(a:Int)*a := by simp
      omega
    have e : ((a:Int)+1)*((a:Int)+1)=(a:Int)*a+2*a+1 := by grind
    right; apply betweenSquares (a:=(a:Int)) (by omega) <;> rw [energyGap] <;> omega
  · exact Or.inl (betweenSquares (a:=(a:Int)) (by omega) (by omega) h)

variable {V : Type}
def elimTwo (M : V → V → Int) (i j a b : V) := M j i * M a b - M a i * M j b

theorem productExpansion (b x y r s t u : Int) :
    (b*x-r*s)*(b*y-t*u) =
      b*b*(x*y) - b*u*(x*t) - b*r*(s*y) + r*u*(s*t) := by grind

theorem expandElim (M : V → V → Int) (l : List V) (i j a b : V) :
    mul l (elimTwo M i j) (elimTwo M i j) a b =
      M j i*M j i*mul l M M a b - M j i*M j b*mul l M M a i -
        M j i*M a i*mul l M M j b + M a i*M j b*mul l M M j i := by
  unfold mul elimTwo
  have h := zcongr (l:=l) (fun z _ => productExpansion (M j i) (M a z) (M z b)
      (M a i) (M j z) (M z i) (M j b))
  rw [h,zadd,zsub,zsub,zscale,zscale,zscale,zscale]

variable [DecidableEq V]

def SquareOn (l : List V) (M : V → V → Int) (c : Int) :=
  ∀ i ∈ l, ∀ j ∈ l, mul l M M i j = c * I i j

omit [DecidableEq V] in
theorem remProduct (M : V → V → Int) (l : List V) (i j a b : V) :
    mul l M M a b = mul (i::j::l) M M a b - M a i*M i b - M a j*M j b := by
  unfold mul
  rw [zcons,zcons];omega

theorem squareElim {M : V → V → Int} {l : List V} {i j : V} {c : Int}
    (nd : (i::j::l).Nodup) (h : SquareOn (i::j::l) M c) :
    SquareOn l (elimTwo M i j) (M j i*M j i*c) := by
  intro a ha b hb
  have hi : i ∈ i::j::l := by simp
  have hj : j ∈ i::j::l := by simp
  have ha' : a ∈ i::j::l := by simp [ha]
  have hb' : b ∈ i::j::l := by simp [hb]
  have h0 := List.nodup_cons.mp nd
  have hi0 : i ≠ j ∧ i ∉ l := by simpa using h0.1
  have hj0 := (List.nodup_cons.mp h0.2).1
  have ia : I a i = 0 := by
    have ne : i ≠ a := fun e => hi0.2 (e.symm ▸ ha)
    simp [I,one,ne]
  have jb : I j b = 0 := by
    have ne : b ≠ j := fun e => hj0 (e ▸ hb)
    simp [I,one,ne]
  have ji : I j i = 0 := by simp [I,one,hi0.1]
  rw [expandElim,remProduct M l i j a b,remProduct M l i j a i,
      remProduct M l i j j b,remProduct M l i j j i,
      h a ha' b hb',h a ha' i hi,h j hj b hb',h j hj i hi,ia,jb,ji]
  simp only [Int.mul_zero]
  grind

theorem traceElim {M : V → V → Int} {l : List V} {i j : V} {c : Int}
    (nd : (i::j::l).Nodup) (h : SquareOn (i::j::l) M c) :
    Z l (fun z => elimTwo M i j z z) = M j i * Z (i::j::l) (fun z => M z z) := by
  have ne : i ≠ j := fun u => (List.nodup_cons.mp nd).1 (by simp [u])
  have he : I j i = 0 := by simp [I,one,ne]
  have hs := h j (by simp) i (by simp)
  rw [he,Int.mul_zero] at hs
  have hm : Z l (fun z => M z i * M j z) = mul l M M j i :=
    zcongr (fun _ _ => Int.mul_comm _ _)
  unfold elimTwo
  rw [zsub,zscale,hm,remProduct M l i j j i,hs,zcons,zcons]
  grind

theorem pivot {M : V → V → Int} {l : List V} {i : V} {c : Int}
    (nd : l.Nodup) (h : SquareOn l M c) (hn : Nonsquare c) (hi : i ∈ l) :
    ∃ j ∈ l, j ≠ i ∧ M j i ≠ 0 := by
  apply Classical.byContradiction; intro no
  have he : mul l M M i i = Z l (fun z => I i z * (M i i * M i i)) := by
    apply zcongr;intro z hz
    by_cases neq : z = i
    · subst z;simp [I,one]
    have h0 : M z i = 0 := by
      apply Classical.byContradiction; intro nonzero
      exact no ⟨z,hz,neq,nonzero⟩
    simp [h0,I,one,neq]
  rw [pulse nd hi (fun _ => M i i*M i i),h i hi i hi] at he
  apply hn (M i i) 1 (by decide)
  simpa [I,one] using he.symm

theorem zeroTrace {l : List V} {M : V → V → Int} {c : Int}
    (nd : l.Nodup) (h : SquareOn l M c) (hn : Nonsquare c) :
    Z l (fun i => M i i) = 0 := by
  suffices aux : ∀ n, ∀ (L : List V) (A : V → V → Int) (s : Int), L.length ≤ n →
      L.Nodup → SquareOn L A s → Nonsquare s → Z L (fun i => A i i) = 0 from
    aux _ l M c (Nat.le_refl _) nd h hn
  intro n
  induction n with
  | zero =>
    intro L A s sz _ _ _
    have he : L=[] := List.length_eq_zero_iff.mp (by omega)
    subst L; rfl
  | succ n ih =>
    intro L A s sz nL hs h0
    cases L with
    | nil => rfl
    | cons i L =>
      obtain ⟨j,hj,ne,nz⟩ := pivot nL hs h0 (show i ∈ i::L by simp)
      have hj' : j ∈ L := (List.mem_cons.mp hj).resolve_left ne
      have eq : (i::L).Perm (i::j::L.erase j) := (List.perm_cons_erase hj').cons i
      have nr := eq.nodup nL
      have hr : SquareOn (i::j::L.erase j) A s := by
        intro a ha b hb; unfold mul
        rw [← zperm eq]
        exact hs a (eq.mem_iff.mpr ha) b (eq.mem_iff.mpr hb)
      have hi := squareElim nr hr
      have len := eq.length_eq
      simp only [List.length_cons] at len sz
      have sm := ih _ _ _ (by omega : (L.erase j).length ≤ n)
        (List.nodup_cons.mp (List.nodup_cons.mp nr).2).2 hi (scaleNonsquare h0 nz)
      rw [traceElim nr hr] at sm
      rw [zperm eq]
      exact (Int.mul_eq_zero.mp sm).resolve_left nz

end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.scaleNonsquare
#print axioms BiRamsey.Adaptive.absoluteSquare
#print axioms BiRamsey.Adaptive.squareOrder
#print axioms BiRamsey.Adaptive.strictSquareRoot
#print axioms BiRamsey.Adaptive.betweenSquares
#print axioms BiRamsey.Adaptive.adjacentSquares
#print axioms BiRamsey.Adaptive.nonsquareAlternative
#print axioms BiRamsey.Adaptive.productExpansion
#print axioms BiRamsey.Adaptive.expandElim
#print axioms BiRamsey.Adaptive.remProduct
#print axioms BiRamsey.Adaptive.squareElim
#print axioms BiRamsey.Adaptive.traceElim
#print axioms BiRamsey.Adaptive.pivot
#print axioms BiRamsey.Adaptive.zeroTrace
