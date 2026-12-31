import Parameters

/- Exact matrix reduction for all parameters u at least two. -/
namespace BiRamsey.Adaptive

variable {V : Type}

def Z (l : List V) (f : V → Int) : Int := (l.map f).sum

@[simp] theorem znil (f : V → Int) : Z [] f = 0 := rfl
@[simp] theorem zcons (i : V) (l : List V) (f : V → Int) :
    Z (i::l) f = f i + Z l f := by simp [Z]

theorem zadd (l : List V) (f g : V → Int) :
    Z l (fun i => f i + g i) = Z l f + Z l g := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [zcons,zcons,zcons,ih]; omega

theorem zsub (l : List V) (f g : V → Int) :
    Z l (fun i => f i - g i) = Z l f - Z l g := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [zcons,zcons,zcons,ih]; omega

theorem zscale (l : List V) (k : Int) (f : V → Int) :
    Z l (fun i => k * f i) = k * Z l f := by
  induction l with
  | nil => simp
  | cons z l ih => rw [zcons,zcons,ih,Int.mul_add]

theorem zconst (l : List V) (k : Int) : Z l (fun _ => k) = k * l.length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [zcons,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega

theorem zcongr {l : List V} {f g : V → Int}
    (h : ∀ i ∈ l, f i = g i) : Z l f = Z l g := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [zcons,zcons,h z (by simp),ih (fun _ hi => h _ (by simp [hi]))]

theorem zswap {W : Type} (l : List V) (r : List W) (f : V → W → Int) :
    Z l (fun i => Z r (f i)) = Z r (fun j => Z l (fun i => f i j)) := by
  induction l with
  | nil => simp [zconst]
  | cons z l ih => simp only [zcons,ih,zadd]

theorem zcast (l : List V) (f : V → Nat) :
    Z l (fun z => (f z : Int)) = ↑(S l f) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [zcons,cons,ih,Int.natCast_add]

variable [DecidableEq V]
def I (i j : V) : Int := (one i j : Int)

theorem eye {l : List V} (nd : l.Nodup) {i : V} (hi : i ∈ l) : Z l (I i) = 1 := by
  unfold I; rw [zcast,lone nd hi]; rfl

theorem pulse {l : List V} (nd : l.Nodup) {i : V} (hi : i ∈ l) (f : V → Int) :
    Z l (fun z => I i z * f z) = f i := by
  calc
    _ = Z l (fun z => f i * I i z) := by
      apply zcongr; intro z _
      by_cases he : z = i
      · subst z; simp [I,one]
      · simp [I,one,he]
    _ = _ := by rw [zscale,eye nd hi,Int.mul_one]

variable (G : Colour V) (L : List V) (u : Param)

def k (x : V) : Int := (centre u : Int) - (degree G.a L x : Int)
def w (x : V) : Int := 2 * k G L u x + 1
def base (i j : V) : Int := 2 * (G.a i j : Int) - 1
def H (i j : V) : Int := base G i j + w G L u i * I i j
def P (i j : V) : Int :=
  if i = j then 1 - k G L u i * k G L u i
  else (capR u : Int) - (pair G.a L i j : Int) - (1+k G L u i+k G L u j)*(G.a i j : Int)

def mul (l : List V) (M N : V → V → Int) (i j : V) :=
  Z l (fun z => M i z * N z j)

theorem diagH (i : V) : H G L u i i = 2 * k G L u i := by
  have hs := G.split i i
  simp [one] at hs
  simp [H,base,w,I,one,hs]
  omega

theorem symH (i j : V) : H G L u i j = H G L u j i := by
  by_cases he : i = j
  · subst j; rfl
  · simp [H,base,I,one,he,Ne.symm he,G.sym i j]

theorem offH {i j : V} (ne : i ≠ j) : H G L u i j = 1 ∨ H G L u i j = -1 := by
  have ha := edgeval G i j
  simp [H,base,I,one,Ne.symm ne]
  omega

theorem symP (i j : V) : P G L u i j = P G L u j i := by
  by_cases he : i = j
  · subst j; rfl
  · have hc : pair G.a L i j = pair G.a L j i := congr (fun _ _ => Nat.mul_comm _ _)
    have hk : 1 + k G L u i + k G L u j = 1 + k G L u j + k G L u i := by omega
    simp [P,he,Ne.symm he,hc,hk,G.sym i j]

theorem pairTotal (nd : L.Nodup) {i j : V} (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j) :
    pair G.b L i j + degree G.a L i + degree G.a L j + 1 + 1 =
    L.length + pair G.a L i j + G.a j i + G.a i j := by
  have h : S L (fun z => G.b i z * G.b j z + G.a i z + G.a j z + one i z + one j z) =
      S L (fun z => 1 + G.a i z * G.a j z + G.a j i * one i z + G.a i j * one j z) := by
    apply congr; intro z _
    have hs := G.split i z
    have ht := G.split j z
    by_cases hzi : z = i
    · subst z; simp [one] at hs; simp [one,hs,ne]; omega
    by_cases hzj : z = j
    · subst z; simp [one] at ht; simp [one,ht,Ne.symm ne]; omega
    simp [one,hzi] at hs
    simp [one,hzj] at ht
    rcases (show (G.a i z = 0 ∧ G.b i z = 1) ∨ (G.a i z = 1 ∧ G.b i z = 0) by omega)
      with ⟨a,b⟩|⟨a,b⟩ <;>
      simp [a,b,one,hzi,hzj] <;> omega
  simp only [add,times,const,lone nd hi,lone nd hj,Nat.mul_one,Nat.one_mul] at h
  exact h


theorem base_sum (i : V) : Z L (base G i) = 2*(degree G.a L i : Int) - L.length := by
  unfold base degree
  rw [zsub,zscale,zconst,zcast,Int.one_mul]

theorem base_pair (i j : V) :
    Z L (fun z => base G i z * base G j z) =
      4 * (pair G.a L i j : Int) - 2 * degree G.a L i -
      2 * degree G.a L j + L.length := by
  have h : Z L (fun z => base G i z * base G j z) =
      Z L (fun z => 4*((G.a i z * G.a j z : Nat) : Int)
            - 2*(G.a i z : Int) - 2*(G.a j z : Int) + 1) := by
    apply zcongr; intro z _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G i z) with hi|hi <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G j z) with hj|hj <;>
      simp [base,hi,hj] <;> decide
  rw [h,zadd,zsub,zsub,zscale,zscale,zscale,zcast,zcast,zcast,zconst,Int.one_mul]
  rfl

theorem h_product (nd : L.Nodup) {i j : V} (hi : i ∈ L) (hj : j ∈ L) :
    mul L (H G L u) (H G L u) i j =
      Z L (fun z => base G i z * base G j z) +
        w G L u i * base G j i + w G L u j * H G L u i j := by
  unfold mul
  have h : Z L (fun z => H G L u i z * H G L u z j) =
      Z L (fun z => base G i z * base G j z +
        w G L u i * (I i z * base G j z) + w G L u j * (I j z * H G L u i z)) := by
    apply zcongr
    intro z _
    rw [symH G L u z j]
    conv => lhs; arg 2; unfold H
    rw [Int.mul_add,Int.mul_comm (H G L u i z) (w G L u j * I j z),Int.mul_assoc]
    conv => lhs; arg 1; arg 1; unfold H
    rw [Int.add_mul,Int.mul_assoc]
  rw [h,zadd,zadd,zscale,zscale,pulse nd hi,pulse nd hj]

theorem square (size : L.length = order u) (nd : L.Nodup)
    {i j : V} (hi : i ∈ L) (hj : j ∈ L) :
    mul L (H G L u) (H G L u) i j = energy u * I i j + extra u - 4 * P G L u i j := by
  rw [h_product G L u nd hi hj,base_pair,size]
  have balance := splitCentre u
  have energyId := splitEnergy u
  by_cases he : i = j
  · subst j
    rw [diagH,pair_diag]
    have hs := G.split i i
    simp [one] at hs
    simp only [base,hs.1,Int.natCast_zero,Int.mul_zero,I,one,ite_true,P,w]
    simp only [Int.add_mul,Int.one_mul,Int.mul_assoc,
      Int.mul_left_comm (k G L u i) (2:Int)]
    unfold k
    omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G j i) with ha|ha <;>
      simp [P,H,base,one,I,he,Ne.symm he,w,k,ha,G.sym i j] <;> omega

theorem h_sum (size : L.length = order u) (nd : L.Nodup)
    {i : V} (hi : i ∈ L) : Z L (H G L u i) = -(gap u : Int) := by
  unfold H
  rw [zadd,zscale,eye nd hi,base_sum,size]
  unfold w k
  have h := splitOrder u
  omega

theorem degreeWindow (size : L.length = order u)
    (g : Caps G L (capR u) (capB u)) {i : V} (hi : i ∈ L) :
    centre u ≤ degree G.a L i + 1 ∧ degree G.a L i ≤ centre u + 1 := by
  have h := sizes G g.nd hi
  rw [size] at h
  rw [redDegree]
  exact window h (g.three hi)

theorem krange (size : L.length = order u) (g : Caps G L (capR u) (capB u))
    {i : V} (hi : i ∈ L) : k G L u i = -1 ∨ k G L u i = 0 ∨ k G L u i = 1 := by
  have h := degreeWindow G L u size g hi
  unfold k; omega

theorem p_nonneg (size : L.length = order u) (g : Caps G L (capR u) (capB u))
    {i j : V} (hi : i ∈ L) (hj : j ∈ L) : 0 ≤ P G L u i j := by
  by_cases he : i = j
  · subst j; rcases krange G L u size g hi with h|h|h <;> simp [P,h]
  have ns := splitOrder u
  have cb := splitCap u
  have ha := g.red i hi j hj he
  have hb := g.blue i hi j hj he
  have hs := pairTotal G L g.nd hi hj he
  rw [G.sym j i] at hs
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeval G i j) with h|h <;>
    simp [P,he,h,k] <;> omega


theorem same_pos (nd : L.Nodup) (size : L.length = order u)
    (blue : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pair G.b L i j ≤ capB u)
    {i j : V} (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j)
    (ki : k G L u i = 1) (kj : k G L u j = 1) (zero : P G L u i j = 0) :
    H G L u i j = 1 := by
  have h := pairTotal G L nd hi hj ne
  rw [G.sym j i] at h
  have ns := splitOrder u
  have cb := splitCap u
  have hb := blue i hi j hj ne
  simp [P,ne,ki,kj] at zero
  unfold k at ki kj
  have ha := edgeval G i j
  simp [H,base,I,one,Ne.symm ne]
  omega

theorem same_neg (red : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pair G.a L i j ≤ capR u)
    {i j : V} (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j)
    (ki : k G L u i = -1) (kj : k G L u j = -1) (zero : P G L u i j = 0) :
    H G L u i j = -1 := by
  have hr := red i hi j hj ne
  simp [P,ne,ki,kj] at zero
  simp [H,base,I,one,Ne.symm ne]
  omega

omit [DecidableEq V] in
theorem mul_sum {A B : V → V → Int} (a b : Int)
    (ha : ∀ z ∈ L, Z L (A z) = a) (hb : ∀ z ∈ L, Z L (B z) = b)
    {i : V} (hi : i ∈ L) : Z L (mul L A B i) = b * a := by
  unfold mul
  rw [zswap L L (fun j z => A i z * B z j)]
  calc
    _ = Z L (fun z => b * A i z) := by
      apply zcongr; intro z hz
      rw [zscale,hb z hz,Int.mul_comm]
    _ = _ := by rw [zscale,ha i hi]

theorem p_sum (size : L.length = order u) (nd : L.Nodup)
    {i : V} (hi : i ∈ L) : Z L (P G L u i) = 2 := by
  have he := zcongr (fun _ hj => square G L u size nd hi hj)
  have hs : ∀ z ∈ L, Z L (H G L u z) = -(gap u : Int) := fun _ hz => h_sum G L u size nd hz
  rw [mul_sum L (-(gap u:Int)) (-(gap u:Int)) hs hs hi,zsub,zadd,zscale,zscale,zconst,eye nd hi,Int.neg_mul_neg,Int.mul_one,size,squareGap] at he
  omega

omit [DecidableEq V] in
theorem mul_assoc (A B C : V → V → Int) (i j : V) :
    mul L (mul L A B) C i j = mul L A (mul L B C) i j := by
  unfold mul
  calc
    _ = Z L (fun w => Z L (fun z => A i z * (B z w * C w j))) := by
      apply zcongr; intro w _
      rw [Int.mul_comm,←zscale]
      apply zcongr; intro z _
      rw [Int.mul_comm (C w j), Int.mul_assoc]
    _ = _ := by
      rw [zswap L L (fun w z => A i z * (B z w * C w j))]
      apply zcongr; intro z _
      rw [zscale]

theorem commute (size : L.length = order u) (nd : L.Nodup)
    {i j : V} (hi : i ∈ L) (hj : j ∈ L) :
    mul L (P G L u) (H G L u) i j = mul L (H G L u) (P G L u) i j := by
  have hcol : Z L (fun z => H G L u z j) = -(gap u:Int) := by
    rw [zcongr (l:=L) (fun z _ => symH G L u z j)]
    exact h_sum G L u size nd hj
  have left : mul L (mul L (H G L u) (H G L u)) (H G L u) i j =
      energy u * H G L u i j + extra u * (-(gap u:Int)) -
        4 * mul L (P G L u) (H G L u) i j := by
    calc
      _ = Z L (fun z => energy u * (I i z * H G L u z j) + extra u * H G L u z j -
          4 * (P G L u i z * H G L u z j)) := by
        apply zcongr; intro z hz
        rw [square G L u size nd hi hz,Int.sub_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc]
      _ = _ := by rw [zsub,zadd,zscale,zscale,zscale,pulse nd hi,hcol];rfl
  have right : mul L (H G L u) (mul L (H G L u) (H G L u)) i j =
      energy u * H G L u i j + extra u * (-(gap u:Int)) -
        4 * mul L (H G L u) (P G L u) i j := by
    calc
      _ = Z L (fun z => energy u * (I j z * H G L u i z) + extra u * H G L u i z -
          4 * (H G L u i z * P G L u z j)) := by
        apply zcongr; intro z hz
        have he : I z j = I j z := by
          by_cases h : j = z
          · subst j; rfl
          · simp [I,one,h,Ne.symm h]
        rw [square G L u size nd hz hj,he];grind
      _ = _ := by rw [zsub,zadd,zscale,zscale,zscale,pulse nd hj,h_sum G L u size nd hi];rfl
  rw [mul_assoc] at left
  omega

end BiRamsey.Adaptive

#print axioms BiRamsey.Adaptive.znil
#print axioms BiRamsey.Adaptive.zcons
#print axioms BiRamsey.Adaptive.zadd
#print axioms BiRamsey.Adaptive.zsub
#print axioms BiRamsey.Adaptive.zscale
#print axioms BiRamsey.Adaptive.zconst
#print axioms BiRamsey.Adaptive.zcongr
#print axioms BiRamsey.Adaptive.zswap
#print axioms BiRamsey.Adaptive.zcast
#print axioms BiRamsey.Adaptive.eye
#print axioms BiRamsey.Adaptive.pulse
#print axioms BiRamsey.Adaptive.diagH
#print axioms BiRamsey.Adaptive.symH
#print axioms BiRamsey.Adaptive.offH
#print axioms BiRamsey.Adaptive.symP
#print axioms BiRamsey.Adaptive.pairTotal
#print axioms BiRamsey.Adaptive.base_sum
#print axioms BiRamsey.Adaptive.base_pair
#print axioms BiRamsey.Adaptive.h_product
#print axioms BiRamsey.Adaptive.square
#print axioms BiRamsey.Adaptive.h_sum
#print axioms BiRamsey.Adaptive.degreeWindow
#print axioms BiRamsey.Adaptive.krange
#print axioms BiRamsey.Adaptive.p_nonneg
#print axioms BiRamsey.Adaptive.same_pos
#print axioms BiRamsey.Adaptive.same_neg
#print axioms BiRamsey.Adaptive.mul_sum
#print axioms BiRamsey.Adaptive.p_sum
#print axioms BiRamsey.Adaptive.mul_assoc
#print axioms BiRamsey.Adaptive.commute
