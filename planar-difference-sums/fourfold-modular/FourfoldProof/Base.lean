module
public import Lean
@[expose] public section
namespace HallFirstMoment
variable {A K : Type} [DecidableEq K]
def tallyKey (f : A → K) (k : K) : List A → Nat
  | [] => 0
  | a :: as => (if f a = k then 1 else 0) + tallyKey f k as
def keySum (f : A → K) (xs : List A) : List K → Nat
  | [] => 0
  | k :: ks => tallyKey f k xs + keySum f xs ks
theorem keySum_nil (f : A → K) (ks : List K) : keySum f [] ks = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [keySum, tallyKey, ih]
theorem keySum_cons (f : A → K) (a : A) (xs : List A) (ks : List K) :
    keySum f (a::xs) ks = keySum f xs ks + tallyKey id (f a) ks := by
  induction ks with
  | nil => simp [keySum, tallyKey]
  | cons k ks ih =>
    simp only [keySum, tallyKey, id, ih]
    by_cases h : f a = k
    · subst k
      simp <;> omega
    · have h' : k ≠ f a := Ne.symm h
      simp [h, h'] <;> omega
theorem tallyAbsent (k : K) (ks : List K) (h : k ∉ ks) : tallyKey id k ks = 0 := by
  induction ks with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ k := by intro e; apply h; simp [e]
    have ht : k ∉ bs := by intro hm; apply h; simp [hm]
    simp [tallyKey, hb, ih ht]
theorem tallyOnce (k : K) (ks : List K) (hn : ks.Nodup) (h : k ∈ ks) : tallyKey id k ks = 1 := by
  induction ks with
  | nil => simp at h
  | cons b bs ih =>
    have hh := List.nodup_cons.mp hn
    by_cases e : b = k
    · subst b
      simp [tallyKey, tallyAbsent k bs hh.1]
    · have hk : k ∈ bs := by simpa [Ne.symm e] using h
      simp [tallyKey, e, ih hh.2 hk]
theorem firstMoment (f : A → K) (xs : List A) (ks : List K) (hn : ks.Nodup)
    (hc : ∀ a, a ∈ xs → f a ∈ ks) : keySum f xs ks = xs.length := by
  induction xs with
  | nil => simpa using keySum_nil f ks
  | cons a as ih =>
    have ha : f a ∈ ks := hc a (by simp)
    have ht : ∀ b, b ∈ as → f b ∈ ks := by intro b hb; exact hc b (by simp [hb])
    rw [keySum_cons, ih ht, tallyOnce (f a) ks hn ha] <;> simp
def product (xs : List A) (ys : List B) : List (A × B) := xs.flatMap fun a => ys.map fun b => (a,b)
theorem productLength (xs : List A) (ys : List B) : (product xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih =>
    change ((ys.map (fun b => (a,b))) ++ product xs ys).length = (xs.length+1)*ys.length
    rw [List.length_append, List.length_map, ih, Nat.add_mul]
    omega
theorem overlapFirstMoment (f : A × B → K) (as : List A) (ds : List B) (keys : List K) (hn : keys.Nodup)
    (hc : ∀ a, a ∈ product as ds → f a ∈ keys) : keySum f (product as ds) keys = as.length*ds.length := by
  rw [firstMoment f _ _ hn hc, productLength]
#print axioms keySum_nil
#print axioms keySum_cons
#print axioms tallyAbsent
#print axioms tallyOnce
#print axioms firstMoment
#print axioms productLength
#print axioms overlapFirstMoment
end HallFirstMoment

namespace HallMoment
variable {K : Type} [DecidableEq K]
def freq (a : K) : List K → Nat
  | [] => 0
  | b :: bs => if a = b then freq a bs + 1 else freq a bs
def moment (U xs : List K) : Nat :=
  match U with
  | [] => 0
  | a :: us => freq a xs * (freq a xs - 1) + moment us xs
def collisions : List K → Nat
  | [] => 0
  | a :: xs => freq a xs + collisions xs
def orderedCollisions : List K → Nat
  | [] => 0
  | a :: xs => freq a xs + freq a xs + orderedCollisions xs
private theorem factStep (n : Nat) :
    (n+1) * ((n+1)-1) = n*(n-1) + 2*n := by
  cases n with
  | zero => decide
  | succ n =>
    have h1 : (n+1+1)-1=n+1 := by omega
    have h2 : (n+1)-1=n := by omega
    simp only [Nat.succ_eq_add_one,h1,h2,Nat.add_mul,Nat.mul_add]
    omega
private theorem momentNil (U : List K) : moment U [] = 0 := by
  induction U with
  | nil => rfl
  | cons b U ih => simp [moment, freq, ih]
private theorem momentAbsent (U xs : List K) (a : K) (h : a ∉ U) :
    moment U (a::xs) = moment U xs := by
  induction U with
  | nil => rfl
  | cons b U ih =>
    have hab : b ≠ a := by intro e; apply h; simp [e]
    have htail : a ∉ U := by intro hm; apply h; simp [hm]
    simp only [moment, freq, if_neg hab, ih htail]
private theorem momentPresent (U xs : List K) (a : K)
    (hn : U.Nodup) (hm : a ∈ U) :
    moment U (a::xs) = moment U xs + 2*freq a xs := by
  induction U with
  | nil => simp at hm
  | cons b U ih =>
    have ht := List.nodup_cons.mp hn
    by_cases hab : b = a
    · subst b
      have hz := momentAbsent U xs a ht.1
      simp only [moment, freq, eq_self, if_true, hz, factStep]
      omega
    · have hm' : a ∈ U := (List.mem_cons.mp hm).resolve_left (Ne.symm hab)
      simp only [moment, freq, if_neg hab, ih ht.2 hm']
      omega
theorem secondMoment (U xs : List K) (hn : U.Nodup)
    (hc : ∀ a, a ∈ xs → a ∈ U) :
    moment U xs = 2*collisions xs := by
  induction xs with
  | nil => simp only [collisions, Nat.mul_zero]; exact momentNil U
  | cons a xs ih =>
    have ha : a ∈ U := hc a (by simp)
    have ht : ∀ b, b ∈ xs → b ∈ U := by intro b hb; exact hc b (by simp [hb])
    rw [momentPresent U xs a hn ha, ih ht]
    simp only [collisions, Nat.mul_add]
    omega
theorem orderedTwice (xs : List K) : orderedCollisions xs = 2*collisions xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [orderedCollisions, collisions, ih, Nat.mul_add]; omega
theorem orderedSecondMoment (U xs : List K) (hn : U.Nodup)
    (hc : ∀ a, a ∈ xs → a ∈ U) : moment U xs = orderedCollisions xs := by
  rw [secondMoment U xs hn hc, orderedTwice]
def rect : List K → List K → Nat
  | [], _ => 0
  | a::xs, ys => freq a ys + rect xs ys
private theorem rectRight (xs ys : List K) (a : K) :
    rect xs (a::ys) = rect xs ys + freq a xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases h : b = a
    · subst b; simp only [rect, freq, eq_self, if_true, ih]; omega
    · have h' : a ≠ b := Ne.symm h
      simp only [rect, freq, if_neg h, if_neg h', ih]; omega
theorem squareCount (xs : List K) :
    rect xs xs = xs.length + orderedCollisions xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [rect, freq, eq_self, if_true, rectRight, List.length_cons, orderedCollisions, ih]
    omega
theorem momentMap (U xs : List K) : moment U xs = (U.map (fun a => freq a xs * (freq a xs - 1))).sum := by
  induction U with
  | nil => rfl
  | cons a U ih => simp [moment, ih]
theorem freqTally (f : A → K) (k : K) (xs : List A) :
    freq k (xs.map f) = HallFirstMoment.tallyKey f k xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : k = f a
    · have h' : f a = k := h.symm
      simp only [List.map_cons, freq, HallFirstMoment.tallyKey, if_pos h, if_pos h', ih, Nat.add_comm]
    · have h' : f a ≠ k := Ne.symm h
      simp [freq, HallFirstMoment.tallyKey, h,h',ih]
#print axioms factStep
#print axioms momentNil
#print axioms momentAbsent
#print axioms momentPresent
#print axioms secondMoment
#print axioms orderedTwice
#print axioms orderedSecondMoment
#print axioms rectRight
#print axioms squareCount
#print axioms momentMap
#print axioms freqTally
end HallMoment

namespace HallOverlap
variable {R : Type} [Lean.Grind.CommRing R]
def DiffUnique (D : R → Prop) : Prop :=
  ∀ a b c d : R, D a → D b → D c → D d →
    a ≠ b → c ≠ d → a-b=c-d → a=c ∧ b=d
def DiffCover (D : R → Prop) : Prop :=
  ∀ h : R, h ≠ 0 → ∃ a b : R, D a ∧ D b ∧ a-b=h
theorem overlapKeyIff (a a' d d' : R) :
    a-d=a'-d' ↔ a-a'=d-d' := by
  constructor <;> intro h <;> grind only []
theorem overlapDistinct (a a' d d' : R) (h : a-d=a'-d') :
    (a ≠ a' ∧ d ≠ d') ↔ (a,d) ≠ (a',d') := by
  constructor
  · intro hne he
    exact hne.1 (congrArg (fun p : R × R => p.1) he)
  · intro hp
    have ha : a ≠ a' := by
      intro e
      have ed : d=d' := by grind only []
      exact hp (by rw [e,ed])
    have hd : d ≠ d' := by
      intro e
      exact ha (by grind only [])
    exact ⟨ha,hd⟩
theorem overlapDifferenceNonzero (a a' d d' : R)
    (hk : a-d=a'-d') (hne : (a,d) ≠ (a',d')) : a-a' ≠ 0 := by
  have h := ((overlapDistinct a a' d d' hk).mpr hne).1
  intro e
  exact h (by grind only [])
theorem overlapDifferenceInjective (A D : R → Prop)
    (uA : DiffUnique A) (uD : DiffUnique D)
    (a a' d d' b b' e e' : R)
    (ha : A a) (ha' : A a') (hd : D d) (hd' : D d')
    (hb : A b) (hb' : A b') (he : D e) (he' : D e')
    (hk1 : a-d=a'-d') (hk2 : b-e=b'-e')
    (hne1 : (a,d) ≠ (a',d')) (hne2 : (b,e) ≠ (b',e'))
    (hh : a-a'=b-b') : a=b ∧ a'=b' ∧ d=e ∧ d'=e' := by
  have hn1 := (overlapDistinct a a' d d' hk1).mpr hne1
  have hn2 := (overlapDistinct b b' e e' hk2).mpr hne2
  have hA := uA a a' b b' ha ha' hb hb' hn1.1 hn2.1 hh
  have hD := uD d d' e e' hd hd' he he' hn1.2 hn2.2 (by grind only [])
  exact ⟨hA.1,hA.2,hD.1,hD.2⟩
theorem overlapDifferenceSurjective (A D : R → Prop)
    (cA : DiffCover A) (cD : DiffCover D) (h : R) (hn : h ≠ 0) :
    ∃ a a' d d' : R, A a ∧ A a' ∧ D d ∧ D d' ∧
      a-d=a'-d' ∧ (a,d) ≠ (a',d') ∧ a-a'=h := by
  obtain ⟨a,a',ha,ha',hA⟩ := cA h hn
  obtain ⟨d,d',hd,hd',hD⟩ := cD h hn
  have hk : a-d=a'-d' := (overlapKeyIff a a' d d').mpr (hA.trans hD.symm)
  have hne : a ≠ a' := by intro e; exact hn (by grind only [])
  have hpair : (a,d) ≠ (a',d') := by intro e; exact hne (congrArg (fun p : R × R => p.1) e)
  exact ⟨a,a',d,d',ha,ha',hd,hd',hk,hpair,hA⟩
#print axioms overlapKeyIff
#print axioms overlapDistinct
#print axioms overlapDifferenceNonzero
#print axioms overlapDifferenceInjective
#print axioms overlapDifferenceSurjective
end HallOverlap

namespace HallArithmetic
def sumN : List Nat → Nat
  | [] => 0
  | x::xs => x + sumN xs
theorem kPlusOneMod (k ℓ : Nat) (hl : 1 < ℓ) (hd : ℓ ∣ k) :
    (k+1)%ℓ = 1 := by
  have h0 : k%ℓ = 0 := Nat.mod_eq_zero_of_dvd hd
  have h1 : 1%ℓ = 1 := Nat.mod_eq_of_lt hl
  rw [Nat.add_mod k 1 ℓ, h0, h1]
  simpa using h1
theorem lastDifferenceSumMod (k ℓ : Nat) (hl : 1 < ℓ) (hd : ℓ ∣ k)
    (l : List Nat) (h : ∀ x ∈ l, x=1 ∨ x=k+1) :
    sumN l % ℓ = l.length % ℓ := by
  have h1 : 1%ℓ=1 := Nat.mod_eq_of_lt hl
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a%ℓ=1 := by
      rcases h a (by simp) with e | e
      · simpa [e] using h1
      · rw [e]; exact kPlusOneMod k ℓ hl hd
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [sumN,List.length_cons]
    calc
      (a+sumN as)%ℓ = (a%ℓ+sumN as%ℓ)%ℓ := Nat.add_mod _ _ _
      _ = (1+as.length%ℓ)%ℓ := by rw [ha,ht]
      _ = (as.length+1)%ℓ := by
        rw [Nat.add_mod as.length 1 ℓ,h1,Nat.add_comm (as.length%ℓ) 1]
theorem prefixPowMod (k ℓ n : Nat) (hl : 1<ℓ) (hd : ℓ ∣ k) :
    ((k+1)^n)%ℓ=1 := by
  have h1 : 1%ℓ=1 := Nat.mod_eq_of_lt hl
  have hb := kPlusOneMod k ℓ hl hd
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod ((k+1)^n) (k+1) ℓ,ih,hb]
    simpa using h1
theorem lastDifferencePowMod (k ℓ n : Nat) (hl : 1<ℓ) (hd : ℓ ∣ k)
    (l : List Nat) (h : ∀ x ∈ l, x=1 ∨ x=k+1)
    (hn : l.length=(k+1)^n) : sumN l%ℓ=1 := by
  rw [lastDifferenceSumMod k ℓ hl hd l h,hn]
  exact prefixPowMod k ℓ n hl hd
#print axioms kPlusOneMod
#print axioms lastDifferenceSumMod
#print axioms prefixPowMod
#print axioms lastDifferencePowMod
end HallArithmetic

namespace HallPairs
variable {α β : Type}
def orderedPairs : List α → List (α × α)
| [] => []
| x::xs => xs.map (fun y => (x,y)) ++ (xs.map (fun y => (y,x)) ++ orderedPairs xs)
theorem lengthOrderedPairs (xs : List α) : (orderedPairs xs).length = xs.length * (xs.length-1) := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    simp only [orderedPairs,List.length_append,List.length_map,List.length_cons,ih]
    cases h : xs.length with
    | zero => simp
    | succ k => simp [Nat.succ_mul,Nat.mul_succ] <;> omega
private theorem nodupMap (f : α → β) (hf : ∀ a b, f a = f b → a = b) (l : List α) : l.Nodup → (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro hn
    have h := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      have hab := hf b a he
      exact h.1 (by simpa [hab] using hb)
    · exact ih h.2
private theorem nodupJoin (l r : List α) : l.Nodup → r.Nodup → (∀ a, a ∈ l → a ∈ r → False) → (l++r).Nodup := by
  induction l with
  | nil => intro _ hr _; simpa using hr
  | cons a l ih =>
    intro hl hr hd
    have h := List.nodup_cons.mp hl
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.1 hm
      · exact hd a (by simp) hm
    · exact ih h.2 hr (fun b hb hb' => hd b (by simp [hb]) hb')
theorem memOrderedPairs {xs : List α} {a b : α} (hn : xs.Nodup) : (a,b) ∈ orderedPairs xs ↔ a ∈ xs ∧ b ∈ xs ∧ a ≠ b := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    have h := List.nodup_cons.mp hn
    simp only [orderedPairs,List.mem_append]
    constructor
    · intro hm
      rcases hm with hm | hm | hm
      · obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
        have ha := congrArg Prod.fst he
        have hb := congrArg Prod.snd he
        simp only at ha hb
        subst a; subst b
        exact ⟨by simp,by simp [hy],fun hxy => h.1 (by simpa [←hxy] using hy)⟩
      · obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
        have ha := congrArg Prod.fst he
        have hb := congrArg Prod.snd he
        simp only at ha hb
        subst a; subst b
        exact ⟨by simp [hy],by simp,fun hyx => h.1 (by simpa [hyx] using hy)⟩
      · obtain ⟨ha,hb,hab⟩ := (ih h.2).mp hm
        exact ⟨by simp [ha],by simp [hb],hab⟩
    · rintro ⟨ha,hb,hab⟩
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        rcases List.mem_cons.mp hb with hb | hb
        · subst b; exact False.elim (hab rfl)
        · exact Or.inl (List.mem_map.mpr ⟨b,hb,rfl⟩)
      · rcases List.mem_cons.mp hb with hb | hb
        · subst b; exact Or.inr (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))
        · exact Or.inr (Or.inr ((ih h.2).mpr ⟨ha,hb,hab⟩))
theorem nodupOrderedPairs (xs : List α) : xs.Nodup → (orderedPairs xs).Nodup := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    intro hn
    have h := List.nodup_cons.mp hn
    have hL : ∀ p, p ∈ xs.map (fun y => (x,y)) → p.1=x ∧ p.2∈xs := by
      intro p hp; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp; exact ⟨rfl,hy⟩
    have hR : ∀ p, p ∈ xs.map (fun y => (y,x)) → p.1∈xs ∧ p.2=x := by
      intro p hp; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp; exact ⟨hy,rfl⟩
    have hT : ∀ p, p ∈ orderedPairs xs → p.1∈xs ∧ p.2∈xs := by
      intro p hp; rcases p with ⟨a,b⟩
      have hh := (memOrderedPairs h.2).mp hp
      exact ⟨hh.1,hh.2.1⟩
    change ((xs.map (fun y => (x,y))) ++ ((xs.map (fun y => (y,x))) ++ orderedPairs xs)).Nodup
    apply nodupJoin
    · exact nodupMap _ (fun a b hab => congrArg Prod.snd hab) xs h.2
    · apply nodupJoin
      · exact nodupMap _ (fun a b hab => congrArg Prod.fst hab) xs h.2
      · exact ih h.2
      · intro p hp hq
        exact h.1 (by rw [←(hR p hp).2]; exact (hT p hq).2)
    · intro p hp hq
      rcases List.mem_append.mp hq with hq | hq
      · exact h.1 (by rw [←(hL p hp).1]; exact (hR p hq).1)
      · exact h.1 (by rw [←(hL p hp).1]; exact (hT p hq).1)
#print axioms lengthOrderedPairs
#print axioms nodupMap
#print axioms nodupJoin
#print axioms memOrderedPairs
#print axioms nodupOrderedPairs
end HallPairs

namespace HallCount
theorem pull [DecidableEq α] (a : α) (R : List α) (hN : R.Nodup) (ha : a ∈ R) :
    ∃ R', R.Perm (a :: R') ∧ R'.Nodup ∧ (∀ z, z ∈ R' ↔ z ∈ R ∧ z ≠ a) := by
  induction R with
  | nil => simp at ha
  | cons b R ih =>
    rcases List.nodup_cons.mp hN with ⟨hb, hR⟩
    by_cases hab : a = b
    · subst b
      refine ⟨R, List.Perm.refl _, hR, ?_⟩
      intro z
      constructor
      · intro hz
        exact ⟨List.mem_cons.mpr (Or.inr hz), fun he => hb (he ▸ hz)⟩
      · rintro ⟨hz, hn⟩
        exact (List.mem_cons.mp hz).resolve_left hn
    · have haR : a ∈ R := (List.mem_cons.mp ha).resolve_left hab
      obtain ⟨R', hp, hn, hm⟩ := ih hR haR
      have hb' : b ∉ R' := fun h => hb ((hm b).mp h).1
      have hp' : (b :: R).Perm (a :: b :: R') :=
        (List.Perm.cons b hp).trans (by first | exact List.Perm.swap a b R' | exact List.Perm.swap b a R')
      refine ⟨b :: R', hp', List.nodup_cons.mpr ⟨hb', hn⟩, ?_⟩
      intro z
      simp only [List.mem_cons, hm]
      constructor
      · rintro (he | ⟨hz, hne⟩)
        · exact ⟨Or.inl he, fun hz => hab (hz.symm.trans he)⟩
        · exact ⟨Or.inr hz, hne⟩
      · rintro ⟨he, hne⟩
        rcases he with he | hz
        · exact Or.inl he
        · exact Or.inr ⟨hz, hne⟩
theorem permFromNodupMem [DecidableEq α] (L R : List α)
    (hL : L.Nodup) (hR : R.Nodup) (hm : ∀ z, z ∈ L ↔ z ∈ R) : L.Perm R := by
  induction L generalizing R with
  | nil =>
    cases R with
    | nil => exact List.Perm.nil
    | cons b R =>
      have h : b ∈ ([] : List α) := (hm b).mpr (by simp)
      simp at h
  | cons a L ih =>
    rcases List.nodup_cons.mp hL with ⟨ha, hL'⟩
    have haR : a ∈ R := (hm a).mp (by simp)
    obtain ⟨R', hp, hn, hmem⟩ := pull a R hR haR
    have hm' : ∀ z, z ∈ L ↔ z ∈ R' := by
      intro z
      constructor
      · intro hz
        exact (hmem z).mpr ⟨(hm z).mp (List.mem_cons.mpr (Or.inr hz)), fun he => ha (he ▸ hz)⟩
      · intro hz
        obtain ⟨hzR, hza⟩ := (hmem z).mp hz
        exact (List.mem_cons.mp ((hm z).mpr hzR)).resolve_left hza
    exact (List.Perm.cons a (ih R' hL' hn hm')).trans hp.symm
theorem nodupMapOfInjOn (f : α → β) (L : List α) (hL : L.Nodup)
    (hf : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rcases List.nodup_cons.mp hL with ⟨ha, hL'⟩
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      have hab : a = b := hf a (by simp) b (List.mem_cons.mpr (Or.inr hb)) he.symm
      exact ha (hab.symm ▸ hb)
    · exact ih hL' (fun x hx y hy he => hf x (List.mem_cons.mpr (Or.inr hx)) y (List.mem_cons.mpr (Or.inr hy)) he)
theorem lengthOfBijection [DecidableEq β] (f : α → β) (L : List α) (R : List β)
    (hL : L.Nodup) (hR : R.Nodup)
    (hf : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (hr : ∀ y, y ∈ R ↔ ∃ x ∈ L, f x = y) : L.length = R.length := by
  have hp : (L.map f).Perm R := permFromNodupMem _ _ (nodupMapOfInjOn f L hL hf) hR (by
    intro y; constructor
    · intro h; exact (hr y).mpr (List.mem_map.mp h)
    · intro h; exact List.mem_map.mpr ((hr y).mp h))
  simpa using hp.length_eq
theorem filterNeAll [DecidableEq α] (a : α) (L : List α) (h : a ∉ L) :
    L.filter (fun x => decide (x ≠ a)) = L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have hb : b ≠ a := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    have hL : a ∉ L := fun ha => h (List.mem_cons.mpr (Or.inr ha))
    have hpd : decide (b ≠ a) = true := by simp [hb]
    rw [List.filter_cons]
    simp only [hpd, Bool.true_eq, if_true, ih hL]
theorem lengthFilterNe [DecidableEq α] (a : α) (L : List α) (hN : L.Nodup) (ha : a ∈ L) :
    (L.filter (fun x => decide (x ≠ a))).length + 1 = L.length := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.nodup_cons.mp hN with ⟨hb, hN'⟩
    by_cases he : b = a
    · subst b
      have hfilter := filterNeAll a L hb
      have hpd : decide (a ≠ a) = false := by simp
      rw [List.filter_cons]
      simp only [hpd, Bool.false_eq_true, if_false, hfilter, List.length_cons]
    · have haL : a ∈ L := by simpa [List.mem_cons, Ne.symm he] using ha
      have h := ih hN' haL
      have hpd : decide (b ≠ a) = true := by simp [he]
      rw [List.filter_cons]
      simp only [hpd, Bool.true_eq, if_true, List.length_cons]
      omega
theorem finRangeNonzeroLength (v : Nat) [NeZero v] :
    ((List.finRange v).filter (fun x : Fin v => decide (x ≠ 0))).length = v - 1 := by
  have hmem : (0 : Fin v) ∈ List.finRange v := by simp
  have hn : (List.finRange v).Nodup := List.nodup_finRange _
  have h := lengthFilterNe (0 : Fin v) (List.finRange v) hn hmem
  have hl : (List.finRange v).length = v := by simp
  rw [hl] at h
  omega
#print axioms pull
#print axioms permFromNodupMem
#print axioms nodupMapOfInjOn
#print axioms lengthOfBijection
#print axioms filterNeAll
#print axioms lengthFilterNe
#print axioms finRangeNonzeroLength
end HallCount

namespace HallFinite
open scoped Fin.NatCast
variable {α β K : Type}
theorem memProduct (a : α) (b : β) (as : List α) (bs : List β) :
    (a,b) ∈ HallFirstMoment.product as bs ↔ a ∈ as ∧ b ∈ bs := by
  induction as with
  | nil => simp [HallFirstMoment.product]
  | cons x as ih =>
    change (a,b) ∈ (bs.map (fun y => (x,y))) ++ HallFirstMoment.product as bs ↔ a ∈ x::as ∧ b ∈ bs
    simp only [List.mem_append, ih, List.mem_cons, List.mem_map]
    constructor
    · rintro (⟨y,hy,he⟩ | ⟨ha,hb⟩)
      · have hx : x=a := congrArg Prod.fst he
        have hy' : y=b := congrArg Prod.snd he
        exact ⟨Or.inl hx.symm,by simpa [hy'] using hy⟩
      · exact ⟨Or.inr ha,hb⟩
    · rintro ⟨ha | ha,hb⟩
      · subst x
        exact Or.inl ⟨b,hb,rfl⟩
      · exact Or.inr ⟨ha,hb⟩
theorem nodupProduct (as : List α) (bs : List β) (ha : as.Nodup) (hb : bs.Nodup) :
    (HallFirstMoment.product as bs).Nodup := by
  induction as with
  | nil => simp [HallFirstMoment.product]
  | cons a as ih =>
    have h := List.nodup_cons.mp ha
    change ((bs.map (fun b => (a,b))) ++ HallFirstMoment.product as bs).Nodup
    apply HallPairs.nodupJoin
    · exact HallPairs.nodupMap _ (fun x y hxy => congrArg Prod.snd hxy) bs hb
    · exact ih h.2
    · intro p hp hq
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hp
      exact h.1 ((memProduct a b as bs).mp hq).1
def sameKeyPairs [DecidableEq K] (f : α → K) (xs : List α) :=
  (HallPairs.orderedPairs xs).filter (fun p => decide (f p.1 = f p.2))
theorem sameKeyMem [DecidableEq K] (f : α → K) (xs : List α) (hn : xs.Nodup) (a b : α) :
    (a,b) ∈ sameKeyPairs f xs ↔ a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ f a = f b := by
  simp only [sameKeyPairs, List.mem_filter, decide_eq_true_eq, HallPairs.memOrderedPairs hn]
  constructor
  · rintro ⟨⟨ha,hb,hn⟩,hk⟩
    exact ⟨ha,hb,hn,hk⟩
  · rintro ⟨ha,hb,hn,hk⟩
    exact ⟨⟨ha,hb,hn⟩,hk⟩
theorem nodupSameKey [DecidableEq K] (f : α → K) (xs : List α) (hn : xs.Nodup) :
    (sameKeyPairs f xs).Nodup := by
  exact List.Pairwise.filter _ (HallPairs.nodupOrderedPairs xs hn)
theorem forwardCount [DecidableEq K] (f : α → K) (a : α) (xs : List α) :
    ((xs.map (fun y => (a,y))).filter (fun p => decide (f p.1 = f p.2))).length =
      HallMoment.freq (f a) (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f a = f x
    · simp [HallMoment.freq,h,ih]
    · simp [HallMoment.freq,h,ih]
theorem reverseCount [DecidableEq K] (f : α → K) (a : α) (xs : List α) :
    ((xs.map (fun y => (y,a))).filter (fun p => decide (f p.1 = f p.2))).length =
      HallMoment.freq (f a) (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f a = f x
    · simp [HallMoment.freq,h,ih]
    · have h' : f x ≠ f a := Ne.symm h
      simp [HallMoment.freq,h,h',ih]
theorem sameKeyLength [DecidableEq K] (f : α → K) (xs : List α) :
    (sameKeyPairs f xs).length = HallMoment.orderedCollisions (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sameKeyPairs, HallPairs.orderedPairs, List.filter_append, List.length_append, List.map_cons, HallMoment.orderedCollisions,
       forwardCount, reverseCount] at ih ⊢
    omega

def nonzeroList (v : Nat) [NeZero v] := (List.finRange v).filter (fun x : Fin v => decide (x ≠ 0))
theorem nonzeroNodup (v : Nat) [NeZero v] : (nonzeroList v).Nodup := by
  unfold nonzeroList
  have h : (List.finRange v).Nodup := List.nodup_finRange _
  exact List.Pairwise.filter _ h
theorem nonzeroMem (v : Nat) [NeZero v] (x : Fin v) : x ∈ nonzeroList v ↔ x ≠ 0 := by
  simp [nonzeroList]
theorem nonzeroLength (v : Nat) [NeZero v] : (nonzeroList v).length = v-1 :=
  HallCount.finRangeNonzeroLength v
theorem overlapFactorialCount (v : Nat) [NeZero v] (A D : List (Fin v))
    (hA : A.Nodup) (hD : D.Nodup)
    (uA : HallOverlap.DiffUnique (fun x => x ∈ A))
    (uD : HallOverlap.DiffUnique (fun x => x ∈ D))
    (cA : HallOverlap.DiffCover (fun x => x ∈ A))
    (cD : HallOverlap.DiffCover (fun x => x ∈ D)) :
    HallMoment.moment (List.finRange v)
      ((HallFirstMoment.product A D).map (fun x => x.1-x.2)) = v-1 := by
  let xs := HallFirstMoment.product A D
  let f : Fin v × Fin v → Fin v := fun p => p.1-p.2
  let L := sameKeyPairs f xs
  let g : (Fin v × Fin v) × (Fin v × Fin v) → Fin v := fun z => z.1.1-z.2.1
  have hx : xs.Nodup := nodupProduct A D hA hD
  have hL : L.Nodup := nodupSameKey f xs hx
  have hf : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x=y := by
    rintro ⟨⟨a,d⟩,⟨a',d'⟩⟩ h1 ⟨⟨b,e⟩,⟨b',e'⟩⟩ h2 hdiff
    obtain ⟨hpa,hpa',hn1,hk1⟩ := (sameKeyMem f xs hx (a,d) (a',d')).mp h1
    obtain ⟨hpb,hpb',hn2,hk2⟩ := (sameKeyMem f xs hx (b,e) (b',e')).mp h2
    obtain ⟨ha,hd⟩ := (memProduct a d A D).mp hpa
    obtain ⟨ha',hd'⟩ := (memProduct a' d' A D).mp hpa'
    obtain ⟨hb,he⟩ := (memProduct b e A D).mp hpb
    obtain ⟨hb',he'⟩ := (memProduct b' e' A D).mp hpb'
    obtain ⟨e1,e2,e3,e4⟩ := HallOverlap.overlapDifferenceInjective
      _ _ uA uD a a' d d' b b' e e' ha ha' hd hd' hb hb' he he' hk1 hk2 hn1 hn2 hdiff
    simp [e1,e2,e3,e4]
  have hc : ∀ y, y ∈ nonzeroList v ↔ ∃ x ∈ L, g x=y := by
    intro y
    rw [nonzeroMem]
    constructor
    · intro hn
      obtain ⟨a,a',d,d',ha,ha',hd,hd',hk,hnp,hh⟩ :=
        HallOverlap.overlapDifferenceSurjective _ _ cA cD y hn
      refine ⟨((a,d),(a',d')),?_,hh⟩
      exact (sameKeyMem f xs hx (a,d) (a',d')).mpr
        ⟨(memProduct a d A D).mpr ⟨ha,hd⟩,(memProduct a' d' A D).mpr ⟨ha',hd'⟩,hnp,hk⟩
    · rintro ⟨⟨⟨a,d⟩,⟨a',d'⟩⟩,hm,he⟩
      obtain ⟨_,_,hn,hk⟩ := (sameKeyMem f xs hx (a,d) (a',d')).mp hm
      have hh : a-a' ≠ 0 := HallOverlap.overlapDifferenceNonzero a a' d d' hk hn
      change a-a'=y at he
      exact he ▸ hh
  have hlen := HallCount.lengthOfBijection g L (nonzeroList v) hL (nonzeroNodup v) hf hc
  have hkeys : (List.finRange v).Nodup := List.nodup_finRange _
  have hcover : ∀ a, a ∈ xs.map f → a ∈ List.finRange v := by intro a _; simp
  change HallMoment.moment (List.finRange v) (xs.map f)=v-1
  rw [HallMoment.orderedSecondMoment _ _ hkeys hcover, ← sameKeyLength f xs]
  change L.length=v-1
  rw [hlen,nonzeroLength]
theorem overlapFirstConcrete (v : Nat) [NeZero v] (A D : List (Fin v)) :
    HallFirstMoment.keySum (fun x : Fin v × Fin v => x.1-x.2) (HallFirstMoment.product A D) (List.finRange v) =
      A.length*D.length := by
  apply HallFirstMoment.overlapFirstMoment
  · exact List.nodup_finRange _
  · intro _ _; simp
#print axioms memProduct
#print axioms nodupProduct
#print axioms sameKeyMem
#print axioms nodupSameKey
#print axioms forwardCount
#print axioms reverseCount
#print axioms sameKeyLength
#print axioms nonzeroNodup
#print axioms nonzeroMem
#print axioms nonzeroLength
#print axioms overlapFactorialCount
#print axioms overlapFirstConcrete
end HallFinite

namespace FourfoldHall
def total : List Nat → Nat
  | [] => 0
  | a :: l => a + total l

def sqTotal : List Nat → Nat
  | [] => 0
  | a :: l => a*a + sqTotal l

theorem totalZeroAll (l : List Nat) (h : total l = 0) : ∀ x ∈ l, x=0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change a + total l = 0 at h
    have ha : a=0 := by omega
    have ht : total l=0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with hxa | hxl
    · exact hxa.trans ha
    · exact ih ht x hxl

theorem totalSquareExpand (a b : Nat) :
    (a+b)*(a+b) = a*a + b*b + 2*(a*b) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
  omega

theorem sqTotalLe (l : List Nat) : sqTotal l ≤ total l*total l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    change a*a+sqTotal l ≤ (a+total l)*(a+total l)
    rw [totalSquareExpand]
    omega

theorem squareEqualityTail (a : Nat) (l : List Nat)
    (h : sqTotal (a::l)=total (a::l)*total (a::l)) :
    a*total l=0 ∧ sqTotal l=total l*total l := by
  change a*a+sqTotal l=(a+total l)*(a+total l) at h
  rw [totalSquareExpand] at h
  have hle := sqTotalLe l
  omega

theorem filterZeroOfTotalZero (l : List Nat) (h : total l=0) :
    l.filter (fun x => x != 0) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a+total l=0 at h
    have ha : a=0 := by omega
    have ht : total l=0 := by omega
    simp [ha, ih ht]

theorem filterNonzeroSingletonOfSquareEq (l : List Nat)
    (h : sqTotal l=total l*total l) (hp : total l>0) :
    l.filter (fun x => x != 0) = [total l] := by
  induction l with
  | nil => simp [total] at hp
  | cons a l ih =>
    have hs := squareEqualityTail a l h
    by_cases ha : a=0
    · subst a
      have hp' : total l>0 := by simpa [total] using hp
      simp [total, ih hs.2 hp']
    · have hl : total l=0 := (Nat.mul_eq_zero.mp hs.1).resolve_left ha
      have hf := filterZeroOfTotalZero l hl
      simp [ha, hf, total, hl]

theorem overlapConcentration (overlaps : List Nat) (k : Nat)
    (hpos : k>0)
    (hsum : total overlaps=k)
    (hsq : sqTotal overlaps=k*k) :
    overlaps.filter (fun x => x != 0) = [k] := by
  have heq : sqTotal overlaps=total overlaps*total overlaps := by rw [hsq,hsum]
  have hp : total overlaps>0 := by rwa [hsum]
  simpa [hsum] using filterNonzeroSingletonOfSquareEq overlaps heq hp

example : ([0,3,0,0]:List Nat).filter (fun x => x != 0) = [3] := by decide
example : sqTotal [1,2] ≠ total [1,2]*total [1,2] := by decide
#print axioms totalZeroAll
#print axioms totalSquareExpand
#print axioms sqTotalLe
#print axioms squareEqualityTail
#print axioms filterZeroOfTotalZero
#print axioms filterNonzeroSingletonOfSquareEq
#print axioms overlapConcentration
end FourfoldHall

namespace HallFull
open scoped Fin.NatCast
open FourfoldHall
theorem totalEqSum (xs : List Nat) : total xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]
theorem sumBMap [DecidableEq K] (f : α → K) (xs : List α) (keys : List K) :
    total (keys.map (fun t => HallFirstMoment.tallyKey f t xs)) = HallFirstMoment.keySum f xs keys := by
  induction keys with
  | nil => rfl
  | cons t keys ih => simp [total,HallFirstMoment.keySum,ih]
theorem factBMap [DecidableEq K] (f : α → K) (xs : List α) (keys : List K) :
    ((keys.map (fun t => HallFirstMoment.tallyKey f t xs)).map (fun b => b*(b-1))).sum =
       HallMoment.moment keys (xs.map f) := by
  induction keys with
  | nil => rfl
  | cons t keys ih => simp only [List.map_cons,List.sum_cons,HallMoment.moment,HallMoment.freqTally,ih]
theorem excessMoments (B : List Nat) (hp : ∀ b ∈ B, b>0) :
    total (B.map (fun b => b-1)) + B.length = total B ∧
    sqTotal (B.map (fun b => b-1)) + total (B.map (fun b => b-1)) =
      (B.map (fun b => b*(b-1))).sum := by
  induction B with
  | nil => decide
  | cons b bs ih =>
    have hb : b>0 := hp b (by simp)
    have ht := ih (fun x hx => hp x (by simp [hx]))
    have h1 : b-1+1=b := by omega
    have h2 : b*(b-1)=(b-1)*(b-1)+(b-1) := by
      calc
        b*(b-1) = ((b-1)+1)*(b-1) := by rw [h1]
        _ = (b-1)*(b-1)+(b-1) := by simp [Nat.add_mul]
    constructor
    · simp only [List.map_cons,total,List.length_cons]
      omega
    · simp only [List.map_cons,total,sqTotal,List.sum_cons]
      omega
theorem fullOverlapValue (k : Nat) (hk : k>0) (B : List Nat)
    (hv : B.length = k*k+k+1) (hp : ∀ b ∈ B, b>0)
    (hs : total B=(k+1)*(k+1))
    (hf : (B.map (fun b => b*(b-1))).sum = k*k+k) :
    ∃ b ∈ B, b=k+1 := by
  let H := B.map (fun b => b-1)
  have hm := excessMoments B hp
  have hsum : total H=k := by
    have h1 := hm.1
    change total H + B.length = total B at h1
    rw [hv,hs,Nat.add_mul,Nat.mul_add] at h1
    omega
  have hsq : sqTotal H=k*k := by
    have h2 := hm.2
    change sqTotal H + total H = (B.map (fun b => b*(b-1))).sum at h2
    omega
  have hfilter := overlapConcentration H k hk hsum hsq
  have hmem : k ∈ H.filter (fun x => x != 0) := by rw [hfilter]; simp
  have hmH := (List.mem_filter.mp hmem).1
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hmH
  exact ⟨b,hb,by omega⟩
theorem keyFilterLength [DecidableEq K] (f : α → K) (t : K) (xs : List α) :
    HallFirstMoment.tallyKey f t xs = (xs.filter (fun x => decide (f x=t))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : f a=t <;> simp [HallFirstMoment.tallyKey,h,ih,Nat.add_comm]
theorem subsetLength [DecidableEq α] (L R : List α) (hL : L.Nodup) (hR : R.Nodup)
    (sub : ∀ a∈L, a∈R) : L.length≤R.length := by
  induction L generalizing R with
  | nil => simp
  | cons a L ih =>
    obtain ⟨R',hp,hn,hm⟩ := HallCount.pull a R hR (sub a (by simp))
    have hl := List.nodup_cons.mp hL
    have hsub : ∀ b∈L, b∈R' := by
      intro b hb
      apply (hm b).mpr
      constructor
      · exact sub b (by simp [hb])
      · intro e; exact hl.1 (by simpa [e] using hb)
    have hi := ih R' hl.2 hn hsub
    have he := hp.length_eq
    simp only [List.length_cons] at he ⊢
    omega
theorem equalLengthCoverage [DecidableEq α] (L R : List α) (hL : L.Nodup) (hR : R.Nodup)
    (sub : ∀ a∈L, a∈R) (hl : L.length=R.length) : ∀ a∈R, a∈L := by
  intro a ha
  by_cases hn : a∈L
  · exact hn
  · have hnod : (a::L).Nodup := List.nodup_cons.mpr ⟨hn,hL⟩
    have hh : ∀ b∈a::L, b∈R := by
      intro b hb
      rcases List.mem_cons.mp hb with e|e
      · simpa [e] using ha
      · exact sub b e
    have he := subsetLength (a::L) R hnod hR hh
    simp only [List.length_cons] at he
    omega

theorem fullTallyTranslation (v : Nat) [NeZero v] (A D : List (Fin v))
    (ha : A.Nodup) (hd : D.Nodup) (hl : A.length=D.length) (t : Fin v)
    (hfull : HallFirstMoment.tallyKey (fun x : Fin v × Fin v => x.1-x.2) t
      (HallFirstMoment.product A D) = A.length) :
    ∀ a : Fin v, a∈A ↔ a-t∈D := by
  let f : Fin v × Fin v → Fin v := fun p => p.1-p.2
  let P := (HallFirstMoment.product A D).filter (fun p => decide (f p=t))
  have hp : P.Nodup := List.Pairwise.filter _ (HallFinite.nodupProduct A D ha hd)
  have plen : P.length=A.length := by
    change HallFirstMoment.tallyKey f t (HallFirstMoment.product A D)=A.length at hfull
    rw [keyFilterLength] at hfull
    exact hfull
  have pm : ∀ p∈P, p.1∈A ∧ p.2∈D ∧ f p=t := by
    rintro ⟨a,d⟩ h
    have hh := List.mem_filter.mp h
    have hmem := (HallFinite.memProduct a d A D).mp hh.1
    exact ⟨hmem.1,hmem.2,of_decide_eq_true hh.2⟩
  let PA := P.map Prod.fst
  let PD := P.map Prod.snd
  have hpa : PA.Nodup := HallCount.nodupMapOfInjOn Prod.fst P hp (by
    rintro ⟨a,d⟩ h1 ⟨b,e⟩ h2 h
    have h1' := (pm _ h1).2.2
    have h2' := (pm _ h2).2.2
    change a=b at h
    change a-d=t at h1'
    change b-e=t at h2'
    have eq : d=e := by grind only []
    simp [h,eq])
  have hpd : PD.Nodup := HallCount.nodupMapOfInjOn Prod.snd P hp (by
    rintro ⟨a,d⟩ h1 ⟨b,e⟩ h2 h
    have h1' := (pm _ h1).2.2
    have h2' := (pm _ h2).2.2
    change d=e at h
    change a-d=t at h1'
    change b-e=t at h2'
    have eq : a=b := by grind only []
    simp [h,eq])
  have hpaSub : ∀ a∈PA,a∈A := by
    intro a h
    obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    rw [←he]
    exact (pm p hp).1
  have hpdSub : ∀ d∈PD,d∈D := by
    intro d h
    obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    rw [←he]
    exact (pm p hp).2.1
  have hpaLen : PA.length=A.length := by simp [PA,plen]
  have hpdLen : PD.length=D.length := by simp [PD,plen,hl]
  have coverA := equalLengthCoverage PA A hpa ha hpaSub hpaLen
  have coverD := equalLengthCoverage PD D hpd hd hpdSub hpdLen
  intro a
  constructor
  · intro ha'
    obtain ⟨p,hp,he⟩ := List.mem_map.mp (coverA a ha')
    have h := pm p hp
    have hkey := h.2.2
    change p.1-p.2=t at hkey
    have eq : p.2=a-t := by grind only []
    rw [←eq]
    exact h.2.1
  · intro hd'
    obtain ⟨p,hp,he⟩ := List.mem_map.mp (coverD (a-t) hd')
    have h := pm p hp
    have hkey := h.2.2
    change p.1-p.2=t at hkey
    have eq : p.1=a := by grind only []
    rw [←eq]
    exact h.1
theorem multiplierFromPositive (k : Nat) [NeZero (k*k+k+1)] (hk : k>0)
    (A D : List (Fin (k*k+k+1))) (ha : A.Nodup) (hd : D.Nodup)
    (haLen : A.length=k+1) (hdLen : D.length=k+1)
    (uA : HallOverlap.DiffUnique (fun x=>x∈A)) (uD : HallOverlap.DiffUnique (fun x=>x∈D))
    (cA : HallOverlap.DiffCover (fun x=>x∈A)) (cD : HallOverlap.DiffCover (fun x=>x∈D))
    (hp : ∀ t : Fin (k*k+k+1), HallFirstMoment.tallyKey (fun x : Fin (k*k+k+1) × Fin (k*k+k+1) => x.1-x.2) t
        (HallFirstMoment.product A D)>0) :
    ∃ t : Fin (k*k+k+1), ∀ a, a∈A ↔ a-t∈D := by
  let v := k*k+k+1
  let xs := HallFirstMoment.product A D
  let f : Fin v × Fin v → Fin v := fun p => p.1-p.2
  let B := (List.finRange v).map (fun t => HallFirstMoment.tallyKey f t xs)
  have hlen : B.length=k*k+k+1 := by simp [B,v]
  have hBpos : ∀ b∈B,b>0 := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    exact hp t
  have hsum : total B=(k+1)*(k+1) := by
    rw [sumBMap]
    have hf := HallFinite.overlapFirstConcrete v A D
    change HallFirstMoment.keySum f xs (List.finRange v)=A.length*D.length at hf
    rw [hf,haLen,hdLen]
  have hfact : (B.map (fun b=>b*(b-1))).sum=k*k+k := by
    rw [factBMap]
    have hf := HallFinite.overlapFactorialCount v A D ha hd uA uD cA cD
    change HallMoment.moment (List.finRange v) (xs.map f)=v-1 at hf
    rw [hf]
    simp [v]
  obtain ⟨b,hb,hbval⟩ := fullOverlapValue k hk B hlen hBpos hsum hfact
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hb
  refine ⟨t,?_⟩
  apply fullTallyTranslation v A D ha hd (haLen.trans hdLen.symm) t
  rw [haLen,←hbval]
  exact he
theorem positiveOfMod (n ℓ : Nat) (h : n%ℓ=1) : n>0 := by
  by_cases h0 : n=0
  · simp [h0] at h
  · omega
#print axioms totalEqSum
#print axioms sumBMap
#print axioms factBMap
#print axioms excessMoments
#print axioms fullOverlapValue
#print axioms keyFilterLength
#print axioms subsetLength
#print axioms equalLengthCoverage
#print axioms fullTallyTranslation
#print axioms multiplierFromPositive
#print axioms positiveOfMod
end HallFull
namespace HallPeriod
variable {A : Type}
def iter (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => f (iter f n x)
theorem iterAdd (f : A → A) (m n : Nat) (x : A) :
    iter f (m+n) x = iter f n (iter f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.add_succ, iter, ih]
theorem iterMul (f : A → A) (p q : Nat) (x : A)
    (hp : iter f p x = x) : iter f (q*p) x = x := by
  induction q with
  | zero => simp [iter]
  | succ q ih => rw [Nat.succ_mul, iterAdd, ih, hp]
theorem boundedMin (P : Nat → Prop) (t : Nat)
    (h : ∃ r, 0 < r ∧ r ≤ t ∧ P r) :
    ∃ p, 0 < p ∧ p ≤ t ∧ P p ∧ ∀ r, 0 < r → r < p → ¬ P r := by
  classical
  induction t with
  | zero => obtain ⟨r, hr, hle, _⟩ := h; omega
  | succ t ih =>
    by_cases he : ∃ r, 0 < r ∧ r ≤ t ∧ P r
    · obtain ⟨p, hp, hle, hh, hm⟩ := ih he
      exact ⟨p,hp,by omega,hh,hm⟩
    · obtain ⟨r, hr, hle, hP⟩ := h
      have hrt : ¬ r ≤ t := fun hh => he ⟨r,hr,hh,hP⟩
      have eq : r=t+1 := by omega
      subst r
      exact ⟨t+1,by omega,by omega,hP,fun r hr hlt hPr => he ⟨r,hr,by omega,hPr⟩⟩
theorem periodDvd (f : A → A) (x : A) (p N : Nat) (hp : 0 < p)
    (hper : iter f p x = x) (hmin : ∀ r, 0 < r → r < p → iter f r x ≠ x)
    (hN : iter f N x = x) : p ∣ N := by
  have eq : N / p * p + N % p = N := by
    have h := Nat.mod_add_div N p
    simpa [Nat.mul_comm, Nat.add_comm] using h
  have hrs : iter f (N % p) x = x := by
    calc
      iter f (N % p) x = iter f (N / p * p + N % p) x := by rw [iterAdd, iterMul f p (N/p) x hper]
      _ = x := by rw [eq, hN]
  have hz : N%p=0 := by
    by_cases hn : N%p=0
    · exact hn
    · exact False.elim (hmin (N%p) (by omega) (Nat.mod_lt N hp) hrs)
  exact ⟨N/p, by rw [hz, Nat.add_zero, Nat.mul_comm] at eq; exact eq.symm⟩
theorem primeNoShort (f : A → A) (x : A) (N : Nat) (hN : 0<N)
    (hprime : ∀ d, d∣N → d=1 ∨ d=N) (hper : iter f N x=x) (hnf : f x ≠ x) :
    ∀ r, 0<r → r<N → iter f r x ≠ x := by
  obtain ⟨p,hp,hple,hpp,hmin⟩ := boundedMin (fun r => iter f r x=x) N ⟨N,hN,by omega,hper⟩
  rcases hprime p (periodDvd f x p N hp hpp hmin hper) with h1 | he
  · subst p; exact (hnf (by simpa [iter] using hpp)).elim
  · subst p; exact hmin
theorem orbitInjective (f : A → A) (x : A) (N : Nat) (hN : 0 < N)
    (hprime : ∀ d, d ∣ N → d=1 ∨ d=N) (hper : iter f N x=x) (hnf : f x ≠ x)
    (i j : Nat) (hi : i<N) (hj : j<N) (he : iter f i x=iter f j x) : i=j := by
  have noLt : ∀ a b : Nat, a < b → a < N → b < N → iter f a x = iter f b x → False := by
    intro a b hab ha hb hEq
    have hh := congrArg (iter f (N-a)) hEq
    rw [← iterAdd, ← iterAdd] at hh
    have e1 : a+(N-a)=N := by omega
    have e2 : b+(N-a)=N+(b-a) := by omega
    rw [e1,e2,iterAdd,hper] at hh
    exact primeNoShort f x N hN hprime hper hnf (b-a) (by omega) (by omega) hh.symm
  by_cases h : i=j
  · exact h
  · by_cases hlt : i<j
    · exact False.elim (noLt i j hlt hi hj he)
    · exact False.elim (noLt j i (by omega) hj hi he.symm)
#print axioms iterAdd
#print axioms iterMul
#print axioms boundedMin
#print axioms periodDvd
#print axioms primeNoShort
#print axioms orbitInjective
end HallPeriod
namespace HallPrefixes
universe u
def prefixes (D : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => D.flatMap (fun x => (prefixes D n).map (List.cons x))
theorem extendLength (D : List α) (P : List (List α)) :
    (D.flatMap (fun x => P.map (List.cons x))).length = D.length * P.length := by
  induction D with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega
theorem prefixesLength (D : List α) (n : Nat) :
    (prefixes D n).length=D.length^n := by
  induction n with
  | zero => simp [prefixes]
  | succ n ih =>
    rw [prefixes, extendLength, ih, Nat.pow_succ]
    exact Nat.mul_comm _ _
theorem appendNodup {α : Type u} (l r : List α)
    (hl:l.Nodup) (hr:r.Nodup) (hdis:∀ z, z∈l → z∉r) : (l++r).Nodup := by
  induction l with
  | nil => simpa using hr
  | cons x xs ih =>
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp hl).2 (fun z hz => hdis z (List.mem_cons_of_mem x hz))⟩
    intro h
    rcases List.mem_append.mp h with h | h
    · exact (List.nodup_cons.mp hl).1 h
    · exact hdis x (by simp) h
theorem consMapNodup (x : α) (P : List (List α)) (hn:P.Nodup) :
    (P.map (List.cons x)).Nodup := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp hn).2⟩
    intro hm
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    have e : q=p := (List.cons.inj he).2
    exact (List.nodup_cons.mp hn).1 (by simpa [e] using hq)
theorem extendNodup (D : List α) (P : List (List α))
    (hd:D.Nodup) (hp:P.Nodup) :
    (D.flatMap (fun x => P.map (List.cons x))).Nodup := by
  induction D with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    apply appendNodup _ _ (consMapNodup x P hp) (ih (List.nodup_cons.mp hd).2)
    intro z hz hz'
    obtain ⟨p,hp',e⟩ := List.mem_map.mp hz
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hz'
    obtain ⟨q,hq,e'⟩ := List.mem_map.mp h
    have eq : x=y := (List.cons.inj (e.trans e'.symm)).1
    exact (List.nodup_cons.mp hd).1 (by simpa [eq] using hy)
theorem prefixesNodup (D : List α) (hd:D.Nodup) (n:Nat) :
    (prefixes D n).Nodup := by
  induction n with
  | zero => simp [prefixes]
  | succ n ih =>
    rw [prefixes]
    exact extendNodup D _ hd ih
theorem memPrefixes (D : List α) (n : Nat) (p : List α) :
    p∈prefixes D n ↔ p.length=n ∧ ∀ x∈p,x∈D := by
  induction n generalizing p with
  | zero => cases p <;> simp [prefixes]
  | succ n ih =>
    cases p with
    | nil => simp [prefixes]
    | cons a as =>
      constructor
      · intro h
        change a::as ∈ D.flatMap (fun x => (prefixes D n).map (List.cons x)) at h
        obtain ⟨d,hd,hq⟩ := List.mem_flatMap.mp h
        obtain ⟨q,hq,he⟩ := List.mem_map.mp hq
        have ed : d=a := (List.cons.inj he).1
        have eq : q=as := (List.cons.inj he).2
        subst d; subst q
        obtain ⟨hl,hm⟩ := (ih as).mp hq
        refine ⟨by simp [hl], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e|e
        · simpa [e] using hd
        · exact hm x e
      · rintro ⟨hl,hm⟩
        have ha := hm a (by simp)
        have htail : as.length=n := by simp at hl; omega
        have htailmem : ∀ x∈as, x∈D := by intro x hx; exact hm x (by simp [hx])
        exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨as,(ih as).mpr ⟨htail,htailmem⟩,rfl⟩⟩
theorem mappedPrefixCountMod (D : List α) (k ℓ n : Nat)
    (hl : 1<ℓ) (hd : ℓ ∣ k) (hlen : D.length=k+1)
    (contrib : List α → Nat)
    (h : ∀ p ∈ prefixes D n, contrib p=1 ∨ contrib p=k+1) :
    HallArithmetic.sumN ((prefixes D n).map contrib)%ℓ=1 := by
  apply HallArithmetic.lastDifferencePowMod k ℓ n hl hd
  · intro a ha
    obtain ⟨p,hp,e⟩ := List.mem_map.mp ha
    rw [← e]
    exact h p hp
  · simp [prefixesLength,hlen]
theorem tallyKeyAppendAux {A K : Type} [DecidableEq K]
    (f : A → K) (k : K) (l r : List A) :
    HallFirstMoment.tallyKey f k (l++r) =
      HallFirstMoment.tallyKey f k l + HallFirstMoment.tallyKey f k r := by
  induction l with
  | nil => simp [HallFirstMoment.tallyKey]
  | cons a as ih =>
    by_cases e : f a=k <;>
      simp [HallFirstMoment.tallyKey,e,ih,Nat.add_assoc]
theorem tallyKeyFlatMap {A B K : Type} [DecidableEq K]
    (f : B → K) (k : K) (g : A → List B) (l : List A) :
    HallFirstMoment.tallyKey f k (l.flatMap g) =
      HallArithmetic.sumN (l.map (fun a => HallFirstMoment.tallyKey f k (g a))) := by
  induction l with
  | nil => simp [HallFirstMoment.tallyKey,HallArithmetic.sumN]
  | cons a as ih =>
    simp only [List.flatMap_cons,tallyKeyAppendAux,ih,List.map_cons,HallArithmetic.sumN]
theorem lastPrefixTallyMod {R A K : Type} [DecidableEq K]
    (D : List R) (k ℓ n : Nat) (hl:1<ℓ) (hd:ℓ ∣ k) (hlen:D.length=k+1)
    (g : List R → List A) (f : A → K) (target : K)
    (h : ∀ p ∈ prefixes D n,
      HallFirstMoment.tallyKey f target (g p)=1 ∨ HallFirstMoment.tallyKey f target (g p)=k+1) :
    HallFirstMoment.tallyKey f target ((prefixes D n).flatMap g)%ℓ=1 := by
  rw [tallyKeyFlatMap]
  exact mappedPrefixCountMod D k ℓ n hl hd hlen _ h
#print axioms extendLength
#print axioms prefixesLength
#print axioms appendNodup
#print axioms consMapNodup
#print axioms extendNodup
#print axioms prefixesNodup
#print axioms memPrefixes
#print axioms mappedPrefixCountMod
#print axioms tallyKeyAppendAux
#print axioms tallyKeyFlatMap
#print axioms lastPrefixTallyMod
end HallPrefixes

namespace HallOrbitCount
open HallPeriod
variable {α : Type}
def orbitList (f : α → α) (N : Nat) (x : α) :=
  (List.range N).map (fun j => iter f j x)
theorem iterClosed (f : α → α) (L : List α) (hc : ∀ x∈L, f x∈L)
    (x : α) (hx : x∈L) (j : Nat) : iter f j x∈L := by
  induction j with
  | zero => exact hx
  | succ j ih => exact hc _ ih
theorem orbitMem (f : α → α) (N : Nat) (x y : α) :
    y∈orbitList f N x ↔ ∃ j, j<N ∧ iter f j x=y := by
  simp only [orbitList,List.mem_map,List.mem_range]
theorem orbitLength (f : α → α) (N : Nat) (x : α) :
    (orbitList f N x).length=N := by simp [orbitList]
theorem orbitNodup (f : α → α) (N : Nat) (x : α)
    (hN : 0<N) (hprime : ∀ d, d∣N → d=1∨d=N)
    (hper : iter f N x=x) (hnf : f x≠x) : (orbitList f N x).Nodup := by
  unfold orbitList
  apply HallCount.nodupMapOfInjOn
  · exact List.nodup_range
  · intro i hi j hj he
    exact orbitInjective f x N hN hprime hper hnf i j (List.mem_range.mp hi) (List.mem_range.mp hj) he
theorem orbitPredecessor (f : α → α) (N : Nat) (x y : α) (hN : 0<N)
    (hx : iter f N x=x) (hy : iter f N y=y)
    (h : f y ∈ orbitList f N x) : y∈orbitList f N x := by
  obtain ⟨i,hi,he⟩ := (orbitMem f N x (f y)).mp h
  have h1 : iter f 1 y=f y := rfl
  have ee := congrArg (iter f (N-1)) he
  rw [← iterAdd,←h1,← iterAdd] at ee
  have hN1 : 1+(N-1)=N := by omega
  rw [hN1,hy] at ee
  by_cases h0 : i=0
  · subst i
    simp at ee
    exact (orbitMem f N x y).mpr ⟨N-1,by omega,ee⟩
  · have hsplit : i+(N-1)=N+(i-1) := by omega
    rw [hsplit,iterAdd,hx] at ee
    exact (orbitMem f N x y).mpr ⟨i-1,by omega,ee⟩
theorem nonfixedCountDvd [DecidableEq α] (f : α → α) (N : Nat)
    (hN : 0<N) (hprime : ∀ d, d∣N → d=1∨d=N)
    (bound : Nat) (L : List α) (hbound : L.length≤bound) (hn : L.Nodup)
    (hc : ∀ x∈L,f x∈L) (hp : ∀x∈L,iter f N x=x) (nf : ∀x∈L,f x≠x) :
    N∣L.length := by
  induction bound generalizing L with
  | zero =>
    have hz : L.length=0 := by omega
    rw [hz]
    exact ⟨0,by simp⟩
  | succ n ih =>
    by_cases h0 : L=[]
    · simp [h0]
    · cases L with
      | nil => contradiction
      | cons x xs =>
        let O := orbitList f N x
        let R := (x::xs).filter (fun z => decide (z∉O))
        have hx : x∈x::xs := by simp
        have hO : O.Nodup := orbitNodup f N x hN hprime (hp x hx) (nf x hx)
        have hR : R.Nodup := List.Pairwise.filter _ hn
        have hOsub : ∀ z∈O,z∈x::xs := by
          intro z hz
          obtain ⟨i,hi,rfl⟩ := (orbitMem f N x z).mp hz
          exact iterClosed f (x::xs) hc x hx i
        have hRm : ∀ z, z∈R ↔ z∈x::xs ∧ z∉O := by
          intro z; simp [R]
        have hdis : ∀ z∈O,z∈R→False := fun z ho hr => ((hRm z).mp hr).2 ho
        have hm : ∀ z, z∈O++R ↔ z∈x::xs := by
          intro z; rw [List.mem_append]
          constructor
          · rintro (ho|hr)
            · exact hOsub z ho
            · exact ((hRm z).mp hr).1
          · intro hz
            by_cases ho : z∈O
            · exact Or.inl ho
            · exact Or.inr ((hRm z).mpr ⟨hz,ho⟩)
        have hperm := HallCount.permFromNodupMem (O++R) (x::xs) (HallPairs.nodupJoin O R hO hR hdis) hn hm
        have hlen := hperm.length_eq
        have hOlen : O.length=N := orbitLength f N x
        rw [List.length_append,hOlen] at hlen
        have hRbound : R.length≤n := by omega
        have hRc : ∀ y∈R,f y∈R := by
          intro y hy
          obtain ⟨hyL,hyO⟩ := (hRm y).mp hy
          refine (hRm (f y)).mpr ⟨hc y hyL,?_⟩
          intro hfy
          exact hyO (orbitPredecessor f N x y hN (hp x hx) (hp y hyL) hfy)
        have hRp : ∀ y∈R,iter f N y=y := fun y hy => hp y ((hRm y).mp hy).1
        have hRnf : ∀ y∈R,f y≠y := fun y hy => nf y ((hRm y).mp hy).1
        obtain ⟨m,he⟩ := ih R hRbound hR hRc hRp hRnf
        exact ⟨m+1,by rw [←hlen,he,Nat.mul_add,Nat.mul_one]; omega⟩
#print axioms iterClosed
#print axioms orbitMem
#print axioms orbitLength
#print axioms orbitNodup
#print axioms orbitPredecessor
#print axioms nonfixedCountDvd
end HallOrbitCount
namespace HallRotation
open HallPeriod
def rotate : List α → List α
  | [] => []
  | a::as => as++[a]
theorem rotateAppend (a b : List α) :
    iter rotate a.length (a++b)=b++a := by
  induction a generalizing b with
  | nil => simp [iter]
  | cons x xs ih =>
    have hlen : (x::xs).length=1+xs.length := by simp [Nat.add_comm]
    rw [hlen,iterAdd]
    change iter rotate xs.length ((xs++b)++[x])=b++x::xs
    rw [List.append_assoc,ih]
    simp [List.append_assoc]
theorem rotatePeriod (l : List α) : iter rotate l.length l=l := by
  simpa using rotateAppend l []
theorem rotateLength (l : List α) : (rotate l).length=l.length := by
  cases l <;> simp [rotate,Nat.add_comm]
theorem rotateMem (l : List α) (x : α) : x∈rotate l ↔ x∈l := by
  cases l <;> simp [rotate,or_comm]
theorem commutesWithHead (a : α) (xs : List α) (h : xs++[a]=a::xs) :
    xs=List.replicate xs.length a := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b=a := (List.cons.inj h).1
    subst b
    have hh : bs++[a]=a::bs := (List.cons.inj h).2
    change a::bs=a::List.replicate bs.length a
    exact congrArg (List.cons a) (ih hh)
theorem fixedRotateConstant (a : α) (xs : List α) (h : rotate (a::xs)=a::xs) :
    a::xs=List.replicate (a::xs).length a := by
  have hh : xs++[a]=a::xs := h
  have hx := commutesWithHead a xs hh
  simp [List.replicate,←hx]
theorem rotateConstant (a : α) (n : Nat) :
    rotate (List.replicate n a)=List.replicate n a := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [List.replicate_succ,rotate]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
#print axioms rotateAppend
#print axioms rotatePeriod
#print axioms rotateLength
#print axioms rotateMem
#print axioms commutesWithHead
#print axioms fixedRotateConstant
#print axioms rotateConstant
end HallRotation

namespace HallTuple
open HallFirstMoment HallFull HallCount HallPrefixes HallOrbitCount HallRotation HallPeriod HallOverlap
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
def sumR : List R → R
  | [] => 0
  | a::as => a+sumR as
theorem sumAppend (l r : List R) : sumR (l++r)=sumR l+sumR r := by
  induction l with
  | nil => change sumR r=0+sumR r; grind only []
  | cons a l ih => simp only [List.cons_append,sumR,ih]; grind only []
theorem sumRotate (l : List R) : sumR (rotate l)=sumR l := by
  cases l with
  | nil => rfl
  | cons a as =>
    change sumR (as++[a])=a+sumR as
    rw [sumAppend]
    simp only [sumR]
    grind only []
def repeatSum (a : R) (n : Nat) := sumR (List.replicate n a)
def pairKey (l : List R × R) := sumR l.1-l.2
def rotPair (p : List R × R) := (rotate p.1,p.2)
theorem iterRotPair (n : Nat) (p : List R × R) :
    iter rotPair n p=(iter rotate n p.1,p.2) := by
  induction n with
  | zero => cases p; rfl
  | succ n ih => simp [iter,ih,rotPair]
theorem keyRotate (p : List R × R) : pairKey (rotPair p)=pairKey p := by
  simp [pairKey,rotPair,sumRotate]
def diffKey (p : R × R) := p.1-p.2
def diffFiber (D : List R) (h : R) := (product D D).filter (fun p => decide (diffKey p=h))
theorem diffFiberMem (D : List R) (h : R) (a b : R) :
    (a,b)∈diffFiber D h ↔ a∈D ∧ b∈D ∧ a-b=h := by
  simp only [diffFiber,List.mem_filter,decide_eq_true_eq,HallFinite.memProduct,diffKey]
  constructor
  · rintro ⟨⟨ha,hb⟩,he⟩; exact ⟨ha,hb,of_decide_eq_true he⟩
  · rintro ⟨ha,hb,he⟩; exact ⟨⟨ha,hb⟩,by simp [he]⟩
theorem zeroDiffCount (D : List R) (hn : D.Nodup) :
    tallyKey diffKey 0 (product D D)=D.length := by
  rw [keyFilterLength]
  change (diffFiber D 0).length=D.length
  have hL : (diffFiber D 0).Nodup := List.Pairwise.filter _ (HallFinite.nodupProduct D D hn hn)
  apply lengthOfBijection Prod.fst (diffFiber D 0) D hL hn
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    have h1 := ((diffFiberMem D 0 a b).mp hp).2.2
    have h2 := ((diffFiberMem D 0 c d).mp hq).2.2
    change a=c at he
    have he' : b=d := by grind only []
    simp [he,he']
  · intro a
    constructor
    · intro ha; exact ⟨(a,a),(diffFiberMem D 0 a a).mpr ⟨ha,ha,by grind only []⟩,rfl⟩
    · rintro ⟨⟨b,c⟩,hm,he⟩
      have hb := ((diffFiberMem D 0 b c).mp hm).1
      change b=a at he
      rwa [he] at hb
theorem nonzeroDiffCount (D : List R) (hn : D.Nodup)
    (hu : DiffUnique (fun x=>x∈D)) (hc : DiffCover (fun x=>x∈D))
    (h : R) (hz : h≠0) : tallyKey diffKey h (product D D)=1 := by
  rw [keyFilterLength]
  change (diffFiber D h).length=1
  obtain ⟨a,b,ha,hb,hab⟩ := hc h hz
  have hL : (diffFiber D h).Nodup := List.Pairwise.filter _ (HallFinite.nodupProduct D D hn hn)
  have he : ∀ p, p∈diffFiber D h ↔ p∈[(a,b)] := by
    rintro ⟨c,d⟩
    constructor
    · intro hp
      obtain ⟨hc,hd,hcd⟩ := (diffFiberMem D h c d).mp hp
      have hne1 : c≠d := by intro e; exact hz (by grind only [])
      have hne2 : a≠b := by intro e; exact hz (by grind only [])
      obtain ⟨e1,e2⟩ := hu c d a b hc hd ha hb hne1 hne2 (hcd.trans hab.symm)
      simp [e1,e2]
    · intro hp
      have hp' : (c,d)=(a,b) := by simpa using hp
      rw [hp']
      exact (diffFiberMem D h a b).mpr ⟨ha,hb,hab⟩
  exact (permFromNodupMem _ _ hL (by simp) he).length_eq
def tupleList (D : List R) (n : Nat) := product (prefixes D n) D
def tupleFiber (D : List R) (n : Nat) (t : R) := (tupleList D n).filter (fun p=>decide (pairKey p=t))
theorem tupleMem (D : List R) (n : Nat) (p : List R × R) :
    p∈tupleList D n ↔ (p.1.length=n ∧ ∀x∈p.1,x∈D) ∧ p.2∈D := by
  rcases p with ⟨l,e⟩
  simp only [tupleList, HallFinite.memProduct,memPrefixes]
theorem tupleFiberMem (D : List R) (n : Nat) (t : R) (p : List R × R) :
    p∈tupleFiber D n t ↔ p∈tupleList D n ∧ pairKey p=t := by
  simp [tupleFiber]
theorem tupleListNodup (D : List R) (n : Nat) (hn : D.Nodup) :
    (tupleList D n).Nodup := HallFinite.nodupProduct _ _ (prefixesNodup D hn n) hn
theorem tupleFiberNodup (D : List R) (n : Nat) (t : R) (hn : D.Nodup) :
    (tupleFiber D n t).Nodup := List.Pairwise.filter _ (tupleListNodup D n hn)
theorem tupleRotateClosed (D : List R) (n : Nat) (t : R) (p : List R × R)
    (hp : p∈tupleFiber D n t) : rotPair p∈tupleFiber D n t := by
  obtain ⟨hL,hk⟩ := (tupleFiberMem D n t p).mp hp
  obtain ⟨⟨hlen,hm⟩,he⟩ := (tupleMem D n p).mp hL
  apply (tupleFiberMem D n t _).mpr
  constructor
  · apply (tupleMem D n _).mpr
    exact ⟨⟨by simp [rotPair,rotateLength,hlen],fun x hx => hm x ((rotateMem p.1 x).mp hx)⟩,he⟩
  · exact (keyRotate p).trans hk
theorem tuplePeriod (D : List R) (n : Nat) (t : R) (p : List R × R)
    (hp : p∈tupleFiber D n t) : iter rotPair n p=p := by
  have hlen := ((tupleMem D n p).mp ((tupleFiberMem D n t p).mp hp).1).1.1
  rw [iterRotPair,←hlen,rotatePeriod]
def fixedFiber (D : List R) (n : Nat) (t : R) :=
  (tupleFiber D n t).filter (fun p=>decide (rotPair p=p))
def movedFiber (D : List R) (n : Nat) (t : R) :=
  (tupleFiber D n t).filter (fun p=>decide (rotPair p≠p))
theorem filterSplit (f : α → Bool) (L : List α) :
    L.length=(L.filter f).length+(L.filter (fun x=>!f x)).length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases h : f a <;> simp [List.filter,h] <;> omega
theorem lenFiberSplit (D : List R) (n : Nat) (t : R) :
    (tupleFiber D n t).length=(fixedFiber D n t).length+(movedFiber D n t).length := by
  change _ = ((tupleFiber D n t).filter (fun p=>decide (rotPair p=p))).length+
    ((tupleFiber D n t).filter (fun p=>decide (rotPair p≠p))).length
  have h := filterSplit (fun p : List R × R=>decide (rotPair p=p)) (tupleFiber D n t)
  simpa only [decide_not] using h
theorem fixedDoesNotFollowMoved (f : α → α) (n : Nat) (x : α) (hn : n>0)
    (hp : iter f n x=x) (hfx : iter f n (f x)=f x) (hm : f x≠x) :
    f (f x)≠f x := by
  intro he
  have eq := congrArg (iter f (n-1)) he
  have hh : 1+(n-1)=n := by omega
  have e1 := iterAdd f 1 (n-1) (f x)
  have e2 := iterAdd f 1 (n-1) x
  rw [hh] at e1 e2
  change iter f n (f x)=iter f (n-1) (f (f x)) at e1
  change iter f n x=iter f (n-1) (f x) at e2
  exact hm (hfx.symm.trans (e1.trans (eq.trans (e2.symm.trans hp))))
theorem movedCountDvd (D : List R) (n : Nat) (t : R) (hn : D.Nodup)
    (hp : n>0) (hprime : ∀ d, d∣n→d=1∨d=n) : n∣(movedFiber D n t).length := by
  let L := movedFiber D n t
  have hL : L.Nodup := List.Pairwise.filter _ (tupleFiberNodup D n t hn)
  have hm : ∀ p, p∈L ↔ p∈tupleFiber D n t ∧ rotPair p≠p := by intro p; simp [L,movedFiber]
  have hc : ∀p∈L,rotPair p∈L := by
    intro p h
    obtain ⟨ht,hne⟩ := (hm p).mp h
    have ht' := tupleRotateClosed D n t p ht
    exact (hm (rotPair p)).mpr ⟨ht',fixedDoesNotFollowMoved rotPair n p hp
      (tuplePeriod D n t p ht) (tuplePeriod D n t (rotPair p) ht') hne⟩
  exact nonfixedCountDvd rotPair n hp hprime L.length L (by omega) hL hc
    (fun p h=>tuplePeriod D n t p ((hm p).mp h).1) (fun p h=>((hm p).mp h).2)
def constantKey (n : Nat) (p : R × R) := repeatSum p.1 n-p.2
def constantFiber (D : List R) (n : Nat) (t : R) :=
  (product D D).filter (fun p=>decide (constantKey n p=t))
def constMap (n : Nat) (p : R × R) := (List.replicate n p.1,p.2)
theorem constMapInj (n : Nat) (hn : n>0) (p q : R × R)
    (h : constMap n p=constMap n q) : p=q := by
  rcases p with ⟨a,e⟩
  rcases q with ⟨b,d⟩
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change e=d at hs
  change List.replicate n a=List.replicate n b at hf
  cases n with
  | zero => omega
  | succ n =>
    simp only [List.replicate_succ] at hf
    have he := (List.cons.inj hf).1
    simp [he,hs]
theorem constImage (D : List R) (n : Nat) (t : R) (hn : n>0) (p : List R × R) :
    p∈fixedFiber D n t ↔ ∃ z∈constantFiber D n t, constMap n z=p := by
  constructor
  · intro hp
    obtain ⟨ht,hf⟩ := List.mem_filter.mp hp
    have hfx : rotPair p=p := of_decide_eq_true hf
    obtain ⟨hlist,hkey⟩ := (tupleFiberMem D n t p).mp ht
    obtain ⟨⟨hlen,hm⟩,he⟩ := (tupleMem D n p).mp hlist
    rcases p with ⟨l,e⟩
    cases l with
    | nil => simp at hlen; omega
    | cons a as =>
      have hrot : rotate (a::as)=a::as := congrArg Prod.fst hfx
      have hconst : a::as=List.replicate n a := by
        rw [←hlen]
        exact fixedRotateConstant a as hrot
      have ha := hm a (by simp)
      have hkey' : constantKey n (a,e)=t := by
        change sumR (a::as)-e=t at hkey
        rw [hconst] at hkey
        exact hkey
      refine ⟨(a,e),?_,?_⟩
      · exact List.mem_filter.mpr ⟨(HallFinite.memProduct a e D D).mpr ⟨ha,he⟩,by simp [hkey']⟩
      · change (List.replicate n a,e)=(a::as,e)
        rw [←hconst]
  · rintro ⟨⟨a,e⟩,hz,rfl⟩
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hz
    obtain ⟨ha,he⟩ := (HallFinite.memProduct a e D D).mp hm
    have hkey := of_decide_eq_true hk
    apply List.mem_filter.mpr
    constructor
    · apply (tupleFiberMem D n t _).mpr
      constructor
      · apply (tupleMem D n _).mpr
        refine ⟨⟨by simp [constMap],?_⟩,he⟩
        intro x hx
        have eq : x=a := by
          change x∈List.replicate n a at hx
          simpa using (List.mem_replicate.mp hx).2
        simpa [eq] using ha
      · exact hkey
    · apply decide_eq_true
      change (rotate (List.replicate n a),e)=(List.replicate n a,e)
      rw [rotateConstant]
theorem constantFiberLength (D : List R) (n : Nat) (t : R) (hn : D.Nodup) (hp : n>0) :
    (fixedFiber D n t).length = tallyKey (constantKey n) t (product D D) := by
  rw [keyFilterLength]
  change (fixedFiber D n t).length=(constantFiber D n t).length
  have hC : (constantFiber D n t).Nodup := List.Pairwise.filter _ (HallFinite.nodupProduct D D hn hn)
  have hF : (fixedFiber D n t).Nodup := List.Pairwise.filter _ (tupleFiberNodup D n t hn)
  exact (lengthOfBijection (constMap n) (constantFiber D n t) (fixedFiber D n t) hC hF
    (fun x _ y _ h=>constMapInj n hp x y h) (constImage D n t hp)).symm

def preTupleMap (z : List R × (R×R)) : List R × R := (z.2.1::z.1,z.2.2)
theorem preTupleInj (x y : List R × (R×R)) (h : preTupleMap x=preTupleMap y) : x=y := by
  rcases x with ⟨l,a,e⟩
  rcases y with ⟨m,b,d⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change a::l=b::m at h1
  change e=d at h2
  obtain ⟨he,hl⟩ := List.cons.inj h1
  simp [he,hl,h2]
theorem mappedProduct (P : List α) (D : List β) (f : α×β→γ) :
    ((product P D).map f)=P.flatMap (fun p=>D.map (fun q=>f (p,q))) := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    change ((D.map (fun q => (a,q)) ++ product as D).map f)=_
    rw [List.map_append,List.map_map,ih]
    rfl
theorem preTupleImage (D : List R) (n : Nat) (p : List R × R) :
    p∈tupleList D (n+1) ↔ ∃ z∈product (prefixes D n) (product D D),preTupleMap z=p := by
  rcases p with ⟨l,e⟩
  constructor
  · intro hp
    obtain ⟨⟨hl,hm⟩,he⟩ := (tupleMem D (n+1) (l,e)).mp hp
    cases l with
    | nil => simp at hl
    | cons a as =>
      have ha := hm a (by simp)
      have hlen : as.length=n := by simp at hl; omega
      have hmem : ∀x∈as,x∈D := fun x hx=>hm x (by simp [hx])
      exact ⟨(as,a,e),(HallFinite.memProduct _ _ _ _).mpr ⟨(memPrefixes D n as).mpr ⟨hlen,hmem⟩,
         (HallFinite.memProduct a e D D).mpr ⟨ha,he⟩⟩,rfl⟩
  · rintro ⟨⟨as,a,d⟩,hz,he⟩
    obtain ⟨hp,hq⟩ := (HallFinite.memProduct as (a,d) _ _).mp hz
    obtain ⟨hl,hm⟩ := (memPrefixes D n as).mp hp
    obtain ⟨ha,hd⟩ := (HallFinite.memProduct a d D D).mp hq
    have ht : (a::as,d)∈tupleList D (n+1) := (tupleMem D (n+1) _).mpr
      ⟨⟨by simp [hl],by
        intro x hx
        rcases List.mem_cons.mp hx with h|h
        · simpa [h] using ha
        · exact hm x h⟩,hd⟩
    change (a::as,d)=(l,e) at he
    exact he ▸ ht
theorem prefixFiberEquiv (D : List R) (n : Nat) (hn : D.Nodup) (t : R) :
    tallyKey pairKey t (tupleList D (n+1)) =
      tallyKey pairKey t ((prefixes D n).flatMap (fun p=>(product D D).map (fun z=>(z.1::p,z.2)))) := by
  let L := tupleList D (n+1)
  let Q := (product (prefixes D n) (product D D)).map preTupleMap
  have hQ : Q.Nodup := HallCount.nodupMapOfInjOn _ _ (HallFinite.nodupProduct _ _ (prefixesNodup D hn n)
    (HallFinite.nodupProduct D D hn hn)) (fun x _ y _ h=>preTupleInj x y h)
  have hmem : ∀p,p∈L↔p∈Q := by intro p; exact (preTupleImage D n p).trans List.mem_map.symm
  have hperm := permFromNodupMem L Q (tupleListNodup D (n+1) hn) hQ hmem
  have hQeq : Q=(prefixes D n).flatMap (fun p=>(product D D).map (fun z=>(z.1::p,z.2))) := mappedProduct _ _ _
  rw [←hQeq,keyFilterLength,keyFilterLength]
  exact (hperm.filter _).length_eq
theorem prefixContribution (D : List R) (hn : D.Nodup) (uD : DiffUnique (fun x=>x∈D))
    (cD : DiffCover (fun x=>x∈D)) (p : List R) (t : R) :
    tallyKey pairKey t ((product D D).map (fun z=>(z.1::p,z.2))) = 1 ∨
    tallyKey pairKey t ((product D D).map (fun z=>(z.1::p,z.2))) = D.length := by
  have eq : ∀ L : List (R×R), tallyKey pairKey t (L.map (fun z=>(z.1::p,z.2))) =
      tallyKey diffKey (t-sumR p) L := by
    intro L; induction L with
    | nil => rfl
    | cons z zs ih =>
      have he : pairKey (z.1::p,z.2)=t ↔ diffKey z=t-sumR p := by
        simp only [pairKey,sumR,diffKey]
        constructor <;> intro h <;> grind only []
      by_cases h : diffKey z=t-sumR p
      · simp [tallyKey,h,he.mpr h,ih]
      · have h' : pairKey (z.1::p,z.2)≠t := fun hh=>h (he.mp hh)
        simp [tallyKey,h,h',ih]
  rw [eq]
  by_cases h : t-sumR p=0
  · exact Or.inr (by rw [h,zeroDiffCount D hn])
  · exact Or.inl (nonzeroDiffCount D hn uD cD _ h)
theorem tupleCountCongruence (D : List R) (k ℓ : Nat) (hn : D.Nodup) (hlen : D.length=k+1)
    (hl : ℓ>1) (hd : ℓ∣k) (uD : DiffUnique (fun x=>x∈D)) (cD : DiffCover (fun x=>x∈D))
    (t : R) : tallyKey pairKey t (tupleList D ℓ)%ℓ=1 := by
  have eq : ℓ=(ℓ-1)+1 := by omega
  have hEq : tupleList D ℓ=tupleList D ((ℓ-1)+1) := congrArg (tupleList D) eq
  rw [hEq,prefixFiberEquiv D (ℓ-1) hn t]
  exact lastPrefixTallyMod D k ℓ (ℓ-1) hl hd hlen _ pairKey t (fun p _=>by
    have h := prefixContribution D hn uD cD p t
    simpa [hlen] using h)
theorem scaledOverlapCongruence (D : List R) (k ℓ : Nat) (hn : D.Nodup) (hlen : D.length=k+1)
    (hl : ℓ>1) (hd : ℓ∣k) (hprime : ∀ d, d∣ℓ→d=1∨d=ℓ)
    (uD : DiffUnique (fun x=>x∈D)) (cD : DiffCover (fun x=>x∈D))
    (t : R) : tallyKey (constantKey ℓ) t (product D D)%ℓ=1 := by
  have hT := tupleCountCongruence D k ℓ hn hlen hl hd uD cD t
  rw [keyFilterLength] at hT
  change (tupleFiber D ℓ t).length%ℓ=1 at hT
  rw [lenFiberSplit,constantFiberLength D ℓ t hn (by omega),Nat.add_mod] at hT
  have hz : (movedFiber D ℓ t).length%ℓ=0 := Nat.mod_eq_zero_of_dvd (movedCountDvd D ℓ t hn (by omega) hprime)
  simpa [hz] using hT
#print axioms sumAppend
#print axioms sumRotate
#print axioms iterRotPair
#print axioms keyRotate
#print axioms diffFiberMem
#print axioms zeroDiffCount
#print axioms nonzeroDiffCount
#print axioms tupleMem
#print axioms tupleFiberMem
#print axioms tupleListNodup
#print axioms tupleFiberNodup
#print axioms tupleRotateClosed
#print axioms tuplePeriod
#print axioms filterSplit
#print axioms lenFiberSplit
#print axioms fixedDoesNotFollowMoved
#print axioms movedCountDvd
#print axioms constMapInj
#print axioms constImage
#print axioms constantFiberLength
#print axioms preTupleInj
#print axioms mappedProduct
#print axioms preTupleImage
#print axioms prefixFiberEquiv
#print axioms prefixContribution
#print axioms tupleCountCongruence
#print axioms scaledOverlapCongruence
end HallTuple

namespace HallScale
open HallFirstMoment HallFinite HallTuple HallFull HallOverlap
open scoped Fin.NatCast
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
def scaled (a : R) (D : List R) := D.map (fun x=>a*x)
theorem mulInjective (a b x y : R) (hu : a*b=1) (h : a*x=a*y) : x=y := by
  have he := congrArg (fun t : R => b*t) h
  grind only []
theorem scaledNodup (a b : R) (D : List R) (hu : a*b=1) (hn : D.Nodup) :
    (scaled a D).Nodup :=
  HallCount.nodupMapOfInjOn _ D hn (fun x _ y _ h=>mulInjective a b x y hu h)
theorem scaleDiffUnique (a b : R) (D : List R) (hu : a*b=1)
    (hD : DiffUnique (fun x=>x∈D)) : DiffUnique (fun x=>x∈scaled a D) := by
  intro x y z w hx hy hz hw hxy hzw heq
  obtain ⟨x0,hx0,hx1⟩ := List.mem_map.mp hx
  obtain ⟨y0,hy0,hy1⟩ := List.mem_map.mp hy
  obtain ⟨z0,hz0,hz1⟩ := List.mem_map.mp hz
  obtain ⟨w0,hw0,hw1⟩ := List.mem_map.mp hw
  subst x; subst y; subst z; subst w
  have hne1 : x0≠y0 := by intro h; exact hxy (by rw [h])
  have hne2 : z0≠w0 := by intro h; exact hzw (by rw [h])
  have hh : a*(x0-y0)=a*(z0-w0) := by grind only []
  obtain ⟨e1,e2⟩ := hD x0 y0 z0 w0 hx0 hy0 hz0 hw0 hne1 hne2 (mulInjective a b _ _ hu hh)
  exact ⟨by rw [e1], by rw [e2]⟩
theorem scaleDiffCover (a b : R) (D : List R) (hu : a*b=1)
    (hD : DiffCover (fun x=>x∈D)) : DiffCover (fun x=>x∈scaled a D) := by
  intro h hn
  have hh : b*h≠0 := by intro h0; exact hn (by grind only [])
  obtain ⟨x,y,hx,hy,he⟩ := hD (b*h) hh
  refine ⟨a*x,a*y,?_,?_,?_⟩
  · exact List.mem_map.mpr ⟨x,hx,rfl⟩
  · exact List.mem_map.mpr ⟨y,hy,rfl⟩
  · grind only []
theorem repeatSumFin (v n : Nat) [NeZero v] (a : Fin v) :
    repeatSum a n=(n : Fin v)*a := by
  induction n with
  | zero => change 0= (0 : Fin v)*a; grind only []
  | succ n ih =>
    change a+repeatSum a n=((n+1:Nat):Fin v)*a
    rw [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one,ih]
    grind only []
theorem scaleInverse (k ℓ m : Nat) [NeZero (k*k+k+1)] (hk : k=ℓ*m) :
    (ℓ : Fin (k*k+k+1)) * (-(m : Fin (k*k+k+1))*((k : Fin (k*k+k+1))+1)) = 1 := by
  have h : ((k*k+k+1 : Nat) : Fin (k*k+k+1)) = 0 :=
    (Lean.Grind.IsCharP.natCast_eq_zero_iff (α := Fin (k*k+k+1)) (k*k+k+1) (k*k+k+1)).mpr (Nat.mod_self _)
  rw [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_add,
    Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_one] at h
  have hk' := congrArg (fun n : Nat => (n : Fin (k*k+k+1))) hk
  rw [Lean.Grind.Semiring.natCast_mul] at hk'
  grind only []
theorem productMapLeft (f : α→β) (D : List α) (E : List γ) :
    product (D.map f) E = (product D E).map (fun p=>(f p.1,p.2)) := by
  induction D with
  | nil => rfl
  | cons x xs ih =>
    change E.map (fun q => (f x,q)) ++ product (xs.map f) E =
      ((E.map (fun q => (x,q)))++product xs E).map (fun p=>(f p.1,p.2))
    rw [List.map_append,List.map_map,←ih]
    rfl
theorem tallyKeyMap [DecidableEq K] (f : β→K) (g : α→β) (t : K) (L : List α) :
    tallyKey f t (L.map g)=tallyKey (fun x=>f (g x)) t L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,tallyKey,ih]
theorem scaledTallyFin (v n : Nat) [NeZero v] (D : List (Fin v)) (t : Fin v) :
    tallyKey (fun p : Fin v × Fin v=>p.1-p.2) t
      (product (scaled (n : Fin v) D) D) =
    tallyKey (constantKey n) t (product D D) := by
  unfold scaled
  rw [productMapLeft,tallyKeyMap]
  have hf : (fun p : Fin v × Fin v => ((n : Fin v)*p.1)-p.2) = constantKey n := by
    funext p
    simp [constantKey, repeatSumFin]
  rw [hf]
theorem primeMultiplierFin (k ℓ : Nat) [NeZero (k*k+k+1)] (hk : k>0)
    (hl : ℓ>1) (hd : ℓ∣k) (hprime : ∀ d, d∣ℓ → d=1∨d=ℓ)
    (D : List (Fin (k*k+k+1))) (hn : D.Nodup) (hlen : D.length=k+1)
    (uD : DiffUnique (fun x=>x∈D)) (cD : DiffCover (fun x=>x∈D)) :
    ∃ t : Fin (k*k+k+1), ∀ x, x∈scaled (ℓ : Fin (k*k+k+1)) D ↔ x-t∈D := by
  obtain ⟨m,hm⟩ := hd
  let v:=k*k+k+1
  let a : Fin v := (ℓ : Fin v)
  let b : Fin v := -(m : Fin v)*((k : Fin v)+1)
  have hu : a*b=1 := scaleInverse k ℓ m hm
  let A:=scaled a D
  have ha : A.Nodup := scaledNodup a b D hu hn
  have ua : DiffUnique (fun x=>x∈A) := scaleDiffUnique a b D hu uD
  have ca : DiffCover (fun x=>x∈A) := scaleDiffCover a b D hu cD
  have hA : A.length=k+1 := by simp [A,scaled,hlen]
  have hpos : ∀t : Fin v, tallyKey (fun p : Fin v × Fin v=>p.1-p.2) t (product A D)>0 := by
    intro t
    have hh := scaledOverlapCongruence D k ℓ hn hlen hl ⟨m,hm⟩ hprime uD cD t
    have ht := scaledTallyFin v ℓ D t
    change tallyKey (fun p : Fin v × Fin v=>p.1-p.2) t (product A D)=_ at ht
    rw [ht]
    exact positiveOfMod _ _ hh
  exact multiplierFromPositive k hk A D ha hn hA hlen ua uD ca cD hpos
#print axioms mulInjective
#print axioms scaledNodup
#print axioms scaleDiffUnique
#print axioms scaleDiffCover
#print axioms repeatSumFin
#print axioms scaleInverse
#print axioms productMapLeft
#print axioms tallyKeyMap
#print axioms scaledTallyFin
#print axioms primeMultiplierFin
end HallScale

namespace HallCentered
open HallScale HallTuple HallCount HallOverlap
open scoped Fin.NatCast
variable {R : Type} [Lean.Grind.CommRing R]
def translated (D : List R) (u : R) := D.map (fun x=>x+u)
theorem sumPerm (L M : List R) (h : L.Perm M) : sumR L=sumR M := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [sumR,ih]
  | swap a b l => simp only [sumR]; grind only []
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
theorem sumScale (D : List R) (a : R) : sumR (scaled a D)=a*sumR D := by
  induction D with
  | nil => change 0=a*0; grind only []
  | cons x xs ih =>
    change a*x+sumR (scaled a xs)=a*(x+sumR xs)
    rw [ih]; grind only []
theorem sumTranslate (D : List R) (u : R) : sumR (translated D u)=sumR D+repeatSum u D.length := by
  induction D with
  | nil => change 0=0+0; grind only []
  | cons x xs ih =>
    change (x+u)+sumR (translated xs u)=(x+sumR xs)+(u+repeatSum u xs.length)
    rw [ih]; grind only []
theorem translatedNodup (D : List R) (u : R) (hn : D.Nodup) : (translated D u).Nodup := by
  apply HallCount.nodupMapOfInjOn _ _ hn
  intro x hx y hy he
  change x+u=y+u at he
  grind only []
theorem translatedMem (D : List R) (u x : R) : x∈translated D u ↔ x-u∈D := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    have hh : b=x-u := by change b+u=x at he; grind only []
    simpa [hh] using hb
  · intro h
    refine List.mem_map.mpr ⟨x-u,h,?_⟩
    grind only []
theorem sumCenteredTranslation (k : Nat) [NeZero (k*k+k+1)]
    (D : List (Fin (k*k+k+1))) (a b t : Fin (k*k+k+1))
    (hu : a*b=1) (hn : D.Nodup) (hlen : D.length=k+1)
    (hzero : sumR D=0)
    (hm : ∀ x, x∈scaled a D↔x-t∈D) :
    t=0 := by
  let v:=k*k+k+1
  have hS := scaledNodup a b D hu hn
  have hT := translatedNodup D t hn
  have hperm : (scaled a D).Perm (translated D t) :=
    permFromNodupMem _ _ hS hT (fun x=>(hm x).trans (translatedMem D t x).symm)
  have hs := sumPerm _ _ hperm
  rw [sumScale,sumTranslate,hzero,hlen,repeatSumFin] at hs
  have ht : ((k : Fin v)+1)*t=0 := by
    rw [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one] at hs
    grind only []
  have hpoly : ((k*k+k+1 : Nat):Fin (k*k+k+1))=0 :=
    (Lean.Grind.IsCharP.natCast_eq_zero_iff (α:=Fin (k*k+k+1)) (k*k+k+1) (k*k+k+1)).mpr (Nat.mod_self _)
  rw [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_one] at hpoly
  have hunit : ((k : Fin (k*k+k+1))+1)*(-(k : Fin (k*k+k+1)))=1 := by
    grind only []
  change ((k : Fin (k*k+k+1))+1)*t=0 at ht
  have heq : ((k : Fin (k*k+k+1))+1)*t=((k : Fin (k*k+k+1))+1)*0 := by
    rw [ht]
    grind only []
  exact mulInjective _ _ _ _ hunit heq

theorem centeredPrimeClosed (k ℓ : Nat) [NeZero (k*k+k+1)] (hk:k>0)
    (hl:ℓ>1) (hd:ℓ∣k) (hprime:∀d,d∣ℓ→d=1∨d=ℓ)
    (D : List (Fin (k*k+k+1))) (hn:D.Nodup) (hlen:D.length=k+1)
    (uD:DiffUnique (fun x=>x∈D)) (cD:DiffCover (fun x=>x∈D))
    (hzero:sumR D=0) : ∀ x∈D, (ℓ : Fin (k*k+k+1))*x∈D := by
  obtain ⟨t,ht⟩ := primeMultiplierFin k ℓ hk hl hd hprime D hn hlen uD cD
  obtain ⟨m,hm⟩ := hd
  let v:=k*k+k+1
  let b : Fin v := -(m:Fin v)*((k:Fin v)+1)
  have hu : (ℓ:Fin v)*b=1 := scaleInverse k ℓ m hm
  have htz := sumCenteredTranslation k D (ℓ:Fin v) b t hu hn hlen hzero ht
  intro x hx
  have hmem : (ℓ:Fin v)*x∈scaled (ℓ:Fin v) D := List.mem_map.mpr ⟨x,hx,rfl⟩
  have hh := (ht _).mp hmem
  rw [htz] at hh
  have hsub : (ℓ:Fin v)*x-0=(ℓ:Fin v)*x := by grind only []
  rwa [hsub] at hh
theorem primeDivisor (n : Nat) (hn : n>1) :
    ∃ q : Nat, q>1 ∧ q∣n ∧ ∀ d, d∣q→d=1∨d=q := by
  have h : ∃ r, 0<r ∧ r≤n-1 ∧ (r+1)∣n := ⟨n-1,by omega,by omega,by
    have eq : n-1+1=n := by omega
    rw [eq]; exact ⟨1,by simp⟩⟩
  obtain ⟨p,hp,hple,hq,hmin⟩ := HallPeriod.boundedMin (fun r => (r+1)∣n) (n-1) h
  refine ⟨p+1,by omega,hq,?_⟩
  intro d hdiv
  by_cases h1 : d=1
  · exact Or.inl h1
  · by_cases h2 : d=p+1
    · exact Or.inr h2
    · have hle : d≤p+1 := Nat.le_of_dvd (by omega) hdiv
      have hpos : d>0 := by
        by_cases hd0 : d=0
        · obtain ⟨m,hm⟩ := hdiv
          rw [hd0] at hm
          simp at hm <;> omega
        · omega
      have hd2 : 0<d-1 := by omega
      have hlt : d-1<p := by omega
      have hdvd : (d-1+1)∣n := by
        have he : d-1+1=d := by omega
        rw [he]
        exact Nat.dvd_trans hdiv hq
      exact False.elim (hmin (d-1) hd2 hlt hdvd)

theorem allDivisorsClosed (k : Nat) [NeZero (k*k+k+1)]
    (D : List (Fin (k*k+k+1)))
    (hyp : ∀q, q>1→q∣k→(∀d,d∣q→d=1∨d=q)→∀x∈D,(q:Fin (k*k+k+1))*x∈D)
    (bound n : Nat) (hb:n≤bound) (hn:n>0) (hd:n∣k) :
    ∀x∈D,(n:Fin (k*k+k+1))*x∈D := by
  induction bound generalizing n with
  | zero => omega
  | succ b ih =>
    by_cases h1 : n=1
    · subst n
      intro x hx
      have he : (1:Fin (k*k+k+1))*x=x := by grind only []
      rwa [show ((1:Nat):Fin (k*k+k+1)) = 1 from Lean.Grind.Semiring.natCast_one,he]
    · obtain ⟨q,hq,hdiv,hprime⟩ := primeDivisor n (by omega)
      obtain ⟨m,hm⟩ := hdiv
      have hmpos : m>0 := by
        by_cases h0 : m=0
        · simp [h0] at hm; omega
        · omega
      have hmlt : m<n := by
        have hmul : 2*m≤q*m := Nat.mul_le_mul_right m (by omega)
        omega
      have hmd : m∣n := ⟨q,by rw [hm,Nat.mul_comm]⟩
      have hqk : q∣k := Nat.dvd_trans ⟨m,hm⟩ hd
      have hmk : m∣k := Nat.dvd_trans hmd hd
      have hcq := hyp q hq hqk hprime
      have hcm := ih m (by omega) hmpos hmk
      intro x hx
      have hx' := hcq ((m:Fin (k*k+k+1))*x) (hcm x hx)
      have hc := congrArg (fun n : Nat => (n:Fin (k*k+k+1))) hm
      rw [Lean.Grind.Semiring.natCast_mul] at hc
      rw [hc]
      have he : ((q:Fin (k*k+k+1)))*(m:Fin (k*k+k+1))*x=(q:Fin (k*k+k+1))*((m:Fin (k*k+k+1))*x) := by grind only []
      rwa [he]
theorem centeredKClosed (k : Nat) [NeZero (k*k+k+1)] (hk:k>0)
    (D : List (Fin (k*k+k+1))) (hn:D.Nodup) (hlen:D.length=k+1)
    (uD:DiffUnique (fun x=>x∈D)) (cD:DiffCover (fun x=>x∈D)) (hzero:sumR D=0) :
    (∀ x∈D, (k:Fin (k*k+k+1))*x∈D) ∧
    (3∣k → ∀ x∈D, (3:Fin (k*k+k+1))*x∈D) := by
  have hq : ∀q, q>1→q∣k→(∀d,d∣q→d=1∨d=q)→∀x∈D,(q:Fin (k*k+k+1))*x∈D := by
    intro q hq hd hp
    exact centeredPrimeClosed k q hk hq hd hp D hn hlen uD cD hzero
  constructor
  · exact allDivisorsClosed k D hq k k (by omega) hk ⟨1,by simp⟩
  · intro h3
    exact allDivisorsClosed k D hq 3 3 (by omega) (by omega) h3
#print axioms sumPerm
#print axioms sumScale
#print axioms sumTranslate
#print axioms translatedNodup
#print axioms translatedMem
#print axioms sumCenteredTranslation
#print axioms centeredPrimeClosed
#print axioms primeDivisor
#print axioms allDivisorsClosed
#print axioms centeredKClosed
end HallCentered


namespace FourfoldStructural

/-- A count on a finite enumerating list (no finset library needed). -/
def tally (P : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => (if P x then 1 else 0) + tally P xs

theorem tallyOne (P : α → Bool) (l : List α) (a : α)
    (ha : a ∈ l) (hPa : P a = true) : 1 ≤ tally P l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.mem_cons] at ha
    rcases ha with he | ht
    · subst x
      simp [tally, hPa]
    · have hi := ih ht
      cases hx : P x <;> simp [tally, hx] <;> omega

theorem tallyTwo (P : α → Bool) (l : List α) (a b : α)
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (hPa : P a = true) (hPb : P b = true) :
    2 ≤ tally P l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.mem_cons] at ha hb
    rcases ha with he | ht
    · rcases hb with he' | ht'
      · exact False.elim (hab (he.trans he'.symm))
      · subst x
        have hi := tallyOne P xs b ht' hPb
        simp [tally, hPa]
        omega
    · rcases hb with he' | ht'
      · subst x
        have hi := tallyOne P xs a ht hPa
        simp [tally, hPb]
        omega
      · have hi := ih ht ht'
        cases hx : P x <;> simp [tally, hx] <;> omega

theorem tallyPartition (P T : α → Bool) (l : List α)
    (hd : ∀ x, x ∈ l → P x = true → T x = false) :
    tally P l + tally T l + tally (fun x => !(P x || T x)) l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hh := hd x (by simp)
    have ht : ∀ a, a ∈ xs → P a = true → T a = false := by
      intro a ha hp
      exact hd a (by simp [ha]) hp
    have hi := ih ht
    cases hp : P x <;> cases hq : T x <;>
      simp [hp, hq] at hh <;>
      simp [tally, hp, hq] at hi ⊢ <;> omega

/-- If disjoint predicates occupy all but one position of a complete
    finite enumeration, the already known missing point is the only
    possible missing element. No decidability/typeclass beyond Bool is needed. -/
theorem finiteCoverage (P T : α → Bool) (l : List α) (m : α)
    (hall : ∀ x : α, x ∈ l)
    (hd : ∀ x, P x = true → T x = false)
    (hcard : tally P l + tally T l + 1 = l.length)
    (hmP : P m = false) (hmT : T m = false) :
    ∀ x : α, x ≠ m → P x = true ∨ T x = true := by
  have hpart := tallyPartition P T l (fun x _ hp => hd x hp)
  have hmissing : tally (fun x => !(P x || T x)) l = 1 := by omega
  intro x hne
  cases hp : P x with
  | true => exact Or.inl rfl
  | false =>
    cases ht : T x with
    | true => exact Or.inr rfl
    | false =>
      exfalso
      have hx : (!(P x || T x)) = true := by simp [hp, ht]
      have hm : (!(P m || T m)) = true := by simp [hmP, hmT]
      have hh := tallyTwo (fun z => !(P z || T z)) l x m
        (hall x) (hall m) hne hx hm
      omega

variable {R : Type} [Lean.Grind.CommRing R]

/-- The ambient ring is only used additively: this applies to cyclic
    residue rings. DifferenceUnique is the planar-set uniqueness half. -/
def DifferenceUnique (D : R → Prop) : Prop :=
  ∀ a b c d : R, D a → D b → D c → D d →
    a ≠ b → c ≠ d → a-b=c-d → a=c ∧ b=d

def Deleted (D : R → Prop) (p : R) : R → Prop :=
  fun x => D x ∧ x ≠ p

def PairSum (D : R → Prop) (x : R) : Prop :=
  ∃ a b : R, D a ∧ D b ∧ a+b=x

theorem unorderedUnique (D : R → Prop) (hU : DifferenceUnique D)
    (a b c d : R) (ha : D a) (hb : D b) (hc : D c) (hd : D d)
    (hs : a+b=c+d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases e : a=c
  · exact Or.inl ⟨e, by grind only []⟩
  · have e2 : d ≠ b := by
      intro he
      exact e (by grind only [])
    have heq : a-c=d-b := by grind only []
    have h := hU a c d b ha hc hd hb e e2 heq
    exact Or.inr ⟨h.1,h.2.symm⟩

theorem sumDeletedExcluded (D : R → Prop) (hU : DifferenceUnique D)
    (p q : R) (hp : D p) (hq : D q) :
    ¬ PairSum (Deleted D p) (p+q) := by
  intro h
  obtain ⟨a,b,ha,hb,hab⟩ := h
  have hu := unorderedUnique D hU p q a b hp hq ha.1 hb.1 hab.symm
  rcases hu with h | h
  · exact ha.2 h.1.symm
  · exact hb.2 h.1.symm

/-- The core nonfixed-deletion contradiction. At this point the missing
    fourfold sum is known to equal p, and p,q,r are the three orbit
    members with sum zero. The size/disjointness hypotheses are exactly
    those of the unordered Sidon pair-sum set S and its reflection. -/
theorem nonfixedDeletionImpossible
    (D : R → Prop) (hU : DifferenceUnique D)
    (p q r m : R) (hp : D p) (hq : D q) (hr : D r)
    (hqr : q ≠ r) (horbit : p+q+r=0) (hm : m+m=p)
    (S : R → Bool) (hS : ∀ x, S x = true ↔ PairSum (Deleted D p) x)
    (l : List R) (hall : ∀ x : R, x ∈ l)
    (hdisj : ∀ x, S x = true → S (p-x) = false)
    (hcard : tally S l + tally (fun x => S (p-x)) l + 1 = l.length) :
    False := by
  have hmid : p-m=m := by grind only []
  have hSm : S m = false := by
    cases h : S m with
    | false => rfl
    | true =>
      have hc := hdisj m h
      rw [hmid,h] at hc
      contradiction
  have hTm : S (p-m)=false := by rw [hmid,hSm]
  have hcov := finiteCoverage S (fun x => S (p-x)) l m hall hdisj hcard hSm hTm
  have hx : S (p+q) = false := by
    cases h : S (p+q) with
    | false => rfl
    | true =>
      exact False.elim ((sumDeletedExcluded D hU p q hp hq) ((hS (p+q)).mp h))
  have hy : S (p+r) = false := by
    cases h : S (p+r) with
    | false => rfl
    | true =>
      exact False.elim ((sumDeletedExcluded D hU p r hp hr) ((hS (p+r)).mp h))
  have href : p-(p+q)=p+r := by grind only []
  have hne : p+q ≠ m := by
    intro he
    exact hqr (by grind only [])
  rcases hcov (p+q) hne with h | h
  · rw [hx] at h
    contradiction
  · change S (p-(p+q)) = true at h
    rw [href,hy] at h
    contradiction

/-- Existence half of the incidence argument for t outside D:
    every a in D gives at least one point t+e in 2D. -/
theorem lineWitness (D : R → Prop)
    (hcover : ∀ x : R, x ≠ 0 → ∃ b e : R, D b ∧ D e ∧ x=b-e)
    (t a : R) (ht : ¬ D t) (ha : D a) :
    ∃ e b : R, D e ∧ D b ∧ t+e=a+b := by
  have hne : t-a ≠ 0 := by
    intro h
    apply ht
    have hta : t=a := by grind only []
    rw [hta]
    exact ha
  obtain ⟨b,e,hb,he,h⟩ := hcover (t-a) hne
  exact ⟨e,b,he,hb,by grind only []⟩

/-- Capacity half: a fixed point t+e has at most two possible sources a.
    This is the exact local combinatorial premise of the counting lower
    bound ceil((k+1)/2), not yet its finite cardinality deduction. -/
theorem lineAtMostTwo (D : R → Prop) (hU : DifferenceUnique D)
    (z a1 a2 a3 b1 b2 b3 : R)
    (ha1 : D a1) (ha2 : D a2) (ha3 : D a3)
    (hb1 : D b1) (hb2 : D b2) (hb3 : D b3)
    (h1 : a1+b1=z) (h2 : a2+b2=z) (h3 : a3+b3=z) :
    a1=a2 ∨ a1=a3 ∨ a2=a3 := by
  have h12 := unorderedUnique D hU a1 b1 a2 b2 ha1 hb1 ha2 hb2 (h1.trans h2.symm)
  have h13 := unorderedUnique D hU a1 b1 a3 b3 ha1 hb1 ha3 hb3 (h1.trans h3.symm)
  rcases h12 with h | h
  · exact Or.inl h.1
  · rcases h13 with h' | h'
    · exact Or.inr (Or.inl h'.1)
    · exact Or.inr (Or.inr (h.2.symm.trans h'.2))

#print axioms FourfoldStructural.tallyPartition
#print axioms FourfoldStructural.finiteCoverage
#print axioms FourfoldStructural.unorderedUnique
#print axioms FourfoldStructural.sumDeletedExcluded
#print axioms FourfoldStructural.nonfixedDeletionImpossible
#print axioms FourfoldStructural.lineWitness
#print axioms FourfoldStructural.lineAtMostTwo

end FourfoldStructural


namespace FourfoldLineCounting

/-- A distinct finite list in which every three members include a repeated
    element has length at most two. -/
theorem atMostTwoMembers (l : List α) (hn : l.Nodup)
    (h : ∀ a b c : α, a ∈ l → b ∈ l → c ∈ l →
      a=b ∨ a=c ∨ b=c) : l.length ≤ 2 := by
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l =>
        have ha := (List.nodup_cons.mp hn).1
        have hb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
        rcases h a b c (by simp) (by simp) (by simp) with hab | hac | hbc
        · exact False.elim (ha (by simp [hab]))
        · exact False.elim (ha (by simp [hac]))
        · exact False.elim (hb (by simp [hbc]))

theorem filterPartition (P : α → Bool) (l : List α) :
    (l.filter P).length + (l.filter (fun a => !P a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : P a <;> simp [List.filter, hp, ih] <;> omega

/-- Abstract capacity counting. Each source is assigned to a target;
    the source list is duplicate-free and every target's fiber contains
    at most two distinct elements. The target list need not be nodup for
    the inequality (duplicate targets only weaken the bound). -/
theorem capacityTwo [DecidableEq β] (f : α → β) (l : List α) (w : List β)
    (hn : l.Nodup) (hm : ∀ a : α, a ∈ l → f a ∈ w)
    (hc : ∀ a b c : α, a ∈ l → b ∈ l → c ∈ l →
      f a=f b → f a=f c → a=b ∨ a=c ∨ b=c) :
    l.length ≤ 2*w.length := by
  induction w generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons a l =>
      have h := hm a (by simp)
      simp at h
  | cons e w ih =>
    let P : α → Bool := fun a => decide (f a=e)
    let yes := l.filter P
    let no := l.filter (fun a => !P a)
    have hyesnodup : yes.Nodup := List.Pairwise.filter P hn
    have hnonodup : no.Nodup := List.Pairwise.filter (fun a => !P a) hn
    have hyesMem : ∀ a, a ∈ yes → a ∈ l ∧ f a=e := by
      intro a ha
      have h := List.mem_filter.mp ha
      exact ⟨h.1, by simpa [P] using h.2⟩
    have hnoMem : ∀ a, a ∈ no → a ∈ l ∧ f a≠e := by
      intro a ha
      have h := List.mem_filter.mp ha
      refine ⟨h.1, ?_⟩
      intro he
      have h' := h.2
      simp [P, he] at h'
    have hy : yes.length ≤ 2 := by
      apply atMostTwoMembers yes hyesnodup
      intro a b c ha hb hc'
      obtain ⟨ha',ea⟩ := hyesMem a ha
      obtain ⟨hb',eb⟩ := hyesMem b hb
      obtain ⟨hc'',ec⟩ := hyesMem c hc'
      exact hc a b c ha' hb' hc'' (ea.trans eb.symm) (ea.trans ec.symm)
    have hrestMap : ∀ a : α, a ∈ no → f a ∈ w := by
      intro a ha
      obtain ⟨ha',he⟩ := hnoMem a ha
      have h := hm a ha'
      rw [List.mem_cons] at h
      rcases h with h | h
      · exact False.elim (he h)
      · exact h
    have hrestCap : ∀ a b c : α, a ∈ no → b ∈ no → c ∈ no →
        f a=f b → f a=f c → a=b ∨ a=c ∨ b=c := by
      intro a b c ha hb hc' h1 h2
      exact hc a b c (hnoMem a ha).1 (hnoMem b hb).1 (hnoMem c hc').1 h1 h2
    have hrest := ih no hnonodup hrestMap hrestCap
    have hpart : yes.length + no.length=l.length := filterPartition P l
    simp only [List.length_cons]
    omega

theorem ceilCapacity (k n : Nat) (h : k+1 ≤ 2*n) :
    (k+2)/2 ≤ n := by omega

theorem greaterThanThree (k n : Nat) (hk : 6 ≤ k) (h : k+1 ≤ 2*n) :
    3<n := by omega

variable {R : Type} [Lean.Grind.CommRing R]

/-- This is the missing cardinality bridge in the fourfold proof.
    U is the unordered-pair uniqueness lemma already proved separately.
    Every nonzero difference has a D representation. Dlist enumerates
    D exactly once, Wlist similarly enumerates e in D with t+e in 2D.
    No group-cardinality or multiplier theorem is assumed here. -/
theorem lineIncidenceBound
    (D : R → Prop) (t : R) (k : Nat) (Dlist Wlist : List R)
    (hk : 6 ≤ k) (ht : ¬ D t)
    (dn : Dlist.Nodup) (wn : Wlist.Nodup)
    (ds : Dlist.length=k+1)
    (hd : ∀ a : R, a ∈ Dlist ↔ D a)
    (hw : ∀ e : R, e ∈ Wlist ↔
      D e ∧ ∃ a b : R, D a ∧ D b ∧ a+b=t+e)
    (cover : ∀ x : R, x ≠ 0 → ∃ b e : R, D b ∧ D e ∧ x=b-e)
    (U : ∀ a b c d : R, D a → D b → D c → D d →
      a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) :
    (k+2)/2 ≤ Wlist.length ∧ 3<Wlist.length := by
  classical
  have hpair (a : R) : ∃ e b : R, a ∈ Dlist →
      D e ∧ D b ∧ t+e=a+b := by
    by_cases ha : a ∈ Dlist
    · have hDa := (hd a).mp ha
      have hne : t-a ≠ 0 := by
        intro h
        apply ht
        have hta : t=a := by grind only []
        rw [hta]
        exact hDa
      obtain ⟨b,e,hb,he,h⟩ := cover (t-a) hne
      exact ⟨e,b,fun _ => ⟨he,hb,by grind only []⟩⟩
    · exact ⟨0,0,fun h => False.elim (ha h)⟩
  let f : R → R := fun a => Classical.choose (hpair a)
  let g : R → R := fun a => Classical.choose (Classical.choose_spec (hpair a))
  have ass (a : R) (ha : a ∈ Dlist) :
      D (f a) ∧ D (g a) ∧ t+f a=a+g a :=
    (Classical.choose_spec (Classical.choose_spec (hpair a))) ha
  have mapWitness : ∀ a : R, a ∈ Dlist → f a ∈ Wlist := by
    intro a ha
    have h := ass a ha
    exact (hw (f a)).mpr ⟨h.1,a,g a,(hd a).mp ha,h.2.1,h.2.2.symm⟩
  have cap : ∀ a b c : R, a ∈ Dlist → b ∈ Dlist → c ∈ Dlist →
      f a=f b → f a=f c → a=b ∨ a=c ∨ b=c := by
    intro a b c ha hb hc hfa hfc
    have hA := ass a ha
    have hB := ass b hb
    have hC := ass c hc
    have e1 : a+g a=b+g b := by
      calc
        a+g a=t+f a := hA.2.2.symm
        _=t+f b := by rw [hfa]
        _=b+g b := hB.2.2
    have e2 : a+g a=c+g c := by
      calc
        a+g a=t+f a := hA.2.2.symm
        _=t+f c := by rw [hfc]
        _=c+g c := hC.2.2
    have h12 := U a (g a) b (g b) ((hd a).mp ha) hA.2.1 ((hd b).mp hb) hB.2.1 e1
    have h13 := U a (g a) c (g c) ((hd a).mp ha) hA.2.1 ((hd c).mp hc) hC.2.1 e2
    rcases h12 with h | h
    · exact Or.inl h.1
    · rcases h13 with h' | h'
      · exact Or.inr (Or.inl h'.1)
      · exact Or.inr (Or.inr (h.2.symm.trans h'.2))
  have bound := capacityTwo f Dlist Wlist dn mapWitness cap
  have hnum : k+1 ≤ 2*Wlist.length := by omega
  exact ⟨ceilCapacity k Wlist.length hnum,greaterThanThree k Wlist.length hk hnum⟩

#print axioms FourfoldLineCounting.atMostTwoMembers
#print axioms FourfoldLineCounting.filterPartition
#print axioms FourfoldLineCounting.capacityTwo
#print axioms FourfoldLineCounting.ceilCapacity
#print axioms FourfoldLineCounting.greaterThanThree
#print axioms FourfoldLineCounting.lineIncidenceBound

end FourfoldLineCounting

namespace FourfoldBridge
open FourfoldStructural
variable {R : Type} [Lean.Grind.CommRing R]

def FourSum (A : R → Prop) (t : R) : Prop :=
  ∃ a b c d : R, A a ∧ A b ∧ A c ∧ A d ∧ a+b+c+d=t

theorem orbitPairUnless (D : R → Prop) (σ : R → R)
    (hCycle : ∀ x, σ (σ (σ x)) = x)
    (hClosed : ∀ x, D x → D (σ x))
    (hZero : ∀ x, x + σ x + σ (σ x) = 0)
    (p r : R) (hr : D r) (hr1 : r ≠ σ p) (hr2 : r ≠ σ (σ p)) :
    PairSum (Deleted D p) (-r) := by
  have h1 : σ r ≠ p := by
    intro e
    exact hr2 ((hCycle r).symm.trans (congrArg (fun x => σ (σ x)) e))
  have h2 : σ (σ r) ≠ p := by
    intro e
    exact hr1 ((hCycle r).symm.trans (congrArg σ e))
  have hz := hZero r
  exact ⟨σ r, σ (σ r), ⟨hClosed r hr, h1⟩,
    ⟨hClosed (σ r) (hClosed r hr), h2⟩, by grind only []⟩

theorem holeDisjoint {A : R → Prop} {t x : R}
    (h : ¬ FourSum A t) (hx : PairSum A x) :
    ¬ PairSum A (t-x) := by
  intro hy
  rcases hx with ⟨a,b,ha,hb,hab⟩
  rcases hy with ⟨c,d,hc,hd,hcd⟩
  exact h ⟨a,b,c,d,ha,hb,hc,hd,by grind only []⟩

theorem badSource {D : R → Prop} {e t p : R}
    (hs : PairSum D (t+e)) (hh : ¬ FourSum (Deleted D p) t)
    (hm : PairSum (Deleted D p) (-e)) :
    ∃ q, D q ∧ t+e=p+q := by
  rcases hs with ⟨a,b,ha,hb,hab⟩
  by_cases hap : a=p
  · exact ⟨b,hb,by grind only []⟩
  by_cases hbp : b=p
  · exact ⟨a,ha,by grind only []⟩
  have hh' := holeDisjoint hh hm
  exact False.elim (hh' ⟨a,b,⟨ha,hap⟩,⟨hb,hbp⟩,by grind only []⟩)

theorem translateIntersectionUnique {D : R → Prop}
    {t p e e' q q' : R} (ht : t ≠ p) (hu : DifferenceUnique D)
    (he : D e) (he' : D e') (hq : D q) (hq' : D q')
    (h : t+e=p+q) (h' : t+e'=p+q') : e=e' := by
  have hne : q ≠ e := by
    intro hh
    apply ht
    grind only []
  have hne' : q' ≠ e' := by
    intro hh
    apply ht
    grind only []
  have hd : q-e=q'-e' := by grind only []
  exact (hu q e q' e' hq he hq' he' hne hne' hd).2

theorem atMostThreeOfExceptions {α : Type} (Wlist : List α)
    (u v : α) (P : α → Prop)
    (hn : Wlist.Nodup)
    (hc : ∀ e ∈ Wlist, e = u ∨ e = v ∨ P e)
    (hp : ∀ a b, P a → P b → a = b) : Wlist.length ≤ 3 := by
  classical
  by_cases h : ∃ w, P w
  · obtain ⟨w,hw⟩ := h
    have sub : Wlist ⊆ [u,v,w] := by
      intro x hx
      rcases hc x hx with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · have eq := hp x w h3 hw
        simp [eq]
    simpa using hn.length_le_of_subset sub
  · have sub : Wlist ⊆ [u,v] := by
      intro x hx
      rcases hc x hx with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · exact False.elim (h ⟨x,h3⟩)
    have bound := hn.length_le_of_subset sub
    simp at bound
    omega

/-- A hypothetical fourfold hole for a cyclic planar difference set
    must belong to D, provided Hall invariance, 3-cycle and orbit zero-sum.
    No multiplier theorem or finite cyclic cardinality is hidden here. -/
theorem holeMustBeMember (D : R → Prop) (σ : R → R)
    (p t : R) (k : Nat) (Dlist : List R)
    (hk : 6 ≤ k) (hp : D p) (hu : DifferenceUnique D)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ a : R, a ∈ Dlist ↔ D a)
    (cover : ∀ x : R, x ≠ 0 → ∃ b e : R, D b ∧ D e ∧ x=b-e)
    (hCycle : ∀ x, σ (σ (σ x)) = x)
    (hClosed : ∀ x, D x → D (σ x))
    (hZero : ∀ x, x + σ x + σ (σ x) = 0)
    (hh : ¬ FourSum (Deleted D p) t) : D t := by
  classical
  by_cases ht : D t
  · exact ht
  · have htp : t ≠ p := by
      intro h
      exact ht (h.symm ▸ hp)
    let Wlist := Dlist.filter (fun e => decide (PairSum D (t+e)))
    have hw : ∀ e : R, e ∈ Wlist ↔
        D e ∧ ∃ a b : R, D a ∧ D b ∧ a+b=t+e := by
      intro e
      simp [Wlist, hd e, PairSum]
    have wn : Wlist.Nodup := List.Pairwise.filter _ dn
    let P : R → Prop := fun e => D e ∧ ∃ q, D q ∧ t+e=p+q
    have hmembers : ∀ e ∈ Wlist, e=σ p ∨ e=σ (σ p) ∨ P e := by
      intro e he
      have hE := (hw e).mp he
      by_cases h1 : e=σ p
      · exact Or.inl h1
      by_cases h2 : e=σ (σ p)
      · exact Or.inr (Or.inl h2)
      have hm := orbitPairUnless D σ hCycle hClosed hZero p e hE.1 h1 h2
      exact Or.inr (Or.inr ⟨hE.1, badSource hE.2 hh hm⟩)
    have hsingle : ∀ a b, P a → P b → a=b := by
      intro a b ha hb
      obtain ⟨ha,q,hq,hqa⟩ := ha
      obtain ⟨hb,r,hr,hrb⟩ := hb
      exact translateIntersectionUnique htp hu ha hb hq hr hqa hrb
    have upper := atMostThreeOfExceptions Wlist (σ p) (σ (σ p)) P wn hmembers hsingle
    have lower := FourfoldLineCounting.lineIncidenceBound D t k Dlist Wlist
      hk ht dn wn ds hd hw cover (fun a b c d ha hb hc hdd hs =>
        unorderedUnique D hu a b c d ha hb hc hdd hs)
    exfalso
    omega

theorem retainedHallTriple {D : R → Prop} {p : R}
    (σ : R → R) (hCycle : ∀ x, σ (σ (σ x)) = x)
    (hClosed : ∀ x, D x → D (σ x))
    (hZero : ∀ x, x + σ x + σ (σ x) = 0)
    (hq : ∃ q, D q ∧ q ≠ p ∧ q ≠ σ p ∧ q ≠ σ (σ p)) :
    ∃ q r s, Deleted D p q ∧ Deleted D p r ∧ Deleted D p s ∧ q+r+s=0 := by
  obtain ⟨q,hD,hqp,hq1,hq2⟩ := hq
  have h1 : σ q ≠ p := by
    intro he
    apply hq2
    calc
      q = σ (σ (σ q)) := (hCycle q).symm
      _ = σ (σ p) := congrArg (fun x => σ (σ x)) he
  have h2 : σ (σ q) ≠ p := by
    intro he
    apply hq1
    calc
      q = σ (σ (σ q)) := (hCycle q).symm
      _ = σ p := congrArg σ he
  exact ⟨q, σ q, σ (σ q), ⟨hD,hqp⟩, ⟨hClosed q hD,h1⟩,
    ⟨hClosed (σ q) (hClosed q hD),h2⟩, hZero q⟩

theorem outsideTripleExists {D : R → Prop} (σ : R → R) (p : R)
    (Dlist : List R) (dn : Dlist.Nodup) (ds : 3 < Dlist.length)
    (hd : ∀ a : R, a ∈ Dlist → D a) :
    ∃ q, D q ∧ q ≠ p ∧ q ≠ σ p ∧ q ≠ σ (σ p) := by
  classical
  by_cases he : ∃ q, D q ∧ q ≠ p ∧ q ≠ σ p ∧ q ≠ σ (σ p)
  · exact he
  · exfalso
    have hm : ∀ q ∈ Dlist, q = p ∨ q = σ p ∨ q = σ (σ p) := by
      intro q hq
      by_cases h0 : q=p
      · exact Or.inl h0
      by_cases h1 : q=σ p
      · exact Or.inr (Or.inl h1)
      by_cases h2 : q=σ (σ p)
      · exact Or.inr (Or.inr h2)
      exact False.elim (he ⟨q,hd q hq,h0,h1,h2⟩)
    have hbound := atMostThreeOfExceptions Dlist p (σ p)
      (fun q => q=σ (σ p)) dn hm (fun a b ha hb => ha.trans hb.symm)
    omega

theorem holeMemberEqDeleted {D : R → Prop} {p t : R}
    (ht : D t) (hole : ¬ FourSum (Deleted D p) t)
    (hzero : ∃ q r s, Deleted D p q ∧ Deleted D p r ∧ Deleted D p s ∧ q+r+s=0) :
    t=p := by
  classical
  by_cases hne : t=p
  · exact hne
  · exfalso
    obtain ⟨q,r,s,hq,hr,hs,hz⟩ := hzero
    exact hole ⟨q,r,s,t,hq,hr,hs,⟨ht,hne⟩,by grind only []⟩

/-- Connected alignment conclusion of §1, under the stated Hall orbit
    hypotheses. This proves t=p, not yet fixedness of p or fourfold coverage. -/
theorem holeAlignsAtDeleted (D : R → Prop) (σ : R → R)
    (p t : R) (k : Nat) (Dlist : List R)
    (hk : 6 ≤ k) (hp : D p) (hu : DifferenceUnique D)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ a : R, a ∈ Dlist ↔ D a)
    (cover : ∀ x : R, x ≠ 0 → ∃ b e : R, D b ∧ D e ∧ x=b-e)
    (hCycle : ∀ x, σ (σ (σ x)) = x)
    (hClosed : ∀ x, D x → D (σ x))
    (hZero : ∀ x, x + σ x + σ (σ x) = 0)
    (hh : ¬ FourSum (Deleted D p) t) : t=p := by
  have hm := holeMustBeMember D σ p t k Dlist hk hp hu dn ds hd cover hCycle hClosed hZero hh
  have hlen : 3 < Dlist.length := by omega
  have ex := outsideTripleExists σ p Dlist dn hlen (fun a ha => (hd a).mp ha)
  exact holeMemberEqDeleted hm hh (retainedHallTriple σ hCycle hClosed hZero ex)

#print axioms FourfoldBridge.orbitPairUnless
#print axioms FourfoldBridge.holeDisjoint
#print axioms FourfoldBridge.badSource
#print axioms FourfoldBridge.translateIntersectionUnique
#print axioms FourfoldBridge.atMostThreeOfExceptions
#print axioms FourfoldBridge.holeMustBeMember
#print axioms FourfoldBridge.retainedHallTriple
#print axioms FourfoldBridge.outsideTripleExists
#print axioms FourfoldBridge.holeMemberEqDeleted
#print axioms FourfoldBridge.holeAlignsAtDeleted
end FourfoldBridge

namespace FourfoldStructural

theorem tallyEqFilterLength (P : α → Bool) (l : List α) :
    tally P l = (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : P a <;> simp [tally, List.filter, h, ih] <;> omega

theorem tallyEqNodupLength (P : α → Bool) (l xs : List α)
    (hl : l.Nodup) (hx : xs.Nodup) (hall : ∀ a : α, a ∈ l)
    (hp : ∀ a : α, P a = true ↔ a ∈ xs) : tally P l = xs.length := by
  have hfn : (l.filter P).Nodup := List.Pairwise.filter P hl
  have hsub1 : l.filter P ⊆ xs := by
    intro a ha
    exact (hp a).mp (List.mem_filter.mp ha).2
  have hsub2 : xs ⊆ l.filter P := by
    intro a ha
    exact List.mem_filter.mpr ⟨hall a, (hp a).mpr ha⟩
  have h1 := hfn.length_le_of_subset hsub1
  have h2 := hx.length_le_of_subset hsub2
  rw [tallyEqFilterLength]
  omega

end FourfoldStructural

namespace FourfoldFixedness
open FourfoldStructural FourfoldBridge
variable {R : Type} [Lean.Grind.CommRing R]

def pairSums : List R → List R
  | [] => []
  | x::xs => ((x::xs).map (fun y => x+y)) ++ pairSums xs

theorem pairSumsLength (l : List R) : 2*(pairSums l).length = l.length*(l.length+1) := by
  induction l with
  | nil => simp [pairSums]
  | cons x xs ih =>
    simp only [pairSums, List.length_append, List.length_map, List.length_cons]
    have hcalc : 2*(xs.length+1+(pairSums xs).length) = 2*(xs.length+1)+2*(pairSums xs).length := by omega
    rw [hcalc, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

theorem memPairSums (l : List R) (z : R) : z ∈ pairSums l ↔ PairSum (fun u => u ∈ l) z := by
  induction l with
  | nil => simp [pairSums, PairSum]
  | cons x xs ih =>
    rw [pairSums, List.mem_append]
    constructor
    · intro h
      rcases h with h | h
      · obtain ⟨y,hy,he⟩ := List.mem_map.mp h
        exact ⟨x,y,by simp,hy,he⟩
      · obtain ⟨a,b,ha,hb,he⟩ := ih.mp h
        exact ⟨a,b,List.mem_cons_of_mem x ha,List.mem_cons_of_mem x hb,he⟩
    · rintro ⟨a,b,ha,hb,he⟩
      rcases List.mem_cons.mp ha with h | ha'
      · subst a
        exact Or.inl (List.mem_map.mpr ⟨b,hb,he⟩)
      · rcases List.mem_cons.mp hb with h | hb'
        · subst b
          exact Or.inl (List.mem_map.mpr ⟨a,List.mem_cons_of_mem x ha',by grind only []⟩)
        · exact Or.inr (ih.mpr ⟨a,b,ha',hb',he⟩)

theorem mapAddNodup (x : R) (l : List R) (hn : l.Nodup) : (l.map (fun y => x+y)).Nodup := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hn).2⟩
    intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    have e : a=y := by grind only []
    exact (List.nodup_cons.mp hn).1 (by simpa [e] using ha)

theorem nodupAppendAux {α : Type} (l r : List α) (hl : l.Nodup) (hr : r.Nodup)
    (hdis : ∀ z, z ∈ l → z ∉ r) : (l++r).Nodup := by
  induction l with
  | nil => simpa using hr
  | cons x xs ih =>
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hl).2 (fun z hz => hdis z (List.mem_cons_of_mem x hz))⟩
    intro h
    rcases List.mem_append.mp h with h | h
    · exact (List.nodup_cons.mp hl).1 h
    · exact hdis x (by simp) h

theorem pairSumsNodup (D : R → Prop) (hU : DifferenceUnique D)
    (l : List R) (hn : l.Nodup) (hmem : ∀ y, y ∈ l → D y) : (pairSums l).Nodup := by
  induction l with
  | nil => simp [pairSums]
  | cons x xs ih =>
    have ht : ∀ y, y ∈ xs → D y := fun y hy => hmem y (List.mem_cons_of_mem x hy)
    have hx := (List.nodup_cons.mp hn).1
    have htail := ih (List.nodup_cons.mp hn).2 ht
    rw [pairSums]
    apply nodupAppendAux _ _ (mapAddNodup x (x::xs) hn) htail
    intro z hz hz'
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hz
    obtain ⟨a,b,ha,hb,hab⟩ := (memPairSums xs z).mp hz'
    have hu := unorderedUnique D hU x y a b (hmem x (by simp)) (hmem y hy) (ht a ha) (ht b hb) (he.trans hab.symm)
    rcases hu with h | h
    · apply hx
      rw [h.1]
      exact ha
    · apply hx
      rw [h.1]
      exact hb

theorem filterDeleteAbsent [DecidableEq R] (p : R) (l : List R)
    (h : p ∉ l) : l.filter (fun x => decide (x ≠ p)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hap : a ≠ p := by intro e; apply h; simp [e]
    have ht : p ∉ l := by intro e; apply h; simp [e]
    have hpd : decide (a ≠ p) = true := by simp [hap]
    rw [List.filter_cons]
    simp only [hpd, Bool.true_eq, if_true, ih ht]

theorem filterDeleteLength [DecidableEq R] (p : R) (l : List R)
    (hn : l.Nodup) (hp : p ∈ l) :
    (l.filter (fun x => decide (x ≠ p))).length + 1 = l.length := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    by_cases e : a = p
    · subst a
      have hnmem := (List.nodup_cons.mp hn).1
      have hfilter := filterDeleteAbsent p l hnmem
      have hpd : decide (p ≠ p) = false := by simp
      rw [List.filter_cons]
      simp only [hpd, Bool.false_eq_true, if_false, hfilter, List.length_cons]
    · have htail : p ∈ l := by
        simpa [List.mem_cons, Ne.symm e] using hp
      have hi := ih (List.nodup_cons.mp hn).2 htail
      simp [List.filter, e]
      omega

theorem deleteListBridge [DecidableEq R] (D : R → Prop) (p : R)
    (l : List R) (k : Nat) (hn : l.Nodup) (hd : ∀ x, x ∈ l ↔ D x)
    (hl : l.length = k+1) (hp : D p) :
    let A := l.filter (fun x => decide (x ≠ p))
    A.Nodup ∧ (∀ x, x ∈ A ↔ Deleted D p x) ∧ A.length = k := by
  dsimp
  refine ⟨List.Pairwise.filter _ hn, ?_, ?_⟩
  · intro x
    simp [Deleted, hd x]
  · change (l.filter (fun x => decide (x ≠ p))).length = k
    have h := filterDeleteLength p l hn ((hd p).mpr hp)
    rw [hl] at h
    exact Nat.add_right_cancel h

theorem reflectedMem (p x : R) (l : List R) :
    x ∈ l.map (fun y => p-y) ↔ p-x ∈ l := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have eq : p-x=y := by grind only []
    simpa [eq] using hy
  · intro h
    exact List.mem_map.mpr ⟨p-x,h,by grind only []⟩

theorem reflectedNodup (p : R) (l : List R) (hn : l.Nodup) :
    (l.map (fun y => p-y)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp hn).2⟩
    intro h
    have hm := (reflectedMem p (p-a) l).mp h
    have e : p-(p-a)=a := by grind only []
    rw [e] at hm
    exact (List.nodup_cons.mp hn).1 hm

/-- At an aligned hole the missing tally is one. Two distinct orbit
    partner sums are both outside S and its reflection, impossible.
    This proof needs no midpoint or inverse of two. -/
theorem alignedHoleFixed
    (D : R → Prop) (hU : DifferenceUnique D)
    (σ : R → R) (hCycle : ∀ x, σ (σ (σ x)) = x)
    (hClosed : ∀ x, D x → D (σ x))
    (hZero : ∀ x, x + σ x + σ (σ x) = 0)
    (p : R) (hp : D p)
    (hHole : ¬ FourSum (Deleted D p) p)
    (S : R → Bool) (hS : ∀ x, S x = true ↔ PairSum (Deleted D p) x)
    (l : List R) (hall : ∀ x : R, x ∈ l)
    (hcard : tally S l + tally (fun x => S (p-x)) l + 1 = l.length) :
    σ p = p := by
  by_cases he : σ p = p
  · exact he
  · exfalso
    have hqr : σ p ≠ σ (σ p) := by
      intro h
      have h' := congrArg σ h
      rw [hCycle p] at h'
      exact he (h.trans h')
    have hdisj : ∀ x, S x = true → S (p-x) = false := by
      intro x hx
      cases hy : S (p-x) with
      | false => rfl
      | true =>
        exact False.elim (holeDisjoint hHole ((hS x).mp hx) ((hS (p-x)).mp hy))
    have hpart := tallyPartition S (fun x => S (p-x)) l (fun x _ hx => hdisj x hx)
    have hmissing : tally (fun x => !(S x || S (p-x))) l = 1 := by omega
    have hq : D (σ p) := hClosed p hp
    have hr : D (σ (σ p)) := hClosed (σ p) hq
    have hx : S (p+σ p) = false := by
      cases h : S (p+σ p) with
      | false => rfl
      | true =>
        exact False.elim (sumDeletedExcluded D hU p (σ p) hp hq ((hS (p+σ p)).mp h))
    have hy : S (p+σ (σ p)) = false := by
      cases h : S (p+σ (σ p)) with
      | false => rfl
      | true =>
        exact False.elim (sumDeletedExcluded D hU p (σ (σ p)) hp hr ((hS (p+σ (σ p))).mp h))
    have hz := hZero p
    have hxy : p-(p+σ p)=p+σ (σ p) := by grind only []
    have hyx : p-(p+σ (σ p))=p+σ p := by grind only []
    have hne : p+σ p ≠ p+σ (σ p) := by
      intro h
      apply hqr
      grind only []
    have hxm : (!(S (p+σ p) || S (p-(p+σ p)))) = true := by
      simp [hx,hxy,hy]
    have hym : (!(S (p+σ (σ p)) || S (p-(p+σ (σ p))))) = true := by
      simp [hy,hyx,hx]
    have htwo := tallyTwo (fun x => !(S x || S (p-x))) l (p+σ p) (p+σ (σ p))
      (hall _) (hall _) hne hxm hym
    omega

/-- Pair-sum size and reflection cardinality from actual finite enumerations. -/
theorem skewCardFromLists
    (D : R → Prop) (p : R) (k : Nat) (hp : D p)
    (hU : DifferenceUnique D) (Dlist Glist : List R)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ x, x ∈ Dlist ↔ D x)
    (gn : Glist.Nodup) (gs : Glist.length=k*k+k+1)
    (hall : ∀ x : R, x ∈ Glist)
    (S : R → Bool) (hS : ∀ x, S x = true ↔ PairSum (Deleted D p) x) :
    tally S Glist + tally (fun x => S (p-x)) Glist + 1 = Glist.length := by
  classical
  let A := Dlist.filter (fun x => decide (x ≠ p))
  have hA := deleteListBridge D p Dlist k dn hd ds hp
  change A.Nodup ∧ (∀ x, x ∈ A ↔ Deleted D p x) ∧ A.length=k at hA
  obtain ⟨an,am,ak⟩ := hA
  let L := pairSums A
  have ln : L.Nodup := pairSumsNodup D hU A an (fun x hx => ((am x).mp hx).1)
  have lm : ∀ x : R, x ∈ L ↔ PairSum (Deleted D p) x := by
    intro x
    constructor
    · intro hx
      obtain ⟨a,b,ha,hb,e⟩ := (memPairSums A x).mp hx
      exact ⟨a,b,(am a).mp ha,(am b).mp hb,e⟩
    · rintro ⟨a,b,ha,hb,e⟩
      exact (memPairSums A x).mpr ⟨a,b,(am a).mpr ha,(am b).mpr hb,e⟩
  have hL : 2*L.length=k*(k+1) := by
    simpa [L,ak] using pairSumsLength A
  have hT : tally S Glist=L.length :=
    tallyEqNodupLength S Glist L gn ln hall (fun x => (hS x).trans (lm x).symm)
  have hR : tally (fun x => S (p-x)) Glist=L.length := by
    have e := tallyEqNodupLength (fun x => S (p-x)) Glist (L.map (fun x => p-x))
      gn (reflectedNodup p L ln) hall
      (fun x => ((hS (p-x)).trans (lm (p-x)).symm).trans (reflectedMem p x L).symm)
    simpa using e
  rw [hT,hR,gs]
  have e : k*(k+1)=k*k+k := by simp [Nat.mul_add]
  omega

/-- For k≥6, every hypothetical hole is aligned and the deleted
element is fixed by the Hall orbit map. The finite cardinality
hypotheses now derive skew cardinality, rather than assume it. -/
theorem holeAlignedAndFixed
    (D : R → Prop) (σ : R → R)
    (p t : R) (k : Nat) (Dlist Glist : List R)
    (hk : 6 ≤ k) (hp : D p) (hu : DifferenceUnique D)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ a : R, a ∈ Dlist ↔ D a)
    (gn : Glist.Nodup) (gs : Glist.length=k*k+k+1)
    (hall : ∀ x : R, x ∈ Glist)
    (cover : ∀ x : R, x ≠ 0 → ∃ b e : R, D b ∧ D e ∧ x=b-e)
    (hCycle : ∀ x, σ (σ (σ x)) = x)
    (hClosed : ∀ x, D x → D (σ x))
    (hZero : ∀ x, x + σ x + σ (σ x) = 0)
    (hh : ¬ FourSum (Deleted D p) t) : t=p ∧ σ p=p := by
  classical
  have ht := holeAlignsAtDeleted D σ p t k Dlist hk hp hu dn ds hd cover hCycle hClosed hZero hh
  have hpHole : ¬ FourSum (Deleted D p) p := by simpa [ht] using hh
  let S : R → Bool := fun x => decide (PairSum (Deleted D p) x)
  have hS : ∀ x, S x = true ↔ PairSum (Deleted D p) x := by intro x; simp [S]
  have hcard := skewCardFromLists D p k hp hu Dlist Glist dn ds hd gn gs hall S hS
  exact ⟨ht,alignedHoleFixed D hu σ hCycle hClosed hZero p hp hpHole S hS Glist hall hcard⟩

theorem fixedTripleZero (σ : R → R) (p : R)
    (hz : ∀ x, x + σ x + σ (σ x) = 0) (hf : σ p=p) :
    p+p+p=0 := by simpa [hf] using hz p

#print axioms fixedTripleZero
#print axioms FourfoldStructural.tallyEqFilterLength
#print axioms FourfoldStructural.tallyEqNodupLength
#print axioms pairSumsLength
#print axioms memPairSums
#print axioms mapAddNodup
#print axioms nodupAppendAux
#print axioms pairSumsNodup
#print axioms filterDeleteAbsent
#print axioms filterDeleteLength
#print axioms deleteListBridge
#print axioms reflectedMem
#print axioms reflectedNodup
#print axioms alignedHoleFixed
#print axioms skewCardFromLists
#print axioms holeAlignedAndFixed
end FourfoldFixedness

namespace FourfoldFixedness
open scoped Fin.NatCast

def hallMulFin (k : Nat) [NeZero (k*k+k+1)] (x : Fin (k*k+k+1)) : Fin (k*k+k+1) :=
  Fin.ofNat (k*k+k+1) k * x

theorem hallPolyFin (k : Nat) [NeZero (k*k+k+1)] :
    (1 : Fin (k*k+k+1)) + Fin.ofNat (k*k+k+1) k + Fin.ofNat (k*k+k+1) k * Fin.ofNat (k*k+k+1) k = 0 := by
  change (1 : Fin (k*k+k+1)) + (k : Fin (k*k+k+1)) + (k : Fin (k*k+k+1))*(k : Fin (k*k+k+1)) = 0
  have h : ((k*k+k+1 : Nat) : Fin (k*k+k+1)) = 0 :=
    (Lean.Grind.IsCharP.natCast_eq_zero_iff (α := Fin (k*k+k+1)) (k*k+k+1) (k*k+k+1)).mpr (Nat.mod_self _)
  rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_add,
    Lean.Grind.Semiring.natCast_mul, Lean.Grind.Semiring.natCast_one] at h
  grind only []

theorem hallCubeFin (k : Nat) [NeZero (k*k+k+1)] :
    Fin.ofNat (k*k+k+1) k * Fin.ofNat (k*k+k+1) k * Fin.ofNat (k*k+k+1) k = 1 := by
  have h := congrArg (fun z : Fin (k*k+k+1) => z*(Fin.ofNat (k*k+k+1) k-1)) (hallPolyFin k)
  grind only []

theorem hallCycleFin (k : Nat) [NeZero (k*k+k+1)] : ∀ x : Fin (k*k+k+1), hallMulFin k (hallMulFin k (hallMulFin k x))=x := by
  intro x
  simp only [hallMulFin]
  calc
    _ = (Fin.ofNat (k*k+k+1) k * Fin.ofNat (k*k+k+1) k * Fin.ofNat (k*k+k+1) k)*x := by grind only []
    _ = x := by rw [hallCubeFin k]; grind only []

theorem hallZeroFin (k : Nat) [NeZero (k*k+k+1)] : ∀ x : Fin (k*k+k+1), x+hallMulFin k x+hallMulFin k (hallMulFin k x)=0 := by
  intro x
  simp only [hallMulFin]
  calc
    _ = ((1 : Fin (k*k+k+1)) + Fin.ofNat (k*k+k+1) k + Fin.ofNat (k*k+k+1) k * Fin.ofNat (k*k+k+1) k)*x := by grind only []
    _ = 0 := by rw [hallPolyFin k]; grind only []
end FourfoldFixedness

namespace FourfoldConcrete
open Lean.Grind
open FourfoldStructural FourfoldBridge FourfoldFixedness

local instance modulusNeZero (k : Nat) : NeZero (k*k+k+1) := ⟨by omega⟩

/-- In the actual cyclic residue type, once Hall closure holds, an aligned
    hole is precisely the deleted residue and is fixed by multiplication by k.
    The ambient enumeration and orbit polynomial are derived in core Lean. -/
theorem holeAlignedAndFixedFin (k : Nat)
    (D : Fin (k*k+k+1) → Prop) (p t : Fin (k*k+k+1))
    (Dlist : List (Fin (k*k+k+1)))
    (hk : 6 ≤ k) (hp : D p) (hu : DifferenceUnique D)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ a, a ∈ Dlist ↔ D a)
    (cover : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, D b ∧ D e ∧ x=b-e)
    (hClosed : ∀ x, D x → D (Fin.ofNat (k*k+k+1) k * x))
    (hh : ¬ FourSum (Deleted D p) t) :
    t=p ∧ Fin.ofNat (k*k+k+1) k * p=p := by
  let σ := hallMulFin k
  let Glist := List.finRange (k*k+k+1)
  have gn : Glist.Nodup := List.nodup_finRange _
  have gs : Glist.length=k*k+k+1 := by simp [Glist]
  have hall : ∀ x : Fin (k*k+k+1), x ∈ Glist := by intro x; simp [Glist]
  have hc : ∀ x, σ (σ (σ x))=x := hallCycleFin k
  have hz : ∀ x, x+σ x+σ (σ x)=0 := hallZeroFin k
  exact holeAlignedAndFixed D σ p t k Dlist Glist hk hp hu dn ds hd gn gs hall cover hc hClosed hz hh

theorem fixedTripleZeroFin (k : Nat) (p : Fin (k*k+k+1))
    (hf : Fin.ofNat (k*k+k+1) k * p=p) : p+p+p=0 := by
  exact fixedTripleZero (hallMulFin k) p (hallZeroFin k) hf

#print axioms FourfoldFixedness.hallPolyFin
#print axioms FourfoldFixedness.hallCubeFin
#print axioms FourfoldFixedness.hallCycleFin
#print axioms FourfoldFixedness.hallZeroFin
#print axioms holeAlignedAndFixedFin
#print axioms fixedTripleZeroFin
end FourfoldConcrete

namespace FourfoldConcrete
theorem fixedValAlternatives (v : Nat) [NeZero v] (p : Fin v)
    (h : p+p+p=0) :
    p.val=0 ∨ 3*p.val=v ∨ 3*p.val=2*v := by
  have hm : ((p.val+p.val)+p.val)%v=0 := by
    have hh := congrArg Fin.val h
    simp only [Fin.val_add, Fin.val_zero] at hh
    rw [Nat.add_mod (p.val+p.val) p.val v, Nat.mod_eq_of_lt p.isLt]
    exact hh
  have hd : v ∣ 3*p.val := by
    apply Nat.dvd_of_mod_eq_zero
    have e : 3*p.val=p.val+p.val+p.val := by omega
    rw [e]
    exact hm
  obtain ⟨j,hj⟩ := hd
  have hlt : 3*p.val < 3*v := by omega
  have hjlt : j < 3 := by
    by_cases h : j < 3
    · exact h
    · have hge : 3 ≤ j := by omega
      have hx := Nat.mul_le_mul_left v hge
      rw [← hj] at hx
      omega
  have hjcases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hjcases with h0 | h1 | h2
  · left; rw [h0] at hj; simp at hj; omega
  · right; left; simpa [h1] using hj
  · right; right; rw [h2] at hj; omega

theorem fixedZeroWhenNotThree (v : Nat) [NeZero v] (p : Fin v)
    (hv : v % 3 ≠ 0) (h : p+p+p=0) : p=0 := by
  rcases fixedValAlternatives v p h with h0 | h1 | h2
  · apply Fin.ext
    simpa only [Fin.val_zero] using h0
  · omega
  · omega

theorem fixedThirdsWhenThree (v : Nat) [NeZero v] (p : Fin v)
    (hv : v % 3 = 0) (h : p+p+p=0) :
    p.val=0 ∨ p.val=v/3 ∨ p.val=2*(v/3) := by
  rcases fixedValAlternatives v p h with h0 | h1 | h2
  · exact Or.inl h0
  · right; left; omega
  · right; right; omega

theorem modulusNotThreeOfKZeroOrTwo (k : Nat)
    (hk : k%3=0 ∨ k%3=2) : (k*k+k+1)%3≠0 := by
  rcases hk with h | h
  · rw [Nat.add_mod (k*k+k) 1 3, Nat.add_mod (k*k) k 3, Nat.mul_mod k k 3, h]
    decide
  · rw [Nat.add_mod (k*k+k) 1 3, Nat.add_mod (k*k) k 3, Nat.mul_mod k k 3, h]
    decide

#print axioms fixedValAlternatives
#print axioms fixedZeroWhenNotThree
#print axioms fixedThirdsWhenThree
#print axioms modulusNotThreeOfKZeroOrTwo
end FourfoldConcrete

namespace FourfoldOrbits
variable {v : Nat}

def Rep (σ : Fin v → Fin v) (x : Fin v) : Prop :=
  x.val < (σ x).val ∧ x.val < (σ (σ x)).val

instance (σ : Fin v → Fin v) : DecidablePred (Rep σ) := fun x => by
  unfold Rep
  infer_instance

theorem cycleInjective (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x)) = x) :
    ∀ a b, σ a = σ b → a=b := by
  intro a b h
  exact (hc a).symm.trans ((congrArg (fun y => σ (σ y)) h).trans (hc b))

theorem nonfixedDistinct (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x)) = x)
    (x : Fin v) (hn : σ x ≠ x) :
    x ≠ σ x ∧ x ≠ σ (σ x) ∧ σ x ≠ σ (σ x) := by
  have h01 : x ≠ σ x := fun h => hn h.symm
  have h02 : x ≠ σ (σ x) := by
    intro h
    have hh := congrArg σ h
    rw [hc x] at hh
    exact hn hh
  have h12 : σ x ≠ σ (σ x) := by
    intro h
    exact h01 (cycleInjective σ hc x (σ x) h)
  exact ⟨h01,h02,h12⟩

theorem orbitExhaustive (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x)) = x)
    (x : Fin v) :
    σ x=x ∨ Rep σ x ∨ Rep σ (σ x) ∨ Rep σ (σ (σ x)) := by
  by_cases hf : σ x=x
  · exact Or.inl hf
  · obtain ⟨h01,h02,h12⟩ := nonfixedDistinct σ hc x hf
    have n01 : x.val ≠ (σ x).val := fun h => h01 (Fin.ext h)
    have n02 : x.val ≠ (σ (σ x)).val := fun h => h02 (Fin.ext h)
    have n12 : (σ x).val ≠ (σ (σ x)).val := fun h => h12 (Fin.ext h)
    have h4 : σ (σ (σ (σ x))) = σ x := congrArg σ (hc x)
    by_cases ha : x.val < (σ x).val
    · by_cases hb : x.val < (σ (σ x)).val
      · exact Or.inr (Or.inl ⟨ha,hb⟩)
      · have h20 : (σ (σ x)).val < x.val := by omega
        have h21 : (σ (σ x)).val < (σ x).val := by omega
        exact Or.inr (Or.inr (Or.inr (by simpa [Rep,hc x,h4] using And.intro h20 h21)))
    · by_cases hb : (σ x).val < (σ (σ x)).val
      · have h10 : (σ x).val < x.val := by omega
        exact Or.inr (Or.inr (Or.inl (by simpa [Rep,hc x] using And.intro hb h10)))
      · have h20 : (σ (σ x)).val < x.val := by omega
        have h21 : (σ (σ x)).val < (σ x).val := by omega
        exact Or.inr (Or.inr (Or.inr (by simpa [Rep,hc x,h4] using And.intro h20 h21)))

theorem repNotFixed (σ : Fin v → Fin v) (x : Fin v) (hr : Rep σ x) :
    σ x ≠ x := by
  intro h
  have hh := hr.1
  rw [h] at hh
  omega

theorem repNextNotRep (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x))=x)
    (x : Fin v) (hr : Rep σ x) : ¬ Rep σ (σ x) := by
  intro hs
  have h1 := hr.1
  have h2 := hs.2
  rw [hc x] at h2
  omega

theorem repNext2NotRep (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x))=x)
    (x : Fin v) (hr : Rep σ x) : ¬ Rep σ (σ (σ x)) := by
  intro hs
  have h1 := hr.2
  have h2 := hs.1
  rw [hc x] at h2
  omega

theorem repNextNotFixed (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x))=x)
    (x : Fin v) (hr : Rep σ x) : σ (σ x) ≠ σ x := by
  intro h
  exact repNotFixed σ x hr (cycleInjective σ hc (σ x) x h)

theorem repNext2NotFixed (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x))=x)
    (x : Fin v) (hr : Rep σ x) : σ (σ (σ x)) ≠ σ (σ x) := by
  intro h
  have he : x=σ (σ x) := (hc x).symm.trans h
  have hv := congrArg Fin.val he
  have hh := hr.2
  omega

theorem repNextDisjointNext2 (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x))=x)
    (a b : Fin v) (ha : Rep σ a) (hb : Rep σ b) : σ a ≠ σ (σ b) := by
  intro h
  have e : a=σ b := cycleInjective σ hc a (σ b) h
  exact repNextNotRep σ hc b hb (e ▸ ha)

theorem nodupMapInjective' {α β : Type} (f : α → β)
    (hf : ∀ a b, f a = f b → a=b) (l : List α) (hn : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      have hba : b=a := hf b a he
      exact hh.1 (hba ▸ hb)
    · exact ih hh.2

def fixedList (σ : Fin v → Fin v) (Dlist : List (Fin v)) :=
  Dlist.filter (fun x => decide (σ x=x))
def repList (σ : Fin v → Fin v) (Dlist : List (Fin v)) :=
  Dlist.filter (fun x => decide (Rep σ x))
def orbitList (σ : Fin v → Fin v) (Dlist : List (Fin v)) :=
  fixedList σ Dlist ++ (repList σ Dlist ++ ((repList σ Dlist).map σ ++
    (repList σ Dlist).map (fun y => σ (σ y))))

theorem memFixedList (σ : Fin v → Fin v) (Dlist : List (Fin v)) (x : Fin v) :
    x ∈ fixedList σ Dlist ↔ x∈Dlist ∧ σ x=x := by simp [fixedList]
theorem memRepList (σ : Fin v → Fin v) (Dlist : List (Fin v)) (x : Fin v) :
    x ∈ repList σ Dlist ↔ x∈Dlist ∧ Rep σ x := by simp [repList]

theorem orbitListMem (σ : Fin v → Fin v)
    (hc : ∀ x, σ (σ (σ x)) = x) (Dlist : List (Fin v))
    (hD : ∀ x, x ∈ Dlist → σ x ∈ Dlist) (x : Fin v) :
    x ∈ Dlist ↔ x ∈ orbitList σ Dlist := by
  let F := fixedList σ Dlist
  let R := repList σ Dlist
  change x ∈ Dlist ↔ x ∈ F ++ (R ++ (R.map σ ++ R.map (fun y => σ (σ y))))
  have hF (y : Fin v) : y ∈ F ↔ y∈Dlist ∧ σ y=y := memFixedList σ Dlist y
  have hR (y : Fin v) : y ∈ R ↔ y∈Dlist ∧ Rep σ y := memRepList σ Dlist y
  constructor
  · intro hx
    have hx1 := hD x hx
    have hx2 := hD (σ x) hx1
    rcases orbitExhaustive σ hc x with hf | hr | hr1 | hr2
    · have hm := (hF x).mpr ⟨hx,hf⟩
      exact List.mem_append.mpr (Or.inl hm)
    · have hm := (hR x).mpr ⟨hx,hr⟩
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hm)))
    · have hm : x ∈ R.map (fun y => σ (σ y)) :=
        List.mem_map.mpr ⟨σ x,(hR (σ x)).mpr ⟨hx1,hr1⟩,hc x⟩
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm)))))
    · have hm : x ∈ R.map σ :=
        List.mem_map.mpr ⟨σ (σ x),(hR (σ (σ x))).mpr ⟨hx2,hr2⟩,hc x⟩
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hm)))))
  · intro hx
    simp only [List.mem_append] at hx
    rcases hx with hf | hr | hr1 | hr2
    · exact ((hF x).mp hf).1
    · exact ((hR x).mp hr).1
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hr1
      exact he ▸ hD y ((hR y).mp hy).1
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hr2
      exact he ▸ hD (σ y) (hD y ((hR y).mp hy).1)

theorem orbitListNodup (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x))=x)
    (Dlist : List (Fin v)) (dn : Dlist.Nodup) : (orbitList σ Dlist).Nodup := by
  let F := fixedList σ Dlist
  let R := repList σ Dlist
  let R1 := R.map σ
  let R2 := R.map (fun y => σ (σ y))
  change (F ++ (R ++ (R1 ++ R2))).Nodup
  have fn : F.Nodup := List.Pairwise.filter _ dn
  have rn : R.Nodup := List.Pairwise.filter _ dn
  have r1n : R1.Nodup := nodupMapInjective' σ (cycleInjective σ hc) R rn
  have r2n : R2.Nodup := nodupMapInjective' (fun y => σ (σ y))
    (fun a b h => cycleInjective σ hc a b (cycleInjective σ hc (σ a) (σ b) h)) R rn
  have hf (x : Fin v) (hx : x∈F) : σ x=x := ((memFixedList σ Dlist x).mp hx).2
  have hr (x : Fin v) (hx : x∈R) : Rep σ x := ((memRepList σ Dlist x).mp hx).2
  have hFR : ∀ x, x∈F → x∉R := by
    intro x hx hy
    exact repNotFixed σ x (hr x hy) (hf x hx)
  have hF1 : ∀ x, x∈F → x∉R1 := by
    intro x hx hy
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hy
    have h := hf x hx
    rw [←he] at h
    exact repNextNotFixed σ hc a (hr a ha) h
  have hF2 : ∀ x, x∈F → x∉R2 := by
    intro x hx hy
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hy
    have h := hf x hx
    rw [←he] at h
    exact repNext2NotFixed σ hc a (hr a ha) h
  have hR1 : ∀ x, x∈R → x∉R1 := by
    intro x hx hy
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hy
    have h := hr x hx
    rw [←he] at h
    exact repNextNotRep σ hc a (hr a ha) h
  have hR2 : ∀ x, x∈R → x∉R2 := by
    intro x hx hy
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hy
    have h := hr x hx
    rw [←he] at h
    exact repNext2NotRep σ hc a (hr a ha) h
  have h12 : ∀ x, x∈R1 → x∉R2 := by
    intro x hx hy
    obtain ⟨a,ha,e1⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,e2⟩ := List.mem_map.mp hy
    exact repNextDisjointNext2 σ hc a b (hr a ha) (hr b hb) (e1.trans e2.symm)
  have n12 := FourfoldFixedness.nodupAppendAux R1 R2 r1n r2n h12
  have nR := FourfoldFixedness.nodupAppendAux R (R1++R2) rn n12 (by
    intro x hx hy
    rcases List.mem_append.mp hy with h | h
    · exact hR1 x hx h
    · exact hR2 x hx h)
  exact FourfoldFixedness.nodupAppendAux F (R++(R1++R2)) fn nR (by
    intro x hx hy
    rcases List.mem_append.mp hy with h | h
    · exact hFR x hx h
    · rcases List.mem_append.mp h with h1 | h2
      · exact hF1 x hx h1
      · exact hF2 x hx h2)

theorem orbitCount (σ : Fin v → Fin v) (hc : ∀ x, σ (σ (σ x))=x)
    (Dlist : List (Fin v)) (dn : Dlist.Nodup)
    (hD : ∀ x, x∈Dlist → σ x∈Dlist) :
    Dlist.length = (fixedList σ Dlist).length+3*(repList σ Dlist).length := by
  have en := orbitListNodup σ hc Dlist dn
  have hDE : Dlist ⊆ orbitList σ Dlist := fun x hx => (orbitListMem σ hc Dlist hD x).mp hx
  have hED : orbitList σ Dlist ⊆ Dlist := fun x hx => (orbitListMem σ hc Dlist hD x).mpr hx
  have heq := Nat.le_antisymm (dn.length_le_of_subset hDE) (en.length_le_of_subset hED)
  rw [heq]
  simp only [orbitList,List.length_append,List.length_map]
  omega

#print axioms cycleInjective
#print axioms nonfixedDistinct
#print axioms orbitExhaustive
#print axioms repNotFixed
#print axioms repNextNotRep
#print axioms repNext2NotRep
#print axioms repNextNotFixed
#print axioms repNext2NotFixed
#print axioms repNextDisjointNext2
#print axioms nodupMapInjective'
#print axioms memFixedList
#print axioms memRepList
#print axioms orbitListMem
#print axioms orbitListNodup
#print axioms orbitCount
end FourfoldOrbits

namespace FourfoldOrbits

variable {R : Type} [Lean.Grind.CommRing R]

def listTotal : List R → R
  | [] => 0
  | a::l => a+listTotal l

theorem listTotalPerm {l m : List R} (h : l.Perm m) :
    listTotal l=listTotal m := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [listTotal,ih]
  | swap a b l => simp only [listTotal]; grind only []
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listTotalAppend (l m : List R) :
    listTotal (l++m)=listTotal l+listTotal m := by
  induction l with
  | nil => simp only [List.nil_append,listTotal]; grind only []
  | cons a l ih =>
    simp only [List.cons_append,listTotal,ih]
    grind only []

theorem tripleTotal (σ : R → R) (hz : ∀ x, x+σ x+σ (σ x)=0) (l : List R) :
    listTotal l + listTotal (l.map σ) + listTotal (l.map (fun x => σ (σ x)))=0 := by
  induction l with
  | nil => simp only [List.map_nil,listTotal]; grind only []
  | cons a l ih =>
    simp only [List.map_cons,listTotal]
    have h := hz a
    grind only []

end FourfoldOrbits

namespace FourfoldOrbits

theorem fixedTotalEq (v : Nat) [NeZero v] (σ : Fin v → Fin v)
    (hc : ∀ x, σ (σ (σ x))=x) (hz : ∀ x, x+σ x+σ (σ x)=0)
    (Dlist : List (Fin v)) (dn : Dlist.Nodup)
    (hD : ∀ x, x∈Dlist → σ x∈Dlist) :
    listTotal Dlist=listTotal (fixedList σ Dlist) := by
  have en := orbitListNodup σ hc Dlist dn
  have hp : Dlist.Perm (orbitList σ Dlist) :=
    (List.perm_ext_iff_of_nodup dn en).mpr (orbitListMem σ hc Dlist hD)
  rw [listTotalPerm hp]
  simp only [orbitList,listTotalAppend]
  have h := tripleTotal σ hz (repList σ Dlist)
  grind only []

#print axioms listTotalPerm
#print axioms listTotalAppend
#print axioms tripleTotal
#print axioms fixedTotalEq
end FourfoldOrbits

namespace FourfoldConcrete
open FourfoldStructural FourfoldBridge FourfoldFixedness FourfoldOrbits
local instance modulusNeZeroOrbit (k : Nat) : NeZero (k*k+k+1) := ⟨by omega⟩

theorem fixedCountModFin (k : Nat) (Dlist : List (Fin (k*k+k+1)))
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hc : ∀ x, x∈Dlist → hallMulFin k x∈Dlist) :
    (fixedList (hallMulFin k) Dlist).length%3=(k+1)%3 := by
  have h := orbitCount (hallMulFin k) (hallCycleFin k) Dlist dn hc
  omega

theorem fixedFilterLengthLeOneFin (k : Nat)
    (Dlist : List (Fin (k*k+k+1))) (dn : Dlist.Nodup)
    (hkmod : k%3=0 ∨ k%3=2) :
    (fixedList (hallMulFin k) Dlist).length ≤ 1 := by
  let F := fixedList (hallMulFin k) Dlist
  have fn : F.Nodup := List.Pairwise.filter _ dn
  have sub : F ⊆ [0] := by
    intro x hx
    have hf : hallMulFin k x = x := ((memFixedList (hallMulFin k) Dlist x).mp hx).2
    have hz := fixedTripleZero (hallMulFin k) x (hallZeroFin k) hf
    have hzero := fixedZeroWhenNotThree (k*k+k+1) x
      (modulusNotThreeOfKZeroOrTwo k hkmod) hz
    simp [hzero]
  change F.length ≤ 1
  simpa using fn.length_le_of_subset sub

theorem fixedFilterZeroOfKTwoFin (k : Nat)
    (Dlist : List (Fin (k*k+k+1))) (dn : Dlist.Nodup)
    (ds : Dlist.length=k+1) (hkmod : k%3=2)
    (hc : ∀ x, x∈Dlist → hallMulFin k x∈Dlist) :
    (fixedList (hallMulFin k) Dlist).length = 0 := by
  have hle := fixedFilterLengthLeOneFin k Dlist dn (Or.inr hkmod)
  have hmod := fixedCountModFin k Dlist dn ds hc
  omega

theorem fixedFilterOneOfKZeroFin (k : Nat)
    (Dlist : List (Fin (k*k+k+1))) (dn : Dlist.Nodup)
    (ds : Dlist.length=k+1) (hkmod : k%3=0)
    (hc : ∀ x, x∈Dlist → hallMulFin k x∈Dlist) :
    (fixedList (hallMulFin k) Dlist).length = 1 := by
  have hle := fixedFilterLengthLeOneFin k Dlist dn (Or.inl hkmod)
  have hmod := fixedCountModFin k Dlist dn ds hc
  omega

/-- Complete coverage in the residue k ≡ 2 mod 3, under actual
    multiplication-by-k Hall closure. No orbit count is assumed. -/
theorem fourfoldCoverageOfKTwoFin (k : Nat)
    (D : Fin (k*k+k+1) → Prop) (p : Fin (k*k+k+1))
    (Dlist : List (Fin (k*k+k+1)))
    (hk : 6 ≤ k) (hkmod : k%3=2) (hp : D p) (hu : DifferenceUnique D)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ a, a ∈ Dlist ↔ D a)
    (cover : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, D b ∧ D e ∧ x=b-e)
    (hClosed : ∀ x, D x → D (Fin.ofNat (k*k+k+1) k * x)) :
    ∀ t : Fin (k*k+k+1), FourSum (Deleted D p) t := by
  classical
  have hc : ∀ x, x∈Dlist → hallMulFin k x∈Dlist := by
    intro x hx
    exact (hd _).mpr (hClosed x ((hd x).mp hx))
  have hF := fixedFilterZeroOfKTwoFin k Dlist dn ds hkmod hc
  intro t
  by_cases hh : FourSum (Deleted D p) t
  · exact hh
  · exfalso
    have h := holeAlignedAndFixedFin k D p t Dlist hk hp hu dn ds hd cover hClosed hh
    have hpF : p∈fixedList (hallMulFin k) Dlist :=
      (memFixedList (hallMulFin k) Dlist p).mpr ⟨(hd p).mpr hp,h.2⟩
    have hpos := List.length_pos_of_mem hpF
    omega

theorem fixedListThirdsBound (v : Nat) [NeZero v] (F : List (Fin v))
    (hn : F.Nodup) (hv : v%3=0)
    (hzero : ∀ x, x∈F → x+x+x=0) : F.length≤3 := by
  have fn : (F.map Fin.val).Nodup :=
    nodupMapInjective' Fin.val (fun a b h => Fin.ext h) F hn
  have hsub : F.map Fin.val ⊆ [0,v/3,2*(v/3)] := by
    intro y hy
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hy
    rcases fixedThirdsWhenThree v x hv (hzero x hx) with h0 | h1 | h2
    · rw [←he,h0]; simp
    · rw [←he,h1]; simp
    · rw [←he,h2]; simp
  simpa using fn.length_le_of_subset hsub

theorem modulusThreeOfKOne (k : Nat) (hk : k%3=1) : (k*k+k+1)%3=0 := by
  rw [Nat.add_mod (k*k+k) 1 3, Nat.add_mod (k*k) k 3, Nat.mul_mod k k 3, hk]

theorem fixedFilterTwoOfKOneFin (k : Nat)
    (Dlist : List (Fin (k*k+k+1))) (dn : Dlist.Nodup)
    (ds : Dlist.length=k+1) (hkmod : k%3=1)
    (hc : ∀ x, x∈Dlist → hallMulFin k x∈Dlist) :
    (fixedList (hallMulFin k) Dlist).length = 2 := by
  let F := fixedList (hallMulFin k) Dlist
  have fn : F.Nodup := List.Pairwise.filter _ dn
  have hz : ∀ x, x∈F → x+x+x=0 := by
    intro x hx
    exact fixedTripleZero (hallMulFin k) x (hallZeroFin k)
      ((memFixedList (hallMulFin k) Dlist x).mp hx).2
  have hb := fixedListThirdsBound (k*k+k+1) F fn (modulusThreeOfKOne k hkmod) hz
  have hm := fixedCountModFin k Dlist dn ds hc
  change F.length%3=(k+1)%3 at hm
  change F.length=2
  omega

theorem distinctZeroSumThirds (v : Nat) [NeZero v] (a b : Fin v)
    (hv : v%3=0) (ha : a+a+a=0) (hb : b+b+b=0)
    (hne : a≠b) (hs : a+b=0) :
    (a.val=v/3 ∧ b.val=2*(v/3)) ∨ (a.val=2*(v/3) ∧ b.val=v/3) := by
  have hna : a.val≠0 := by
    intro h
    have h0 : a=0 := by apply Fin.ext; simpa only [Fin.val_zero] using h
    exact hne (by grind only [])
  have hnb : b.val≠0 := by
    intro h
    have h0 : b=0 := by apply Fin.ext; simpa only [Fin.val_zero] using h
    exact hne (by grind only [])
  rcases fixedThirdsWhenThree v a hv ha with h0 | h1 | h2
  · exact False.elim (hna h0)
  · rcases fixedThirdsWhenThree v b hv hb with g0 | g1 | g2
    · exact False.elim (hnb g0)
    · exact False.elim (hne (Fin.ext (h1.trans g1.symm)))
    · exact Or.inl ⟨h1,g2⟩
  · rcases fixedThirdsWhenThree v b hv hb with g0 | g1 | g2
    · exact False.elim (hnb g0)
    · exact Or.inr ⟨h2,g1⟩
    · exact False.elim (hne (Fin.ext (h2.trans g2.symm)))

theorem lengthTwoList {α : Type} (l : List α) (h : l.length=2) :
    ∃ a b, l=[a,b] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => exact ⟨a,b,rfl⟩
      | cons c l => simp at h

/-- If a Hall-closed D is explicitly centered, its two fixed members
    in k ≡ 1 mod 3 are the two nonzero third-residues. -/
theorem fixedPairThirdsOfKOneCentered (k : Nat)
    (Dlist : List (Fin (k*k+k+1))) (dn : Dlist.Nodup)
    (ds : Dlist.length=k+1) (hkmod : k%3=1)
    (hc : ∀ x, x∈Dlist → hallMulFin k x∈Dlist)
    (hcenter : listTotal Dlist=0) :
    ∃ a b : Fin (k*k+k+1),
      fixedList (hallMulFin k) Dlist=[a,b] ∧
      ((a.val=(k*k+k+1)/3 ∧ b.val=2*((k*k+k+1)/3)) ∨
       (a.val=2*((k*k+k+1)/3) ∧ b.val=(k*k+k+1)/3)) := by
  let F := fixedList (hallMulFin k) Dlist
  have fn : F.Nodup := List.Pairwise.filter _ dn
  have ftwo : F.length=2 := fixedFilterTwoOfKOneFin k Dlist dn ds hkmod hc
  obtain ⟨a,b,hab⟩ := lengthTwoList F ftwo
  have ht := fixedTotalEq (k*k+k+1) (hallMulFin k) (hallCycleFin k) (hallZeroFin k) Dlist dn hc
  have hft : listTotal F=0 := ht.symm.trans hcenter
  have haF : a∈F := by simp [hab]
  have hbF : b∈F := by simp [hab]
  have hfa := ((memFixedList (hallMulFin k) Dlist a).mp haF).2
  have hfb := ((memFixedList (hallMulFin k) Dlist b).mp hbF).2
  have ha := fixedTripleZero (hallMulFin k) a (hallZeroFin k) hfa
  have hb := fixedTripleZero (hallMulFin k) b (hallZeroFin k) hfb
  have hn : a≠b := by
    rw [hab] at fn
    simpa using fn
  have hs : a+b=0 := by
    rw [hab] at hft
    simp only [listTotal] at hft
    grind only []
  exact ⟨a,b,hab,distinctZeroSumThirds (k*k+k+1) a b (modulusThreeOfKOne k hkmod) ha hb hn hs⟩

#print axioms fixedCountModFin
#print axioms fixedFilterLengthLeOneFin
#print axioms fixedFilterZeroOfKTwoFin
#print axioms fixedFilterOneOfKZeroFin
#print axioms fourfoldCoverageOfKTwoFin
#print axioms fixedListThirdsBound
#print axioms modulusThreeOfKOne
#print axioms fixedFilterTwoOfKOneFin
#print axioms distinctZeroSumThirds
#print axioms lengthTwoList
#print axioms fixedPairThirdsOfKOneCentered
end FourfoldConcrete

namespace FourfoldConcrete
open FourfoldStructural FourfoldBridge FourfoldFixedness FourfoldOrbits
local instance modulusNeZeroClass (k : Nat) : NeZero (k*k+k+1) := ⟨by omega⟩

/-- Every hypothetical hole for k≥6 lies in one of the two precise
    residue branches of Section 1, under Hall closure and explicit centering. -/
theorem holeClassificationCenteredFin (k : Nat)
    (D : Fin (k*k+k+1) → Prop) (p t : Fin (k*k+k+1))
    (Dlist : List (Fin (k*k+k+1)))
    (hk : 6 ≤ k) (hp : D p) (hu : DifferenceUnique D)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ a, a ∈ Dlist ↔ D a)
    (cover : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, D b ∧ D e ∧ x=b-e)
    (hClosed : ∀ x, D x → D (Fin.ofNat (k*k+k+1) k * x))
    (hcenter : listTotal Dlist=0)
    (hh : ¬ FourSum (Deleted D p) t) :
    t=p ∧ ((k%3=0 ∧ p=0) ∨
      (k%3=1 ∧ (p.val=(k*k+k+1)/3 ∨ p.val=2*((k*k+k+1)/3)))) := by
  classical
  have h := holeAlignedAndFixedFin k D p t Dlist hk hp hu dn ds hd cover hClosed hh
  refine ⟨h.1,?_⟩
  by_cases h0 : k%3=0
  · exact Or.inl ⟨h0,fixedZeroWhenNotThree (k*k+k+1) p
      (modulusNotThreeOfKZeroOrTwo k (Or.inl h0)) (fixedTripleZeroFin k p h.2)⟩
  · by_cases h1 : k%3=1
    · have hc : ∀ x, x∈Dlist → hallMulFin k x∈Dlist := by
        intro x hx
        exact (hd _).mpr (hClosed x ((hd x).mp hx))
      obtain ⟨a,b,hab,halts⟩ := fixedPairThirdsOfKOneCentered k Dlist dn ds h1 hc hcenter
      have hpF : p∈fixedList (hallMulFin k) Dlist :=
        (memFixedList (hallMulFin k) Dlist p).mpr ⟨(hd p).mpr hp,h.2⟩
      rw [hab] at hpF
      have hpab : p=a ∨ p=b := by simpa using hpF
      right
      refine ⟨h1,?_⟩
      rcases hpab with hpa | hpb
      · rw [hpa]
        rcases halts with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1
      · rw [hpb]
        rcases halts with h | h
        · exact Or.inr h.2
        · exact Or.inl h.2
    · have h2 : k%3=2 := by omega
      exact False.elim (hh (fourfoldCoverageOfKTwoFin k D p Dlist hk h2 hp hu dn ds hd cover hClosed t))

#print axioms holeClassificationCenteredFin
end FourfoldConcrete


/- DRAFT: centering and translation from a numerical multiplier translate.
   Mac offline at construction; no kernel check for this extension yet. -/
namespace FourfoldOrbits
open scoped Fin.NatCast
variable {m : Nat} [NeZero m]

theorem totalMapAffine (a b : Fin m) (l : List (Fin m)) :
    listTotal (l.map (fun x => a*x+b)) = a*listTotal l + (l.length : Fin m)*b := by
  induction l with
  | nil =>
    change (0:Fin m)=a*0+((0:Nat):Fin m)*b
    rw [Lean.Grind.Semiring.natCast_zero] <;> grind only []
  | cons x xs ih =>
    change (a*x+b)+listTotal (xs.map (fun y => a*y+b)) =
      a*(x+listTotal xs)+((xs.length+1:Nat):Fin m)*b
    rw [ih, Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
    grind only []

theorem totalMapMulSub (a u : Fin m) (l : List (Fin m)) :
    listTotal (l.map (fun x => a*x-u)) = a*listTotal l - (l.length:Fin m)*u := by
  have hmap : l.map (fun x => a*x-u) = l.map (fun x => a*x+(-u)) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,ih]
      congr 1 <;> grind only []
  rw [hmap,totalMapAffine]
  grind only []

theorem totalMapSub (c : Fin m) (l : List (Fin m)) :
    listTotal (l.map (fun x => x-c)) = listTotal l - (l.length:Fin m)*c := by
  have hmap : l.map (fun x => x-c) = l.map (fun x => (1:Fin m)*x-c) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,ih]
      congr 1 <;> grind only []
  rw [hmap,totalMapMulSub]
  grind only []

#print axioms totalMapAffine
#print axioms totalMapMulSub
#print axioms totalMapSub
end FourfoldOrbits

namespace FourfoldCentering
open FourfoldOrbits FourfoldStructural FourfoldBridge
variable {R : Type} [Lean.Grind.CommRing R]

theorem affineInjective (a u : R) (hc : ∀ x : R, a*(a*(a*x))=x) :
    ∀ x y : R, a*x-u=a*y-u → x=y := by
  intro x y h
  have hmul : a*x=a*y := by grind only []
  exact (hc x).symm.trans ((congrArg (fun z : R => a*(a*z)) hmul).trans (hc y))

theorem affineMapPerm (D : R → Prop) (Dlist : List R) (a u : R)
    (hc : ∀ x : R, a*(a*(a*x))=x)
    (hn : Dlist.Nodup) (hd : ∀ x : R, x∈Dlist ↔ D x)
    (ha : ∀ y : R, D y ↔ ∃ x : R, D x ∧ a*x-u=y) :
    (Dlist.map (fun x => a*x-u)).Perm Dlist := by
  have hm : (Dlist.map (fun x => a*x-u)).Nodup :=
    nodupMapInjective' (fun x => a*x-u) (affineInjective a u hc) Dlist hn
  apply (List.perm_ext_iff_of_nodup hm hn).mpr
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := List.mem_map.mp hy
    exact (hd y).mpr ((ha y).mpr ⟨x,(hd x).mp hx,hxy⟩)
  · intro hy
    obtain ⟨x,hx,hxy⟩ := (ha y).mp ((hd y).mp hy)
    exact List.mem_map.mpr ⟨x,(hd x).mpr hx,hxy⟩

theorem centerInverse (a : R) (ha : 1+a+a*a=0) :
    (a+1)*(-a)=1 := by
  calc
    (a+1)*(-a) = -(a*a+a) := by grind only []
    _ = 1 := by grind only []

theorem centerSum (a s : R) (ha : 1+a+a*a=0) :
    (a+1)*(-a*s)=s := by
  calc
    (a+1)*(-a*s) = ((a+1)*(-a))*s := by grind only []
    _ = s := by rw [centerInverse a ha] <;> grind only []

theorem centerShift (a s u : R) (ha : 1+a+a*a=0)
    (hs : a*s-(a+1)*u=s) :
    (a-1)*(-a*s)=u := by
  have h : (a-1)*s=(a+1)*u := calc
    (a-1)*s=a*s-s := by grind only []
    _=(a+1)*u := by grind only []
  calc
    (a-1)*(-a*s)=(-a)*((a-1)*s) := by grind only []
    _=(-a)*((a+1)*u) := by rw [h]
    _=((a+1)*(-a))*u := by grind only []
    _=u := by rw [centerInverse a ha] <;> grind only []

theorem centerUnique (a s c : R) (ha : 1+a+a*a=0)
    (hc : (a+1)*c=s) : c = -a*s := by
  calc
    c = ((a+1)*(-a))*c := by rw [centerInverse a ha] <;> grind only []
    _ = (-a)*((a+1)*c) := by grind only []
    _ = -a*s := by rw [hc]

def translatePred (D : R → Prop) (c : R) : R → Prop := fun x => D (x+c)
def translateList (l : List R) (c : R) : List R := l.map (fun x => x-c)

theorem translateDifferenceUnique (D : R → Prop) (c : R)
    (hU : DifferenceUnique D) : DifferenceUnique (translatePred D c) := by
  intro a b u v ha hb hu hv hab huv heq
  have hab' : a+c ≠ b+c := by
    intro e
    exact hab (by grind only [])
  have huv' : u+c ≠ v+c := by
    intro e
    exact huv (by grind only [])
  have heq' : (a+c)-(b+c)=(u+c)-(v+c) := by grind only []
  obtain ⟨h₁,h₂⟩ := hU (a+c) (b+c) (u+c) (v+c) ha hb hu hv hab' huv' heq'
  exact ⟨by grind only [], by grind only []⟩

theorem translateCover (D : R → Prop) (c : R)
    (cover : ∀ x : R, x ≠ 0 → ∃ b e, D b ∧ D e ∧ x=b-e) :
    ∀ x : R, x ≠ 0 → ∃ b e, translatePred D c b ∧ translatePred D c e ∧ x=b-e := by
  intro x hx
  obtain ⟨b,e,hb,he,heq⟩ := cover x hx
  refine ⟨b-c,e-c,?_,?_,by grind only []⟩
  · change D ((b-c)+c)
    rw [show (b-c)+c=b by grind only []]
    exact hb
  · change D ((e-c)+c)
    rw [show (e-c)+c=e by grind only []]
    exact he

theorem translateListNodup (l : List R) (c : R) (hn : l.Nodup) :
    (translateList l c).Nodup :=
  nodupMapInjective' (fun x => x-c) (fun a b h => by grind only []) l hn

theorem translateListLength (l : List R) (c : R) :
    (translateList l c).length=l.length := by simp [translateList]

theorem translateListMem (D : R → Prop) (l : List R) (c : R)
    (hd : ∀ x, x ∈ l ↔ D x) :
    ∀ x, x ∈ translateList l c ↔ translatePred D c x := by
  intro x
  change x ∈ l.map (fun y => y-c) ↔ D (x+c)
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    have e : y=x+c := by grind only []
    rw [← e]
    exact (hd y).mp hy
  · intro hx
    exact List.mem_map.mpr ⟨x+c,(hd (x+c)).mpr hx,by grind only []⟩

theorem translateHole (D : R → Prop) (c p t : R)
    (hh : ¬ FourSum (Deleted D p) t) :
    ¬ FourSum (Deleted (translatePred D c) (p-c)) (t-(c+c+c+c)) := by
  intro h
  obtain ⟨a,b,u,v,ha,hb,hu,hv,heq⟩ := h
  have hA : Deleted D p (a+c) := ⟨ha.1, by
    intro e; apply ha.2; grind only []⟩
  have hB : Deleted D p (b+c) := ⟨hb.1, by
    intro e; apply hb.2; grind only []⟩
  have hU : Deleted D p (u+c) := ⟨hu.1, by
    intro e; apply hu.2; grind only []⟩
  have hV : Deleted D p (v+c) := ⟨hv.1, by
    intro e; apply hv.2; grind only []⟩
  exact hh ⟨a+c,b+c,u+c,v+c,hA,hB,hU,hV,by grind only []⟩

theorem translateClosed (D : R → Prop) (a u c : R)
    (ha : ∀ y : R, D y ↔ ∃ x : R, D x ∧ a*x-u=y)
    (hs : (a-1)*c=u) :
    ∀ x, translatePred D c x → translatePred D c (a*x) := by
  intro x hx
  change D (a*x+c)
  exact (ha _).mpr ⟨x+c,hx,by grind only []⟩

#print axioms affineInjective
#print axioms affineMapPerm
#print axioms centerInverse
#print axioms centerSum
#print axioms centerShift
#print axioms centerUnique
#print axioms translateDifferenceUnique
#print axioms translateCover
#print axioms translateListNodup
#print axioms translateListLength
#print axioms translateListMem
#print axioms translateHole
#print axioms translateClosed
end FourfoldCentering

namespace FourfoldConcrete
open FourfoldStructural FourfoldBridge FourfoldFixedness FourfoldOrbits FourfoldCentering
open scoped Fin.NatCast
local instance modulusNeZeroCenter (k : Nat) : NeZero (k*k+k+1) := ⟨by omega⟩

def canonicalCenter (k : Nat) (Dlist : List (Fin (k*k+k+1))) : Fin (k*k+k+1) :=
  -(Fin.ofNat (k*k+k+1) k)*listTotal Dlist

theorem centerFromTranslateFin (k : Nat) (D : Fin (k*k+k+1) → Prop)
    (Dlist : List (Fin (k*k+k+1))) (u : Fin (k*k+k+1))
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1) (hd : ∀ x, x∈Dlist ↔ D x)
    (ha : ∀ y, D y ↔ ∃ x, D x ∧ Fin.ofNat (k*k+k+1) k*x-u=y) :
    let c := canonicalCenter k Dlist
    listTotal (translateList Dlist c)=0 ∧
    (Fin.ofNat (k*k+k+1) k-1)*c=u ∧
    (∀ x, translatePred D c x → translatePred D c (Fin.ofNat (k*k+k+1) k*x)) := by
  let a : Fin (k*k+k+1) := Fin.ofNat (k*k+k+1) k
  let s := listTotal Dlist
  let c := canonicalCenter k Dlist
  have hp : 1+a+a*a=0 := hallPolyFin k
  have hc : ∀ x : Fin (k*k+k+1), a*(a*(a*x))=x := hallCycleFin k
  have hlen : (Dlist.length : Fin (k*k+k+1))=a+1 := by
    rw [ds,Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one] <;> rfl
  have hperm := affineMapPerm D Dlist a u hc dn hd ha
  have hsm := listTotalPerm hperm
  rw [totalMapMulSub,hlen] at hsm
  have hshift : (a-1)*c=u := centerShift a s u hp hsm
  have hcs : (a+1)*c=s := centerSum a s hp
  have hzero : listTotal (translateList Dlist c)=0 := by
    change listTotal (Dlist.map (fun x => x-c))=0
    rw [totalMapSub,hlen]
    change s-(a+1)*c=0
    grind only []
  exact ⟨hzero,hshift,translateClosed D a u c ha hshift⟩

/-- Original-coordinate candidate holes, under explicit numerical multiplier translate.
    The numerical multiplier theorem itself remains external. -/
theorem holeClassificationTranslateFin (k : Nat)
    (D : Fin (k*k+k+1) → Prop) (p t : Fin (k*k+k+1))
    (Dlist : List (Fin (k*k+k+1))) (u : Fin (k*k+k+1))
    (hk : 6 ≤ k) (hp : D p) (hu : DifferenceUnique D)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ a, a ∈ Dlist ↔ D a)
    (cover : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, D b ∧ D e ∧ x=b-e)
    (ha : ∀ y, D y ↔ ∃ x, D x ∧ Fin.ofNat (k*k+k+1) k*x-u=y)
    (hh : ¬ FourSum (Deleted D p) t) :
    let c := canonicalCenter k Dlist
    t=p+c+c+c ∧ ((k%3=0 ∧ p=c) ∨
      (k%3=1 ∧ ((p-c).val=(k*k+k+1)/3 ∨ (p-c).val=2*((k*k+k+1)/3)))) := by
  let c := canonicalCenter k Dlist
  let E := translatePred D c
  let El := translateList Dlist c
  have hC := centerFromTranslateFin k D Dlist u dn ds hd ha
  change listTotal El=0 ∧ (Fin.ofNat (k*k+k+1) k-1)*c=u ∧
    (∀ x, E x → E (Fin.ofNat (k*k+k+1) k*x)) at hC
  have hep : E (p-c) := by
    change D ((p-c)+c)
    rw [show (p-c)+c=p by grind only []]
    exact hp
  have hen : El.Nodup := translateListNodup Dlist c dn
  have hes : El.length=k+1 := (translateListLength Dlist c).trans ds
  have hem : ∀ x, x∈El ↔ E x := translateListMem D Dlist c hd
  have heh := translateHole D c p t hh
  have h := holeClassificationCenteredFin k E (p-c) (t-(c+c+c+c)) El hk hep
    (translateDifferenceUnique D c hu) hen hes hem
    (translateCover D c cover) hC.2.2 hC.1 heh
  have ht : t=p+c+c+c := by have h' := h.1; grind only []
  refine ⟨ht,?_⟩
  rcases h.2 with h0 | h1
  · exact Or.inl ⟨h0.1,by have h' := h0.2; grind only []⟩
  · exact Or.inr h1

theorem fourfoldCoverageOfKTwoTranslateFin (k : Nat)
    (D : Fin (k*k+k+1) → Prop) (p : Fin (k*k+k+1))
    (Dlist : List (Fin (k*k+k+1))) (u : Fin (k*k+k+1))
    (hk : 6 ≤ k) (hkmod : k%3=2) (hp : D p) (hu : DifferenceUnique D)
    (dn : Dlist.Nodup) (ds : Dlist.length=k+1)
    (hd : ∀ a, a ∈ Dlist ↔ D a)
    (cover : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, D b ∧ D e ∧ x=b-e)
    (ha : ∀ y, D y ↔ ∃ x, D x ∧ Fin.ofNat (k*k+k+1) k*x-u=y) :
    ∀ t : Fin (k*k+k+1), FourSum (Deleted D p) t := by
  classical
  intro t
  by_cases hh : FourSum (Deleted D p) t
  · exact hh
  · exfalso
    have h := holeClassificationTranslateFin k D p t Dlist u hk hp hu dn ds hd cover ha hh
    rcases h.2 with h0 | h1
    · have h' := h0.1
      omega
    · have h' := h1.1
      omega

#print axioms centerFromTranslateFin
#print axioms holeClassificationTranslateFin
#print axioms fourfoldCoverageOfKTwoTranslateFin
end FourfoldConcrete

#print axioms FourfoldStructural.tallyOne
#print axioms FourfoldStructural.tallyTwo

namespace FourfoldIntegrated
open FourfoldStructural FourfoldConcrete FourfoldOrbits FourfoldCentering FourfoldBridge
open scoped Fin.NatCast
local instance modulusNeZero (k : Nat) : NeZero (k*k+k+1) := ⟨by omega⟩

theorem totalsEq {R : Type} [Lean.Grind.CommRing R] (l : List R) :
    HallTuple.sumR l = listTotal l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [HallTuple.sumR,listTotal,ih]

theorem centeredClosedFin (k : Nat) (D : List (Fin (k*k+k+1)))
    (hk : k>0) (dn : D.Nodup) (ds : D.length=k+1)
    (hu : DifferenceUnique (fun x => x∈D))
    (cover : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, b∈D ∧ e∈D ∧ x=b-e)
    (hz : listTotal D=0) :
    (∀ x, x∈D → Fin.ofNat (k*k+k+1) k*x∈D) ∧
    (3∣k → ∀ x, x∈D → (3:Fin (k*k+k+1))*x∈D) := by
  have hcov : HallOverlap.DiffCover (fun x => x∈D) := by
    intro x hx
    obtain ⟨b,e,hb,he,heq⟩ := cover x hx
    exact ⟨b,e,hb,he,heq.symm⟩
  have hzero : HallTuple.sumR D=0 := (totalsEq D).trans hz
  exact HallCentered.centeredKClosed k hk D dn ds hu hcov hzero

theorem centerSumZero (k : Nat) (D : List (Fin (k*k+k+1))) (ds : D.length=k+1) :
    listTotal (translateList D (canonicalCenter k D))=0 := by
  let a : Fin (k*k+k+1) := Fin.ofNat (k*k+k+1) k
  let s := listTotal D
  let c := canonicalCenter k D
  have hp : 1+a+a*a=0 := FourfoldFixedness.hallPolyFin k
  have hlen : (D.length : Fin (k*k+k+1))=a+1 := by
    rw [ds,Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one] <;> rfl
  have hcs : (a+1)*c=s := centerSum a s hp
  change listTotal (D.map (fun x => x-c))=0
  rw [totalMapSub,hlen]
  change s-(a+1)*c=0
  grind only []

theorem holeClassificationFin (k : Nat) (D : List (Fin (k*k+k+1)))
    (p t : Fin (k*k+k+1)) (hk : 6≤k) (hp : p∈D)
    (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, b∈D ∧ e∈D ∧ x=b-e)
    (hh : ¬ FourSum (Deleted (fun x=>x∈D) p) t) :
    let c := canonicalCenter k D
    t=p+c+c+c ∧ ((k%3=0 ∧ p=c) ∨
      (k%3=1 ∧ ((p-c).val=(k*k+k+1)/3 ∨ (p-c).val=2*((k*k+k+1)/3)))) := by
  let c := canonicalCenter k D
  let E := translatePred (fun x => x∈D) c
  let El := translateList D c
  have hep : E (p-c) := by
    change (p-c)+c∈D
    rw [show (p-c)+c=p by grind only []]
    exact hp
  have hen : El.Nodup := translateListNodup D c dn
  have hes : El.length=k+1 := (translateListLength D c).trans ds
  have hem : ∀ x, x∈El ↔ E x := translateListMem (fun x=>x∈D) D c (fun _=>Iff.rfl)
  have heU := translateDifferenceUnique (fun x=>x∈D) c hu
  have heC := translateCover (fun x=>x∈D) c cover
  have heU' : DifferenceUnique (fun x=>x∈El) := by
    intro a b c' d ha hb hc hd hab hcd eq
    exact heU a b c' d ((hem _).mp ha) ((hem _).mp hb) ((hem _).mp hc) ((hem _).mp hd) hab hcd eq
  have heC' : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, b∈El ∧ e∈El ∧ x=b-e := by
    intro x hx
    obtain ⟨b,e,hb,he,eq⟩ := heC x hx
    exact ⟨b,e,(hem _).mpr hb,(hem _).mpr he,eq⟩
  have hz : listTotal El=0 := centerSumZero k D ds
  have hc := (centeredClosedFin k El (by omega) hen hes heU' heC' hz).1
  have hClosed : ∀ x, E x → E (Fin.ofNat (k*k+k+1) k*x) :=
    fun x hx => (hem _).mp (hc x ((hem _).mpr hx))
  have heh := translateHole (fun x=>x∈D) c p t hh
  have h := holeClassificationCenteredFin k E (p-c) (t-(c+c+c+c)) El hk hep heU hen hes hem heC hClosed hz heh
  have ht : t=p+c+c+c := by have h' := h.1; grind only []
  refine ⟨ht,?_⟩
  rcases h.2 with h0 | h1
  · exact Or.inl ⟨h0.1,by have h' := h0.2; grind only []⟩
  · exact Or.inr h1

theorem fourfoldKTwoFin (k : Nat) (D : List (Fin (k*k+k+1)))
    (p : Fin (k*k+k+1)) (hk : 6≤k) (hm : k%3=2) (hp : p∈D)
    (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover : ∀ x : Fin (k*k+k+1), x ≠ 0 → ∃ b e, b∈D ∧ e∈D ∧ x=b-e) :
    ∀ t, FourSum (Deleted (fun x=>x∈D) p) t := by
  classical
  intro t
  by_cases hh : FourSum (Deleted (fun x=>x∈D) p) t
  · exact hh
  · have h := holeClassificationFin k D p t hk hp dn ds hu cover hh
    rcases h.2 with h0 | h1
    · omega
    · omega

#print axioms totalsEq
#print axioms centeredClosedFin
#print axioms centerSumZero
#print axioms holeClassificationFin
#print axioms fourfoldKTwoFin
end FourfoldIntegrated

-- DRAFT ONLY: not checked by a Lean kernel as of 16:08 MSK.
namespace HallK5
abbrev F := Fin 31
def reps : List F := [1,2,3,4,6,8,11,12,16,17]
def orb (a : F) : List F := [a,5*a,5*(5*a)]
def pair (a b : F) : List F := orb a ++ orb b
def allC {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a::l => p a && allC p l
def anyC {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | a::l => p a || anyC p l
theorem allCIff {α : Type} (p : α→Bool) (l : List α) :
    allC p l = true ↔ ∀ x, x∈l → p x=true := by
  induction l with
  | nil => simp [allC]
  | cons a l ih =>
    change (p a && allC p l)=true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨ha,ht⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ht x hx
    · intro h
      exact ⟨h a (by simp), fun x hx => h x (by simp [hx])⟩
theorem anyCIff {α : Type} (p : α→Bool) (l : List α) :
    anyC p l=true ↔ ∃ x, x∈l ∧ p x=true := by
  induction l with
  | nil => simp [anyC]
  | cons a l ih =>
    change (p a || anyC p l)=true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (ha | ⟨x,hx,hp⟩)
      · exact ⟨a,by simp,ha⟩
      · exact ⟨x,by simp [hx],hp⟩
    · rintro ⟨x,hx,hp⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hp
      · exact Or.inr ⟨x,hx,hp⟩
def diffB (D : List F) : Bool :=
  allC (fun t => decide (t=0) || anyC (fun a=>anyC (fun b=>decide (a-b=t)) D) D) (List.finRange 31)
def pairSums (E : List F) : List F := E.flatMap (fun a=>E.map (fun b=>a+b))
def fourB (D : List F) : Bool :=
  allC (fun p=> let E:=D.filter (fun x=>decide (x≠p));
    let S:= (List.finRange 31).filter (fun t=>anyC (fun u=>decide (u=t)) (pairSums E));
    allC (fun t=>anyC (fun a=>anyC (fun b=>decide (a+b=t)) S) S) (List.finRange 31)) D
def goodPairs : List (F × F) := [(1,11),(1,17),(2,3),(2,17),(3,4),(4,6),(6,8),(8,12),(11,16),(12,16)]
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem validPairTable : allC (fun a=>allC (fun b=>decide (¬ a.val < b.val) || !diffB (pair a b) || decide ((a,b)∈goodPairs)) reps) reps=true := by decide
theorem four01 : fourB (pair 1 11)=true := by decide
theorem four02 : fourB (pair 1 17)=true := by decide
theorem four03 : fourB (pair 2 3)=true := by decide
theorem four04 : fourB (pair 2 17)=true := by decide
theorem four05 : fourB (pair 3 4)=true := by decide
theorem four06 : fourB (pair 4 6)=true := by decide
theorem four07 : fourB (pair 6 8)=true := by decide
theorem four08 : fourB (pair 8 12)=true := by decide
theorem four09 : fourB (pair 11 16)=true := by decide
theorem four10 : fourB (pair 12 16)=true := by decide
theorem validFour (a b : F) (h:(a,b)∈goodPairs) : fourB (pair a b)=true := by
  simp [goodPairs] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact four01
  · exact four02
  · exact four03
  · exact four04
  · exact four05
  · exact four06
  · exact four07
  · exact four08
  · exact four09
  · exact four10
theorem repCheck : allC (fun x : F => decide (x∈reps ↔ x.val < ((5:F)*x).val ∧ x.val < ((5:F)*((5:F)*x)).val)) (List.finRange 31)=true := by decide
theorem pairSumsMem {E : List F} {z : F} (hz : z∈pairSums E) :
    ∃ a b, a∈E ∧ b∈E ∧ a+b=z := by
  unfold pairSums at hz
  rcases List.mem_flatMap.mp hz with ⟨a,ha,hb⟩
  rcases List.mem_map.mp hb with ⟨b,hb,he⟩
  exact ⟨a,b,ha,hb,he⟩
theorem fourWitness (D : List F) (h : fourB D=true) (p t : F) (hp : p∈D) :
    ∃ a b c d, a∈D ∧ a≠p ∧ b∈D ∧ b≠p ∧ c∈D ∧ c≠p ∧ d∈D ∧ d≠p ∧ a+b+c+d=t := by
  let E := D.filter (fun x=>decide (x≠p))
  let S := (List.finRange 31).filter (fun z=>anyC (fun u=>decide (u=z)) (pairSums E))
  have hh := (allCIff _ _).mp h p hp
  change allC (fun z=>anyC (fun a=>anyC (fun b=>decide (a+b=z)) S) S) (List.finRange 31)=true at hh
  have ht := (allCIff _ _).mp hh t (by simp)
  rcases (anyCIff _ _).mp ht with ⟨u,hu,ht⟩
  rcases (anyCIff _ _).mp ht with ⟨v,hv,ht⟩
  have huv : u+v=t := of_decide_eq_true ht
  have lift : ∀ z, z∈S → z∈pairSums E := by
    intro z hz
    have hh := (List.mem_filter.mp hz).2
    rcases (anyCIff _ _).mp hh with ⟨w,hw,he⟩
    have e : w=z := of_decide_eq_true he
    simpa [e] using hw
  rcases pairSumsMem (lift u hu) with ⟨a,b,ha,hb,hab⟩
  rcases pairSumsMem (lift v hv) with ⟨c,d,hc,hd,hcd⟩
  have liftE : ∀ z, z∈E → z∈D ∧ z≠p := by
    intro z hz
    have hh := List.mem_filter.mp hz
    exact ⟨hh.1,of_decide_eq_true hh.2⟩
  exact ⟨a,b,c,d,(liftE a ha).1,(liftE a ha).2,(liftE b hb).1,(liftE b hb).2,(liftE c hc).1,(liftE c hc).2,(liftE d hd).1,(liftE d hd).2,by grind⟩
theorem diffBTrue (D : List F) (h : ∀ t : F, t≠0 → ∃ a b, a∈D ∧ b∈D ∧ a-b=t) : diffB D=true := by
  unfold diffB
  apply (allCIff _ _).mpr
  intro t ht
  rw [Bool.or_eq_true]
  by_cases hz : t=0
  · exact Or.inl (by simp [hz])
  · rcases h t hz with ⟨a,b,ha,hb,he⟩
    exact Or.inr ((anyCIff _ _).mpr ⟨a,ha,(anyCIff _ _).mpr ⟨b,hb,by simp [he]⟩⟩)
theorem sortedPairFour (a b : F) (ha:a∈reps) (hb:b∈reps) (hlt:a.val<b.val) (hc:diffB (pair a b)=true) : fourB (pair a b)=true := by
  have h := (allCIff _ _).mp ((allCIff _ _).mp validPairTable a ha) b hb
  have hg : (a,b)∈goodPairs := by
    simp [hlt,hc] at h
    exact h
  exact validFour a b hg
#print axioms allCIff
#print axioms anyCIff
#print axioms validPairTable
#print axioms four01
#print axioms four02
#print axioms four03
#print axioms four04
#print axioms four05
#print axioms four06
#print axioms four07
#print axioms four08
#print axioms four09
#print axioms four10
#print axioms validFour
#print axioms repCheck
#print axioms pairSumsMem
#print axioms fourWitness
#print axioms diffBTrue
#print axioms sortedPairFour
end HallK5

-- DRAFT ONLY. Append after FourfoldIntegratedKernel and FourfoldK5FiniteDraft (remove second import).
namespace HallK5
open FourfoldStructural FourfoldBridge FourfoldOrbits FourfoldFixedness
open FourfoldCentering FourfoldConcrete FourfoldIntegrated

theorem pairSolve (D : F→Prop) (a b : F) (ha:a∈reps) (hb:b∈reps) (hlt:a.val<b.val)
    (hm : ∀ x, x∈pair a b ↔ D x)
    (cover : ∀ x : F, x≠0 → ∃ u v, D u ∧ D v ∧ x=u-v)
    (p t : F) (hp:D p) : FourSum (Deleted D p) t := by
  have hc : diffB (pair a b)=true := diffBTrue _ (by
    intro x hx
    rcases cover x hx with ⟨u,v,hu,hv,he⟩
    exact ⟨u,v,(hm u).mpr hu,(hm v).mpr hv,he.symm⟩)
  have hf := sortedPairFour a b ha hb hlt hc
  rcases fourWitness (pair a b) hf p t ((hm p).mpr hp) with ⟨u,v,w,z,hu,hup,hv,hvp,hw,hwp,hz,hzp,he⟩
  exact ⟨u,v,w,z,⟨(hm u).mp hu,hup⟩,⟨(hm v).mp hv,hvp⟩,⟨(hm w).mp hw,hwp⟩,⟨(hm z).mp hz,hzp⟩,he⟩

theorem centeredFromRepList (D : F→Prop) (R : List F)
    (hn : R.Nodup) (hl : R.length=2) (hr : ∀ a, a∈R→a∈reps)
    (hmem : ∀ x, D x ↔ ∃ a, a∈R ∧ x∈orb a)
    (cover : ∀ x : F, x≠0 → ∃ u v, D u ∧ D v ∧ x=u-v)
    (p t : F) (hp:D p) : FourSum (Deleted D p) t := by
  obtain ⟨a,b,hR⟩ : ∃ a b : F, R=[a,b] := by
    cases R with
    | nil => simp at hl
    | cons a R =>
      cases R with
      | nil => simp at hl
      | cons b R =>
        cases R with
        | nil => exact ⟨a,b,rfl⟩
        | cons c R => simp at hl
  subst R
  have ha : a∈reps := hr a (by simp)
  have hb : b∈reps := hr b (by simp)
  have hne : a≠b := by simpa using hn
  have hm : ∀ x, x∈pair a b ↔ D x := by
    intro x
    rw [hmem x]
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ⟨a,by simp,hx⟩
      · exact ⟨b,by simp,hx⟩
    · rintro ⟨r,hr,hx⟩
      have hh : r=a ∨ r=b := by simpa using hr
      rcases hh with rfl|rfl
      · exact List.mem_append.mpr (Or.inl hx)
      · exact List.mem_append.mpr (Or.inr hx)
  by_cases hlt : a.val < b.val
  · exact pairSolve D a b ha hb hlt hm cover p t hp
  · have hval : a.val≠b.val := by intro he; exact hne (Fin.ext he)
    have hgt : b.val<a.val := by omega
    have hm' : ∀ x, x∈pair b a ↔ D x := by
      intro x
      rw [←hm x]
      simp only [pair,List.mem_append]
      exact or_comm
    exact pairSolve D b a hb ha hgt hm' cover p t hp

theorem centeredK5 (D : F→Prop) (l : List F)
    (dn : l.Nodup) (ds : l.length=6) (hd : ∀ x, x∈l↔D x)
    (hD : ∀ x, x∈l→hallMulFin 5 x∈l)
    (cover : ∀ x : F, x≠0→∃ u v, D u∧D v∧x=u-v)
    (p t : F) (hp : D p) : FourSum (Deleted D p) t := by
  let σ : F→F := hallMulFin 5
  let R := repList σ l
  have hc : ∀ x : F, σ (σ (σ x))=x := hallCycleFin 5
  have hcl : ∀ x, x∈l→σ x∈l := hD
  have hf0 : (fixedList σ l).length=0 := FourfoldConcrete.fixedFilterZeroOfKTwoFin 5 l dn ds (by decide) hcl
  have hf : fixedList σ l=[] := by
    cases h : fixedList σ l with
    | nil => rfl
    | cons a xs => rw [h,List.length_cons] at hf0; omega
  have hcnt := orbitCount σ hc l dn hcl
  have hlen : R.length=2 := by
    change l.length=(fixedList σ l).length+3*R.length at hcnt
    rw [hf,ds] at hcnt
    simp at hcnt
    omega
  have hn : R.Nodup := by
    unfold R repList
    exact List.Pairwise.filter _ dn
  have hr : ∀ a, a∈R→a∈reps := by
    intro a ha
    have hrep := ((memRepList σ l a).mp ha).2
    have hh := of_decide_eq_true ((allCIff _ _).mp repCheck a (by simp))
    apply hh.mpr
    exact hrep
  have hmem : ∀ x, D x ↔ ∃ r,r∈R∧x∈orb r := by
    intro x
    rw [←hd x, orbitListMem σ hc l hcl x]
    unfold orbitList
    rw [hf]
    change x∈([] : List F)++(R++(R.map σ++R.map (fun y=>σ (σ y)))) ↔ _
    simp only [List.nil_append,List.mem_append,List.mem_map]
    constructor
    · rintro (hx | ⟨r,hr,he⟩ | ⟨r,hr,he⟩)
      · exact ⟨x,hx,by simp [orb]⟩
      · exact ⟨r,hr,by simp [orb,←he,σ,hallMulFin]⟩
      · exact ⟨r,hr,by simp [orb,←he,σ,hallMulFin]⟩
    · rintro ⟨r,hr,hx⟩
      have hx' : x=r ∨ x=σ r ∨ x=σ (σ r) := by
        simpa [orb,σ,hallMulFin] using hx
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl hr
      · exact Or.inr (Or.inl ⟨r,hr,rfl⟩)
      · exact Or.inr (Or.inr ⟨r,hr,rfl⟩)
  exact centeredFromRepList D R hn hlen hr hmem cover p t hp

theorem uncenteredK5 (D : F→Prop) (l : List F)
    (dn : l.Nodup) (ds : l.length=6) (hd : ∀ x,x∈l↔D x)
    (hu : DifferenceUnique D)
    (cover : ∀ x : F,x≠0→∃ a b,D a∧D b∧x=a-b)
    (p t : F) (hp:D p) : FourSum (Deleted D p) t := by
  classical
  let c := canonicalCenter 5 l
  let E := translatePred D c
  let L := translateList l c
  have hdE : ∀ x,x∈L↔E x := translateListMem D l c hd
  have dnE : L.Nodup := translateListNodup l c dn
  have dsE : L.length=6 := by
    change (translateList l c).length=6
    rw [translateListLength l c,ds]
  have huE : DifferenceUnique E := translateDifferenceUnique D c hu
  have coverE : ∀ x : F,x≠0→∃ a b,E a∧E b∧x=a-b := translateCover D c cover
  have huM : DifferenceUnique (fun x=>x∈L) := by
    intro a b d e ha hb hd he hab hde hdiff
    exact huE a b d e ((hdE a).mp ha) ((hdE b).mp hb) ((hdE d).mp hd) ((hdE e).mp he) hab hde hdiff
  have coverM : ∀ x : F,x≠0→∃ a b,a∈L∧b∈L∧x=a-b := by
    intro x hx
    rcases coverE x hx with ⟨a,b,ha,hb,he⟩
    exact ⟨a,b,(hdE a).mpr ha,(hdE b).mpr hb,he⟩
  have hz : listTotal L=0 := centerSumZero 5 l ds
  have hcl : ∀ x,x∈L→FourfoldFixedness.hallMulFin 5 x∈L :=
    (centeredClosedFin 5 L (by decide) dnE dsE huM coverM hz).1
  have hpE : E (p-c) := by
    unfold E translatePred
    rw [show p-c+c=p by grind only []]
    exact hp
  by_cases hh : FourSum (Deleted D p) t
  · exact hh
  · exfalso
    have hhole := translateHole D c p t hh
    exact hhole (centeredK5 E L dnE dsE hdE hcl coverE (p-c) (t-(c+c+c+c)) hpE)

#print axioms pairSolve
#print axioms centeredFromRepList
#print axioms centeredK5
#print axioms uncenteredK5
end HallK5
-- DRAFT ONLY. Append to FourfoldIntegratedKernel source.
namespace FourfoldSums
open FourfoldStructural
variable {R : Type} [Lean.Grind.CommRing R]
def usums : List R → List R
  | [] => []
  | a::tail => (a+a) :: (tail.map (fun b => a+b) ++ usums tail)
theorem tallyAppend (P : α → Bool) (xs ys : List α) :
    tally P (xs ++ ys) = tally P xs + tally P ys := by
  induction xs with
  | nil => simp [tally]
  | cons a tail ih =>
    simp only [List.cons_append, tally, ih]
    omega
theorem tallyMap (P : β → Bool) (f : α → β) (xs : List α) :
    tally P (xs.map f) = tally (fun x => P (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp only [List.map_cons, tally, ih]
def pairTally (P : α → α → Bool) : List α → List α → Nat
  | [], _ => 0
  | a::tail, ys => tally (P a) ys + pairTally P tail ys
theorem pairTallyRight (P : α → α → Bool) (xs ys : List α) (a : α) :
    pairTally P xs (a::ys) = tally (fun b => P b a) xs + pairTally P xs ys := by
  induction xs with
  | nil => rfl
  | cons b tail ih =>
    simp only [pairTally, tally, ih]
    omega
theorem orderedDiag (P : R → Bool) (xs : List R) :
    pairTally (fun a b => P (a+b)) xs xs + tally (fun a => P (a+a)) xs = 2*tally P (usums xs) := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have hcom : (fun b : R => P (b+a)) = (fun b : R => P (a+b)) := by
      funext b
      have he : b+a=a+b := by grind only []
      rw [he]
    simp only [pairTally, pairTallyRight (fun a b : R => P (a+b)) tail tail a,
      tally, usums, tallyAppend, tallyMap, hcom]
    omega
theorem usumsLength (xs : List R) : 2*(usums xs).length = xs.length*(xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    simp only [usums,List.length_cons,List.length_append,List.length_map]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ih ⊢
    omega
theorem usumsSound (xs : List R) (z : R) (hz : z∈usums xs) :
    ∃ a b, a∈xs ∧ b∈xs ∧ a+b=z := by
  induction xs with
  | nil => simp [usums] at hz
  | cons a tail ih =>
    rw [usums,List.mem_cons] at hz
    rcases hz with he | ht
    · exact ⟨a,a,by simp,by simp,he.symm⟩
    · rcases List.mem_append.mp ht with hm | hu
      · obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
        exact ⟨a,b,by simp,by simp [hb],he⟩
      · obtain ⟨b,c,hb,hc,he⟩ := ih hu
        exact ⟨b,c,by simp [hb],by simp [hc],he⟩
theorem appendNodup (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (hdis : ∀ z∈xs, z∉ys) : (xs++ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons a tail ih =>
    have h := List.nodup_cons.mp hx
    have hrest : (tail++ys).Nodup := ih h.2 (fun z hz => hdis z (by simp [hz]))
    simp only [List.cons_append,List.nodup_cons]
    refine ⟨?_,hrest⟩
    intro ha
    rcases List.mem_append.mp ha with ht | ht
    · exact h.1 ht
    · exact hdis a (by simp) ht
theorem translateListNodup (a : R) (xs : List R) (hn : xs.Nodup) :
    (xs.map (fun b=>a+b)).Nodup := by
  induction xs with
  | nil => simp
  | cons b tail ih =>
    have hb := List.nodup_cons.mp hn
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hb.2⟩
    intro hc
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hc
    have eq : c=b := by grind only []
    exact hb.1 (eq ▸ hc)
theorem usumsNodup (D : R → Prop) (hU : DifferenceUnique D) (xs : List R)
    (hn : xs.Nodup) (hD : ∀ x∈xs, D x) : (usums xs).Nodup := by
  induction xs with
  | nil => simp [usums]
  | cons a tail ih =>
    have hnod := List.nodup_cons.mp hn
    have ha : D a := hD a (by simp)
    have ht : ∀ x∈tail, D x := fun x hx => hD x (by simp [hx])
    have hu := ih hnod.2 ht
    have hm := translateListNodup a tail hnod.2
    have hdis : ∀ z∈tail.map (fun b=>a+b), z∉usums tail := by
      intro z hz hzu
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hz
      obtain ⟨c,d,hc,hd,hcd⟩ := usumsSound tail z hzu
      rcases unorderedUnique D hU a b c d ha (ht b hb) (ht c hc) (ht d hd) (he.trans hcd.symm) with h | h
      · exact hnod.1 (h.1.symm ▸ hc)
      · exact hnod.1 (h.1.symm ▸ hd)
    have htail := appendNodup _ _ hm hu hdis
    simp only [usums,List.nodup_cons]
    refine ⟨?_,htail⟩
    intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      have eq : b=a := by grind only []
      exact hnod.1 (eq ▸ hb)
    · obtain ⟨b,c,hb,hc,he⟩ := usumsSound tail (a+a) h
      rcases unorderedUnique D hU a a b c ha ha (ht b hb) (ht c hc) he.symm with h | h
      · exact hnod.1 (h.1.symm ▸ hb)
      · exact hnod.1 (h.1.symm ▸ hc)
theorem usumsComplete (xs : List R) (a b : R) (ha : a∈xs) (hb : b∈xs) : a+b∈usums xs := by
  induction xs with
  | nil => simp at ha
  | cons c tail ih =>
    rcases List.mem_cons.mp ha with hac | hat
    · subst a
      rcases List.mem_cons.mp hb with hbc | hbt
      · subst b; simp [usums]
      · apply List.mem_cons.mpr; right
        apply List.mem_append.mpr; left
        exact List.mem_map.mpr ⟨b,hbt,rfl⟩
    · rcases List.mem_cons.mp hb with hbc | hbt
      · subst b
        apply List.mem_cons.mpr; right
        apply List.mem_append.mpr; left
        exact List.mem_map.mpr ⟨a,hat,by grind only []⟩
      · apply List.mem_cons.mpr; right
        apply List.mem_append.mpr; right
        exact ih hat hbt
theorem tallyNodupEq [DecidableEq α] (xs : List α) (g : α) (hn : xs.Nodup) :
    tally (fun x=>decide (x=g)) xs = if g∈xs then 1 else 0 := by
  induction xs with
  | nil => simp [tally]
  | cons a tail ih =>
    have hnod := List.nodup_cons.mp hn
    by_cases e : a=g
    · subst a
      simp [tally, ih hnod.2, hnod.1]
    · have en : g≠a := Ne.symm e
      simp [tally,e,en,ih hnod.2]
#print axioms tallyAppend
#print axioms tallyMap
#print axioms pairTallyRight
#print axioms orderedDiag
#print axioms usumsLength
#print axioms usumsSound
#print axioms appendNodup
#print axioms translateListNodup
#print axioms usumsNodup
#print axioms usumsComplete
#print axioms tallyNodupEq
end FourfoldSums

-- DRAFT ONLY: skew partition from finite enumeration.
namespace FourfoldSums
open FourfoldStructural FourfoldBridge
variable {R : Type} [Lean.Grind.CommRing R]
theorem negListMem (xs : List R) (z : R) : z ∈ xs.map (fun x=>-x) ↔ -z∈xs := by
  constructor
  · intro hz
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hz
    have eq : a = -z := by grind only []
    simpa only [eq] using ha
  · intro hz
    exact List.mem_map.mpr ⟨-z,hz,by grind only []⟩
theorem negListNodup (xs : List R) (hn : xs.Nodup) : (xs.map (fun x=>-x)).Nodup := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    have h := List.nodup_cons.mp hn
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro ha
    have hh := (negListMem tail (-a)).mp ha
    have he : -(-a)=a := by grind only []
    rw [he] at hh
    exact h.1 hh
theorem skewPartition (D : R → Prop) (xs all : List R)
    (hu : DifferenceUnique D) (hn : xs.Nodup) (hd : ∀ a∈xs, D a)
    (hole : ¬ FourSum D (0:R)) (hall : ∀ x : R, x∈all)
    (hlen : all.length=xs.length*(xs.length+1)+1) :
    (∀ x, x∈usums xs → -x∉usums xs) ∧
    (0:R)∉usums xs ∧
    (∀ x : R, x≠0 → x∈usums xs ∨ -x∈usums xs) := by
  have hdis : ∀ x, x∈usums xs → -x∉usums xs := by
    intro x hx hy
    obtain ⟨a,b,ha,hb,hab⟩ := usumsSound xs x hx
    obtain ⟨c,d,hc,hdd,hcd⟩ := usumsSound xs (-x) hy
    exact hole ⟨a,b,c,d,hd a ha,hd b hb,hd c hc,hd d hdd,by grind only []⟩
  have hz : (0:R)∉usums xs := by
    intro hz
    have he : -(0:R)=0 := by grind only []
    apply hdis 0 hz
    simpa only [he] using hz
  let L := usums xs
  let P := (0:R)::(L ++ L.map (fun x=>-x))
  have hlN : L.Nodup := usumsNodup D hu xs hn hd
  have hdN : ∀ x∈L, x∉L.map (fun x=>-x) := by
    intro x hx hy
    exact hdis x hx ((negListMem L x).mp hy)
  have happ : (L ++ L.map (fun x=>-x)).Nodup := appendNodup _ _ hlN (negListNodup L hlN) hdN
  have hpN : P.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,happ⟩
    intro hh
    rcases List.mem_append.mp hh with h | h
    · exact hz h
    · have h0 := (negListMem L 0).mp h
      have he : -(0:R)=0 := by grind only []
      rw [he] at h0
      exact hz h0
  have hpLen : P.length=all.length := by
    have h := usumsLength xs
    simp only [P,L,List.length_cons,List.length_append,List.length_map]
    omega
  have hpAll : ∀ x : R, x∈P := by
    intro x
    by_cases hx : x∈P
    · exact hx
    · have hnn : (x::P).Nodup := List.nodup_cons.mpr ⟨hx,hpN⟩
      have hsub : x::P ⊆ all := fun y _ => hall y
      have hbound := hnn.length_le_of_subset hsub
      simp only [List.length_cons] at hbound
      omega
  refine ⟨hdis,hz,?_⟩
  intro x hx
  have h := List.mem_cons.mp (hpAll x)
  rcases h with he | h
  · exact False.elim (hx he)
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr ((negListMem L x).mp h)
variable [DecidableEq R]
def ordCoeff (xs : List R) (g : R) : Nat := pairTally (fun a b => decide (a+b=g)) xs xs
def diagCoeff (xs : List R) (g : R) : Nat := tally (fun a => decide (a+a=g)) xs
theorem skewCoefficient (D : R → Prop) (xs all : List R)
    (hu : DifferenceUnique D) (hn : xs.Nodup) (hd : ∀ a∈xs, D a)
    (hole : ¬ FourSum D (0:R)) (hall : ∀ x : R, x∈all)
    (hlen : all.length=xs.length*(xs.length+1)+1) (g : R) :
    ordCoeff xs g + diagCoeff xs g + ordCoeff xs (-g) + diagCoeff xs (-g) =
      if g=0 then 0 else 2 := by
  obtain ⟨hdis,hzero,hcov⟩ := skewPartition D xs all hu hn hd hole hall hlen
  have hN := usumsNodup D hu xs hn hd
  have hpair (x : R) : ordCoeff xs x + diagCoeff xs x =
      2*(if x∈usums xs then 1 else 0) := by
    unfold ordCoeff diagCoeff
    rw [orderedDiag (fun z : R => decide (z=x)) xs, tallyNodupEq _ _ hN]
  have h1 := hpair g
  have h2 := hpair (-g)
  by_cases hg : g=0
  · subst g
    have hneg : -(0:R)=0 := by grind only []
    simp [hneg,hzero] at h1 h2 ⊢ <;> omega
  · rcases hcov g hg with h | h
    · have hh := hdis g h
      simp [h,hh] at h1 h2
      simp [hg]
      omega
    · have hh : g∉usums xs := fun he => hdis g he h
      simp [h,hh] at h1 h2
      simp [hg]
      omega
#print axioms negListMem
#print axioms negListNodup
#print axioms skewPartition
#print axioms skewCoefficient
end FourfoldSums

-- DRAFT ONLY / not checked by Lean kernel.
namespace HallFrob
variable {A B : Type}
def total (xs : List A) (f : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | a::rest => f a + total rest f
theorem totalZero (xs : List A) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [total, ih]
theorem totalAdd (xs : List A) (f g : A→Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [total, ih]; omega
theorem totalCongr (xs : List A) (f g : A→Nat) (h : ∀ a, f a=g a) :
    total xs f=total xs g := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [total, h a, ih]
theorem totalSwap (xs : List A) (ys : List B) (f : A→B→Nat) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil => simp [total, totalZero]
  | cons a rest ih =>
    simp only [total]
    rw [totalAdd, ih]
def T (p : A→A→A→Bool) (xs ys zs : List A) : Nat :=
  total xs (fun a => total ys (fun b => total zs (fun c => if p a b c then 1 else 0)))
theorem T12 (p : A→A→A→Bool) (h : ∀ a b c, p a b c = p b a c) (xs ys zs : List A) :
    T p xs ys zs = T p ys xs zs := by
  unfold T
  rw [totalSwap]
  apply totalCongr; intro b
  apply totalCongr; intro a
  apply totalCongr; intro c
  rw [h a b c]
theorem T23 (p : A→A→A→Bool) (h : ∀ a b c, p a b c = p a c b) (xs ys zs : List A) :
    T p xs ys zs = T p xs zs ys := by
  unfold T
  apply totalCongr; intro a
  rw [totalSwap]
  apply totalCongr; intro c
  apply totalCongr; intro b
  rw [h a b c]
theorem Tcons1 (p : A→A→A→Bool) (a : A) (xs ys zs : List A) :
    T p (a::xs) ys zs = T p [a] ys zs + T p xs ys zs := by
  simp [T,total]
theorem Tcons2 (p : A→A→A→Bool) (a : A) (xs ys zs : List A) :
    T p xs (a::ys) zs = T p xs [a] zs + T p xs ys zs := by
  simp only [T,total,Nat.add_zero,← totalAdd]
theorem Tcons3 (p : A→A→A→Bool) (a : A) (xs ys zs : List A) :
    T p xs ys (a::zs) = T p xs ys [a] + T p xs ys zs := by
  simp only [T,total,Nat.add_zero,← totalAdd]
theorem Texpand (p : A→A→A→Bool) (h12 : ∀ a b c, p a b c=p b a c)
    (h23 : ∀ a b c, p a b c=p a c b) (a : A) (xs : List A) :
    T p (a::xs) (a::xs) (a::xs) = T p xs xs xs + 3*T p [a] xs xs +
      3*T p [a] [a] xs + (if p a a a then 1 else 0) := by
  rw [Tcons1 p a xs (a::xs) (a::xs)]
  simp only [Tcons2 p a [a] xs (a::xs), Tcons2 p a xs xs (a::xs),
    Tcons3 p a [a] [a] xs, Tcons3 p a [a] xs xs,
    Tcons3 p a xs [a] xs, Tcons3 p a xs xs xs]
  simp only [T12 p h12 xs [a] [a], T23 p h23 [a] xs [a],
    T23 p h23 xs xs [a], T12 p h12 xs [a] xs]
  have hd : T p [a] [a] [a] = (if p a a a then 1 else 0) := by simp [T,total]
  rw [hd]
  omega
theorem frobeniusCount (p : A→A→A→Bool) (h12 : ∀ a b c, p a b c=p b a c)
    (h23 : ∀ a b c, p a b c=p a c b) (xs : List A) :
    T p xs xs xs % 3 = total xs (fun a => if p a a a then 1 else 0) % 3 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [Texpand p h12 h23]
    simp only [total]
    omega

variable {K : Type} [DecidableEq K]
theorem keyAbsent (ks : List K) (g : K) (w : K→Nat) (h : g ∉ ks) :
    total ks (fun k => if g=k then w k else 0)=0 := by
  induction ks with
  | nil => rfl
  | cons a rest ih =>
    have ha : g≠a := by intro e; apply h; simp [e]
    have ht : g∉rest := by intro hm; apply h; simp [hm]
    simp [total,ha,ih ht]
theorem keyOne (ks : List K) (g : K) (w : K→Nat) (hn : ks.Nodup) (hh : g∈ks) :
    total ks (fun k => if g=k then w k else 0)=w g := by
  induction ks with
  | nil => simp at hh
  | cons a rest ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases ha : g=a
    · subst a; simp [total,keyAbsent rest g w hn'.1]
    · have ht : g∈rest := by simpa [ha] using hh
      simp [total,ha,ih hn'.2 ht]
theorem weightedReindex (xs : List A) (ks : List K) (f : A→K) (w : K→Nat)
    (hn : ks.Nodup) (hc : ∀ k : K, k∈ks) :
    total ks (fun k => total xs (fun a => if f a=k then w k else 0)) =
      total xs (fun a => w (f a)) := by
  rw [totalSwap]
  apply totalCongr
  intro a
  exact keyOne ks (f a) w hn (hc (f a))

theorem fullCoefficient (k A C Cm H D Dm X2 SX : Nat) (hk : 1 ≤ k) (z : Bool)
    (hDiff : H + A = if z then k else 1)
    (hPair : C + Cm + D + Dm = if z then 0 else 2)
    (hX : X2 = (if z then 1 else 0) + 2*A + C + Cm + 2*H)
    (hS : SX = (if z then 1 else 0) + D + Dm) :
    X2 + SX = (if z then 2*k-2 else 0) + 4 := by cases z <;> simp at * <;> omega

#print axioms totalZero
#print axioms totalAdd
#print axioms totalCongr
#print axioms totalSwap
#print axioms T12
#print axioms T23
#print axioms Tcons1
#print axioms Tcons2
#print axioms Tcons3
#print axioms Texpand
#print axioms frobeniusCount
#print axioms keyAbsent
#print axioms keyOne
#print axioms weightedReindex
#print axioms fullCoefficient
end HallFrob
-- Append to accepted HallFrob source. DRAFT, not kernel checked.
namespace HallFrob
section Conv
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
theorem totalMulRight (xs : List A) (f : A→Nat) (c : Nat) :
    total xs (fun a => f a*c)=total xs f*c := by
  induction xs with
  | nil => simp [total]
  | cons a rest ih => simp [total,ih,Nat.add_mul]
theorem totalMulLeft (xs : List A) (f : A→Nat) (c : Nat) :
    total xs (fun a => c*f a)=c*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a rest ih => simp [total,ih,Nat.mul_add]
def conv (ks : List R) (u v : R→Nat) (t : R) : Nat :=
  total ks (fun a => u a*v (t-a))
theorem convDouble (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R, a∈ks)
    (u v : R→Nat) (t : R) :
    conv ks u v t = total ks (fun a => total ks (fun b => if a+b=t then u a*v b else 0)) := by
  unfold conv
  apply totalCongr; intro a
  symm
  calc
    total ks (fun b => if a+b=t then u a*v b else 0) =
      total ks (fun b => if t-a=b then u a*v b else 0) := by
        apply totalCongr; intro b
        have h : a+b=t ↔ t-a=b := by grind only []
        simp only [h]
    _ = u a*v (t-a) := keyOne ks (t-a) (fun b => u a*v b) hn (hc (t-a))
theorem convComm (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (u v : R→Nat) (t : R) : conv ks u v t=conv ks v u t := by
  rw [convDouble ks hn hc u v t, convDouble ks hn hc v u t]
  rw [totalSwap]
  apply totalCongr; intro b
  apply totalCongr; intro a
  have h : a+b=t ↔ b+a=t := by grind only []
  simp only [h,Nat.mul_comm]
def tripleDirect (ks : List R) (u v w : R→Nat) (t : R) : Nat :=
  total ks (fun a => total ks (fun b => u a*v b*w (t-a-b)))
theorem assocLeft (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (u v w : R→Nat) (t : R) : conv ks (conv ks u v) w t=tripleDirect ks u v w t := by
  calc
    conv ks (conv ks u v) w t = total ks (fun s => total ks (fun a =>
        total ks (fun b => if a+b=s then u a*v b*w (t-s) else 0))) := by
      change total ks (fun s => conv ks u v s*w (t-s)) = _
      apply totalCongr; intro s
      rw [convDouble ks hn hc u v s]
      simp only [←totalMulRight]
      apply totalCongr; intro a
      apply totalCongr; intro b
      by_cases h : a+b=s <;> simp [h]
    _ = total ks (fun a => total ks (fun b => total ks (fun s =>
        if a+b=s then u a*v b*w (t-s) else 0))) := by
      rw [totalSwap]
      apply totalCongr; intro a
      rw [totalSwap]
    _ = tripleDirect ks u v w t := by
      unfold tripleDirect
      apply totalCongr; intro a
      apply totalCongr; intro b
      rw [keyOne ks (a+b) (fun s => u a*v b*w (t-s)) hn (hc (a+b))]
      have h : t-(a+b)=t-a-b := by grind only []
      rw [h]
theorem assocRight (ks : List R) (u v w : R→Nat) (t : R) :
    conv ks u (conv ks v w) t=tripleDirect ks u v w t := by
  change total ks (fun a => u a*total ks (fun b => v b*w ((t-a)-b))) = _
  unfold tripleDirect
  apply totalCongr; intro a
  rw [←totalMulLeft]
  apply totalCongr; intro b
  rw [Nat.mul_assoc]
theorem convAssoc (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (u v w : R→Nat) (t : R) : conv ks (conv ks u v) w t=conv ks u (conv ks v w) t := by
  rw [assocLeft ks hn hc,assocRight]
theorem totalMod3 (xs : List A) (f : A→Nat) :
    total xs f % 3 = total xs (fun a => f a % 3) % 3 := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [total]; omega
theorem convModCongr (ks : List R) (u u' v v' : R→Nat) (t : R)
    (hu : ∀ a, u a %3=u' a %3) (hv : ∀ a, v a %3=v' a %3) :
    conv ks u v t %3=conv ks u' v' t %3 := by
  unfold conv
  calc
    total ks (fun a => u a*v (t-a)) %3 =
        total ks (fun a => (u a*v (t-a))%3) %3 := totalMod3 _ _
    _ = total ks (fun a => (u' a*v' (t-a))%3) %3 := by
      apply congrArg (fun n : Nat => n%3)
      apply totalCongr; intro a
      rw [Nat.mul_mod (u a) (v (t-a)) 3, Nat.mul_mod (u' a) (v' (t-a)) 3,
        hu a,hv (t-a)]
    _ = total ks (fun a => u' a*v' (t-a)) %3 := (totalMod3 _ _).symm
theorem augConv (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (u v : R→Nat) : total ks (conv ks u v) = total ks u * total ks v := by
  calc
    total ks (conv ks u v) = total ks (fun t => total ks (fun a =>
        total ks (fun b => if a+b=t then u a*v b else 0))) := by
      apply totalCongr; intro t; exact convDouble ks hn hc u v t
    _ = total ks (fun a => total ks (fun b => total ks (fun t =>
        if a+b=t then u a*v b else 0))) := by
      rw [totalSwap]; apply totalCongr; intro a; rw [totalSwap]
    _ = total ks (fun a => total ks (fun b => u a*v b)) := by
      apply totalCongr; intro a; apply totalCongr; intro b
      exact keyOne ks (a+b) (fun _=>u a*v b) hn (hc (a+b))
    _ = total ks u * total ks v := by simp only [totalMulLeft,totalMulRight]
theorem convAddLeft (ks : List R) (u v w : R→Nat) (t : R) :
    conv ks (fun a=>u a+v a) w t=conv ks u w t+conv ks v w t := by
  unfold conv; simp only [Nat.add_mul,totalAdd]
theorem convAddRight (ks : List R) (u v w : R→Nat) (t : R) :
    conv ks u (fun a=>v a+w a) t=conv ks u v t+conv ks u w t := by
  unfold conv; simp only [Nat.mul_add,totalAdd]
theorem reindexBij (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (f g : R→R) (hfg : ∀ x,f (g x)=x) (hgf : ∀ x,g (f x)=x)
    (w : R→Nat) : total ks (fun a=>w (f a))=total ks w := by
  rw [←weightedReindex ks ks f w hn hc]
  apply totalCongr; intro k
  calc
    total ks (fun a=>if f a=k then w k else 0) =
        total ks (fun a=>if g k=a then w k else 0) := by
      apply totalCongr; intro a
      have h : f a=k ↔ g k=a := by
        constructor
        · intro he; rw [←he,hgf]
        · intro he; rw [←he,hfg]
      simp only [h]
    _ = w k := keyOne ks (g k) (fun _=>w k) hn (hc (g k))
def push (inv : R→R) (u : R→Nat) : R→Nat := fun t=>u (inv t)
theorem pushConv (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (f inv : R→R) (hfi : ∀ x,f (inv x)=x) (hif : ∀ x,inv (f x)=x)
    (hs : ∀ x y,inv (x-y)=inv x-inv y) (u v : R→Nat) (t : R) :
    conv ks (push inv u) (push inv v) t=push inv (conv ks u v) t := by
  unfold conv push
  calc
    total ks (fun a=>u (inv a)*v (inv (t-a))) =
        total ks (fun a=>u (inv a)*v (inv t-inv a)) := by
      apply totalCongr; intro a; rw [hs]
    _ = total ks (fun b=>u b*v (inv t-b)) :=
      reindexBij ks hn hc inv f hif hfi (fun b=>u b*v (inv t-b))
def delta (t : R) : Nat := if t=0 then 1 else 0
def ones (_ : R) : Nat := 1
theorem deltaLeft (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (u : R→Nat) (t : R) : conv ks delta u t=u t := by
  unfold conv delta
  calc
    total ks (fun a => (if a=0 then 1 else 0)*u (t-a)) =
        total ks (fun a=>if 0=a then u (t-a) else 0) := by
      apply totalCongr; intro a
      by_cases h : a=0
      · subst a; simp
      · have h' : 0≠a := Ne.symm h; simp [h,h']
    _ = u (t-0) := keyOne ks 0 (fun a=>u (t-a)) hn (hc 0)
    _ = u t := congrArg u (show t-0=t by grind only [])
theorem onesRight (ks : List R) (u : R→Nat) (t : R) :
    conv ks u ones t=total ks u := by simp [conv,ones]
theorem totalOnes (xs : List A) : total xs (fun _=>1)=xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [total,ih,Nat.add_comm]
theorem onesSquare (ks : List R) (t : R) : conv ks ones ones t=ks.length := by
  rw [onesRight]; exact totalOnes ks
theorem k0Complement (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (f inv : R→R) (hfi : ∀ x,f (inv x)=x) (hif : ∀ x,inv (f x)=x)
    (hs : ∀ x y,inv (x-y)=inv x-inv y) (X : R→Nat)
    (hCube : ∀ t, conv ks (conv ks X X) X t %3=X t%3)
    (hXJ : ∀ t, conv ks X ones t %3=1)
    (hJ : ks.length%3=1)
    (hI : ∀ t, (conv ks X X t + push inv X t)%3=(delta t+1)%3) :
    (∀ t, conv ks X X t%3=X t%3) ∧ (∀ t, (X t+push inv X t)%3=(delta t+1)%3) := by
  let Y := conv ks X X
  let Z := push inv X
  have hy : ∀ t, conv ks Y Y t %3=Y t%3 := by
    intro t
    change conv ks Y (conv ks X X) t %3=conv ks X X t%3
    rw [←convAssoc ks hn hc Y X X t]
    exact convModCongr ks (conv ks Y X) X X X t hCube (fun _=>rfl)
  have hyJ : ∀ t, conv ks Y ones t%3=1 := by
    intro t
    change conv ks (conv ks X X) ones t%3=1
    rw [convAssoc ks hn hc X X ones t]
    have e := convModCongr ks X X (conv ks X ones) ones t (fun _=>rfl) (by intro a; simpa [ones] using hXJ a)
    have ex := hXJ t
    omega
  have hyZ : ∀ t, conv ks Y Z t%3=1 := by
    intro t
    have e := convModCongr ks Y Y (fun a=>Y a+Z a) (fun a=>delta a+ones a) t
      (fun _=>rfl) (by intro a; simpa [Y,Z,ones] using hI a)
    simp only [convAddRight] at e
    have ed : conv ks Y delta t=Y t := by rw [convComm ks hn hc Y delta t,deltaLeft ks hn hc]
    have e1 := hy t
    have e2 := hyJ t
    omega
  have hz : ∀ t, conv ks Z Z t%3=Z t%3 := by
    intro t
    have hsum : ∀ a,(Y a+Z a)%3=(delta a+ones a)%3 := by intro a; simpa [Y,Z,ones] using hI a
    have e := convModCongr ks (fun a=>Y a+Z a) (fun a=>delta a+ones a)
      (fun a=>Y a+Z a) (fun a=>delta a+ones a) t hsum hsum
    simp only [convAddLeft,convAddRight] at e
    have e1 := hy t
    have e2 := hyZ t
    have e3 : conv ks Z Y t%3=1 := by rw [convComm ks hn hc Z Y t]; exact hyZ t
    have edd := deltaLeft ks hn hc delta t
    have edj := deltaLeft ks hn hc ones t
    have ejd : conv ks ones delta t=1 := by rw [convComm ks hn hc ones delta t,deltaLeft ks hn hc]; rfl
    have ejj := onesSquare ks t
    have ei := hsum t
    simp only [ones] at edj ei
    omega
  have hx : ∀ t,Y t%3=X t%3 := by
    intro t
    have h := hz (f t)
    change conv ks (push inv X) (push inv X) (f t)%3=push inv X (f t)%3 at h
    rw [pushConv ks hn hc f inv hfi hif hs X X (f t)] at h
    simpa [push,Y,hif] using h
  refine ⟨hx,?_⟩
  intro t
  have h := hI t
  have hh := hx t
  change conv ks X X t%3=X t%3 at hh
  omega
#print axioms totalMulRight
#print axioms totalMulLeft
#print axioms convDouble
#print axioms convComm
#print axioms assocLeft
#print axioms assocRight
#print axioms convAssoc
#print axioms totalMod3
#print axioms convModCongr
#print axioms augConv
#print axioms convAddLeft
#print axioms convAddRight
#print axioms reindexBij
#print axioms pushConv
#print axioms deltaLeft
#print axioms onesRight
#print axioms totalOnes
#print axioms onesSquare
#print axioms k0Complement
end Conv
end HallFrob

-- DRAFT ONLY until checked; append to accepted Conv.
namespace HallFrob
section Support
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
def coeff (xs : List R) (t : R) : Nat := total xs (fun a=>if a=t then 1 else 0)
theorem coeffWeighted (ks xs : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (w : R→Nat) : total ks (fun a=>coeff xs a*w a)=total xs w := by
  calc
    total ks (fun a=>coeff xs a*w a) =
        total ks (fun a=>total xs (fun b=>if b=a then w a else 0)) := by
      apply totalCongr; intro a
      unfold coeff
      rw [←totalMulRight]
      apply totalCongr; intro b
      by_cases h : b=a <;> simp [h]
    _ = total xs w := weightedReindex xs ks id w hn hc
def sumPred (t : R) (a b c : R) : Bool := decide (a+b+c=t)
theorem tripleCoeff (ks xs : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (t : R) : tripleDirect ks (coeff xs) (coeff xs) (coeff xs) t = T (sumPred t) xs xs xs := by
  calc
    tripleDirect ks (coeff xs) (coeff xs) (coeff xs) t =
      total ks (fun a=>coeff xs a*total ks (fun b=>coeff xs b*coeff xs (t-a-b))) := by
        unfold tripleDirect
        apply totalCongr; intro a
        rw [←totalMulLeft]
        apply totalCongr; intro b
        rw [Nat.mul_assoc]
    _ = total xs (fun a=>total ks (fun b=>coeff xs b*coeff xs (t-a-b))) :=
      coeffWeighted ks xs hn hc _
    _ = total xs (fun a=>total xs (fun b=>coeff xs (t-a-b))) := by
      apply totalCongr; intro a
      exact coeffWeighted ks xs hn hc _
    _ = T (sumPred t) xs xs xs := by
      unfold T
      apply totalCongr; intro a
      apply totalCongr; intro b
      unfold coeff
      apply totalCongr; intro c
      have h : c=t-a-b ↔ a+b+c=t := by grind only []
      simp [sumPred,h]
theorem sumPred12 (t a b c : R) : sumPred t a b c=sumPred t b a c := by
  have h : a+b+c=b+a+c := by grind only []
  simp [sumPred,h]
theorem sumPred23 (t a b c : R) : sumPred t a b c=sumPred t a c b := by
  have h : a+b+c=a+c+b := by grind only []
  simp [sumPred,h]
theorem cubeDiagonal (ks xs : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (t : R) : conv ks (conv ks (coeff xs) (coeff xs)) (coeff xs) t%3 =
       total xs (fun a=>if a+a+a=t then 1 else 0)%3 := by
  rw [assocLeft ks hn hc, tripleCoeff ks xs hn hc]
  have e := frobeniusCount (sumPred t) (sumPred12 t) (sumPred23 t) xs
  simpa [sumPred] using e
def tripleIdx (a : R) : R := a+a+a
theorem cubePush3 (ks xs : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (inv : R→R) (hfi : ∀ x,tripleIdx (inv x)=x) (hif : ∀ x,inv (tripleIdx x)=x)
    (t : R) : conv ks (conv ks (coeff xs) (coeff xs)) (coeff xs) t%3 =
      coeff xs (inv t)%3 := by
  rw [cubeDiagonal ks xs hn hc]
  unfold coeff
  apply congrArg (fun n : Nat=>n%3)
  apply totalCongr; intro a
  have h : a+a+a=t ↔ a=inv t := by
    constructor
    · intro e
      have he := congrArg inv e
      change inv (tripleIdx a)=inv t at he
      simpa [hif] using he
    · intro e; subst a; exact hfi t
  simp only [h]
theorem coeffIndicator (xs : List R) (hn : xs.Nodup) (t : R) :
    coeff xs t=(if t∈xs then 1 else 0) := by
  have e : coeff xs t=total xs (fun a=>if t=a then 1 else 0) := by
    unfold coeff
    apply totalCongr; intro a
    have h : a=t ↔ t=a := eq_comm
    simp only [h]
  rw [e]
  by_cases h : t∈xs
  · rw [if_pos h]; exact keyOne xs t (fun _=>1) hn h
  · rw [if_neg h]; exact keyAbsent xs t (fun _=>1) h
theorem cubeStable (ks xs : List R) (hk : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (hx : xs.Nodup) (inv : R→R) (hfi : ∀ x,tripleIdx (inv x)=x) (hif : ∀ x,inv (tripleIdx x)=x)
    (hstable : ∀ a,a∈xs ↔ tripleIdx a∈xs) (t : R) :
    conv ks (conv ks (coeff xs) (coeff xs)) (coeff xs) t%3=coeff xs t%3 := by
  rw [cubePush3 ks xs hk hc inv hfi hif]
  have hs := hstable (inv t)
  rw [hfi t] at hs
  simp only [coeffIndicator xs hx (inv t), coeffIndicator xs hx t, hs]
theorem tripleMulInverse (c : R) (h : c+c+c=1) :
    (∀ x : R,tripleIdx (c*x)=x) ∧ (∀ x : R,c*tripleIdx x=x) := by
  constructor
  · intro x; unfold tripleIdx; grind only []
  · intro x; unfold tripleIdx; grind only []
theorem coeffAug (ks xs : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks) :
    total ks (coeff xs)=xs.length := by
  have h := coeffWeighted ks xs hn hc (fun _=>1)
  simpa [totalOnes] using h
theorem coeffLeOne (xs : List R) (hx : xs.Nodup) (t : R) : coeff xs t≤1 := by
  rw [coeffIndicator xs hx t]; split <;> omega
end Support
theorem inverseThreeFin (v : Nat) [NeZero v] (hv : v%3=1) :
    ∃ c : Fin v, c+c+c=1 := by
  let m := v/3
  have he : v=3*m+1 := by
    have hh := Nat.mod_add_div v 3
    dsimp [m]
    omega
  let a := 2*m+1
  refine ⟨Fin.ofNat v a, ?_⟩
  apply Fin.ext
  change (((a%v+a%v)%v+a%v)%v)=1%v
  rw [←Nat.add_mod a a v, ←Nat.add_mod (a+a) a v]
  have ha : a+a+a=2*v+1 := by dsimp [a]; omega
  rw [ha, Nat.add_mod (2*v) 1 v]
  simp
#print axioms coeffWeighted
#print axioms tripleCoeff
#print axioms sumPred12
#print axioms sumPred23
#print axioms cubeDiagonal
#print axioms cubePush3
#print axioms coeffIndicator
#print axioms cubeStable
#print axioms tripleMulInverse
#print axioms coeffAug
#print axioms coeffLeOne
#print axioms inverseThreeFin
end HallFrob


namespace HallCharThree
variable {R : Type} [Lean.Grind.CommRing R]
theorem shiftedIdem (x j : R) (hx : x*x*x=x) (hj : j*j=j) (hxj : x*j=j) :
    (1+j-x*x)*(1+j-x*x)=1+j-x*x := by
  have hy : (x*x)*(x*x)=x*x := by grind only []
  have hyj : (x*x)*j=j := by grind only []
  grind only []
theorem pullIdem (σ : R → R) (hm : ∀ a b, σ (a*b)=σ a*σ b)
    (hi : Function.Injective σ) (x j : R) (hx : x*x*x=x) (hj : j*j=j)
    (hxj : x*j=j) (hσ : σ x = 1+j-x*x) : x*x=x := by
  apply hi
  calc
    σ (x*x) = σ x * σ x := hm x x
    _ = σ x := by rw [hσ]; exact shiftedIdem x j hx hj hxj
theorem complementIdentity (σ : R → R) (hm : ∀ a b, σ (a*b)=σ a*σ b)
    (hi : Function.Injective σ) (x j : R) (hx : x*x*x=x) (hj : j*j=j)
    (hxj : x*j=j) (hσ : σ x = 1+j-x*x) : x+σ x=1+j := by
  have he := pullIdem σ hm hi x j hx hj hxj hσ
  grind only []
theorem unwrapBinary (a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤2)
    (h : (a+b)%3=c%3) : a+b=c := by omega
theorem augmentationExit (k : Nat) (hk : 0<k) (h : 2*(2*k+1)=k*k+k+2) : k=3 := by
  have he : k*k=3*k := by omega
  by_cases hlt : k<3
  · have hh := Nat.mul_lt_mul_of_pos_right hlt hk
    omega
  · by_cases hgt : 3<k
    · have hh := Nat.mul_lt_mul_of_pos_right hgt hk
      omega
    · omega
#print axioms shiftedIdem
#print axioms pullIdem
#print axioms complementIdentity
#print axioms unwrapBinary
#print axioms augmentationExit
end HallCharThree

namespace FourfoldOdd
variable {R : Type} [Lean.Grind.CommRing R]

def iter (f : R → R) : Nat → R → R
  | 0, x => x
  | n+1, x => f (iter f n x)
def weight (f : R → R) (a : R) : Nat → R
  | 0 => 1
  | n+1 => f (weight f a n)*a
def sign (n : Nat) : R := if n%2=0 then 1 else -1

theorem signStep (n : Nat) : (sign (R:=R) (n+1))= -(sign (R:=R) n) := by
  unfold sign
  by_cases h : n%2=0
  · have h' : (n+1)%2≠0 := by omega
    simp [h,h']
  · have h' : (n+1)%2=0 := by omega
    simp [h,h']
    grind only []

theorem signImage (f : R → R) (h1:f 1=1) (hneg:∀ x,f (-x)= -(f x)) (n:Nat) :
    f (sign (R:=R) n)=sign (R:=R) n := by
  unfold sign
  split <;> simp [h1,hneg]

theorem iterateWeight (f : R → R) (h1:f 1=1) (hm:∀ x y,f (x*y)=f x*f y)
    (hn:∀ x,f (-x)= -(f x)) (a x:R) (hx:f x= -(a*x)) (n:Nat) :
    iter f n x=sign (R:=R) n*weight f a n*x := by
  induction n with
  | zero => simp [iter,sign,weight]; grind only []
  | succ n ih =>
    rw [iter,ih,hm,hm,signImage f h1 hn,hx,weight,signStep]
    grind only []

theorem weightSquare (f : R → R) (hm:∀ x y,f (x*y)=f x*f y) (a:R) (n:Nat) :
    weight f (a*a) n=weight f a n*weight f a n := by
  induction n with
  | zero => simp [weight]; grind only []
  | succ n ih =>
    rw [weight,ih,hm,weight]
    grind only []

theorem negFixedZero (w : R) (h3 : (1:R)+1+1=0) (hw : w = -w) : w=0 := by
  have h3w := congrArg (fun r : R => r*w) h3
  have h2w : w+w=0 := by grind only []
  have hw3 : w+w+w=0 := by
    calc
      w+w+w=((1:R)+1+1)*w := by grind only []
      _=0*w := h3w
      _=0 := by grind only []
  have hw0 : (w+w)+w=w := by rw [h2w]; grind only []
  exact hw0.symm.trans hw3

theorem oddProduct (f : R → R) (h1:f 1=1)
    (hm:∀ x y,f (x*y)=f x*f y) (hn:∀ x,f (-x)= -(f x))
    (hs:∀ x y, f (x-y)=f x-f y) (ha:∀ x y,f (x+y)=f x+f y)
    (h3:(1:R)+1+1=0) (U P Q J:R)
    (hU:f U= -(U*U)) (hP:f P= -(U*P)) (hQ:f Q=P*P+U*Q-J) (hJ:U*J=0)
    (m:Nat) (ho:m%2=1) (hper:∀ x,iter f m x=x) :
    P*P=U*Q := by
  let W:=P*P-U*Q
  have hw : f W= -((U*U)*W) := by
    change f (P*P-U*Q)= -((U*U)*(P*P-U*Q))
    rw [hs,hm,hm,hP,hU,hQ]
    have htwo : (1:R)+1 = -(1:R) := by grind only []
    grind only []
  let T:=weight f U m
  have hs' : sign (R:=R) m = -1 := by simp [sign,show m%2≠0 by omega]
  have hu:=iterateWeight f h1 hm hn U U hU m
  have hp:=iterateWeight f h1 hm hn U P hP m
  rw [hper,hs'] at hu hp
  change U=(-1:R)*T*U at hu
  change P=(-1:R)*T*P at hp
  have htw : T*W= -W := by
    change T*(P*P-U*Q)= -(P*P-U*Q)
    grind only []
  have htw2 : T*T*W=W := by
    have hh := congrArg (fun x : R => T*x) htw
    grind only []
  have hwm:=iterateWeight f h1 hm hn (U*U) W hw m
  rw [hper,hs',weightSquare f hm U m] at hwm
  change W=(-1:R)*(T*T)*W at hwm
  have hnegW : W = -W := by
    have hmmm : (-1:R)*(T*T)*W = -(T*T*W) := by grind only []
    rw [hmmm,htw2] at hwm
    exact hwm
  have hzero : W=0 := negFixedZero W h3 hnegW
  change P*P-U*Q=0 at hzero
  grind only []
#print axioms signStep
#print axioms signImage
#print axioms iterateWeight
#print axioms weightSquare
#print axioms negFixedZero
#print axioms oddProduct
end FourfoldOdd

namespace FourfoldTriangleCount
def sumOver {A : Type} (xs : List A) (f : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | a :: rest => f a + sumOver rest f

theorem sumZero {A : Type} (xs : List A) : sumOver xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [sumOver, ih]

theorem sumAdd {A : Type} (xs : List A) (f g : A → Nat) :
    sumOver xs (fun x => f x + g x) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [sumOver, ih]
    omega

theorem sumConst {A : Type} (xs : List A) (n : Nat) :
    sumOver xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [sumOver]
  | cons a rest ih =>
    simp only [sumOver, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem sumCongr {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x = g x) : sumOver xs f = sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have ha : f a = g a := h a (by simp)
    have ht : ∀ x ∈ rest, f x = g x := by
      intro x hx
      exact h x (by simp [hx])
    simp only [sumOver, ha, ih ht]

theorem sumSwap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumOver xs (fun x => sumOver ys (f x)) =
    sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil => simpa only [sumOver] using (sumZero ys).symm
  | cons a rest ih =>
    simp only [sumOver, ih]
    rw [sumAdd]

theorem sumLower {A : Type} (xs : List A) (f : A → Nat)
    (h : ∀ x ∈ xs, 1 ≤ f x) : xs.length ≤ sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons a rest ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [sumOver, List.length_cons]
    omega

theorem eachOne {A : Type} (xs : List A) (f : A → Nat)
    (h : ∀ x ∈ xs, 1 ≤ f x) (hs : sumOver xs f = xs.length) :
    ∀ x ∈ xs, f x = 1 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ rest, 1 ≤ f x := fun x hx => h x (by simp [hx])
    have hl := sumLower rest f ht
    simp only [sumOver, List.length_cons] at hs
    have ha1 : f a = 1 := by omega
    have heq : sumOver rest f = rest.length := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha1
    · exact ih ht heq x hx

theorem lambdaFive {E T : Type} (es : List E) (ts : List T)
    (maj min : E → T → Nat) (lam : E → Nat)
    (hmr : ∀ e ∈ es, sumOver ts (maj e) = 2)
    (hmc : ∀ t ∈ ts, sumOver es (fun e => maj e t) = 2)
    (hnr : ∀ e ∈ es, 1 ≤ sumOver ts (min e))
    (hnc : ∀ t ∈ ts, sumOver es (fun e => min e t) = 1)
    (hlam : ∀ e ∈ es, lam e = 4 + sumOver ts (min e)) :
    ∀ e ∈ es, lam e = 5 := by
  have hleft := sumCongr es (fun e => sumOver ts (maj e)) (fun _ => 2) hmr
  have hright := sumCongr ts (fun t => sumOver es (fun e => maj e t)) (fun _ => 2) hmc
  rw [sumConst] at hleft hright
  have hswap := sumSwap es ts maj
  have hlen : es.length = ts.length := by omega
  have hminor := sumCongr ts (fun t => sumOver es (fun e => min e t)) (fun _ => 1) hnc
  rw [sumConst, Nat.mul_one] at hminor
  have hs : sumOver es (fun e => sumOver ts (min e)) = es.length := by
    rw [sumSwap es ts min, hminor, hlen]
  have hone := eachOne es (fun e => sumOver ts (min e)) hnr hs
  intro e he
  rw [hlam e he, hone e he]

#print axioms sumZero
#print axioms sumAdd
#print axioms sumConst
#print axioms sumCongr
#print axioms sumSwap
#print axioms sumLower
#print axioms eachOne
#print axioms lambdaFive
end FourfoldTriangleCount

-- Append to accepted Skew+Support+V3.
namespace FourfoldSums
open FourfoldStructural
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
def eraseZero (xs : List R) : List R := xs.filter (fun x => decide (x≠0))
def symmetricX (xs : List R) : List R := (0:R)::(xs ++ xs.map (fun x=>-x))
theorem eraseZeroMem (xs : List R) (x : R) : x∈eraseZero xs ↔ x∈xs ∧ x≠0 := by
  simp [eraseZero]
theorem eraseZeroNodup (xs : List R) (hn : xs.Nodup) : (eraseZero xs).Nodup := by
  exact List.Pairwise.filter _ hn
theorem eraseZeroAbsent (xs : List R) (h : (0:R)∉xs) : eraseZero xs = xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have ha : a≠0 := by intro he; apply h; simp [he]
    have ht : (0:R)∉tail := fun he => h (by simp [he])
    have hf : tail.filter (fun x : R => decide (x≠0))=tail := ih ht
    change (a::tail).filter (fun x : R => decide (x≠0)) = a::tail
    have hdec : decide (a≠0) = true := by simp [ha]
    rw [List.filter_cons, if_pos hdec, hf]
theorem eraseZeroLength (xs : List R) (hn : xs.Nodup) (hz : (0:R)∈xs) :
    (eraseZero xs).length+1=xs.length := by
  induction xs with
  | nil => simp at hz
  | cons a tail ih =>
    have h := List.nodup_cons.mp hn
    by_cases ha : a=0
    · subst a
      have hf : tail.filter (fun x : R => decide (x≠0))=tail := eraseZeroAbsent tail h.1
      change ((0::tail).filter (fun x : R => decide (x≠0))).length+1=(0::tail).length
      have hdec : ¬ decide ((0:R)≠0)=true := by simp
      rw [List.filter_cons, if_neg hdec, hf]
      rfl
    · have ht : (0:R)∈tail := by
        rcases List.mem_cons.mp hz with he | he
        · exact False.elim (ha he.symm)
        · exact he
      have hi := ih h.2 ht
      simp [eraseZero,ha,List.length_cons] at hi ⊢ <;> omega
theorem eraseZeroNegDisjoint (D : R→Prop) (hU : DifferenceUnique D) (xs : List R)
    (hz : D 0) (hd : ∀ a∈xs,D a) : ∀ x, x∈eraseZero xs → -x∉eraseZero xs := by
  intro x hx hnx
  obtain ⟨hx,hne⟩ := (eraseZeroMem xs x).mp hx
  obtain ⟨hnx,hnne⟩ := (eraseZeroMem xs (-x)).mp hnx
  have hh := hU x 0 0 (-x) (hd x hx) hz hz (hd (-x) hnx) hne (Ne.symm hnne) (by grind only [])
  exact hne hh.1
theorem symmetricXNodup (xs : List R) (hn : xs.Nodup) (hz : (0:R)∉xs)
    (hdis : ∀ x, x∈xs → -x∉xs) : (symmetricX xs).Nodup := by
  have htail := appendNodup xs (xs.map (fun x=>-x)) hn (negListNodup xs hn)
    (fun x hx hm => hdis x hx ((negListMem xs x).mp hm))
  apply List.nodup_cons.mpr
  refine ⟨?_,htail⟩
  intro h
  rcases List.mem_append.mp h with h | h
  · exact hz h
  · have hh := (negListMem xs 0).mp h
    have he : -(0:R)=0 := by grind only []
    rw [he] at hh
    exact hz hh
theorem symmetricXLength (xs : List R) : (symmetricX xs).length=2*xs.length+1 := by
  simp only [symmetricX,List.length_cons,List.length_append,List.length_map]
  omega
theorem symmetricXMem (xs : List R) (x : R) : x∈symmetricX xs ↔ x=0 ∨ x∈xs ∨ -x∈xs := by
  simp only [symmetricX,List.mem_cons,List.mem_append,negListMem]
theorem symmetricXNeg (xs : List R) (x : R) : x∈symmetricX xs ↔ -x∈symmetricX xs := by
  rw [symmetricXMem,symmetricXMem]
  have hh : -(-x)=x := by grind only []
  have hz : -x=0 ↔ x=0 := by constructor <;> intro h <;> grind only []
  rw [hh,hz]
  constructor <;> intro h <;> rcases h with h | h | h
  all_goals first | exact Or.inl h | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h)

theorem tallyCongrMembers (P Q : α→Bool) (xs : List α)
    (h : ∀ a∈xs,P a=Q a) : tally P xs=tally Q xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have hh := h a (by simp)
    have ht : ∀ x∈tail,P x=Q x := fun x hx => h x (by simp [hx])
    simp only [tally,hh,ih ht]
theorem tallyAllTrue (xs : List α) : tally (fun _=>true) xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp [tally,ih] <;> omega
theorem diffRow (xs ys : List R) (hn : ys.Nodup) (g : R) :
    pairTally (fun a b=>decide (a-b=g)) xs ys = tally (fun a=>decide (a-g∈ys)) xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have hf : (fun b : R=>decide (a-b=g))=(fun b : R=>decide (b=a-g)) := by
      funext b
      by_cases h : a-b=g
      · have h' : b=a-g := by grind only []
        subst b
        have he : a-(a-g)=g := by grind only []
        simp [he]
      · have h' : b≠a-g := by intro h'; apply h; grind only []
        simp only [h,h',decide_true,decide_false]
    have hr : tally (fun b : R=>decide (a-b=g)) ys = if a-g∈ys then 1 else 0 := by
      rw [hf, tallyNodupEq _ _ hn]
    simp only [pairTally,tally,ih,hr]
    by_cases h : a-g∈ys <;> simp [h]
def diffCoeff (xs : List R) (g : R) : Nat := pairTally (fun a b=>decide (a-b=g)) xs xs
theorem diffCoeffZero (xs : List R) (hn : xs.Nodup) : diffCoeff xs 0=xs.length := by
  unfold diffCoeff
  rw [diffRow xs xs hn]
  have he : tally (fun a : R=>decide (a-0∈xs)) xs = tally (fun _=>true) xs := by
    apply tallyCongrMembers
    intro a ha
    have h : a-0=a := by grind only []
    simp [h,ha]
  rw [he,tallyAllTrue]
theorem diffCoeffOne (D : R→Prop) (hU : DifferenceUnique D) (xs : List R)
    (hn : xs.Nodup) (hd : ∀ a∈xs,D a) (g u v : R) (hg : g≠0)
    (hu : u∈xs) (hv : v∈xs) (huv : u-v=g) : diffCoeff xs g=1 := by
  unfold diffCoeff
  rw [diffRow xs xs hn]
  have hh : tally (fun a : R=>decide (a-g∈xs)) xs = tally (fun a=>decide (a=u)) xs := by
    apply tallyCongrMembers
    intro a ha
    by_cases hm : a-g∈xs
    · have hua : u≠v := by intro he; apply hg; grind only []
      have haa : a≠a-g := by intro he; apply hg; grind only []
      have hEq : a-(a-g)=u-v := by grind only []
      have h := (hU a (a-g) u v (hd a ha) (hd (a-g) hm) (hd u hu) (hd v hv) haa hua hEq).1
      subst a
      simp [hm]
    · have h : a≠u := by
        intro he
        apply hm
        have hEq : a-g=v := by grind only []
        rw [hEq]
        exact hv
      simp only [hm,h,decide_true,decide_false]
  rw [hh,tallyNodupEq _ _ hn]
  simp [hu]
theorem diffWithZero (xs : List R) (hn : xs.Nodup) (g : R) :
    diffCoeff ((0:R)::xs) g = (if g=0 then 1 else 0) + (if g∈xs then 1 else 0) + (if -g∈xs then 1 else 0) + diffCoeff xs g := by
  have hleft : (fun b : R => decide (0-b=g)) = (fun b : R => decide (b= -g)) := by
    funext b
    by_cases h : 0-b=g
    · have he : b= -g := by grind only []
      subst b
      have hz : (0:R)-(-g)=g := by grind only []
      simp [hz]
    · have he : b≠ -g := by intro he; apply h; grind only []
      simp only [h,he,decide_true,decide_false]
  have hright : (fun a : R=>decide (a-0=g)) = (fun a : R=>decide (a=g)) := by
    funext a
    have he : a-0=a := by grind only []
    rw [he]
  have hzero : (0:R)-0=0 := by grind only []
  unfold diffCoeff
  simp only [pairTally,pairTallyRight (fun a b : R=>decide (a-b=g)) xs xs 0,tally,hleft,hright,hzero]
  rw [tallyNodupEq _ _ hn,tallyNodupEq _ _ hn]
  by_cases hg : g=0
  · subst g; simp <;> omega
  · have hz : (0:R)≠g := Ne.symm hg
    simp [hg,hz] <;> omega
#print axioms eraseZeroMem
#print axioms eraseZeroNodup
#print axioms eraseZeroAbsent
#print axioms eraseZeroLength
#print axioms eraseZeroNegDisjoint
#print axioms symmetricXNodup
#print axioms symmetricXLength
#print axioms symmetricXMem
#print axioms symmetricXNeg
#print axioms tallyCongrMembers
#print axioms tallyAllTrue
#print axioms diffRow
#print axioms diffCoeffZero
#print axioms diffCoeffOne
#print axioms diffWithZero
end FourfoldSums

namespace HallFrob
open FourfoldSums
section Double
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
def doubleIdx (a : R) : R := a+a
theorem doubleMulInverse (c : R) (h : c+c=1) :
    (∀ x : R,doubleIdx (c*x)=x) ∧ (∀ x : R,c*doubleIdx x=x) := by
  constructor
  · intro x; unfold doubleIdx; grind only []
  · intro x; unfold doubleIdx; grind only []
theorem mulInverseSub (c x y : R) : c*(x-y)=c*x-c*y := by grind only []
theorem totalMap (xs : List A) (f : A→B) (w : B→Nat) :
    total (xs.map f) w=total xs (fun a=>w (f a)) := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp [total,ih]
theorem coeffMapPush (xs : List R) (f inv : R→R)
    (hfi : ∀ a,f (inv a)=a) (hif : ∀ a,inv (f a)=a) (t : R) :
    coeff (xs.map f) t=push inv (coeff xs) t := by
  unfold coeff push
  rw [totalMap]
  apply totalCongr; intro a
  have h : f a=t ↔ a=inv t := by
    constructor
    · intro he; have e:=congrArg inv he; simpa [hif] using e
    · intro he; rw [he,hfi]
  simp only [h]
theorem deltaAug (ks : List R) (hn : ks.Nodup) (hc : ∀ a : R,a∈ks) :
    total ks (delta : R→Nat)=1 := by
  calc
    total ks (delta : R→Nat) = total ks (fun a=>if (0:R)=a then 1 else 0) := by
      unfold delta
      apply totalCongr; intro a
      have h : a=0 ↔ 0=a := by constructor <;> intro he <;> exact he.symm
      simp only [h]
    _ = 1 := keyOne ks 0 (fun _=>1) hn (hc 0)
theorem complementCard (ks xs : List R) (hk : ks.Nodup) (hc : ∀ a : R,a∈ks)
    (hx : xs.Nodup) (f inv : R→R) (hfi : ∀ a,f (inv a)=a) (hif : ∀ a,inv (f a)=a)
    (hComp : ∀ t,(coeff xs t+push inv (coeff xs) t)%3=(delta t+1)%3) :
    2*xs.length=ks.length+1 := by
  have hExact : ∀ t,coeff xs t+push inv (coeff xs) t=delta t+1 := by
    intro t
    have h1 := coeffLeOne xs hx t
    have h2 : push inv (coeff xs) t≤1 := coeffLeOne xs hx (inv t)
    have hd : delta t≤1 := by unfold delta; split <;> omega
    have he := hComp t
    omega
  have e := totalCongr ks (fun t=>coeff xs t+push inv (coeff xs) t) (fun t=>delta t+1) hExact
  have ea : total ks (coeff xs)=xs.length := coeffAug ks xs hk hc
  have ep : total ks (push inv (coeff xs))=xs.length := by
    change total ks (fun t=>coeff xs (inv t))=xs.length
    rw [reindexBij ks hk hc inv f hif hfi (coeff xs),ea]
  have ed := deltaAug ks hk hc
  have eo := totalOnes ks
  rw [totalAdd,totalAdd,ea,ep,ed,eo] at e
  omega
theorem k0CardExit (k : Nat) (hk : 0<k) (ks xs : List R)
    (hks : ks.length=k*k+k+1) (hxs : xs.length=2*k+1)
    (hCard : 2*xs.length=ks.length+1) : k=3 := by
  have he : k*k=3*k := by omega
  by_cases hl : k<3
  · have hh := Nat.mul_lt_mul_of_pos_right hl hk; omega
  · by_cases hg : 3<k
    · have hh := Nat.mul_lt_mul_of_pos_right hg hk; omega
    · omega
end Double
theorem inverseTwoFin (v : Nat) [NeZero v] (hv : v%2=1) :
    ∃ c : Fin v, c+c=1 := by
  let m := v/2
  have he : v=2*m+1 := by
    have hh := Nat.mod_add_div v 2
    dsimp [m]
    omega
  let a := m+1
  refine ⟨Fin.ofNat v a, ?_⟩
  apply Fin.ext
  change ((a%v+a%v)%v)=1%v
  rw [←Nat.add_mod a a v]
  have ha : a+a=v+1 := by dsimp [a]; omega
  rw [ha,Nat.add_mod v 1 v]
  simp
theorem hallOdd (k : Nat) : (k*k+k+1)%2=1 := by
  have hh : k%2=0 ∨ k%2=1 := by omega
  rcases hh with h | h <;>
    simp only [Nat.add_mod (k*k+k) 1 2, Nat.add_mod (k*k) k 2, Nat.mul_mod k k 2, h] <;> decide
theorem hallCharThree (k : Nat) (h : k%3=0) : (k*k+k+1)%3=1 := by
  simp only [Nat.add_mod (k*k+k) 1 3,Nat.add_mod (k*k) k 3,Nat.mul_mod k k 3,h] <;> decide
theorem tripleStableX (v : Nat) [NeZero v] (hv:v%3=1)
    (D : List (Fin v)) (dn:D.Nodup)
    (hD : ∀ x : Fin v,x∈D→(3:Fin v)*x∈D) :
    ∀ x : Fin v, x∈symmetricX (eraseZero D) ↔ tripleIdx x∈symmetricX (eraseZero D) := by
  let E := eraseZero D
  obtain ⟨c,hc⟩ := inverseThreeFin v hv
  have hi := tripleMulInverse c hc
  have hinj : ∀ a b : Fin v,tripleIdx a=tripleIdx b→a=b := by
    intro a b h
    have ha := hi.2 a
    have hb := hi.2 b
    rw [h] at ha
    exact ha.symm.trans hb
  have h0 : tripleIdx (0:Fin v)=0 := by unfold tripleIdx; grind only []
  have hzero : ∀ x : Fin v,tripleIdx x=0↔x=0 := by
    intro x
    constructor
    · intro h; exact hinj x 0 (h.trans h0.symm)
    · rintro rfl; exact h0
  have hcl : ∀ x : Fin v,x∈E→tripleIdx x∈E := by
    intro x hx
    have h := (eraseZeroMem D x).mp hx
    have ht : tripleIdx x∈D := by
      have he : tripleIdx x=(3:Fin v)*x := by unfold tripleIdx; grind only []
      rw [he]
      exact hD x h.1
    exact (eraseZeroMem D _).mpr ⟨ht,fun h' => h.2 ((hzero x).mp h')⟩
  have hEn : E.Nodup := eraseZeroNodup D dn
  have hmapn : (E.map tripleIdx).Nodup := HallCount.nodupMapOfInjOn tripleIdx E hEn (fun x _ y _ he => hinj x y he)
  have hsub : ∀ x,x∈E.map tripleIdx→x∈E := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y,hy,rfl⟩
    exact hcl y hy
  have hrev : ∀ x,x∈E→x∈E.map tripleIdx := by
    intro x hx
    by_cases hh:x∈E.map tripleIdx
    · exact hh
    · have hnn : (x::E.map tripleIdx).Nodup := List.nodup_cons.mpr ⟨hh,hmapn⟩
      have hs : x::E.map tripleIdx ⊆ E := fun y hy => by
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        · exact hsub y hy
      have hbound := hnn.length_le_of_subset hs
      simp at hbound
      omega
  have hE : ∀ x : Fin v,tripleIdx x∈E↔x∈E := by
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp (hrev (tripleIdx x) hx) with ⟨y,hy,he⟩
      have e := hinj y x he
      simpa [e] using hy
    · exact hcl x
  have hneg : ∀ x : Fin v,tripleIdx (-x)= -tripleIdx x := by intro x; unfold tripleIdx; grind only []
  intro x
  rw [symmetricXMem,symmetricXMem,hzero x,hE x,←hneg x,hE (-x)]
#print axioms doubleMulInverse
#print axioms mulInverseSub
#print axioms totalMap
#print axioms coeffMapPush
#print axioms deltaAug
#print axioms complementCard
#print axioms k0CardExit
#print axioms inverseTwoFin
#print axioms hallOdd
#print axioms hallCharThree
#print axioms tripleStableX
end HallFrob

namespace FourfoldSums
open FourfoldStructural HallFrob
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]

theorem coeffTally (xs : List R) (g : R) :
    coeff xs g=tally (fun a=>decide (a=g)) xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    change (if a=g then 1 else 0)+coeff tail g=(if decide (a=g) then 1 else 0)+tally (fun a=>decide (a=g)) tail
    rw [ih]
    by_cases h:a=g <;> simp [h]
theorem tallyCoeffShift (ys : List R) (a g : R) :
    tally (fun b=>decide (a+b=g)) ys=coeff ys (g-a) := by
  rw [coeffTally]
  apply tallyCongrMembers
  intro b hb
  by_cases h : a+b=g
  · have he : b=g-a := by grind only []
    have hb1 : decide (a+b=g)=true := by simp [h]
    have hb2 : decide (b=g-a)=true := by simp [he]
    rw [hb1,hb2]
  · have he : b≠g-a := by intro he; apply h; grind only []
    simp [h,he]
theorem convPair (ks xs ys : List R) (hn:ks.Nodup) (hc:∀ a:R,a∈ks) (g:R) :
    conv ks (coeff xs) (coeff ys) g=pairTally (fun a b=>decide (a+b=g)) xs ys := by
  unfold conv
  rw [coeffWeighted ks xs hn hc (fun a=>coeff ys (g-a))]
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    change coeff ys (g-a)+total tail (fun a=>coeff ys (g-a))=tally (fun b=>decide (a+b=g)) ys+pairTally (fun a b=>decide (a+b=g)) tail ys
    rw [←tallyCoeffShift,ih]
theorem pairAppendLeft (P : α→α→Bool) (xs ys zs : List α) :
    pairTally P (xs++ys) zs=pairTally P xs zs+pairTally P ys zs := by
  induction xs with
  | nil => simp [pairTally]
  | cons a tail ih => simp only [List.cons_append,pairTally,ih]; omega
theorem pairAppendRight (P : α→α→Bool) (xs ys zs : List α) :
    pairTally P xs (ys++zs)=pairTally P xs ys+pairTally P xs zs := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp only [pairTally,tallyAppend,ih]; omega
theorem pairNilRight (P : α→α→Bool) (xs : List α) : pairTally P xs []=0 := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp [pairTally,tally,ih]
theorem pairTranspose (P : α→α→Bool) (xs ys : List α) :
    pairTally P xs ys=pairTally (fun a b=>P b a) ys xs := by
  induction xs with
  | nil => simp [pairTally,pairNilRight]
  | cons a tail ih => simp only [pairTally,pairTallyRight,ih]
theorem pairMapLeft (P : α→α→Bool) (f:α→α) (xs ys:List α) :
    pairTally P (xs.map f) ys=pairTally (fun a b=>P (f a) b) xs ys := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp only [List.map_cons,pairTally,ih]
theorem pairMapRight (P : α→α→Bool) (f:α→α) (xs ys:List α) :
    pairTally P xs (ys.map f)=pairTally (fun a b=>P a (f b)) xs ys := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp only [pairTally,tallyMap,ih]
def sumP (g a b:R) : Bool := decide (a+b=g)
theorem coeffNeg (E : List R) (g:R) :
    coeff (E.map (fun a=>-a)) g=coeff E (-g) := by
  rw [coeffTally,coeffTally,tallyMap]
  apply tallyCongrMembers
  intro a ha
  by_cases h:(-a)=g
  · have he : a= -g := by grind only []
    have h1:decide (-a=g)=true:=by simp [h]
    have h2:decide (a= -g)=true:=by simp [he]
    rw [h1,h2]
  · have he : a≠ -g := by intro he; apply h; grind only []
    simp [h,he]
theorem sumZeroLeft (E : List R) (g:R) : pairTally (sumP g) [0] E=coeff E g := by
  simp only [pairTally,Nat.add_zero,coeffTally]
  apply tallyCongrMembers
  intro a ha
  unfold sumP
  have he:(0:R)+a=a:=by grind only []
  rw [he]
theorem sumTranspose (xs ys : List R) (g:R) : pairTally (sumP g) xs ys=pairTally (sumP g) ys xs := by
  rw [pairTranspose (sumP g) xs ys]
  have he : (fun a b=>sumP g b a) = sumP g := by
    funext a b
    unfold sumP
    have he : b+a=a+b := by grind only []
    rw [he]
  rw [he]
theorem sumZeroRight (E : List R) (g:R) : pairTally (sumP g) E [0]=coeff E g := by
  rw [sumTranspose E [0] g,sumZeroLeft]
theorem sumNegNeg (E : List R) (g:R) :
    pairTally (sumP g) (E.map (fun a=>-a)) (E.map (fun a=>-a))=ordCoeff E (-g) := by
  rw [pairMapLeft,pairMapRight]
  unfold ordCoeff
  have h : (fun a b : R=>sumP g (-a) (-b))=(fun a b=>decide (a+b= -g)) := by
    funext a b
    unfold sumP
    by_cases h : (-a)+(-b)=g
    · have he:a+b= -g:=by grind only []
      have h1:decide ((-a)+(-b)=g)=true:=by simp [h]
      have h2:decide (a+b= -g)=true:=by simp [he]
      rw [h1,h2]
    · have he:a+b≠ -g:=by intro he;apply h;grind only []
      simp [h,he]
  rw [h]
theorem sumNegRight (E : List R) (g:R) :
    pairTally (sumP g) E (E.map (fun a=>-a))=diffCoeff E g := by
  rw [pairMapRight]
  unfold diffCoeff
  have h:(fun a b:R=>sumP g a (-b))=(fun a b=>decide (a-b=g)):=by
    funext a b
    unfold sumP
    have he:a+(-b)=a-b:=by grind only []
    rw [he]
  rw [h]
theorem sumNegLeft (E : List R) (g:R) :
    pairTally (sumP g) (E.map (fun a=>-a)) E=diffCoeff E g := by
  rw [sumTranspose (E.map (fun a=>-a)) E g,sumNegRight]
theorem sumExpansion (E : List R) (g:R) :
    pairTally (sumP g) (symmetricX E) (symmetricX E) =
      (if g=0 then 1 else 0)+2*(coeff E g+coeff E (-g))+
      ordCoeff E g+ordCoeff E (-g)+2*diffCoeff E g := by
  have h00 : pairTally (sumP g) [0] [0]=(if g=0 then 1 else 0) := by
    rw [sumZeroLeft]
    unfold coeff
    by_cases hg:g=0
    · subst g; simp [total]
    · have hn:(0:R)≠g:=Ne.symm hg
      simp [total,hg,hn]
  have h0E := sumZeroLeft E g
  have hE0 := sumZeroRight E g
  have h0N : pairTally (sumP g) [0] (E.map (fun a=>-a))=coeff E (-g) := (sumZeroLeft _ g).trans (coeffNeg E g)
  have hN0 : pairTally (sumP g) (E.map (fun a=>-a)) [0]=coeff E (-g) := (sumZeroRight _ g).trans (coeffNeg E g)
  change pairTally (sumP g) ([0]++(E++E.map (fun a=>-a))) ([0]++(E++E.map (fun a=>-a)))=_
  simp only [pairAppendLeft,pairAppendRight,h00,h0E,hE0,h0N,hN0,sumNegNeg,sumNegRight,sumNegLeft]
  have hC : pairTally (sumP g) E E=ordCoeff E g := rfl
  rw [hC]
  omega
theorem doubledCoeff (E : List R) (g:R) : coeff (E.map doubleIdx) g=diagCoeff E g := by
  rw [coeffTally,tallyMap]
  rfl
theorem doubledSymmetricCoeff (E : List R) (g:R) :
    coeff ((symmetricX E).map doubleIdx) g=(if g=0 then 1 else 0)+diagCoeff E g+diagCoeff E (-g) := by
  rw [coeffTally]
  simp only [symmetricX,List.map_cons,List.map_append,List.map_map,tally,tallyAppend,tallyMap]
  have hz : doubleIdx (0:R)=0 := by unfold doubleIdx; grind only []
  rw [hz]
  have he : tally (fun x:R=>decide (doubleIdx x=g)) E=diagCoeff E g := rfl
  have hn : tally (fun x:R=>decide (doubleIdx (-x)=g)) E=diagCoeff E (-g) := by
    unfold diagCoeff
    apply tallyCongrMembers
    intro a ha
    unfold doubleIdx
    by_cases h:(-a)+(-a)=g
    · have he:a+a= -g:=by grind only []
      have h1:decide ((-a)+(-a)=g)=true:=by simp [h]
      have h2:decide (a+a= -g)=true:=by simp [he]
      rw [h1,h2]
    · have he:a+a≠ -g:=by intro he;apply h;grind only []
      simp [h,he]
  simp only [Function.comp_apply]
  rw [he,hn]
  by_cases hg:g=0
  · subst g; simp <;> omega
  · have hne:(0:R)≠g:=Ne.symm hg
    simp [hg,hne] <;> omega
#print axioms coeffTally
#print axioms tallyCoeffShift
#print axioms convPair
#print axioms pairAppendLeft
#print axioms pairAppendRight
#print axioms pairNilRight
#print axioms pairTranspose
#print axioms pairMapLeft
#print axioms pairMapRight
#print axioms coeffNeg
#print axioms sumZeroLeft
#print axioms sumTranspose
#print axioms sumZeroRight
#print axioms sumNegNeg
#print axioms sumNegRight
#print axioms sumNegLeft
#print axioms sumExpansion
#print axioms doubledCoeff
#print axioms doubledSymmetricCoeff
end FourfoldSums

namespace FourfoldKZero
open FourfoldStructural FourfoldBridge FourfoldSums HallFrob FourfoldIntegrated FourfoldConcrete FourfoldCentering FourfoldOrbits
local instance nz (k : Nat) : NeZero (k*k+k+1) := ⟨by omega⟩

theorem centeredNoHoleZero (k : Nat) (D : List (Fin (k*k+k+1)))
    (hk : 6≤k) (hmod:k%3=0) (dn:D.Nodup) (ds:D.length=k+1)
    (h0 : (0:Fin (k*k+k+1))∈D)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover : ∀ x : Fin (k*k+k+1), x≠0→∃ b e,b∈D ∧ e∈D ∧ x=b-e)
    (hz:listTotal D=0) :
    FourSum (Deleted (fun x=>x∈D) 0) 0 := by
  classical
  by_cases hhole : FourSum (Deleted (fun x=>x∈D) 0) 0
  · exact hhole
  · exfalso
    let v := k*k+k+1
    let E := eraseZero D
    let X := symmetricX E
    let ks := List.finRange v
    have hksN : ks.Nodup := List.nodup_finRange _
    have hksAll : ∀ x:Fin v,x∈ks := by intro x; simp [ks]
    have hksLen : ks.length=k*k+k+1 := by simp [ks,v]
    have heN : E.Nodup := eraseZeroNodup D dn
    have he0 : (0:Fin v)∉E := by intro h; exact ((eraseZeroMem D 0).mp h).2 rfl
    have heLen : E.length=k := by
      have h := eraseZeroLength D dn h0
      change E.length+1=D.length at h
      omega
    have hXlen : X.length=2*k+1 := by
      change (symmetricX E).length=2*k+1
      rw [symmetricXLength,heLen]
    have hxN : X.Nodup := symmetricXNodup E heN he0 (eraseZeroNegDisjoint (fun x=>x∈D) hu D h0 (fun _ h=>h))
    have hEn : ∀ x:Fin v,x∈E→Deleted (fun y=>y∈D) 0 x := fun x hx => (eraseZeroMem D x).mp hx
    have hUe : DifferenceUnique (Deleted (fun x=>x∈D) 0) := by
      intro a b c d ha hb hc hd hab hcd eq
      exact hu a b c d ha.1 hb.1 hc.1 hd.1 hab hcd eq
    have hlen : ks.length=E.length*(E.length+1)+1 := by
      rw [hksLen,heLen,Nat.mul_add,Nat.mul_one]
    have hskew := skewCoefficient (Deleted (fun x=>x∈D) 0) E ks hUe heN hEn hhole hksAll hlen
    have hMem : ∀ x : Fin v,x∈0::E↔x∈D := by
      intro x
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with h|h
        · rw [h]; exact h0
        · exact ((eraseZeroMem D x).mp h).1
      · intro hx
        by_cases h:x=0
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr ((eraseZeroMem D x).mpr ⟨hx,h⟩))
    have hN : (0::E).Nodup := List.nodup_cons.mpr ⟨he0,heN⟩
    have hCount : ∀ g:Fin v,diffCoeff E g+coeff E g+coeff E (-g)=if g=0 then k else 1 := by
      intro g
      have hsplit := diffWithZero E heN g
      rw [←coeffIndicator E heN g,←coeffIndicator E heN (-g)] at hsplit
      by_cases hg:g=0
      · subst g
        have hh := diffCoeffZero (0::E) hN
        rw [hh,List.length_cons,heLen] at hsplit
        simp at hsplit ⊢
        omega
      · obtain ⟨a,b,ha,hb,hab⟩ := cover g hg
        have hh := diffCoeffOne (fun x=>x∈D) hu (0::E) hN (fun x hx=>(hMem x).mp hx) g a b hg ((hMem a).mpr ha) ((hMem b).mpr hb) hab.symm
        rw [hh] at hsplit
        simp [hg] at hsplit ⊢
        omega
    obtain ⟨c,hc⟩ := inverseThreeFin v (hallCharThree k hmod)
    have hci := tripleMulInverse c hc
    have hdiv : 3∣k := by omega
    have h3 := (centeredClosedFin k D (by omega) dn ds hu cover hz).2 hdiv
    have hstable := tripleStableX v (hallCharThree k hmod) D dn h3
    have hCube : ∀ t:Fin v, conv ks (conv ks (coeff X) (coeff X)) (coeff X) t%3=coeff X t%3 :=
      cubeStable ks X hksN hksAll hxN (fun x=>c*x) hci.1 hci.2 hstable
    obtain ⟨d,hd⟩ := inverseTwoFin v (hallOdd k)
    have hdi := doubleMulInverse d hd
    have hAug : ∀ t:Fin v,conv ks (coeff X) ones t%3=1 := by
      intro t
      rw [onesRight,coeffAug ks X hksN hksAll,hXlen]
      omega
    have hJ : ks.length%3=1 := by rw [hksLen]; exact hallCharThree k hmod
    have hI : ∀ g:Fin v,(conv ks (coeff X) (coeff X) g+push (fun x=>d*x) (coeff X) g)%3=(delta g+1)%3 := by
      intro g
      have h1 := convPair ks X X hksN hksAll g
      have h2 := sumExpansion E g
      have h3 := doubledSymmetricCoeff E g
      have h4 := coeffMapPush X doubleIdx (fun x=>d*x) hdi.1 hdi.2 g
      have h5 := hCount g
      have h6 := hskew g
      change conv ks (coeff X) (coeff X) g=pairTally (sumP g) X X at h1
      change pairTally (sumP g) X X=_ at h2
      change coeff (X.map doubleIdx) g=_ at h3
      rw [h1,h2,←h4,h3]
      unfold delta
      by_cases hg:g=0
      · simp [hg] at h5 h6 ⊢
        omega
      · simp [hg] at h5 h6 ⊢
        omega
    have hC := (k0Complement ks hksN hksAll doubleIdx (fun x=>d*x) hdi.1 hdi.2 (mulInverseSub d) (coeff X) hCube hAug hJ hI).2
    have hCard := complementCard ks X hksN hksAll hxN doubleIdx (fun x=>d*x) hdi.1 hdi.2 hC
    have hk3 := k0CardExit k (by omega) ks X hksLen hXlen hCard
    omega

theorem fourfoldKZeroFin (k : Nat) (D : List (Fin (k*k+k+1)))
    (p : Fin (k*k+k+1)) (hk : 6≤k) (hm : k%3=0) (hp : p∈D)
    (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover : ∀ x : Fin (k*k+k+1), x≠0→∃ b e,b∈D ∧ e∈D ∧ x=b-e) :
    ∀ t, FourSum (Deleted (fun x=>x∈D) p) t := by
  classical
  intro t
  by_cases hh : FourSum (Deleted (fun x=>x∈D) p) t
  · exact hh
  · exfalso
    let c := canonicalCenter k D
    let L := translateList D c
    let E := translatePred (fun x=>x∈D) c
    have h := holeClassificationFin k D p t hk hp dn ds hu cover hh
    change t=p+c+c+c ∧ _ at h
    have hpC : p=c := by
      rcases h.2 with h0|h1
      · exact h0.2
      · omega
    have htC : t-(c+c+c+c)=0 := by
      have ht := h.1
      grind only []
    have hem : ∀ x,x∈L↔E x := translateListMem (fun x=>x∈D) D c (fun _=>Iff.rfl)
    have hdn : L.Nodup := translateListNodup D c dn
    have hds : L.length=k+1 := (translateListLength D c).trans ds
    have h0E : (0:Fin (k*k+k+1))∈L := by
      apply (hem _).mpr
      change 0+c∈D
      have he : (0:Fin (k*k+k+1))+c=p := by grind only []
      rw [he]
      exact hp
    have heU := translateDifferenceUnique (fun x=>x∈D) c hu
    have heC := translateCover (fun x=>x∈D) c cover
    have huL : DifferenceUnique (fun x=>x∈L) := by
      intro a b d e ha hb hd he hab hde hdif
      exact heU a b d e ((hem _).mp ha) ((hem _).mp hb) ((hem _).mp hd) ((hem _).mp he) hab hde hdif
    have hcL : ∀ x : Fin (k*k+k+1), x≠0→∃ b e,b∈L ∧ e∈L ∧ x=b-e := by
      intro x hx
      obtain ⟨b,e,hb,he,eq⟩ := heC x hx
      exact ⟨b,e,(hem _).mpr hb,(hem _).mpr he,eq⟩
    have hz := centerSumZero k D ds
    have hhE := translateHole (fun x=>x∈D) c p t hh
    have hpc : p-c=0 := by grind only []
    rw [hpc,htC] at hhE
    obtain ⟨a,b,d,e,ha,hb,hd,he,eq⟩ := centeredNoHoleZero k L hk hm hdn hds h0E huL hcL hz
    exact hhE ⟨a,b,d,e,⟨(hem _).mp ha.1,ha.2⟩,⟨(hem _).mp hb.1,hb.2⟩,⟨(hem _).mp hd.1,hd.2⟩,⟨(hem _).mp he.1,he.2⟩,eq⟩
#print axioms centeredNoHoleZero
#print axioms fourfoldKZeroFin
end FourfoldKZero
-- DRAFT ONLY. Append to FourfoldIntegratedKernel.
namespace Quotient3
variable (w : Nat) [NeZero w] [NeZero (3*w)]
def proj (x : Fin (3*w)) : Fin w :=
  ⟨x.val % w, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne w))⟩
def p : Fin (3*w) := ⟨w, by have hw := Nat.pos_of_ne_zero (NeZero.ne w); omega⟩
def p2 : Fin (3*w) := ⟨2*w, by have hw := Nat.pos_of_ne_zero (NeZero.ne w); omega⟩
theorem proj_zero : proj w (0 : Fin (3*w)) = 0 := by
  apply Fin.ext
  simp [proj]
theorem proj_add (x y : Fin (3*w)) : proj w (x+y) = proj w x + proj w y := by
  apply Fin.ext
  change ((x.val + y.val) % (3*w)) % w = (x.val % w + y.val % w) % w
  have hd : w ∣ 3*w := ⟨3, by omega⟩
  rw [Nat.mod_mod_of_dvd _ hd]
  exact Nat.add_mod _ _ _
theorem proj_neg (x : Fin (3*w)) : proj w (-x) = -proj w x := by
  have h := congrArg (proj w) (show x + -x = 0 from by grind only [])
  rw [proj_add, proj_zero] at h
  grind only []
theorem proj_sub (x y : Fin (3*w)) : proj w (x-y) = proj w x - proj w y := by
  calc
    proj w (x-y) = proj w (x + -y) := by congr 1; grind only []
    _ = proj w x + proj w (-y) := proj_add w _ _
    _ = proj w x - proj w y := by rw [proj_neg]; grind only []
theorem neg_p : -(p w) = p2 w := by
  have h : p w + p2 w = 0 := by
    apply Fin.ext
    change (w + 2*w) % (3*w) = 0
    have h0 : w+2*w=3*w := by omega
    rw [h0]
    simp
  grind only []
theorem two_p : p w + p w = -(p w) := by
  rw [neg_p]
  apply Fin.ext
  change (w+w) % (3*w) = 2*w
  have hw := Nat.pos_of_ne_zero (NeZero.ne w)
  rw [Nat.mod_eq_of_lt (show w+w < 3*w by omega)]
  omega
theorem proj_p : proj w (p w) = 0 := by
  apply Fin.ext
  simp [proj,p]
theorem proj_eq_zero_iff (x : Fin (3*w)) :
    proj w x = 0 ↔ x=0 ∨ x=p w ∨ x=-(p w) := by
  constructor
  · intro h
    have hm : x.val % w = 0 := congrArg Fin.val h
    have hx : w*(x.val/w)=x.val := by simpa [hm] using Nat.mod_add_div x.val w
    have hq : x.val / w < 3 := by
      by_cases hh : x.val/w<3
      · exact hh
      · have hg : 3 ≤ x.val/w := by omega
        have hl : w*3 ≤ w*(x.val/w) := Nat.mul_le_mul_left w hg
        have hlt := x.isLt
        omega
    have hcases : ∀ n:Nat,n<3→n=0∨n=1∨n=2 := by intro n hn; omega
    have hc : x.val/w=0 ∨ x.val/w=1 ∨ x.val/w=2 := hcases _ hq
    rcases hc with h0|h1|h2
    · left; apply Fin.ext; simpa [h0] using hx.symm
    · right; left; apply Fin.ext; simpa [p,h1] using hx.symm
    · right; right; rw [neg_p]; apply Fin.ext
      simpa [p2,h2,Nat.mul_comm] using hx.symm
  · rintro (rfl|rfl|rfl)
    · exact proj_zero w
    · exact proj_p w
    · rw [proj_neg,proj_p]; grind only []
theorem p_ne_neg : p w ≠ -(p w) := by
  rw [neg_p]
  intro h
  have hv : w = 2*w := congrArg Fin.val h
  have hw := Nat.pos_of_ne_zero (NeZero.ne w)
  omega
theorem proj_inj_on_C (D : Fin (3*w) → Prop)
    (du : FourfoldStructural.DifferenceUnique D)
    (hp : D (p w)) (hn : D (-(p w)))
    {x y : Fin (3*w)} (hx : D x) (hy : D y)
    (hxp : x ≠ p w) (hxn : x ≠ -(p w))
    (hxy : proj w x = proj w y) : x = y := by
  by_cases heq : x=y
  · exact heq
  · exfalso
    have hz : proj w (x-y) = 0 := by rw [proj_sub, hxy]; grind only []
    rcases (proj_eq_zero_iff w (x-y)).mp hz with h0|h1|h2
    · exact heq (by grind only [])
    · have hpd : -(p w) - p w = p w := by have ht := two_p w; grind only []
      obtain ⟨he,_⟩ := du x y (-(p w)) (p w) hx hy hn hp heq (Ne.symm (p_ne_neg w)) (h1.trans hpd.symm)
      exact hxn he
    · have hnd : p w - (-(p w)) = -(p w) := by have ht := two_p w; grind only []
      obtain ⟨he,_⟩ := du x y (p w) (-(p w)) hx hy hp hn heq (p_ne_neg w) (h2.trans hnd.symm)
      exact hxp he
theorem proj_nonzero_on_C (D : Fin (3*w) → Prop)
    (du : FourfoldStructural.DifferenceUnique D)
    (hp : D (p w)) (hn : D (-(p w)))
    {x : Fin (3*w)} (hx : D x) (hxp : x ≠ p w) (hxn : x ≠ -(p w)) : proj w x ≠ 0 := by
  intro h
  have he := proj_inj_on_C w D du hp hn hx hp hxp hxn (h.trans (proj_p w).symm)
  exact hxp he
theorem step_fixed_kernel (T : Fin (3*w) → Fin (3*w))
    (h0 : T 0 = 0) (hn : ∀ x, T (-x) = -(T x)) (hp : T (p w)=p w)
    (x : Fin (3*w)) (hx : proj w x=0) : T x=x := by
  rcases (proj_eq_zero_iff w x).mp hx with rfl|rfl|rfl
  · exact h0
  · exact hp
  · rw [hn, hp]
theorem proj_neg_disjoint (D : Fin (3*w) → Prop)
    (du : FourfoldStructural.DifferenceUnique D)
    (T : Fin (3*w) → Fin (3*w))
    (hadd : ∀ x y, T (x+y) = T x + T y)
    (hst : ∀ x, D x → D (T x))
    (h3 : ∀ x, T (T (T x)) = x)
    (hker : ∀ x, proj w x=0 → T x=x)
    {x y : Fin (3*w)} (hx : D x) (hy : D y)
    (hfx : T x ≠ x) (hfy : T y ≠ y)
    (hxy : proj w x = -(proj w y)) : False := by
  have hk : proj w (x+y)=0 := by rw [proj_add,hxy]; grind only []
  have ht := hker (x+y) hk
  rw [hadd] at ht
  have hd : T x - x = y - T y := by grind only []
  obtain ⟨h1,h2⟩ := du (T x) x y (T y) (hst x hx) hx hy (hst y hy) hfx (Ne.symm hfy) hd
  have h2x : T (T x)=x := by rw [h1, ← h2]
  have h3x := h3 x
  rw [h2x] at h3x
  exact hfx h3x
#print axioms proj_zero
#print axioms proj_add
#print axioms proj_neg
#print axioms proj_sub
#print axioms neg_p
#print axioms two_p
#print axioms proj_p
#print axioms proj_eq_zero_iff
#print axioms p_ne_neg
#print axioms proj_inj_on_C
#print axioms proj_nonzero_on_C
#print axioms step_fixed_kernel
#print axioms proj_neg_disjoint
end Quotient3

namespace Quotient3
variable (w : Nat) [NeZero w] [NeZero (3*w)]
def lift0 (z : Fin w) : Fin (3*w) := ⟨z.val, by have := z.isLt; omega⟩
def lift1 (z : Fin w) : Fin (3*w) := ⟨z.val+w, by have := z.isLt; omega⟩
def lift2 (z : Fin w) : Fin (3*w) := ⟨z.val+2*w, by have := z.isLt; omega⟩
theorem proj_lift0 (z : Fin w) : proj w (lift0 w z)=z := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt z.isLt
theorem proj_lift1 (z : Fin w) : proj w (lift1 w z)=z := by
  apply Fin.ext
  change (z.val+w)%w=z.val
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt z.isLt]
theorem proj_lift2 (z : Fin w) : proj w (lift2 w z)=z := by
  apply Fin.ext
  change (z.val+2*w)%w=z.val
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt z.isLt]
theorem lift01 (z : Fin w) : lift0 w z ≠ lift1 w z := by
  intro h
  have hv : z.val=z.val+w := congrArg Fin.val h
  have hw := Nat.pos_of_ne_zero (NeZero.ne w)
  omega
theorem lift02 (z : Fin w) : lift0 w z ≠ lift2 w z := by
  intro h
  have hv : z.val=z.val+2*w := congrArg Fin.val h
  have hw := Nat.pos_of_ne_zero (NeZero.ne w)
  omega
theorem lift12 (z : Fin w) : lift1 w z ≠ lift2 w z := by
  intro h
  have hv : z.val+w=z.val+2*w := congrArg Fin.val h
  have hw := Nat.pos_of_ne_zero (NeZero.ne w)
  omega
theorem proj_eq_iff_lifts (x : Fin (3*w)) (z : Fin w) :
    proj w x=z ↔ x=lift0 w z ∨ x=lift1 w z ∨ x=lift2 w z := by
  constructor
  · intro h
    have hm : x.val%w=z.val := congrArg Fin.val h
    have he : z.val+w*(x.val/w)=x.val := by simpa [hm] using Nat.mod_add_div x.val w
    have hq : x.val/w<3 := by
      by_cases hh:x.val/w<3
      · exact hh
      · have hg : 3≤x.val/w := by omega
        have hl : w*3≤w*(x.val/w) := Nat.mul_le_mul_left w hg
        have hlt := x.isLt
        omega
    have hcases : ∀ n:Nat,n<3→n=0∨n=1∨n=2 := by intro n hn; omega
    have hc : x.val/w=0 ∨ x.val/w=1 ∨ x.val/w=2 := hcases _ hq
    rcases hc with h0|h1|h2
    · left; apply Fin.ext; simpa [lift0,h0] using he.symm
    · right; left; apply Fin.ext; simpa [lift1,h1] using he.symm
    · right; right; apply Fin.ext; simpa [lift2,h2,Nat.mul_comm w 2] using he.symm
  · rintro (rfl|rfl|rfl)
    · exact proj_lift0 w z
    · exact proj_lift1 w z
    · exact proj_lift2 w z
def bitNat (b : Bool) : Nat := if b then 1 else 0
theorem tally_add3 (P Q R S : α→Bool) (L : List α)
    (h : ∀ x, bitNat (P x)=bitNat (Q x)+bitNat (R x)+bitNat (S x)) :
    FourfoldStructural.tally P L = FourfoldStructural.tally Q L + FourfoldStructural.tally R L + FourfoldStructural.tally S L := by
  induction L with
  | nil => simp [FourfoldStructural.tally]
  | cons a L ih =>
    have ha := h a
    unfold bitNat at ha
    simp only [FourfoldStructural.tally]
    omega
theorem pairTally_add3 (P Q R S : α→α→Bool) (L M : List α)
    (h : ∀ a b, bitNat (P a b)=bitNat (Q a b)+bitNat (R a b)+bitNat (S a b)) :
    FourfoldSums.pairTally P L M = FourfoldSums.pairTally Q L M + FourfoldSums.pairTally R L M + FourfoldSums.pairTally S L M := by
  induction L with
  | nil => simp [FourfoldSums.pairTally]
  | cons a L ih =>
    have ha := tally_add3 (P a) (Q a) (R a) (S a) M (h a)
    simp only [FourfoldSums.pairTally]
    omega
theorem fiberBit (z : Fin w) (d : Fin (3*w)) :
    bitNat (decide (proj w d=z)) = bitNat (decide (d=lift0 w z)) + bitNat (decide (d=lift1 w z)) + bitNat (decide (d=lift2 w z)) := by
  by_cases h0 : d=lift0 w z
  · subst d
    simp [bitNat,proj_lift0,lift01,lift02]
  · by_cases h1 : d=lift1 w z
    · subst d
      simp [bitNat,proj_lift1,h0,lift12]
    · by_cases h2 : d=lift2 w z
      · subst d
        simp [bitNat,proj_lift2,h0,h1]
      · have h : proj w d≠z := fun he => ((proj_eq_iff_lifts w d z).mp he).elim h0 (fun hr => hr.elim h1 h2)
        simp [bitNat,h,h0,h1,h2]
theorem allPairsFiberThree (L : List (Fin (3*w)))
    (hOne : ∀ g : Fin (3*w), g≠0 → FourfoldSums.diffCoeff L g=1)
    (z : Fin w) (hz : z≠0) : FourfoldSums.pairTally (fun a b => decide (proj w (a-b)=z)) L L=3 := by
  have hn0 : lift0 w z≠0 := by
    intro he; have h:=proj_lift0 w z
    rw [he,proj_zero] at h
    exact hz h.symm
  have hn1 : lift1 w z≠0 := by
    intro he; have h:=proj_lift1 w z
    rw [he,proj_zero] at h
    exact hz h.symm
  have hn2 : lift2 w z≠0 := by
    intro he; have h:=proj_lift2 w z
    rw [he,proj_zero] at h
    exact hz h.symm
  have h := pairTally_add3
    (fun a b => decide (proj w (a-b)=z))
    (fun a b => decide (a-b=lift0 w z))
    (fun a b => decide (a-b=lift1 w z))
    (fun a b => decide (a-b=lift2 w z)) L L (fun a b => fiberBit w z (a-b))
  change FourfoldSums.pairTally (fun a b => decide (proj w (a-b)=z)) L L = FourfoldSums.diffCoeff L (lift0 w z)+FourfoldSums.diffCoeff L (lift1 w z)+FourfoldSums.diffCoeff L (lift2 w z) at h
  rw [hOne _ hn0,hOne _ hn1,hOne _ hn2] at h
  exact h
#print axioms proj_lift0
#print axioms proj_lift1
#print axioms proj_lift2
#print axioms lift01
#print axioms lift02
#print axioms lift12
#print axioms proj_eq_iff_lifts
#print axioms tally_add3
#print axioms pairTally_add3
#print axioms fiberBit
#print axioms allPairsFiberThree
end Quotient3

namespace Quotient3
theorem tally_consQ (P : α→Bool) (a : α) (L : List α) :
    FourfoldStructural.tally P (a::L)=bitNat (P a)+FourfoldStructural.tally P L := by rfl
theorem tally_mapQ (P : β→Bool) (f : α→β) (L : List α) :
    FourfoldStructural.tally P (L.map f)=FourfoldStructural.tally (fun x=>P (f x)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,tally_consQ,ih]
theorem pairTally_mapQ (P : β→β→Bool) (f : α→β) (L M : List α) :
    FourfoldSums.pairTally P (L.map f) (M.map f)=FourfoldSums.pairTally (fun x y=>P (f x) (f y)) L M := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,FourfoldSums.pairTally]
    rw [tally_mapQ (P (f a)) f M,ih]
theorem pairTally_cons_rightQ (P : α→α→Bool) (L : List α) (b : α) (M : List α) :
    FourfoldSums.pairTally P L (b::M)=FourfoldStructural.tally (fun a=>P a b) L+FourfoldSums.pairTally P L M := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [FourfoldSums.pairTally,tally_consQ,ih]
    omega
theorem tally_coeffQ {R : Type} [Lean.Grind.CommRing R] [DecidableEq R] (L : List R) (z : R) :
    FourfoldStructural.tally (fun x=>decide (x=z)) L=HallFrob.coeff L z := (FourfoldSums.coeffTally L z).symm
variable (w : Nat) [NeZero w] [NeZero (3*w)]
theorem zeroSubEqIff {R:Type} [Lean.Grind.CommRing R] (x y:R) : 0-x=y ↔ x= -y := by constructor <;> intro h <;> grind only []

theorem quotientSplit (C : List (Fin (3*w))) (z : Fin w) (hz : z≠0) :
    FourfoldSums.pairTally (fun a b=>decide (proj w (a-b)=z)) (p w :: -(p w) :: C) (p w :: -(p w) :: C)
      = FourfoldSums.diffCoeff (C.map (proj w)) z + 2*HallFrob.coeff (C.map (proj w)) z + 2*HallFrob.coeff (C.map (proj w)) (-z) := by
  let P : Fin (3*w)→Fin (3*w)→Bool := fun a b=>decide (proj w (a-b)=z)
  let B := C.map (proj w)
  let L := p w :: -(p w) :: C
  have hp0 : proj w (p w)=0 := proj_p w
  have hn0 : proj w (-(p w))=0 := by rw [proj_neg,proj_p]; grind only []
  have hfixed (a b : Fin (3*w)) (ha : proj w a=0) (hb : proj w b=0) : P a b=false := by
    have h : proj w (a-b)=0 := by rw [proj_sub,ha,hb]; grind only []
    simp [P,h,Ne.symm hz]
  have hrow (a : Fin (3*w)) (ha : proj w a=0) : FourfoldStructural.tally (P a) C=HallFrob.coeff B (-z) := by
    have eq : P a = (fun b=>decide (proj w b= -z)) := by
      funext b
      have iff : proj w (a-b)=z ↔ proj w b= -z := by rw [proj_sub,ha]; exact zeroSubEqIff _ _
      by_cases h : proj w (a-b)=z
      · have he := iff.mp h; simp [P,h,he]
      · have he : proj w b≠ -z := fun e=>h (iff.mpr e); simp [P,h,he]
    rw [eq,← tally_mapQ (fun b : Fin w=>decide (b= -z)) (proj w) C]
    exact tally_coeffQ B (-z)
  have hcol (b : Fin (3*w)) (hb : proj w b=0) : FourfoldStructural.tally (fun a=>P a b) C=HallFrob.coeff B z := by
    have eq : (fun a=>P a b) = (fun a=>decide (proj w a=z)) := by
      funext a
      have he : proj w (a-b)=proj w a := by rw [proj_sub,hb]; grind only []
      simp [P,he]
    rw [eq,← tally_mapQ (fun a : Fin w=>decide (a=z)) (proj w) C]
    exact tally_coeffQ B z
  have hrowL (a : Fin (3*w)) (ha : proj w a=0) : FourfoldStructural.tally (P a) L=HallFrob.coeff B (-z) := by
    change FourfoldStructural.tally (P a) (p w :: -(p w) :: C)=_
    rw [tally_consQ,tally_consQ,hfixed a (p w) ha hp0,hfixed a (-(p w)) ha hn0,hrow a ha]
    simp [bitNat]
  have hBB : FourfoldSums.pairTally P C C=FourfoldSums.diffCoeff B z := by
    have eq : P=(fun a b=>decide (proj w a-proj w b=z)) := by
      funext a b
      simp [P,proj_sub]
    rw [eq]
    change FourfoldSums.pairTally (fun a b=>decide (proj w a-proj w b=z)) C C = FourfoldSums.pairTally (fun a b=>decide (a-b=z)) (C.map (proj w)) (C.map (proj w))
    exact (pairTally_mapQ (fun a b : Fin w=>decide (a-b=z)) (proj w) C C).symm
  change FourfoldSums.pairTally P L L=FourfoldSums.diffCoeff B z+2*HallFrob.coeff B z+2*HallFrob.coeff B (-z)
  change FourfoldStructural.tally (P (p w)) L + (FourfoldStructural.tally (P (-(p w))) L+FourfoldSums.pairTally P C L)=_
  rw [hrowL (p w) hp0,hrowL (-(p w)) hn0]
  change HallFrob.coeff B (-z)+(HallFrob.coeff B (-z)+FourfoldSums.pairTally P C (p w :: -(p w) :: C))=_
  rw [pairTally_cons_rightQ P C (p w) (-(p w)::C),pairTally_cons_rightQ P C (-(p w)) C,hcol (p w) hp0,hcol (-(p w)) hn0,hBB]
  omega
theorem quotientCoeffNonzero (C : List (Fin (3*w))) (z : Fin w) (hz : z≠0)
    (hOne : ∀ g : Fin (3*w),g≠0 → FourfoldSums.diffCoeff (p w:: -(p w)::C) g=1) :
    FourfoldSums.diffCoeff (C.map (proj w)) z + 2*HallFrob.coeff (C.map (proj w)) z + 2*HallFrob.coeff (C.map (proj w)) (-z)=3 := by
  have h := allPairsFiberThree w (p w:: -(p w)::C) hOne z hz
  rw [quotientSplit w C z hz] at h
  exact h
#print axioms tally_consQ
#print axioms tally_mapQ
#print axioms pairTally_mapQ
#print axioms pairTally_cons_rightQ
#print axioms tally_coeffQ
#print axioms zeroSubEqIff
#print axioms quotientSplit
#print axioms quotientCoeffNonzero
end Quotient3
