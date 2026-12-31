import Lean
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

namespace FourfoldKOne
open FourfoldStructural FourfoldBridge FourfoldCentering FourfoldConcrete FourfoldIntegrated FourfoldOrbits FourfoldFixedness FourfoldSums
abbrev V (k : Nat) := k*k+k+1

theorem kOneQuotient (k : Nat) (hk:k%3=1) : ∃ w : Nat,V k=3*w ∧ w%3=1 := by
  let m := k/3
  have he : k=3*m+1 := by dsimp [m]; omega
  refine ⟨3*(m*m)+3*m+1,?_,by omega⟩
  unfold V
  rw [he]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  have hprod : (3*m)*(3*m)=9*(m*m) := by
    calc
      _ = 3*(m*(3*m)) := Nat.mul_assoc _ _ _
      _ = 3*(3*(m*m)) := by rw [Nat.mul_left_comm m 3 m]
      _ = 9*(m*m) := by rw [←Nat.mul_assoc] <;> rfl
  rw [hprod]
  omega

theorem thirdOrder (v w : Nat) [NeZero v] (hv:v=3*w) (hw:0<w)
    (q:Fin v) (hq:q.val=w∨q.val=2*w) : q≠0 ∧ q+q+q=0 := by
  constructor
  · intro e
    have he := congrArg Fin.val e
    change q.val=0 at he
    omega
  · apply Fin.ext
    change ((q.val+q.val)%v+q.val)%v=0
    rcases hq with h|h
    · rw [h,hv]
      have h1 : (w+w)%(3*w)=2*w := by
        rw [Nat.mod_eq_of_lt (by omega : w+w<3*w)]
        omega
      rw [h1]
      have h2 : 2*w+w=3*w := by omega
      rw [h2,Nat.mod_self]
    · rw [h,hv]
      have h1 : (2*w+2*w)%(3*w)=w := by
        have he : 2*w+2*w=3*w+w := by omega
        rw [he,Nat.add_mod,Nat.mod_self,Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega : w<3*w)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : w+2*w=3*w := by omega
      rw [h2,Nat.mod_self]

theorem setupFromHole (k : Nat) [NeZero (V k)] (D : List (Fin (V k)))
    (p t : Fin (V k)) (hk:6≤k) (hkmod:k%3=1) (hp:p∈D)
    (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x : Fin (V k),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hh:¬FourSum (Deleted (fun x=>x∈D) p) t) :
    let c:=canonicalCenter k D
    let C:=translateList D c
    let q:=p-c
    let F:=translateList C q
    let E:=eraseZero F
    ∃ w : Nat, V k=3*w ∧ w%3=1 ∧ t=p+c+c+c ∧
      q≠0 ∧ q+q+q=0 ∧ q∈C ∧
      (fixedList (hallMulFin k) C=[q,-q] ∨ fixedList (hallMulFin k) C=[-q,q]) ∧
      F.Nodup ∧ F.length=k+1 ∧ (0:Fin (V k))∈F ∧
      DifferenceUnique (fun x=>x∈F) ∧
      (∀ x : Fin (V k),x≠0→∃ a b,a∈F∧b∈F∧x=a-b) ∧
      ¬FourSum (fun x=>x∈E) 0 ∧ (∀ x,x∈C→hallMulFin k x∈C) ∧ (∀ x,x∈F→hallMulFin k x∈F) ∧
      C.Nodup ∧ C.length=k+1 ∧ DifferenceUnique (fun x=>x∈C) ∧
      (∀ x : Fin (V k),x≠0→∃ a b,a∈C∧b∈C∧x=a-b) ∧ -q∈C := by
  classical
  let c:=canonicalCenter k D
  let C:=translateList D c
  let q:=p-c
  let F:=translateList C q
  let E:=eraseZero F
  have hcM : ∀ x,x∈C↔translatePred (fun y=>y∈D) c x := translateListMem (fun y=>y∈D) D c (fun _=>Iff.rfl)
  have hcN := translateListNodup D c dn
  have hcS : C.length=k+1 := by rw [show C=translateList D c from rfl,translateListLength,ds]
  have hcU0 := translateDifferenceUnique (fun y=>y∈D) c hu
  have hcU : DifferenceUnique (fun x=>x∈C) := by
    intro a b d e ha hb hd he hab hde hdiff
    exact hcU0 a b d e ((hcM a).mp ha) ((hcM b).mp hb) ((hcM d).mp hd) ((hcM e).mp he) hab hde hdiff
  have hcCover0 := translateCover (fun y=>y∈D) c cover
  have hcCover : ∀ x : Fin (V k),x≠0→∃ a b,a∈C∧b∈C∧x=a-b := by
    intro x hx
    rcases hcCover0 x hx with ⟨a,b,ha,hb,he⟩
    exact ⟨a,b,(hcM a).mpr ha,(hcM b).mpr hb,he⟩
  have hz : listTotal C=0 := centerSumZero k D ds
  have hclosed := (centeredClosedFin k C (by omega) hcN hcS hcU hcCover hz).1
  have cl := holeClassificationFin k D p t hk hp dn ds hu cover hh
  change t=p+c+c+c ∧ ((k%3=0∧p=c)∨(k%3=1∧(q.val=V k/3∨q.val=2*(V k/3)))) at cl
  have halign := cl.1
  have hthird : q.val=V k/3∨q.val=2*(V k/3) := by
    rcases cl.2 with h|h
    · omega
    · exact h.2
  obtain ⟨w,hv,hwmod⟩ := kOneQuotient k hkmod
  have hw : 0<w := by unfold V at hv; omega
  have hdiv : V k/3=w := by rw [hv]; omega
  have hqW : q.val=w∨q.val=2*w := by simpa [hdiv] using hthird
  obtain ⟨hq0,hq3⟩ := thirdOrder (V k) w hv hw q hqW
  have hqC : q∈C := by
    apply (hcM q).mpr
    change (p-c)+c∈D
    rw [show p-c+c=p by grind only []]
    exact hp
  have hhC0 := translateHole (fun y=>y∈D) c p t hh
  have hhC : ¬FourSum (Deleted (fun x=>x∈C) q) q := by
    intro h
    apply hhC0
    rcases h with ⟨a,b,d,e,ha,hb,hd,he,hs⟩
    exact ⟨a,b,d,e,⟨(hcM a).mp ha.1,ha.2⟩,⟨(hcM b).mp hb.1,hb.2⟩,⟨(hcM d).mp hd.1,hd.2⟩,⟨(hcM e).mp he.1,he.2⟩,by unfold q at hs; grind only []⟩
  obtain ⟨a,b,hfixed,hab⟩ := fixedPairThirdsOfKOneCentered k C hcN hcS hkmod hclosed hz
  have hsumVal : a.val+b.val=V k := by
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb,hdiv,hv] <;> omega
  have hsum : a+b=0 := by
    apply Fin.ext
    change (a.val+b.val)%(V k)=0
    rw [hsumVal,Nat.mod_self]
  have hba : b= -a := by grind only []
  have hab' : a= -b := by grind only []
  have hqa : q=a∨q=b := by
    rcases hthird with hq|hq
    · rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Or.inl (Fin.ext (hq.trans ha.symm))
      · exact Or.inr (Fin.ext (hq.trans hb.symm))
    · rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Or.inr (Fin.ext (hq.trans hb.symm))
      · exact Or.inl (Fin.ext (hq.trans ha.symm))
  have hfixedPair : fixedList (hallMulFin k) C=[q,-q] ∨ fixedList (hallMulFin k) C=[-q,q] := by
    rcases hqa with hqa|hqb
    · left; rw [hfixed,hqa,hba]
    · right; rw [hfixed,hqb,hab']
  have hfM : ∀ x,x∈F↔translatePred (fun y=>y∈C) q x := translateListMem (fun y=>y∈C) C q (fun _=>Iff.rfl)
  have hqfix : hallMulFin k q=q := by
    have hm : q∈fixedList (hallMulFin k) C := by
      rcases hfixedPair with h|h <;> simp [h]
    exact ((memFixedList (hallMulFin k) C q).mp hm).2
  have hfClosed : ∀ x,x∈F→hallMulFin k x∈F := by
    intro x hx
    apply (hfM _).mpr
    have h := hclosed (x+q) ((hfM x).mp hx)
    change hallMulFin k x+q∈C
    have e : hallMulFin k (x+q)=hallMulFin k x+q := by
      unfold hallMulFin at hqfix ⊢
      grind only []
    change hallMulFin k (x+q)∈C at h
    exact e ▸ h
  have hfN : F.Nodup := translateListNodup C q hcN
  have hfS : F.length=k+1 := by rw [show F=translateList C q from rfl,translateListLength,hcS]
  have hf0 : (0:Fin (V k))∈F := by
    apply (hfM 0).mpr
    change 0+q∈C
    rw [show 0+q=q by grind only []]
    exact hqC
  have hfU0 := translateDifferenceUnique (fun y=>y∈C) q hcU
  have hfU : DifferenceUnique (fun x=>x∈F) := by
    intro a b d e ha hb hd he hab hde hdiff
    exact hfU0 a b d e ((hfM a).mp ha) ((hfM b).mp hb) ((hfM d).mp hd) ((hfM e).mp he) hab hde hdiff
  have hfCover0 := translateCover (fun y=>y∈C) q hcCover
  have hfCover : ∀ x : Fin (V k),x≠0→∃ a b,a∈F∧b∈F∧x=a-b := by
    intro x hx
    rcases hfCover0 x hx with ⟨a,b,ha,hb,he⟩
    exact ⟨a,b,(hfM a).mpr ha,(hfM b).mpr hb,he⟩
  have hhF0 := translateHole (fun y=>y∈C) q q q hhC
  have hhF : ¬FourSum (fun x=>x∈E) 0 := by
    intro h
    apply hhF0
    have lift : ∀ x,x∈E→Deleted (translatePred (fun y=>y∈C) q) (q-q) x := by
      intro x hx
      have hx' := (eraseZeroMem F x).mp hx
      exact ⟨(hfM x).mp hx'.1,by intro he; apply hx'.2; grind only []⟩
    rcases h with ⟨a,b,d,e,ha,hb,hd,he,hs⟩
    exact ⟨a,b,d,e,lift a ha,lift b hb,lift d hd,lift e he,by grind only []⟩
  have hqnegC : -q∈C := by
    have hm : -q∈fixedList (hallMulFin k) C := by rcases hfixedPair with h|h <;> simp [h]
    exact ((memFixedList (hallMulFin k) C (-q)).mp hm).1
  exact ⟨w,hv,hwmod,halign,hq0,hq3,hqC,hfixedPair,hfN,hfS,hf0,hfU,hfCover,hhF,hclosed,hfClosed,hcN,hcS,hcU,hcCover,hqnegC⟩
#print axioms kOneQuotient
#print axioms thirdOrder
#print axioms setupFromHole
end FourfoldKOne

namespace HallFrob
section Projection
variable {R S : Type} [Lean.Grind.CommRing R] [DecidableEq R]
  [Lean.Grind.CommRing S] [DecidableEq S]
def proj (ks : List R) (π : R→S) (u : R→Nat) (t : S) : Nat :=
    total ks (fun a=>if π a=t then u a else 0)
theorem projWeighted (ks : List R) (ls : List S) (hn : ls.Nodup) (hc : ∀ a : S,a∈ls)
    (π : R→S) (u : R→Nat) (w : S→Nat) :
    total ls (fun t=>proj ks π u t*w t)=total ks (fun a=>u a*w (π a)) := by
  calc
    total ls (fun t=>proj ks π u t*w t) =
      total ls (fun t=>total ks (fun a=>if π a=t then u a*w t else 0)) := by
        apply totalCongr; intro t
        unfold proj
        rw [←totalMulRight]
        apply totalCongr; intro a
        by_cases h : π a=t <;> simp [h]
    _ = total ks (fun a=>total ls (fun t=>if π a=t then u a*w t else 0)) := by rw [totalSwap]
    _ = total ks (fun a=>u a*w (π a)) := by
      apply totalCongr; intro a
      exact keyOne ls (π a) (fun t=>u a*w t) hn (hc (π a))
theorem projConv (ks : List R) (ls : List S) (hk : ks.Nodup) (ck : ∀ a : R,a∈ks)
    (hl : ls.Nodup) (cl : ∀ a : S,a∈ls) (π : R→S)
    (hadd : ∀ a b, π (a+b)=π a+π b) (u v : R→Nat) (t : S) :
    proj ks π (conv ks u v) t=conv ls (proj ks π u) (proj ks π v) t := by
  calc
    proj ks π (conv ks u v) t = total ks (fun s=>total ks (fun a=>total ks (fun b=>
        if a+b=s then (if π s=t then u a*v b else 0) else 0))) := by
      unfold proj
      apply totalCongr; intro s
      rw [convDouble ks hk ck u v s]
      by_cases h : π s=t <;> simp [h,totalZero]
    _ = total ks (fun a=>total ks (fun b=>total ks (fun s=>
        if a+b=s then (if π s=t then u a*v b else 0) else 0))) := by
      rw [totalSwap]
      apply totalCongr; intro a
      rw [totalSwap]
    _ = total ks (fun a=>total ks (fun b=>if π a+π b=t then u a*v b else 0)) := by
      apply totalCongr; intro a
      apply totalCongr; intro b
      rw [keyOne ks (a+b) (fun s=>if π s=t then u a*v b else 0) hk (ck (a+b)),hadd]
    _ = conv ls (proj ks π u) (proj ks π v) t := by
      unfold conv
      rw [projWeighted ks ls hl cl π u (fun a=>proj ks π v (t-a))]
      apply totalCongr; intro a
      unfold proj
      rw [←totalMulLeft]
      apply totalCongr; intro b
      have h : π a+π b=t ↔ π b=t-π a := by grind only []
      simp only [h]
      by_cases he : π b=t-π a <;> simp [he]
theorem projAdd (ks : List R) (π : R→S) (u v : R→Nat) (t : S) :
    proj ks π (fun a=>u a+v a) t=proj ks π u t+proj ks π v t := by
  unfold proj
  rw [←totalAdd]
  apply totalCongr; intro a; by_cases h : π a=t <;> simp [h]
theorem projScale (ks : List R) (π : R→S) (c : Nat) (u : R→Nat) (t : S) :
    proj ks π (fun a=>c*u a) t=c*proj ks π u t := by
  unfold proj
  rw [←totalMulLeft]
  apply totalCongr; intro a; by_cases h : π a=t <;> simp [h]
theorem projDelta (ks : List R) (hk : ks.Nodup) (ck : ∀ a : R,a∈ks)
    (π : R→S) (h0 : π 0=0) (t : S) : proj ks π delta t=delta t := by
  unfold proj delta
  calc
    total ks (fun a=>if π a=t then (if a=0 then 1 else 0) else 0) =
      total ks (fun a=>if 0=a then (if π 0=t then 1 else 0) else 0) := by
        apply totalCongr; intro a; by_cases h : a=0
        · subst a; simp
        · have h' : 0≠a := Ne.symm h; simp [h,h']
    _ = (if π 0=t then 1 else 0) := keyOne ks 0 (fun _=>if π 0=t then 1 else 0) hk (ck 0)
    _ = (if t=0 then 1 else 0) := by
      rw [h0]
      have h : (0:S)=t ↔ t=0 := by constructor <;> intro e <;> exact e.symm
      simp only [h]
theorem projOnes (ks : List R) (π : R→S)
    (hFib : ∀ t : S,total ks (fun a=>if π a=t then 1 else 0)=3) (t : S) :
    proj ks π ones t=3 := by simpa [proj,ones] using hFib t
theorem projPush (ks : List R) (hk : ks.Nodup) (ck : ∀ a : R,a∈ks)
    (π : R→S) (f inv : R→R) (g j : S→S)
    (hfi : ∀ a,f (inv a)=a) (hif : ∀ a,inv (f a)=a)
    (hgj : ∀ b,g (j b)=b) (hjg : ∀ b,j (g b)=b)
    (hComm : ∀ a,π (f a)=g (π a)) (u : R→Nat) (t : S) :
    proj ks π (push inv u) t=push j (proj ks π u) t := by
  unfold proj push
  calc
    total ks (fun a=>if π a=t then u (inv a) else 0) =
      total ks (fun b=>if π (f b)=t then u (inv (f b)) else 0) :=
        (reindexBij ks hk ck f inv hfi hif (fun a=>if π a=t then u (inv a) else 0)).symm
    _ = total ks (fun b=>if π b=j t then u b else 0) := by
      apply totalCongr; intro b
      rw [hComm b,hif b]
      have h : g (π b)=t ↔ π b=j t := by
        constructor
        · intro e; have he:=congrArg j e; simpa [hjg] using he
        · intro e; rw [e,hgj]
      simp only [h]
end Projection
section ProjectExpand
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
theorem convScaleLeft (ks : List R) (c : Nat) (u v : R→Nat) (t : R) :
    conv ks (fun a=>c*u a) v t=c*conv ks u v t := by
  unfold conv
  rw [←totalMulLeft]
  apply totalCongr; intro a; rw [Nat.mul_assoc]
theorem convScaleRight (ks : List R) (c : Nat) (u v : R→Nat) (t : R) :
    conv ks u (fun a=>c*v a) t=c*conv ks u v t := by
  unfold conv
  rw [←totalMulLeft]
  apply totalCongr; intro a; rw [Nat.mul_left_comm]
theorem projectedExpand (ks : List R) (hk : ks.Nodup) (ck : ∀ a : R,a∈ks)
    (inv : R→R) (hδ : ∀ t,push inv delta t=delta t) (X U : R→Nat) (k : Nat)
    (hX : ∀ t,X t=3*delta t+U t)
    (hI : ∀ t,conv ks X X t+push inv X t=(2*k-2)*delta t+12) (t : R) :
    conv ks U U t+6*U t+push inv U t+12*delta t=(2*k-2)*delta t+12 := by
  have he : X=(fun a=>3*delta a+U a) := funext hX
  have e := hI t
  rw [he] at e
  simp only [convAddLeft,convAddRight,convScaleLeft,convScaleRight] at e
  have edd := deltaLeft ks hk ck delta t
  have edu := deltaLeft ks hk ck U t
  have eud : conv ks U delta t=U t := by rw [convComm ks hk ck U delta t,deltaLeft ks hk ck]
  have ep : push inv (fun a=>3*delta a+U a) t=3*delta t+push inv U t := by
    unfold push
    have hd:=hδ t
    change delta (inv t)=delta t at hd
    change 3*delta (inv t)+U (inv t)=3*delta t+U (inv t)
    rw [hd]
  rw [ep] at e
  omega
theorem projectedK1 (ks : List R) (hk : ks.Nodup) (ck : ∀ a : R,a∈ks)
    (inv : R→R) (hδ : ∀ t,push inv delta t=delta t) (X U : R→Nat) (k : Nat)
    (hk7 : 7≤k) (hX : ∀ t,X t=3*delta t+U t)
    (hI : ∀ t,conv ks X X t+push inv X t=(2*k-2)*delta t+12) (t : R) :
    conv ks U U t+6*U t+push inv U t=(2*k-14)*delta t+12 := by
  have e := projectedExpand ks hk ck inv hδ X U k hX hI t
  by_cases ht : t=0 <;> simp [delta,ht] at e ⊢ <;> omega
end ProjectExpand
#print axioms projWeighted
#print axioms projConv
#print axioms projAdd
#print axioms projScale
#print axioms projDelta
#print axioms projOnes
#print axioms projPush
#print axioms convScaleLeft
#print axioms convScaleRight
#print axioms projectedExpand
#print axioms projectedK1
end HallFrob

namespace FourfoldColorCounts
open FourfoldStructural FourfoldSums
theorem derive (a b c k w h : Int)
    (hCard : a+b+c=k+1) (hmod : k=3*h+1)
    (hD0 : a*a+b*b+c*c=k+w) (hD1 : a*b+b*c+c*a=w)
    (hX0 : (2*b-1)*(2*b-1)+2*((a+c)*(a+c))+(2*b-1)=2*k-2+4*w)
    (hX1 : 2*(2*b-1)*(a+c)+(a+c)*(a+c)+(a+c)=4*w) :
    ∃ z : Int, 2*b-1-a-c=3*z ∧
      2*k=9*(z*z)+3*z+2 ∧
      (a-c)*(a-c)=3*(z*z)+1 ∧ a+c=3*(z*z)+1 := by
  let z : Int := b-h-1
  let rho : Int := 2*b-1-a-c
  have hr : rho=3*z := by dsimp [rho,z]; omega
  have hrho : rho*rho+rho=2*k-2 := by
    calc
      _ = ((2*b-1)*(2*b-1)+2*((a+c)*(a+c))+(2*b-1)) -
          (2*(2*b-1)*(a+c)+(a+c)*(a+c)+(a+c)) := by
            dsimp [rho]; grind only []
      _ = _ := by rw [hX0,hX1]; omega
  have hd : (rho+1)*(rho+1)+3*((a-c)*(a-c))=4*k := by
    calc
      _ = 4*((a*a+b*b+c*c)-(a*b+b*c+c*a)) := by
            dsimp [rho]; grind only []
      _ = _ := by rw [hD0,hD1]; omega
  have hs : 3*(a+c)=2*k+1-rho := by dsimp [rho]; omega
  have hsq : (3*z)*(3*z)=9*(z*z) := by grind only []
  have hsqd : (3*z+1)*(3*z+1)=9*(z*z)+6*z+1 := by grind only []
  rw [hr,hsq] at hrho
  rw [hr,hsqd] at hd
  rw [hr] at hs
  exact ⟨z,hr,by omega,by omega,by omega⟩
theorem fin3Cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by have hi := i.isLt; omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))
def colorCount (color : α→Fin 3) (xs : List α) (i : Fin 3) : Nat := tally (fun a=>decide (color a=i)) xs
def weighted (color : α→Fin 3) (w : Fin 3→Nat) : List α→Nat
  | [] => 0
  | a::tail => w (color a)+weighted color w tail
theorem weightedThree (color : α→Fin 3) (w : Fin 3→Nat) (xs : List α) :
    weighted color w xs = colorCount color xs 0*w 0+colorCount color xs 1*w 1+colorCount color xs 2*w 2 := by
  induction xs with
  | nil => simp [weighted,colorCount,tally]
  | cons a tail ih =>
    rcases fin3Cases (color a) with h | h | h
    all_goals simp [weighted,colorCount,tally,h,ih,Nat.add_mul] <;> omega
theorem pairWeighted (P : α→α→Bool) (color : α→Fin 3) (w : Fin 3→Nat)
    (xs ys : List α) (h : ∀ a, tally (P a) ys=w (color a)) :
    pairTally P xs ys=weighted color w xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp only [pairTally,weighted,h,ih]
#print axioms derive
#print axioms fin3Cases
#print axioms weightedThree
#print axioms pairWeighted
end FourfoldColorCounts

namespace FourfoldKOneCases
theorem quotientCoeffCases {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
    (B : List R) (k : Nat) (hn : B.Nodup) (hLen : B.length=k-1)
    (hCount : ∀ z : R,z≠0→FourfoldSums.diffCoeff B z+2*HallFrob.coeff B z+2*HallFrob.coeff B (-z)=3)
    (z : R) : FourfoldSums.diffCoeff B z = if z=0 then k-1 else if z∈B∨-z∈B then 1 else 3 := by
  by_cases hz : z=0
  · subst z
    simp [FourfoldSums.diffCoeffZero B hn, hLen]
  · have he := hCount z hz
    rw [HallFrob.coeffIndicator B hn z, HallFrob.coeffIndicator B hn (-z)] at he
    by_cases hp : z∈B <;> by_cases hm : -z∈B <;> simp [hz,hp,hm] at he ⊢ <;> omega

theorem concreteQuotient (w k : Nat) [NeZero w] [NeZero (3*w)]
    (C : List (Fin (3*w))) (dn:(Quotient3.p w:: -(Quotient3.p w)::C).Nodup)
    (hLen:C.length=k-1)
    (hu:FourfoldStructural.DifferenceUnique (fun x=>x∈Quotient3.p w:: -(Quotient3.p w)::C))
    (cover:∀ g : Fin (3*w),g≠0→∃ a b,a∈Quotient3.p w:: -(Quotient3.p w)::C ∧
       b∈Quotient3.p w:: -(Quotient3.p w)::C ∧ g=a-b) :
    let B := C.map (Quotient3.proj w)
    B.Nodup ∧ (0:Fin w)∉B ∧ B.length=k-1 ∧ (∀ z:Fin w,z∈B→-z∉B) ∧
    ∀ z : Fin w, FourfoldSums.diffCoeff B z=if z=0 then k-1 else if z∈B∨-z∈B then 1 else 3 := by
  let p := Quotient3.p w
  let D := p:: -p::C
  let B := C.map (Quotient3.proj w)
  have hp : p∈D := by simp [D]
  have hm : -p∈D := by simp [D]
  have hd : ∀ x∈C,x∈D := by intro x hx; simp [D,hx]
  have hnp : p∉C := by
    intro h
    exact (List.nodup_cons.mp dn).1 (by simp [p,h])
  have hnm : -p∉C := (List.nodup_cons.mp (List.nodup_cons.mp dn).2).1
  have hnC : C.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp dn).2).2
  have hn : B.Nodup := HallCount.nodupMapOfInjOn _ C hnC (by
    intro a ha b hb hab
    exact Quotient3.proj_inj_on_C w (fun x=>x∈D) hu hp hm (hd a ha) (hd b hb)
      (fun e=>hnp (by rw [show p=a from e.symm]; exact ha)) (fun e=>hnm (e ▸ ha)) hab)
  have h0 : (0:Fin w)∉B := by
    intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    exact Quotient3.proj_nonzero_on_C w (fun x=>x∈D) hu hp hm (hd a ha)
      (fun e=>hnp (by rw [show p=a from e.symm]; exact ha)) (fun e=>hnm (e ▸ ha)) he
  have hL : B.length=k-1 := by simpa [B] using hLen
  have hOne : ∀ g : Fin (3*w), g≠0→FourfoldSums.diffCoeff D g=1 := by
    intro g hg
    obtain ⟨a,b,ha,hb,he⟩:=cover g hg
    exact FourfoldSums.diffCoeffOne (fun x=>x∈D) hu D dn (fun _ h=>h) g a b hg ha hb he.symm
  have hDis : ∀ z:Fin w,z∈B→-z∉B := by
    intro z hz hneg
    have hnz:z≠0 := by intro e; exact h0 (e ▸ hz)
    have h:=Quotient3.quotientCoeffNonzero w C z hnz hOne
    rw [HallFrob.coeffIndicator B hn z,HallFrob.coeffIndicator B hn (-z)] at h
    simp [hz,hneg] at h <;> omega
  exact ⟨hn,h0,hL,hDis,quotientCoeffCases B k hn hL (fun z hz=>Quotient3.quotientCoeffNonzero w C z hz hOne)⟩
#print axioms quotientCoeffCases
#print axioms concreteQuotient
end FourfoldKOneCases

namespace FourfoldColorCounts
theorem weightedUnit (color : α→Fin 3) (xs : List α) : weighted color (fun _=>1) xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [weighted,ih,Nat.add_comm]
theorem colorCard (color : α→Fin 3) (xs : List α) :
    colorCount color xs 0 + colorCount color xs 1 + colorCount color xs 2 = xs.length := by
  have h:=weightedThree color (fun _=>1) xs
  rw [weightedUnit] at h
  simpa only [Nat.mul_one] using h.symm
theorem scalarSurvivors : ∃ a b c k w : Nat, k≥6 ∧ k%3=1 ∧ a+b+c=k+1 ∧
    a*a+b*b+c*c=k+w ∧ a*b+b*c+c*a=w ∧
    (2*b-1)^2+2*(a+c)^2+(2*b-1)=2*k-2+4*w ∧
    2*(2*b-1)*(a+c)+(a+c)^2+(a+c)=4*w := by
  exact ⟨3,4,1,7,19,by decide⟩
#print axioms weightedUnit
#print axioms colorCard
#print axioms scalarSurvivors
end FourfoldColorCounts

namespace FourfoldKOneCases
theorem quotientFromList (w k : Nat) [NeZero w] [NeZero (3*w)]
    (D : List (Fin (3*w))) (dn:D.Nodup) (ds:D.length=k+1)
    (hp:Quotient3.p w∈D) (hm: -(Quotient3.p w)∈D)
    (hu:FourfoldStructural.DifferenceUnique (fun x=>x∈D))
    (cover:∀ g : Fin (3*w),g≠0→∃ a b,a∈D ∧ b∈D ∧ g=a-b) :
    ∃ C : List (Fin (3*w)), D.Perm (Quotient3.p w:: -(Quotient3.p w)::C) ∧
      (∀ x,x∈C↔x∈D ∧ x≠Quotient3.p w ∧ x≠ -(Quotient3.p w)) ∧
      let B := C.map (Quotient3.proj w)
      B.Nodup ∧ (0:Fin w)∉B ∧ B.length=k-1 ∧ (∀ z:Fin w,z∈B→-z∉B) ∧
      ∀ z : Fin w, FourfoldSums.diffCoeff B z=if z=0 then k-1 else if z∈B∨-z∈B then 1 else 3 := by
  let p:=Quotient3.p w
  obtain ⟨A,hA,hnA,hAm⟩:=HallCount.pull p D dn hp
  have hmA : -p∈A := (hAm _).mpr ⟨hm,Ne.symm (Quotient3.p_ne_neg w)⟩
  obtain ⟨C,hC,hnC,hCm⟩:=HallCount.pull (-p) A hnA hmA
  have hPerm : D.Perm (p:: -p::C) := hA.trans (List.Perm.cons p hC)
  have hN : (p:: -p::C).Nodup := hPerm.nodup_iff.mp dn
  have hL := hPerm.length_eq
  simp only [List.length_cons] at hL
  have hlen : C.length=k-1 := by omega
  have hMem : ∀ x,x∈C↔x∈D ∧ x≠p ∧ x≠ -p := by
    intro x
    rw [hCm,hAm]
    exact and_assoc
  have hU : FourfoldStructural.DifferenceUnique (fun x=>x∈p:: -p::C) := by
    intro a b c d ha hb hc hd hab hcd he
    exact hu a b c d ((hPerm.mem_iff).mpr ha) ((hPerm.mem_iff).mpr hb)
      ((hPerm.mem_iff).mpr hc) ((hPerm.mem_iff).mpr hd) hab hcd he
  have hCover : ∀ g : Fin (3*w),g≠0→∃ a b,a∈p:: -p::C ∧ b∈p:: -p::C ∧ g=a-b := by
    intro g hg
    obtain ⟨a,b,ha,hb,he⟩:=cover g hg
    exact ⟨a,b,hPerm.mem_iff.mp ha,hPerm.mem_iff.mp hb,he⟩
  exact ⟨C,hPerm,hMem,concreteQuotient w k C hN hlen hU hCover⟩
#print axioms quotientFromList
end FourfoldKOneCases


namespace FourfoldKOneExact
open FourfoldStructural FourfoldBridge FourfoldSums HallFrob FourfoldIntegrated FourfoldConcrete FourfoldCentering FourfoldOrbits
local instance nz (k : Nat) : NeZero (k*k+k+1) := ⟨by omega⟩
theorem puncturedIdentityFin (k : Nat) (D : List (Fin (k*k+k+1)))
    (hk : 6≤k) (dn:D.Nodup) (ds:D.length=k+1)
    (h0 : (0:Fin (k*k+k+1))∈D)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover : ∀ x : Fin (k*k+k+1), x≠0→∃ b e,b∈D ∧ e∈D ∧ x=b-e)
    (hhole : ¬FourSum (Deleted (fun x=>x∈D) 0) 0) :
    let v := k*k+k+1
    let E := eraseZero D
    let X := symmetricX E
    let ks := List.finRange v
    ∃ d : Fin v, (∀ x:Fin v,doubleIdx (d*x)=x) ∧ (∀ x:Fin v,d*doubleIdx x=x) ∧
      ∀ g:Fin v,conv ks (coeff X) (coeff X) g+push (fun x=>d*x) (coeff X) g=(2*k-2)*delta g+4 := by
  classical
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
  obtain ⟨d,hd⟩ := inverseTwoFin v (hallOdd k)
  have hdi := doubleMulInverse d hd
  refine ⟨d,hdi.1,hdi.2,?_⟩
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
#print axioms puncturedIdentityFin
end FourfoldKOneExact

namespace FourfoldKOneCases
open FourfoldStructural
theorem castPerfectToThree (v w k : Nat) [NeZero v] [NeZero w] [NeZero (3*w)] (hv : v=3*w)
    (C : List (Fin v)) (q : Fin v) (dn:C.Nodup) (ds:C.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈C))
    (cover:∀ x : Fin v,x≠0→∃ a b,a∈C∧b∈C∧x=a-b)
    (hq0:q≠0) (hq3:q+q+q=0) (hq:q∈C) (hm:-q∈C) :
    let A:=C.map (Fin.cast hv)
    A.Nodup ∧ A.length=k+1 ∧ DifferenceUnique (fun x=>x∈A) ∧
    (∀ x : Fin (3*w),x≠0→∃ a b,a∈A∧b∈A∧x=a-b) ∧
    Quotient3.p w∈A ∧ -(Quotient3.p w)∈A := by
  subst v
  have hmap : C.map (Fin.cast (rfl : 3*w=3*w)) = C := by
    have e : Fin.cast (rfl : 3*w=3*w) = (id : Fin (3*w)→Fin (3*w)) := by
      funext x; exact Fin.ext rfl
    rw [e,List.map_id]
  simp only [hmap]
  have hval := FourfoldConcrete.fixedValAlternatives (3*w) q hq3
  have hn : q.val≠0 := by intro e; exact hq0 (Fin.ext e)
  have hw : q.val=w ∨ q.val=2*w := by omega
  have hp : q=Quotient3.p w ∨ q= -(Quotient3.p w) := by
    rcases hw with h|h
    · exact Or.inl (Fin.ext h)
    · right; rw [Quotient3.neg_p]; exact Fin.ext h
  refine ⟨dn,ds,hu,cover,?_,?_⟩
  · rcases hp with h|h
    · exact h ▸ hq
    · have e : -q=Quotient3.p w := by rw [h]; grind only []
      exact e ▸ hm
  · rcases hp with h|h
    · have e : -q= -(Quotient3.p w) := congrArg Neg.neg h
      exact e ▸ hm
    · exact h ▸ hq
#print axioms castPerfectToThree
end FourfoldKOneCases

namespace FourfoldColorCounts
open FourfoldStructural FourfoldSums
theorem pairColorDiff (color : α→Fin 3) (xs ys : List α) (t : Fin 3) :
    pairTally (fun a b=>decide (color a-color b=t)) xs ys =
    colorCount color xs 0*colorCount color ys (0-t)+colorCount color xs 1*colorCount color ys (1-t)+colorCount color xs 2*colorCount color ys (2-t) := by
  calc
    _=weighted color (fun i=>colorCount color ys (i-t)) xs := by
      apply pairWeighted
      intro a
      unfold colorCount
      apply tallyCongrMembers
      intro b hb
      have hh : color a-color b=t ↔ color b=color a-t := by grind only []
      by_cases h : color b=color a-t
      · have h' := hh.mpr h; simp [h,h']; grind only []
      · have h' : ¬(color a-color b=t) := fun he=>h (hh.mp he); simp [h,h']
    _=_ := weightedThree color _ xs
theorem pairColorSum (color : α→Fin 3) (xs ys : List α) (t : Fin 3) :
    pairTally (fun a b=>decide (color a+color b=t)) xs ys =
    colorCount color xs 0*colorCount color ys (t-0)+colorCount color xs 1*colorCount color ys (t-1)+colorCount color xs 2*colorCount color ys (t-2) := by
  calc
    _=weighted color (fun i=>colorCount color ys (t-i)) xs := by
      apply pairWeighted
      intro a
      unfold colorCount
      apply tallyCongrMembers
      intro b hb
      have hh : color a+color b=t ↔ color b=t-color a := by grind only []
      by_cases h : color b=t-color a
      · have h' := hh.mpr h; simp [h,h']; grind only []
      · have h' : ¬(color a+color b=t) := fun he=>h (hh.mp he); simp [h,h']
    _=_ := weightedThree color _ xs
#print axioms pairColorDiff
#print axioms pairColorSum
end FourfoldColorCounts

namespace HallFrob
variable {R S : Type} [Lean.Grind.CommRing R] [DecidableEq R] [Lean.Grind.CommRing S] [DecidableEq S]
theorem projCoeff (ks xs : List R) (hk:ks.Nodup) (ck:∀ a:R,a∈ks) (π:R→S) (t:S) :
    proj ks π (coeff xs) t=coeff (xs.map π) t := by
  unfold proj
  have e := coeffWeighted ks xs hk ck (fun a => if π a=t then 1 else 0)
  have he : total ks (fun a=>if π a=t then coeff xs a else 0)=total ks (fun a=>coeff xs a*(if π a=t then 1 else 0)) := by
    apply totalCongr
    intro a
    by_cases h:π a=t <;> simp [h]
  rw [he,e]
  unfold coeff
  rw [totalMap]
#print axioms projCoeff
end HallFrob

namespace HallLiftActual
open FourfoldStructural
variable {R S : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S]
theorem positiveOrbit (F : R→Prop) (hU : DifferenceUnique F)
 (σ : R→R) (hc : ∀ x, F x→F (σ x))
 (hz : ∀ x, x+σ x+σ (σ x)=0)
 (a b c : R) (ha:F a) (hb:F b) (hcc:F c) (h:a+b+c=0) :
 (b=σ a ∧ c=σ (σ a)) ∨ (b=σ (σ a) ∧ c=σ a) := by
  exact unorderedUnique F hU b c (σ a) (σ (σ a)) hb hcc (hc a ha) (hc _ (hc a ha)) (by have h0:=hz a; grind only [])
theorem noMixed (F : R→Prop) (hU : DifferenceUnique F) (h0:F 0)
 (a b c:R) (ha:F a) (hb:F b) (hc:F c) (hna:a≠0) (hnb:b≠0)
 (h:a+b=c) : False := by
  have he : a+b=c+0 := by grind only []
  rcases unorderedUnique F hU a b c 0 ha hb hc h0 he with u|u
  · exact hnb u.2
  · exact hna u.1
theorem signedLiftLabels (F : R→Prop) (hU:DifferenceUnique F) (h0:F 0)
 (σ : R→R) (hc : ∀ x,F x→F (σ x)) (hz : ∀ x,x+σ x+σ (σ x)=0)
 (r : R→S) (hr : ∀ x,r (σ x)=r x) (hn : ∀ x,r (-x)= -(r x))
 (a b c:R) (ha:a≠0) (hb:b≠0) (hc0:c≠0)
 (pa:F a∨F (-a)) (pb:F b∨F (-b)) (pc:F c∨F (-c)) (h:a+b+c=0) :
 r a=r b ∧ r b=r c := by
  have hp : ∀ x y z, F x→F y→F z→x+y+z=0→r x=r y ∧ r y=r z := by
    intro x y z hx hy hz' he
    rcases positiveOrbit F hU σ hc hz x y z hx hy hz' he with e|e
    · rw [e.1,e.2]; simp [hr]
    · rw [e.1,e.2]; simp [hr]
  rcases pa with pa|pa <;> rcases pb with pb|pb <;> rcases pc with pc|pc
  · exact hp a b c pa pb pc h
  · exact False.elim (noMixed F hU h0 a b (-c) pa pb pc ha hb (by grind only []))
  · exact False.elim (noMixed F hU h0 a c (-b) pa pc pb ha hc0 (by grind only []))
  · exact False.elim (noMixed F hU h0 (-b) (-c) a pb pc pa (by grind only []) (by grind only []) (by grind only []))
  · exact False.elim (noMixed F hU h0 b c (-a) pb pc pa hb hc0 (by grind only []))
  · exact False.elim (noMixed F hU h0 (-a) (-c) b pa pc pb (by grind only []) (by grind only []) (by grind only []))
  · exact False.elim (noMixed F hU h0 (-a) (-b) c pa pb pc (by grind only []) (by grind only []) (by grind only []))
  · have hh := hp (-a) (-b) (-c) pa pb pc (by grind only [])
    simp only [hn] at hh
    exact ⟨by grind only [], by grind only []⟩
#print axioms positiveOrbit
#print axioms noMixed
#print axioms signedLiftLabels
end HallLiftActual

namespace HallThreeDescent
variable {R : Type} [Lean.Grind.CommRing R]
def three : R := (1:R)+1+1
def pow3 : Nat → R
  | 0 => 1
  | n+1 => three*pow3 n

theorem quadraticDivStep
    (rad : ∀ x : R, (∃ y, x*x=three*y) → ∃ y, x=three*y)
    (cancel : ∀ x y : R, three*x=three*y → x=y)
    (a b : R) (h : a*a-a*b+b*b=0) :
    ∃ u v : R, a=three*u ∧ b=three*v ∧ u*u-u*v+v*v=0 := by
  have he : (a+a-b)*(a+a-b)=three*(-(b*b)) := by
    unfold three
    have hh := congrArg (fun x : R => (1+1+1+1)*x) h
    grind only []
  obtain ⟨r,hr⟩ := rad (a+a-b) ⟨-(b*b),he⟩
  have hb2 : b*b=three*(-(r*r)) := by
    have hsq := congrArg (fun x : R => x*x) hr
    have hmul : three*(b*b)=three*(three*(-(r*r))) := by
      grind only []
    exact cancel _ _ hmul
  obtain ⟨v,hv⟩ := rad b ⟨-(r*r),hb2⟩
  let u := a-r-v
  have hu : a=three*u := by
    change a=three*(a-r-v)
    unfold three at hr hv ⊢
    grind only []
  have hq : three*(three*(u*u-u*v+v*v))=three*(three*0) := by
    have h' := h
    rw [hu,hv] at h'
    grind only []
  exact ⟨u,v,hu,hv,cancel _ _ (cancel _ _ hq)⟩

theorem quadraticAllPowers
    (rad : ∀ x : R, (∃ y, x*x=three*y) → ∃ y, x=three*y)
    (cancel : ∀ x y : R, three*x=three*y → x=y)
    (n : Nat) (a b : R) (h : a*a-a*b+b*b=0) :
    ∃ u v : R, a=pow3 n*u ∧ b=pow3 n*v := by
  induction n generalizing a b with
  | zero =>
    exact ⟨a,b,by unfold pow3; grind only [],by unfold pow3; grind only []⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,hq⟩ := quadraticDivStep rad cancel a b h
    obtain ⟨u',v',hu',hv'⟩ := ih u v hq
    refine ⟨u',v',?_,?_⟩
    · rw [hu,hu',pow3]; grind only []
    · rw [hv,hv',pow3]; grind only []

theorem quadraticZero
    (rad : ∀ x : R, (∃ y, x*x=three*y) → ∃ y, x=three*y)
    (cancel : ∀ x y : R, three*x=three*y → x=y)
    (sep : ∀ x : R, (∀ n, ∃ y, x=pow3 n*y) → x=0)
    (a b : R) (h : a*a-a*b+b*b=0) : a=0 ∧ b=0 := by
  constructor
  · apply sep
    intro n
    obtain ⟨u,v,hu,hv⟩ := quadraticAllPowers rad cancel n a b h
    exact ⟨u,hu⟩
  · apply sep
    intro n
    obtain ⟨u,v,hu,hv⟩ := quadraticAllPowers rad cancel n a b h
    exact ⟨v,hv⟩

theorem cubeMinus
    (rad : ∀ x : R, (∃ y, x*x=three*y) → ∃ y, x=three*y)
    (cancel : ∀ x y : R, three*x=three*y → x=y)
    (sep : ∀ x : R, (∀ n, ∃ y, x=pow3 n*y) → x=0)
    (dom : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (a b : R) (h : a*a*a+b*b*b=0) : a+b=0 := by
  have he : (a+b)*(a*a-a*b+b*b)=0 := by grind only []
  rcases dom _ _ he with h1|h2
  · exact h1
  · obtain ⟨ha,hb⟩ := quadraticZero rad cancel sep a b h2
    rw [ha,hb]
    grind only []

#print axioms quadraticDivStep
#print axioms quadraticAllPowers
#print axioms quadraticZero
#print axioms cubeMinus
end HallThreeDescent

namespace HallRegular
open HallThreeDescent
variable {R : Type} [Lean.Grind.CommRing R]
theorem regularFromStep (c : R)
 (htf : ∀ z : R, three*z=0 → z=0)
 (hsep : ∀ z : R, (∀ n : Nat, ∃ u : R, z=pow3 n*u) → z=0)
 (hstep : ∀ z : R, c*z=0 → ∃ u : R,z=three*u) : ∀ z : R,c*z=0→z=0 := by
  intro z hz
  apply hsep z
  have lifts : ∀ n : Nat, ∃ u : R, z=pow3 n*u ∧ c*u=0 := by
    intro n
    induction n with
    | zero => exact ⟨z, by unfold pow3; grind only [], hz⟩
    | succ n ih =>
      obtain ⟨u,hu,hcu⟩ := ih
      obtain ⟨v,hv⟩ := hstep u hcu
      have hcv : c*v=0 := htf _ (by grind only [])
      refine ⟨v, ?_, hcv⟩
      rw [hu,hv,pow3]
      grind only []
  intro n
  obtain ⟨u,hu,_⟩ := lifts n
  exact ⟨u,hu⟩
theorem regularModThree (c : R)
 (htf : ∀ z : R,three*z=0→z=0)
 (hsep : ∀ z : R,(∀ n : Nat,∃ u : R,z=pow3 n*u)→z=0)
 (hunit : ∃ u v : R,u*c=1+three*v) : ∀ z : R,c*z=0→z=0 := by
  apply regularFromStep c htf hsep
  intro z hz
  obtain ⟨u,v,huv⟩ := hunit
  exact ⟨-(v*z),by grind only []⟩
theorem regularFromDiscriminant (a b T : R)
 (htf : ∀ z : R,three*z=0→z=0)
 (hsep : ∀ z : R,(∀ n : Nat,∃ u : R,z=pow3 n*u)→z=0)
 (hrad : ∀ z : R,(∃ u : R,z*z=three*u)→∃ u : R,z=three*u)
 (hunit : ∃ u v : R,u*(T*T)=1+three*v)
 (hdisc : ∀ z : R,a*z=0→b*b*z=-(three*(T*T)*z)) : ∀ z : R,a*z=0→z=0 := by
  apply regularFromStep a htf hsep
  intro z hz
  have h := hdisc z hz
  obtain ⟨u,hu⟩ := hrad (b*z) ⟨-(T*T*z*z),by grind only []⟩
  have hau : a*u=0 := htf _ (by grind only [])
  have hbu : b*u=-(T*T*z) := by
    have he : three*(b*u+T*T*z)=0 := by grind only []
    have h0 := htf _ he
    grind only []
  have h' := hdisc u hau
  obtain ⟨v,hv⟩ := hrad (b*u) ⟨-(T*T*u*u),by grind only []⟩
  obtain ⟨r,s,hrs⟩ := hunit
  exact ⟨-(r*v)-s*z, by grind only []⟩
#print axioms regularFromStep
#print axioms regularModThree
#print axioms regularFromDiscriminant
end HallRegular

namespace HallQuadraticPair
variable {R : Type} [Lean.Grind.CommRing R]
def mulPair (a b c d : R) : R × R := (a*c-b*d,a*d+b*c-b*d)
def normPair (a b : R) : R := a*a-a*b+b*b
theorem normMul (a b c d : R) : normPair (mulPair a b c d).1 (mulPair a b c d).2 = normPair a b*normPair c d := by
  unfold normPair mulPair
  grind only []
theorem pairNoZeroDiv
    (rad : ∀ x:R, (∃ y,x*x=HallThreeDescent.three*y) → ∃ y,x=HallThreeDescent.three*y)
    (cancel : ∀ x y:R, HallThreeDescent.three*x=HallThreeDescent.three*y → x=y)
    (sep : ∀ x:R, (∀ n, ∃ y,x=HallThreeDescent.pow3 n*y) → x=0)
    (dom : ∀ x y:R,x*y=0 → x=0 ∨ y=0)
    (a b c d : R) (h : mulPair a b c d=(0,0)) : (a=0 ∧ b=0) ∨ (c=0 ∧ d=0) := by
  have hn := normMul a b c d
  rw [h] at hn
  have hn' : normPair a b*normPair c d=0 := by
    change normPair (0:R) 0=normPair a b*normPair c d at hn
    have hzero : normPair (0:R) 0=0 := by unfold normPair; grind only []
    rw [hzero] at hn
    exact hn.symm
  rcases dom _ _ hn' with h1|h2
  · left; exact HallThreeDescent.quadraticZero rad cancel sep a b h1
  · right; exact HallThreeDescent.quadraticZero rad cancel sep c d h2
#print axioms normMul
#print axioms pairNoZeroDiv
end HallQuadraticPair

namespace HallNormalizedConv
def totalI (xs : List α) (f : α→Int) : Int :=
  match xs with
  | [] => 0
  | x::tail => f x+totalI tail f
theorem totalIMap (xs : List α) (f : α→β) (g : β→Int) :
    totalI (xs.map f) g=totalI xs (fun x=>g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [totalI,ih]
theorem totalICongr (xs : List α) (f g : α→Int) (h : ∀ x,f x=g x) :
    totalI xs f=totalI xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [totalI,h,ih]
theorem totalIAdd (xs : List α) (f g : α→Int) :
    totalI xs (fun x=>f x+g x)=totalI xs f+totalI xs g := by
  induction xs with
  | nil => simp [totalI]
  | cons x xs ih => simp only [totalI,ih]; omega
theorem totalISub (xs : List α) (f g : α→Int) :
    totalI xs (fun x=>f x-g x)=totalI xs f-totalI xs g := by
  induction xs with
  | nil => simp [totalI]
  | cons x xs ih => simp only [totalI,ih]; omega
theorem totalIMulLeft (xs : List α) (c:Int) (f : α→Int) :
    totalI xs (fun x=>c*f x)=c*totalI xs f := by
  induction xs with
  | nil => simp [totalI]
  | cons x xs ih => simp only [totalI,ih]; grind only []
theorem totalIPerm (xs ys : List α) (h:xs.Perm ys) (f : α→Int) :
    totalI xs f=totalI ys f := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [totalI,ih]
  | swap x y l => simp only [totalI]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
theorem totalIReindex (ks : List α) [DecidableEq α] (hn:ks.Nodup) (hc:∀ x:α,x∈ks)
    (f inv : α→α) (hi:∀ x,inv (f x)=x) (hj:∀ x,f (inv x)=x) (g:α→Int) :
    totalI ks (fun x=>g (f x))=totalI ks g := by
  have hN := HallCount.nodupMapOfInjOn f ks hn (by
    intro x hx y hy e
    rw [←hi x,←hi y,e])
  have hp := HallCount.permFromNodupMem (ks.map f) ks hN hn (by
    intro x
    constructor
    · intro _; exact hc x
    · intro _
      exact List.mem_map.mpr ⟨inv x,hc _,hj x⟩)
  rw [←totalIMap]
  exact totalIPerm _ _ hp g
variable (q : Nat) [NeZero q]
def convI (f g : Fin q→Int) (t : Fin q) : Int :=
  totalI (List.finRange q) (fun a=>f a*g (t-a))
def normI (f : Fin q→Int) (t:Fin q) : Int := f t-f 0
theorem normZero (f : Fin q→Int) : normI q f 0=0 := by simp [normI]
theorem normIdem (f : Fin q→Int) : normI q (normI q f)=normI q f := by
  funext t
  simp [normI]
theorem normAdd (f g:Fin q→Int) : normI q (fun x=>f x+g x)=fun t=>normI q f t+normI q g t := by
  funext t
  simp only [normI]
  omega
theorem totalIShift (g : Fin q→Int) (t:Fin q) :
    totalI (List.finRange q) (fun a=>g (t-a))=totalI (List.finRange q) g := by
  apply totalIReindex (List.finRange q) (List.nodup_finRange _) (fun _=>by simp) (fun a=>t-a) (fun a=>t-a)
  · intro x; grind only []
  · intro x; grind only []
theorem convNormPoint (f g : Fin q→Int) (t:Fin q) :
    convI q (normI q f) (normI q g) t=convI q f g t
      -f 0*totalI (List.finRange q) g
      -g 0*totalI (List.finRange q) f
      +totalI (List.finRange q) (fun _=>f 0*g 0) := by
  unfold convI normI
  have e : totalI (List.finRange q) (fun a=>(f a-f 0)*(g (t-a)-g 0)) =
      totalI (List.finRange q) (fun a=>f a*g (t-a)-f 0*g (t-a)-g 0*f a+f 0*g 0) := by
    apply totalICongr
    intro a
    grind only []
  rw [e,totalIAdd,totalISub,totalISub,totalIMulLeft,totalIMulLeft,totalIShift]
theorem normConv (f g : Fin q→Int) :
    normI q (convI q (normI q f) (normI q g))=normI q (convI q f g) := by
  funext t
  change convI q (normI q f) (normI q g) t-convI q (normI q f) (normI q g) 0=convI q f g t-convI q f g 0
  rw [convNormPoint,convNormPoint]
  omega
#print axioms totalIMap
#print axioms totalICongr
#print axioms totalIAdd
#print axioms totalISub
#print axioms totalIMulLeft
#print axioms totalIPerm
#print axioms totalIReindex
#print axioms normZero
#print axioms normIdem
#print axioms normAdd
#print axioms totalIShift
#print axioms convNormPoint
#print axioms normConv
end HallNormalizedConv

namespace HallNormalizedConv
theorem totalIZero (xs : List α) : totalI xs (fun _=>0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [totalI,ih]
theorem totalISwap (xs : List α) (ys : List β) (f : α→β→Int) :
    totalI xs (fun a=>totalI ys (f a))=totalI ys (fun b=>totalI xs (fun a=>f a b)) := by
  induction xs with
  | nil => simp [totalI,totalIZero]
  | cons a xs ih => simp only [totalI]; rw [totalIAdd,ih]
theorem totalIMulRight (xs : List α) (c:Int) (f : α→Int) :
    totalI xs (fun x=>f x*c)=totalI xs f*c := by
  induction xs with
  | nil => simp [totalI]
  | cons x xs ih => simp only [totalI,ih]; grind only []
variable (q : Nat) [NeZero q]
theorem totalITranslate (g:Fin q→Int) (a:Fin q) :
    totalI (List.finRange q) (fun b=>g (a+b))=totalI (List.finRange q) g := by
  apply totalIReindex (List.finRange q) (List.nodup_finRange _) (fun _=>by simp) (fun b=>a+b) (fun s=>s-a)
  · intro x; grind only []
  · intro x; grind only []
theorem convIAssoc (u v w:Fin q→Int) :
    convI q (convI q u v) w=convI q u (convI q v w) := by
  funext t
  calc
    convI q (convI q u v) w t = totalI (List.finRange q) (fun s=>totalI (List.finRange q) (fun a=>u a*v (s-a)*w (t-s))) := by
      unfold convI
      apply totalICongr; intro s
      exact (totalIMulRight _ (w (t-s)) _).symm
    _ = totalI (List.finRange q) (fun a=>totalI (List.finRange q) (fun s=>u a*v (s-a)*w (t-s))) := totalISwap _ _ _
    _ = totalI (List.finRange q) (fun a=>totalI (List.finRange q) (fun b=>u a*v b*w (t-a-b))) := by
      apply totalICongr; intro a
      calc
        totalI (List.finRange q) (fun s=>u a*v (s-a)*w (t-s)) = totalI (List.finRange q) (fun b=>u a*v ((a+b)-a)*w (t-(a+b))) := (totalITranslate q (fun s=>u a*v (s-a)*w (t-s)) a).symm
        _ = _ := by
          apply totalICongr; intro b
          rw [show a+b-a=b by grind only [],show t-(a+b)=t-a-b by grind only []]
    _ = convI q u (convI q v w) t := by
      unfold convI
      apply totalICongr; intro a
      rw [←totalIMulLeft]
      apply totalICongr; intro b
      grind only []
theorem convIComm (u v:Fin q→Int) : convI q u v=convI q v u := by
  funext t
  unfold convI
  calc
    totalI (List.finRange q) (fun a=>u a*v (t-a)) = totalI (List.finRange q) (fun b=>u (t-b)*v (t-(t-b))) := (totalIShift q (fun a=>u a*v (t-a)) t).symm
    _ = _ := by
      apply totalICongr; intro b
      rw [show t-(t-b)=b by grind only []]
      grind only []
def deltaI (t : Fin q) : Int := if t=0 then 1 else 0
theorem convIAdd (f g h : Fin q→Int) : convI q (fun t=>f t+g t) h=(fun t=>convI q f h t+convI q g h t) := by
  funext t
  unfold convI
  rw [←totalIAdd]
  apply totalICongr; intro a; grind only []
theorem totalIAbsent {α : Type} [DecidableEq α] (xs : List α) (a : α) (f : α→Int) (ha:a∉xs) : totalI xs (fun x=>if x=a then f x else 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx:x≠a := by intro e; apply ha; simp [e]
    have ht:a∉xs := by intro e; apply ha; simp [e]
    simp [totalI,hx,ih ht]
theorem totalIOne {α : Type} [DecidableEq α] (xs : List α) (a : α) (f : α→Int) (hn:xs.Nodup) (ha:a∈xs) : totalI xs (fun x=>if x=a then f x else 0)=f a := by
  obtain ⟨ys,hp,hy,hm⟩:=HallCount.pull a xs hn ha
  rw [totalIPerm _ _ hp]
  have hno : a∉ys := by intro h; exact ((hm a).mp h).2 rfl
  simp [totalI,totalIAbsent ys a f hno]
theorem convIDelta (f : Fin q→Int) : convI q (deltaI q) f=f := by
  funext t
  unfold convI deltaI
  have h : totalI (List.finRange q) (fun a=>(if a=0 then 1 else 0)*f (t-a))=totalI (List.finRange q) (fun a=>if a=0 then f (t-a) else 0) := by
    apply totalICongr; intro a; by_cases he:a=0 <;> simp [he]
  rw [h,totalIOne (List.finRange q) 0 (fun a=>f (t-a)) (List.nodup_finRange _) (by simp)]
  grind only []
theorem normConvLeft (f g : Fin q→Int) : normI q (convI q (normI q f) g)=normI q (convI q f g) := by
  calc
    _ = normI q (convI q (normI q (normI q f)) (normI q g)) := (normConv q (normI q f) g).symm
    _ = _ := by rw [normIdem,normConv]
theorem normConvRight (f g : Fin q→Int) : normI q (convI q f (normI q g))=normI q (convI q f g) := by
  calc
    _ = normI q (convI q (normI q f) (normI q (normI q g))) := (normConv q f (normI q g)).symm
    _ = _ := by rw [normIdem,normConv]
def Normal := {f : Fin q→Int // f 0=0}
def mkN (f : Fin q→Int) : Normal q := ⟨normI q f,normZero q f⟩
theorem mkN_self (a : Normal q) : mkN q a.val=a := by
  apply Subtype.ext; funext t; simp [mkN,normI,a.property]
def addN (a b : Normal q) : Normal q := ⟨fun t=>a.val t+b.val t,by simp [a.property,b.property]⟩
def negN (a : Normal q) : Normal q := ⟨fun t=>-a.val t,by simp [a.property]⟩
def zeroN : Normal q := ⟨fun _=>0,rfl⟩
def oneN : Normal q := mkN q (deltaI q)
def mulN (a b : Normal q) : Normal q := mkN q (convI q a.val b.val)
theorem mulN_comm (a b : Normal q) : mulN q a b=mulN q b a := by
  unfold mulN; rw [convIComm]
theorem oneN_mul (a : Normal q) : mulN q (oneN q) a=a := by
  change mkN q (convI q (normI q (deltaI q)) a.val)=a
  have h : mkN q (convI q (normI q (deltaI q)) a.val)=mkN q (convI q (deltaI q) a.val) := Subtype.ext (normConvLeft q _ _)
  rw [h,convIDelta,mkN_self]
theorem addN_mul (a b c : Normal q) : mulN q (addN q a b) c=addN q (mulN q a c) (mulN q b c) := by
  apply Subtype.ext
  change normI q (convI q (fun t=>a.val t+b.val t) c.val)=(fun t=>normI q (convI q a.val c.val) t+normI q (convI q b.val c.val) t)
  rw [convIAdd,normAdd]
theorem mulN_assoc (a b c : Normal q) : mulN q (mulN q a b) c=mulN q a (mulN q b c) := by
  apply Subtype.ext
  change normI q (convI q (normI q (convI q a.val b.val)) c.val)=normI q (convI q a.val (normI q (convI q b.val c.val)))
  rw [normConvLeft,normConvRight,convIAssoc]
#print axioms totalIZero
#print axioms totalISwap
#print axioms totalIMulRight
#print axioms totalITranslate
#print axioms convIAssoc
#print axioms convIComm
#print axioms convIAdd
#print axioms totalIAbsent
#print axioms totalIOne
#print axioms convIDelta
#print axioms normConvLeft
#print axioms normConvRight
#print axioms mkN_self
#print axioms mulN_comm
#print axioms oneN_mul
#print axioms addN_mul
#print axioms mulN_assoc
end HallNormalizedConv

namespace HallNormalizedConv
theorem powThreeGt (n : Nat) : n < 3^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega
theorem intThreeSeparated (x : Int)
    (h : ∀ n:Nat, ∃ y:Int, x=(Int.ofNat (3^n))*y) : x=0 := by
  obtain ⟨y,hy⟩ := h x.natAbs
  have hn := congrArg Int.natAbs hy
  simp only [Int.natAbs_mul] at hn
  change x.natAbs=3^x.natAbs*y.natAbs at hn
  by_cases hz : y=0
  · simpa only [hz,Int.mul_zero] using hy
  · have hp : 1 ≤ y.natAbs := by
      have hne : y.natAbs ≠ 0 := by simpa using hz
      omega
    have hm := Nat.mul_le_mul_left (3^x.natAbs) hp
    rw [Nat.mul_one,←hn] at hm
    exact False.elim (Nat.not_le_of_gt (powThreeGt x.natAbs) hm)
theorem coefficientsSeparated (q : Nat) (f : Fin q→Int)
    (h : ∀ n:Nat, ∃ g:Fin q→Int, ∀ i, f i=Int.ofNat (3^n)*g i) : f=fun _=>0 := by
  funext i
  apply intThreeSeparated (f i)
  intro n
  obtain ⟨g,hg⟩ := h n
  exact ⟨g i,hg i⟩
theorem coefficientCancelThree (q:Nat) (f g:Fin q→Int)
    (h:∀ i, 3*f i=3*g i) : f=g := by
  funext i
  have hi := h i
  omega
#print axioms powThreeGt
#print axioms intThreeSeparated
#print axioms coefficientsSeparated
#print axioms coefficientCancelThree
end HallNormalizedConv

namespace HallLiftCRT
open Quotient3
variable (w : Nat) [NeZero w] [NeZero (3*w)]
def rawColor (x : Fin (3*w)) : Fin 3 := ⟨x.val%3, Nat.mod_lt _ (by decide)⟩
theorem colorAdd (x y : Fin (3*w)) : rawColor w (x+y)=rawColor w x+rawColor w y := by
  apply Fin.ext
  change ((x.val+y.val)%(3*w))%3=(x.val%3+y.val%3)%3
  rw [Nat.mod_mod_of_dvd _ (show 3∣3*w from ⟨w,rfl⟩)]
  exact Nat.add_mod _ _ _
theorem colorZero : rawColor w (0 : Fin (3*w))=0 := by
  apply Fin.ext
  simp [rawColor]
theorem colorNeg (x : Fin (3*w)) : rawColor w (-x)= -(rawColor w x) := by
  have h := congrArg (rawColor w) (show x+ -x=0 from by grind only [])
  rw [colorAdd,colorZero] at h
  grind only []
theorem colorOnto (i : Fin 3) : ∃ a : Fin (3*w),rawColor w a=i := by
  have hw : 0<w := by have h := NeZero.ne (3*w); omega
  refine ⟨⟨i.val,by have h:=i.isLt; omega⟩,?_⟩
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt
theorem jointZero (hw:w%3=1) (x:Fin (3*w))
 (hp:proj w x=0) (hc:rawColor w x=0) : x=0 := by
  rcases (proj_eq_zero_iff w x).mp hp with e|e|e
  · exact e
  · have h := congrArg Fin.val hc
    rw [e] at h
    change w%3=0 at h
    omega
  · have h := congrArg Fin.val hc
    rw [e,neg_p] at h
    change (2*w)%3=0 at h
    omega
theorem triangleLift (hw:w%3=1) (a b c:Fin (3*w))
 (h:proj w a+proj w b+proj w c=0) : a+b+c=0 ↔ rawColor w a+rawColor w b+rawColor w c=0 := by
  constructor
  · intro e
    have hc := congrArg (rawColor w) e
    simpa only [colorAdd,colorZero] using hc
  · intro e
    apply jointZero w hw
    · simpa only [proj_add] using h
    · simpa only [colorAdd] using e
#print axioms colorAdd
#print axioms colorZero
#print axioms colorNeg
#print axioms colorOnto
#print axioms jointZero
#print axioms triangleLift
end HallLiftCRT

namespace FourfoldColorCounts
open FourfoldStructural FourfoldSums
theorem colorTotal (π : α→Fin 3) (L : List α) (t : Fin 3) :
    colorCount π L t=HallFrob.total L (fun x=>if π x=t then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    unfold colorCount at ih ⊢
    simp only [tally,HallFrob.total,ih]
    by_cases hx : π x=t <;> simp [hx]
theorem colorFiberEq {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
    (ks : List R) (hn : ks.Nodup) (hc : ∀ a:R,a∈ks)
    (π : R→Fin 3) (hadd : ∀ a b,π (a+b)=π a+π b)
    (hsurj : ∀ i,∃ u,π u=i) (i : Fin 3) :
    colorCount π ks 0=colorCount π ks i := by
  obtain ⟨u,hu⟩ := hsurj i
  rw [colorTotal,colorTotal]
  calc
    _ = HallFrob.total ks (fun a=>if π (a+u)=i then 1 else 0) := by
      apply HallFrob.totalCongr; intro a
      rw [hadd,hu]
      have he : π a+i=i ↔ π a=0 := by grind only []
      by_cases h:π a=0
      · rw [if_pos h,if_pos (he.mpr h)]
      · rw [if_neg h,if_neg (fun e=>h (he.mp e))]
    _ = _ := HallFrob.reindexBij ks hn hc (fun a=>a+u) (fun a=>a-u)
      (by intro a; grind only []) (by intro a; grind only []) (fun a=>if π a=i then 1 else 0)
theorem actualColorFiber (w:Nat) [NeZero w] [NeZero (3*w)] (i:Fin 3) :
    colorCount (HallLiftCRT.rawColor w) (List.finRange (3*w)) i=w := by
  let ks:=List.finRange (3*w)
  have hn := List.nodup_finRange (3*w)
  have hc : ∀ a:Fin (3*w),a∈ks := by intro a; simp [ks]
  have e1:=colorFiberEq ks hn hc (HallLiftCRT.rawColor w) (HallLiftCRT.colorAdd w) (HallLiftCRT.colorOnto w) 1
  have e2:=colorFiberEq ks hn hc (HallLiftCRT.rawColor w) (HallLiftCRT.colorAdd w) (HallLiftCRT.colorOnto w) 2
  have ei:=colorFiberEq ks hn hc (HallLiftCRT.rawColor w) (HallLiftCRT.colorAdd w) (HallLiftCRT.colorOnto w) i
  have e:=colorCard (HallLiftCRT.rawColor w) ks
  have hlen : ks.length=3*w := by simp [ks]
  change colorCount (HallLiftCRT.rawColor w) ks i=w
  omega
#print axioms colorTotal
#print axioms colorFiberEq
#print axioms actualColorFiber
end FourfoldColorCounts

namespace HallNormalizedConv
theorem totalIMod3 (xs : List α) (f : α→Int) :
    totalI xs f % 3 = totalI xs (fun a=>f a%3)%3 := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [totalI]; omega
variable (q:Nat) [NeZero q]
theorem convIModCongr (u u' v v':Fin q→Int) (t:Fin q)
    (hu:∀ a,u a%3=u' a%3) (hv:∀ a,v a%3=v' a%3) :
    convI q u v t%3=convI q u' v' t%3 := by
  unfold convI
  calc
    totalI (List.finRange q) (fun a=>u a*v (t-a))%3 =
      totalI (List.finRange q) (fun a=>(u a*v (t-a))%3)%3 := totalIMod3 _ _
    _ = totalI (List.finRange q) (fun a=>(u' a*v' (t-a))%3)%3 := by
      apply congrArg (fun n:Int=>n%3)
      apply totalICongr; intro a
      rw [Int.mul_emod (u a) (v (t-a)) 3, Int.mul_emod (u' a) (v' (t-a)) 3, hu a,hv (t-a)]
    _ = totalI (List.finRange q) (fun a=>u' a*v' (t-a))%3 := (totalIMod3 _ _).symm
theorem normIModCongr (f g:Fin q→Int) (h:∀ a,f a%3=g a%3) (t:Fin q) :
    normI q f t%3=normI q g t%3 := by
  unfold normI
  have h0:=h 0
  have ht:=h t
  omega
theorem totalICastNat (xs:List α) (f:α→Nat) :
    totalI xs (fun a=>Int.ofNat (f a))=Int.ofNat (HallFrob.total xs f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [totalI,HallFrob.total,ih]; rfl
theorem convICastNat (f g:Fin q→Nat) (t:Fin q) :
    convI q (fun a=>Int.ofNat (f a)) (fun a=>Int.ofNat (g a)) t =
      Int.ofNat (HallFrob.conv (List.finRange q) f g t) := by
  unfold convI HallFrob.conv
  calc
    totalI (List.finRange q) (fun a=>Int.ofNat (f a)*Int.ofNat (g (t-a))) =
      totalI (List.finRange q) (fun a=>Int.ofNat (f a*g (t-a))) := by
        apply totalICongr; intro a; rfl
    _ = _ := totalICastNat _ _
#print axioms totalIMod3
#print axioms convIModCongr
#print axioms normIModCongr
#print axioms totalICastNat
#print axioms convICastNat
end HallNormalizedConv

namespace Quotient3
open HallFrob
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem totalFiberThree (z:Fin w) : total (List.finRange (3*w)) (fun a=>if proj w a=z then 1 else 0)=3 := by
  let ks := List.finRange (3*w)
  have hn : ks.Nodup := List.nodup_finRange _
  have hAll : ∀ a:Fin (3*w),a∈ks := by intro a; simp [ks]
  have he : total ks (fun a=>if proj w a=z then 1 else 0)=total ks (fun a=>(if a=lift0 w z then 1 else 0)+(if a=lift1 w z then 1 else 0)+(if a=lift2 w z then 1 else 0)) := by
    apply totalCongr; intro a
    have hh:=fiberBit w z a
    by_cases h0:a=lift0 w z <;> by_cases h1:a=lift1 w z <;> by_cases h2:a=lift2 w z <;> by_cases h:proj w a=z <;> simp [bitNat,h0,h1,h2,h] at hh ⊢ <;> omega
  change total ks _=3
  rw [he,totalAdd,totalAdd]
  change coeff ks (lift0 w z)+coeff ks (lift1 w z)+coeff ks (lift2 w z)=3
  rw [coeffIndicator ks hn,coeffIndicator ks hn,coeffIndicator ks hn]
  simp [hAll]
#print axioms totalFiberThree
end Quotient3

namespace HallFrob
variable {R S:Type} [Lean.Grind.CommRing R] [DecidableEq R] [Lean.Grind.CommRing S] [DecidableEq S]
theorem coeffPermQ (L M:List R) (h:L.Perm M) (t:R) : coeff L t=coeff M t := by
  induction h with
  | nil => rfl
  | cons a h ih => unfold coeff at ih ⊢; simp only [total,ih]
  | swap a b l => unfold coeff; simp only [total]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
theorem projSupportQ (ks F E:List R) (B:List S) (hk:ks.Nodup) (ck:∀ a:R,a∈ks) (π:R→S) (h0:π 0=0) (hneg:∀x,π (-x)= -π x) (hF:(F.map π).Perm (0::0::B)) (hE:(0::E).Perm F) (t:S) :
  proj ks π (coeff (FourfoldSums.symmetricX E)) t=3*delta t+coeff B t+coeff B (-t) := by
  have hp := (hE.map π).trans hF
  have hc (x:S) : coeff (E.map π) x=delta x+coeff B x := by
    have he:=coeffPermQ _ _ hp x
    simp only [List.map_cons,h0] at he
    change (if (0:S)=x then 1 else 0)+coeff (E.map π) x=(if (0:S)=x then 1 else 0)+((if (0:S)=x then 1 else 0)+coeff B x) at he
    unfold delta
    by_cases hz:x=0 <;> simp [hz,eq_comm] at he ⊢ <;> omega
  rw [projCoeff ks _ hk ck]
  have hn : (E.map (fun a:R=>-a)).map π=(E.map π).map (fun a:S=>-a) := by
    simp only [List.map_map]; congr 1; funext a; exact hneg a
  change coeff ((0::(E++E.map (fun a:R=>-a))).map π) t=_
  rw [List.map_cons,h0,List.map_append,hn]
  have happ (L M:List S) : coeff (L++M) t=coeff L t+coeff M t := by
    induction L with
    | nil => simp [coeff,total]
    | cons a L ih => change (if a=t then 1 else 0)+coeff (L++M) t=(if a=t then 1 else 0)+coeff L t+coeff M t; rw [ih]; omega
  change (if (0:S)=t then 1 else 0)+coeff (E.map π++(E.map π).map (fun a:S=>-a)) t=_
  rw [happ,FourfoldSums.coeffNeg,hc,hc]
  unfold delta
  by_cases hz:t=0
  · subst t
    have hneg0 : -(0:S)=0 := by grind only []
    simp [hneg0]
    omega
  · have hnz : -t≠0 := by intro he; apply hz; grind only []
    simp [hz,hnz,Ne.symm hz,Ne.symm hnz] <;> omega
theorem projectExact (ks:List R)(ls:List S)(hk:ks.Nodup)(ck:∀ a:R,a∈ks)(hl:ls.Nodup)(cl:∀a:S,a∈ls) (π:R→S)(hadd:∀a b,π (a+b)=π a+π b)(h0:π 0=0)(hFib:∀t:S,total ks (fun a=>if π a=t then 1 else 0)=3) (f inv:R→R)(g j:S→S)(hfi:∀a,f (inv a)=a)(hif:∀a,inv (f a)=a)(hgj:∀b,g (j b)=b)(hjg:∀b,j (g b)=b)(hComm:∀a,π (f a)=g (π a)) (X:R→Nat)(k:Nat)(hI:∀t,conv ks X X t+push inv X t=(2*k-2)*delta t+4)(t:S) : conv ls (proj ks π X) (proj ks π X) t+push j (proj ks π X) t=(2*k-2)*delta t+12 := by
  have H : (fun a=>conv ks X X a+push inv X a)=(fun a=>(2*k-2)*delta a+4*ones a) := by funext a; simpa [ones] using hI a
  have e:=congrArg (fun u=>proj ks π u t) H
  rw [projAdd,projConv ks ls hk ck hl cl π hadd,projPush ks hk ck π f inv g j hfi hif hgj hjg hComm,projAdd,projScale,projDelta ks hk ck π h0,projScale,projOnes ks π hFib] at e
  simpa using e
#print axioms coeffPermQ
#print axioms projSupportQ
#print axioms projectExact
end HallFrob

namespace HallIncidence
open FourfoldStructural
open Quotient3 (bitNat)
theorem rowAdd3Mem (P Q R S:α→Bool) (L:List α)
 (h:∀ a∈L,bitNat (P a)=bitNat (Q a)+bitNat (R a)+bitNat (S a)) :
 tally P L=tally Q L+tally R L+tally S L := by
  induction L with
  | nil => simp [tally]
  | cons a L ih =>
    have he:=h a (by simp)
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    unfold bitNat at he
    simp only [tally]
    omega
theorem pairAdd3Mem (P Q R S:α→α→Bool) (L M:List α)
 (h:∀ a∈L,∀ b∈M,bitNat (P a b)=bitNat (Q a b)+bitNat (R a b)+bitNat (S a b)) :
 FourfoldSums.pairTally P L M=FourfoldSums.pairTally Q L M+FourfoldSums.pairTally R L M+FourfoldSums.pairTally S L M := by
  induction L with
  | nil => simp [FourfoldSums.pairTally]
  | cons a L ih =>
    have he:=rowAdd3Mem (P a) (Q a) (R a) (S a) M (h a (by simp))
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [FourfoldSums.pairTally]
    omega
variable {R :Type} [Lean.Grind.CommRing R] [DecidableEq R]
def liftP (r:R→Fin 3) (g a b:R) : Bool := decide (a+b=g ∧ r a+r b+r (-g)=0)
def majP (r:R→Fin 3) (g a b:R) : Bool := decide (a+b=g ∧ r a≠r b)
def minP (r:R→Fin 3) (g a b:R) : Bool := decide (a+b=g ∧ r a=r b ∧ r a≠r (-g))
theorem fixedEdgePartition (U:List R) (r:R→Fin 3) (g:R)
 (h : ∀ a b, a∈U→b∈U→a+b=g→r a+r b+r (-g)=0→r a=r b ∧ r a=r (-g))
 (hAll : ∀ i:Fin 3, i+i+i=0) :
 FourfoldSums.pairTally (fun a b=>decide (a+b=g)) U U = FourfoldSums.pairTally (liftP r g) U U + FourfoldSums.pairTally (majP r g) U U + FourfoldSums.pairTally (minP r g) U U := by
  apply pairAdd3Mem
  intro a ha b hb
  by_cases hs:a+b=g
  · by_cases he:r a=r b
    · by_cases hf:r a=r (-g)
      · have hz:r a+r b+r (-g)=0 := by rw [←he,←hf]; exact hAll _
        simp [bitNat,liftP,majP,minP,hs,←he,hf,hz] <;> exact hAll _
      · have hz : r a+r b+r (-g)≠0 := fun hh=>hf (h a b ha hb hs hh).2
        simp [bitNat,liftP,majP,minP,hs,←he,hf,hz] <;> simpa [←he] using hz
    · have hz:r a+r b+r (-g)≠0 := fun hh=>he (h a b ha hb hs hh).1
      simp [bitNat,liftP,majP,minP,hs,he,hz]
  · simp [bitNat,liftP,majP,minP,hs]
#print axioms rowAdd3Mem
#print axioms pairAdd3Mem
#print axioms fixedEdgePartition
end HallIncidence

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
def scaleN (z:Int) (a:Normal q) : Normal q := ⟨fun t=>z*a.val t,by simp [a.property]⟩
def scalarN (z:Int) : Normal q := scaleN q z (oneN q)
def powN (a:Normal q) : Nat→Normal q
  | 0 => oneN q
  | n+1 => mulN q (powN a n) a
theorem scalarN_zero : scalarN q 0=zeroN q := by
  apply Subtype.ext; funext t; simp [scalarN,scaleN,zeroN]
theorem scalarN_one : scalarN q 1=oneN q := by
  apply Subtype.ext; funext t; simp [scalarN,scaleN]
theorem scalarN_succ (n:Nat) : scalarN q (Int.ofNat (n+1))=addN q (scalarN q (Int.ofNat n)) (scalarN q 1) := by
  apply Subtype.ext; funext t
  change Int.ofNat (n+1)*(oneN q).val t=Int.ofNat n*(oneN q).val t+1*(oneN q).val t
  have h : Int.ofNat (n+1)=Int.ofNat n+1 := by rfl
  rw [h]; grind only []
theorem convIScale (z:Int) (f g:Fin q→Int) :
    convI q (fun t=>z*f t) g=fun t=>z*convI q f g t := by
  funext t
  unfold convI
  rw [←totalIMulLeft]
  apply totalICongr; intro a; grind only []
theorem normIScale (z:Int) (f:Fin q→Int) :
    normI q (fun t=>z*f t)=fun t=>z*normI q f t := by
  funext t
  simp only [normI]
  grind only []
theorem scalarN_mul (z:Int) (a:Normal q) : mulN q (scalarN q z) a=scaleN q z a := by
  apply Subtype.ext
  change normI q (convI q (fun t=>z*normI q (deltaI q) t) a.val)=(fun t=>z*a.val t)
  rw [convIScale,normIScale,normConvLeft,convIDelta]
  funext t
  simp [normI,a.property]
theorem zeroN_mul (a:Normal q) : mulN q (zeroN q) a=zeroN q := by
  rw [←scalarN_zero q,scalarN_mul]
  apply Subtype.ext; funext t; simp [scaleN,scalarN,zeroN]
instance normalCommRing : Lean.Grind.CommRing (Normal q) where
  add := addN q
  mul := mulN q
  neg := negN q
  sub := fun a b=>addN q a (negN q b)
  natCast := ⟨fun n=>scalarN q (Int.ofNat n)⟩
  ofNat := fun n=>⟨scalarN q (Int.ofNat n)⟩
  nsmul := ⟨fun n a=>scaleN q (Int.ofNat n) a⟩
  npow := ⟨powN q⟩
  intCast := ⟨scalarN q⟩
  zsmul := ⟨scaleN q⟩
  add_zero := by
    intro a
    change addN q a (scalarN q 0)=a
    rw [scalarN_zero]
    apply Subtype.ext; funext t; simp [addN,zeroN]
  add_comm := by
    intro a b
    apply Subtype.ext; funext t
    change a.val t+b.val t=b.val t+a.val t
    omega
  add_assoc := by
    intro a b c
    apply Subtype.ext; funext t
    change a.val t+b.val t+c.val t=a.val t+(b.val t+c.val t)
    omega
  mul_assoc := mulN_assoc q
  mul_comm := mulN_comm q
  mul_one := by
    intro a
    change mulN q a (scalarN q 1)=a
    rw [scalarN_one,mulN_comm,oneN_mul]
  one_mul := by
    intro a
    change mulN q (scalarN q 1) a=a
    rw [scalarN_one,oneN_mul]
  left_distrib := by
    intro a b c
    change mulN q a (addN q b c)=addN q (mulN q a b) (mulN q a c)
    rw [mulN_comm q a (addN q b c),addN_mul,mulN_comm q b a,mulN_comm q c a]
  right_distrib := addN_mul q
  zero_mul := by
    intro a
    change mulN q (scalarN q 0) a=scalarN q 0
    rw [scalarN_zero,zeroN_mul]
  mul_zero := by
    intro a
    change mulN q a (scalarN q 0)=scalarN q 0
    rw [scalarN_zero,mulN_comm,zeroN_mul]
  pow_zero := by
    intro a
    change oneN q=scalarN q 1
    exact (scalarN_one q).symm
  pow_succ := by intros; rfl
  ofNat_succ := scalarN_succ q
  ofNat_eq_natCast := by intros; rfl
  nsmul_eq_natCast_mul := by
    intro n a
    exact (scalarN_mul q (Int.ofNat n) a).symm
  neg_add_cancel := by
    intro a
    change addN q (negN q a) a=scalarN q 0
    rw [scalarN_zero]
    apply Subtype.ext; funext t
    change -a.val t+a.val t=0
    omega
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := by
    intro i a
    apply Subtype.ext; funext t
    change (-i)*a.val t= -(i*a.val t)
    grind only []
  zsmul_natCast_eq_nsmul := by intros; rfl
  intCast_ofNat := by intros; rfl
  intCast_neg := by
    intro i
    apply Subtype.ext; funext t
    change (-i)*(oneN q).val t= -(i*(oneN q).val t)
    grind only []
#print axioms scalarN_mul
#print axioms normalCommRing
end HallNormalizedConv

namespace HallFrob
variable {R : Type} [Lean.Grind.CommRing R] [DecidableEq R]
def copies (f:R→Nat) : List R→List R
  | [] => []
  | a::xs => List.replicate (f a) a ++ copies f xs
theorem coeffAppendCopies (xs ys:List R) (t:R) : coeff (xs++ys) t=coeff xs t+coeff ys t := by
  induction xs with
  | nil => simp [coeff,total]
  | cons x xs ih =>
    change (if x=t then 1 else 0)+coeff (xs++ys) t=(if x=t then 1 else 0)+coeff xs t+coeff ys t
    rw [ih]
    omega
theorem coeffReplicateCopies (n:Nat) (a t:R) : coeff (List.replicate n a) t=if a=t then n else 0 := by
  induction n with
  | zero => simp [coeff,total]
  | succ n ih =>
    change (if a=t then 1 else 0)+coeff (List.replicate n a) t=_
    rw [ih]
    by_cases h:a=t <;> simp [h] <;> omega
theorem coeffCopiesTotal (f:R→Nat) (ks:List R) (t:R) :
    coeff (copies f ks) t=total ks (fun a=>if a=t then f a else 0) := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    simp only [copies,coeffAppendCopies,coeffReplicateCopies,ih,total]
theorem coeffCopies (f:R→Nat) (ks:List R) (hn:ks.Nodup) (hc:∀ a:R,a∈ks) (t:R) :
    coeff (copies f ks) t=f t := by
  rw [coeffCopiesTotal]
  have e : total ks (fun a=>if a=t then f a else 0)=total ks (fun a=>if t=a then f a else 0) := by
    apply totalCongr; intro a
    have h : a=t ↔ t=a := eq_comm
    simp only [h]
  rw [e,keyOne _ _ _ hn (hc t)]
#print axioms coeffAppendCopies
#print axioms coeffReplicateCopies
#print axioms coeffCopiesTotal
#print axioms coeffCopies
end HallFrob

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem intCubePush (f:Fin q→Int) (inv:Fin q→Fin q)
    (hfi:∀ x,HallFrob.tripleIdx (inv x)=x) (hif:∀ x,inv (HallFrob.tripleIdx x)=x)
    (t:Fin q) : convI q (convI q f f) f t%3=f (inv t)%3 := by
  let ks:=List.finRange q
  let n : Fin q→Nat := fun a=>(f a%3).toNat
  have hn : ∀ a, f a%3=Int.ofNat (n a)%3 := by
    intro a
    have h : 0≤f a%3 := Int.emod_nonneg _ (by decide)
    have e : Int.ofNat (n a)=f a%3 := Int.toNat_of_nonneg h
    rw [e,Int.emod_emod]
  let ys:=HallFrob.copies n ks
  have hC : ∀ a,HallFrob.coeff ys a=n a := HallFrob.coeffCopies n ks (List.nodup_finRange _) (fun _=>by simp [ks])
  have hNat := HallFrob.cubePush3 ks ys (List.nodup_finRange _) (fun _=>by simp [ks]) inv hfi hif t
  have hNfun : HallFrob.coeff ys=n := funext hC
  rw [hNfun] at hNat
  have hInt := congrArg Int.ofNat hNat
  change (Int.ofNat (HallFrob.conv ks (HallFrob.conv ks n n) n t))%3=(Int.ofNat (n (inv t)))%3 at hInt
  have h2 : ∀ a,convI q f f a%3=Int.ofNat (HallFrob.conv ks n n a)%3 := by
    intro a
    rw [convIModCongr q f (fun x=>Int.ofNat (n x)) f (fun x=>Int.ofNat (n x)) a hn hn,convICastNat]
  rw [convIModCongr q (convI q f f) (fun a=>Int.ofNat (HallFrob.conv ks n n a)) f (fun a=>Int.ofNat (n a)) t h2 hn,convICastNat]
  exact hInt.trans (hn (inv t)).symm
theorem normalizedCubePush (f:Fin q→Int) (inv:Fin q→Fin q)
    (hfi:∀ x,HallFrob.tripleIdx (inv x)=x) (hif:∀ x,inv (HallFrob.tripleIdx x)=x)
    (h0:inv 0=0) (t:Fin q) :
    normI q (convI q (normI q (convI q f f)) f) t%3=(normI q f (inv t))%3 := by
  rw [normConvLeft]
  unfold normI
  have ht:=intCubePush q f inv hfi hif t
  have hz:=intCubePush q f inv hfi hif 0
  rw [h0] at hz
  omega
#print axioms intCubePush
#print axioms normalizedCubePush
end HallNormalizedConv

namespace HallFrob
theorem inverseThreeFinTwo (v : Nat) [NeZero v] (hv : v%3=2) : ∃ c : Fin v,c+c+c=1 := by
  let m:=v/3
  have he : v=3*m+2 := by have h:=Nat.mod_add_div v 3; dsimp [m]; omega
  let a:=m+1
  refine ⟨Fin.ofNat v a,?_⟩
  apply Fin.ext
  change (((a%v+a%v)%v+a%v)%v)=1%v
  rw [←Nat.add_mod a a v, ←Nat.add_mod (a+a) a v]
  have ha : a+a+a=v+1 := by dsimp [a]; omega
  rw [ha,Nat.add_mod v 1 v]
  simp
theorem inverseThreeFinNonzero (v:Nat) [NeZero v] (hv:v%3≠0) : ∃ c:Fin v,c+c+c=1 := by
  by_cases h:v%3=1
  · exact inverseThreeFin v h
  · exact inverseThreeFinTwo v (by omega)
#print axioms inverseThreeFinTwo
#print axioms inverseThreeFinNonzero
end HallFrob

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem normalRadNonzero (hq:q%3≠0) (a:Normal q)
    (h:∃ b:Normal q,a*a=(3:Normal q)*b) : ∃ b:Normal q,a=(3:Normal q)*b := by
  obtain ⟨b,hb⟩:=h
  have hx : a*a*a=(3:Normal q)*(b*a) := by
    rw [hb]
    exact mulN_assoc q (scalarN q 3) b a
  obtain ⟨c,hc⟩:=HallFrob.inverseThreeFinNonzero q hq
  have hci:=HallFrob.tripleMulInverse c hc
  have hzero : c*(0:Fin q)=0 := by grind only []
  have hdiv : ∀ i:Fin q,a.val i%3=0 := by
    intro i
    let t:=HallFrob.tripleIdx i
    have he : (a*a*a).val t%3=0 := by
      rw [hx]
      change (mulN q (scalarN q 3) (b*a)).val t%3=0
      rw [scalarN_mul]
      change (3*(b*a).val t)%3=0
      omega
    change normI q (convI q (normI q (convI q a.val a.val)) a.val) t%3=0 at he
    have hy:=normalizedCubePush q a.val (fun t=>c*t) hci.1 hci.2 hzero t
    change _ = normI q a.val (c*HallFrob.tripleIdx i)%3 at hy
    rw [hci.2] at hy
    unfold normI at hy
    rw [a.property,Int.sub_zero] at hy
    exact hy.symm.trans he
  let z : Normal q := ⟨fun t=>a.val t/3,by simp [a.property]⟩
  refine ⟨z,?_⟩
  change a=mulN q (scalarN q 3) z
  rw [scalarN_mul]
  apply Subtype.ext; funext t
  change a.val t=3*(a.val t/3)
  have ht:=hdiv t
  omega
theorem normalRad (hq:q%3=1) (a:Normal q)
    (h:∃ b:Normal q,a*a=(3:Normal q)*b) : ∃ b:Normal q,a=(3:Normal q)*b :=
  normalRadNonzero q (by omega) a h
theorem threeScalar : (HallThreeDescent.three (R:=Normal q))=scalarN q 3 := by
  apply Subtype.ext; funext t
  change 1*(oneN q).val t+1*(oneN q).val t+1*(oneN q).val t=3*(oneN q).val t
  omega
theorem normalCancelThree (a b:Normal q)
    (h:HallThreeDescent.three*a=HallThreeDescent.three*b) : a=b := by
  rw [threeScalar q] at h
  change mulN q (scalarN q 3) a=mulN q (scalarN q 3) b at h
  rw [scalarN_mul,scalarN_mul] at h
  apply Subtype.ext
  apply coefficientCancelThree q
  intro i
  have hi:=congrArg (fun a:Normal q=>a.val i) h
  exact hi
theorem pow3Scalar (n:Nat) : (HallThreeDescent.pow3 (R:=Normal q) n)=scalarN q (Int.ofNat (3^n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [HallThreeDescent.pow3,ih,threeScalar q]
    change mulN q (scalarN q 3) (scalarN q (Int.ofNat (3^n)))=_
    rw [scalarN_mul]
    apply Subtype.ext; funext t
    change 3*(Int.ofNat (3^n)*(oneN q).val t)=Int.ofNat (3^(n+1))*(oneN q).val t
    rw [Nat.pow_succ]
    have he : Int.ofNat (3^n*3)=Int.ofNat (3^n)*3 := by rfl
    rw [he]
    grind only []
theorem normalSeparated (a:Normal q) (h:∀ n:Nat,∃ b:Normal q,a=HallThreeDescent.pow3 n*b) : a=0 := by
  apply Subtype.ext
  have hh : ∀ n:Nat, ∃ g:Fin q→Int,∀ i,a.val i=Int.ofNat (3^n)*g i := by
    intro n
    obtain ⟨b,hb⟩:=h n
    rw [pow3Scalar q] at hb
    change a=mulN q (scalarN q (Int.ofNat (3^n))) b at hb
    rw [scalarN_mul] at hb
    exact ⟨b.val,fun i=>congrArg (fun a:Normal q=>a.val i) hb⟩
  have he:=coefficientsSeparated q a.val hh
  change a.val=(scalarN q 0).val
  rw [scalarN_zero]
  exact he
#print axioms normalRadNonzero
#print axioms normalRad
#print axioms threeScalar
#print axioms normalCancelThree
#print axioms pow3Scalar
#print axioms normalSeparated
end HallNormalizedConv

namespace HallQuadraticPair
variable {R:Type} [Lean.Grind.CommRing R]
def piAct (p:R×R) : R×R := (-p.1-p.2,p.1-p.2-p.2)
theorem piMul (a b:R) : mulPair (-1:R) 1 a b=piAct (a,b) := by
  unfold mulPair piAct; apply Prod.ext <;> grind only []
theorem piSquare (a b:R) : piAct (piAct (a,b))=(HallThreeDescent.three*b,HallThreeDescent.three*(b-a)) := by
  unfold piAct HallThreeDescent.three; apply Prod.ext <;> grind only []
theorem piRegular
    (cancel : ∀ x y:R,HallThreeDescent.three*x=HallThreeDescent.three*y→x=y)
    (a b c d:R) (h:piAct (a,b)=piAct (c,d)) : (a,b)=(c,d) := by
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  change -a-b= -c-d at h1
  change a-b-b=c-d-d at h2
  have e:HallThreeDescent.three*b=HallThreeDescent.three*d := by unfold HallThreeDescent.three; grind only []
  have hb:=cancel _ _ e
  have ha:a=c := by grind only []
  rw [ha,hb]
theorem piImage (u v:R) : (∃ p:R×R,piAct p=(u,v)) ↔ ∃ w:R,u+v=HallThreeDescent.three*w := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    have h1:=congrArg Prod.fst h
    have h2:=congrArg Prod.snd h
    change -a-b=u at h1
    change a-b-b=v at h2
    refine ⟨-b,?_⟩
    unfold HallThreeDescent.three; grind only []
  · rintro ⟨w,h⟩
    refine ⟨(v-w-w,-w),?_⟩
    unfold piAct HallThreeDescent.three at *
    apply Prod.ext <;> grind only []
#print axioms piMul
#print axioms piSquare
#print axioms piRegular
#print axioms piImage
end HallQuadraticPair

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
def autoN (inv:Fin q→Fin q) (h0:inv 0=0) (a:Normal q) : Normal q := ⟨fun t=>a.val (inv t),by change a.val (inv 0)=0; rw [h0]; exact a.property⟩
theorem convIAuto (f inv:Fin q→Fin q) (hfi:∀a,f (inv a)=a) (hif:∀a,inv (f a)=a) (hs:∀a b,inv (a-b)=inv a-inv b) (u v:Fin q→Int) (t:Fin q) : convI q (fun a=>u (inv a)) (fun a=>v (inv a)) t=convI q u v (inv t) := by
  unfold convI
  calc
    _ = totalI (List.finRange q) (fun a=>u (inv a)*v (inv t-inv a)) := by
      apply totalICongr; intro a; change u (inv a)*v (inv (t-a))=u (inv a)*v (inv t-inv a); rw [hs]
    _ = _ := totalIReindex (List.finRange q) (List.nodup_finRange _) (fun _=>by simp) inv f hfi hif (fun a=>u a*v (inv t-a))
theorem autoN_mul (f inv:Fin q→Fin q) (hfi:∀a,f (inv a)=a) (hif:∀a,inv (f a)=a) (hs:∀a b,inv (a-b)=inv a-inv b) (h0:inv 0=0) (a b:Normal q) : autoN q inv h0 (a*b)=autoN q inv h0 a * autoN q inv h0 b := by
  apply Subtype.ext; funext t
  change convI q a.val b.val (inv t)-convI q a.val b.val 0=convI q (fun x=>a.val (inv x)) (fun x=>b.val (inv x)) t-convI q (fun x=>a.val (inv x)) (fun x=>b.val (inv x)) 0
  rw [convIAuto q f inv hfi hif hs,convIAuto q f inv hfi hif hs,h0]
theorem autoN_add (inv:Fin q→Fin q) (h0:inv 0=0) (a b:Normal q) : autoN q inv h0 (a+b)=autoN q inv h0 a+autoN q inv h0 b := by rfl
theorem autoN_int (f inv:Fin q→Fin q) (hfi:∀a,f (inv a)=a) (h0:inv 0=0) (hf0:f 0=0) (z:Int) : autoN q inv h0 (scalarN q z)=scalarN q z := by
  apply Subtype.ext; funext t
  change z*(deltaI q (inv t)-deltaI q 0)=z*(deltaI q t-deltaI q 0)
  have he : inv t=0 ↔ t=0 := by
    constructor
    · intro h; rw [←hfi t,h,hf0]
    · intro h; rw [h,h0]
  simp only [deltaI,he]
#print axioms convIAuto
#print axioms autoN_mul
#print axioms autoN_add
#print axioms autoN_int
end HallNormalizedConv

namespace FourfoldKOneCases
open FourfoldStructural FourfoldSums FourfoldCentering HallFrob
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem translateProjectPerm (A C:List (Fin (3*w))) (q:Fin (3*w)) (hq:Quotient3.proj w q=0) (hp:A.Perm (Quotient3.p w:: -(Quotient3.p w)::C)) : ((translateList A q).map (Quotient3.proj w)).Perm (0::0::C.map (Quotient3.proj w)) := by
  have he : (translateList A q).map (Quotient3.proj w)=A.map (Quotient3.proj w) := by
    change (A.map (fun x=>x-q)).map (Quotient3.proj w)=_
    rw [List.map_map]
    congr 1
    funext x
    change Quotient3.proj w (x-q)=Quotient3.proj w x
    rw [Quotient3.proj_sub,hq]
    grind only []
  rw [he]
  have hh:=hp.map (Quotient3.proj w)
  have hn : Quotient3.proj w (-(Quotient3.p w))=0 := by rw [Quotient3.proj_neg,Quotient3.proj_p]; grind only []
  simpa only [List.map_cons,Quotient3.proj_p,hn] using hh
theorem eraseZeroPerm (F:List (Fin (3*w))) (hn:F.Nodup) (h0:(0:Fin (3*w))∈F) : (0::eraseZero F).Perm F := by
  apply HallCount.permFromNodupMem
  · exact List.nodup_cons.mpr ⟨fun h=>((eraseZeroMem F 0).mp h).2 rfl,eraseZeroNodup F hn⟩
  · exact hn
  · intro x; constructor
    · intro hx; rcases List.mem_cons.mp hx with h|h
      · rw [h]; exact h0
      · exact ((eraseZeroMem F x).mp h).1
    · intro hx; by_cases h:x=0
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr ((eraseZeroMem F x).mpr ⟨hx,h⟩))
#print axioms translateProjectPerm
#print axioms eraseZeroPerm
end FourfoldKOneCases

namespace HallIncidence
open HallFrob
def tripleN (U:List α) (f:α→α→α→Nat) : Nat :=
 total U (fun a=>total U (fun b=>total U (f a b)))
theorem tripleCycle (U:List α) (f:α→α→α→Nat) :
 tripleN U (fun a b c=>f b c a)=tripleN U f := by
  unfold tripleN
  rw [totalSwap]
  apply totalCongr
  intro b
  exact totalSwap U U (fun a c=>f b c a)
theorem tripleAdd (U:List α) (f g:α→α→α→Nat) :
 tripleN U (fun a b c=>f a b c+g a b c)=tripleN U f+tripleN U g := by
  unfold tripleN
  have h : ∀ a, total U (fun b=>total U (fun c=>f a b c+g a b c))=total U (fun b=>total U (f a b))+total U (fun b=>total U (g a b)) := by
    intro a
    rw [←totalAdd]
    apply totalCongr; intro b
    exact totalAdd U (f a b) (g a b)
  rw [←totalAdd]
  exact totalCongr U _ _ h
theorem totalCongrMemN (U:List α) (f g:α→Nat) (h:∀ a∈U,f a=g a) : total U f=total U g := by
  induction U with
  | nil => rfl
  | cons a U ih => simp only [total,h a (by simp),ih (fun x hx=>h x (by simp [hx]))]
theorem globalCycleBalance (U:List α) (M m:α→α→α→Nat)
 (h:∀ a∈U,∀ b∈U,∀ c∈U,M a b c=m b c a+m c a b) : tripleN U M=2*tripleN U m := by
  have e : tripleN U M=tripleN U (fun a b c=>m b c a+m c a b) := by
    unfold tripleN
    apply totalCongrMemN; intro a ha
    apply totalCongrMemN; intro b hb
    apply totalCongrMemN; intro c hc
    exact h a ha b hb c hc
  rw [e,tripleAdd,tripleCycle]
  have hh:=tripleCycle U (fun a b c=>m b c a)
  have hh' : tripleN U (fun a b c=>m c a b)=tripleN U m := hh.trans (tripleCycle U m)
  rw [hh']
  omega
#print axioms tripleCycle
#print axioms tripleAdd
#print axioms totalCongrMemN
#print axioms globalCycleBalance
end HallIncidence

namespace HallQuadraticPair
variable {R:Type} [Lean.Grind.CommRing R]
def piEven : Nat → R×R → R×R
 | 0,p => p
 | n+1,p => piAct (piAct (piEven n p))
theorem piEvenScale (n:Nat) (p:R×R) : ∃ r:R×R, piEven n p=(HallThreeDescent.pow3 n*r.1,HallThreeDescent.pow3 n*r.2) := by
  induction n with
  | zero => exact ⟨p,by cases p; unfold piEven HallThreeDescent.pow3; apply Prod.ext <;> grind only []⟩
  | succ n ih =>
    obtain ⟨⟨a,b⟩,h⟩:=ih
    refine ⟨(b,b-a),?_⟩
    rw [piEven,h,piSquare,HallThreeDescent.pow3]
    apply Prod.ext <;> grind only []
theorem piSeparated
 (sep:∀ x:R,(∀ n,∃ y,x=HallThreeDescent.pow3 n*y)→x=0)
 (z:R×R) (h:∀ n,∃ p:R×R,piEven n p=z) : z=(0,0) := by
  have h1 : z.1=0 := by
    apply sep
    intro n
    obtain ⟨p,hp⟩:=h n
    obtain ⟨r,hr⟩:=piEvenScale n p
    exact ⟨r.1,congrArg Prod.fst (hp.symm.trans hr)⟩
  have h2 : z.2=0 := by
    apply sep
    intro n
    obtain ⟨p,hp⟩:=h n
    obtain ⟨r,hr⟩:=piEvenScale n p
    exact ⟨r.2,congrArg Prod.snd (hp.symm.trans hr)⟩
  exact Prod.ext h1 h2
theorem piCancelUnit (a b c d:R)
    (unit : ∃ r s:R,(a+b)*r=1+HallThreeDescent.three*s)
    (h : ∃ p:R×R, piAct p=mulPair a b c d) :
    ∃ p:R×R,piAct p=(c,d) := by
  obtain ⟨r,s,hrs⟩:=unit
  obtain ⟨w,hw⟩:=(piImage (mulPair a b c d).1 (mulPair a b c d).2).mp h
  change a*c-b*d+(a*d+b*c-b*d)=HallThreeDescent.three*w at hw
  have hp:(a+b)*(c+d)=HallThreeDescent.three*(w+b*d) := by
    unfold HallThreeDescent.three at hw ⊢
    grind only []
  apply (piImage c d).mpr
  refine ⟨r*(w+b*d)-s*(c+d),?_⟩
  have hpr := congrArg (fun z:R=>r*z) hp
  have hsr := congrArg (fun z:R=>z*(c+d)) hrs
  grind only []
#print axioms piEvenScale
#print axioms piSeparated
#print axioms piCancelUnit
end HallQuadraticPair

namespace HallNormalizedConv
open HallThreeDescent
variable (q:Nat) [NeZero q]
theorem normalThreeTF (z:Normal q) (h:three*z=0) : z=0 := by
  apply normalCancelThree q z 0
  grind only []
theorem normalRegularPell (hq:q%3≠0) (beta betabar K Z T:Normal q)
    (hprod:beta*betabar=K) (hK:2*K=9*(Z*Z)+3*Z+2) (hT:T*T=3*(Z*Z)+1) :
    ∀ s:Normal q,(beta+betabar-1-3*Z)*s=0→s=0 := by
  apply HallRegular.regularFromDiscriminant (beta+betabar-1-3*Z) (beta-betabar) T
    (normalThreeTF q) (normalSeparated q)
  · intro a h
    change (∃ b:Normal q,a*a=three*b) at h
    rw [threeScalar q] at h ⊢
    exact normalRadNonzero q hq a h
  · refine ⟨1,Z*Z,?_⟩
    unfold three
    grind only []
  · intro s hs
    have he : (beta+betabar)*s=(3*Z+1)*s := by grind only []
    have hsq : (beta+betabar)*(beta+betabar)*s=(3*Z+1)*(3*Z+1)*s := by
      calc
        _ = (beta+betabar)*((beta+betabar)*s) := by grind only []
        _ = (beta+betabar)*((3*Z+1)*s) := by rw [he]
        _ = (3*Z+1)*((beta+betabar)*s) := by grind only []
        _ = _ := by rw [he]; grind only []
    have hd : (beta-betabar)*(beta-betabar)*s = (beta+betabar)*(beta+betabar)*s-4*K*s := by grind only []
    rw [hsq] at hd
    have hk4 : 4*K=18*(Z*Z)+6*Z+4 := by
      calc
        _ = 2*(2*K) := by grind only []
        _ = _ := by rw [hK]; grind only []
    rw [hk4] at hd
    unfold HallThreeDescent.three
    rw [hT]
    calc
      _ = (3*Z+1)*(3*Z+1)*s-(18*(Z*Z)+6*Z+4)*s := hd
      _ = _ := by grind only []
theorem scalarN_addI (u v:Int) : scalarN q (u+v)=scalarN q u+scalarN q v := by
  apply Subtype.ext; funext t
  change (u+v)*(oneN q).val t=u*(oneN q).val t+v*(oneN q).val t
  grind only []
theorem scalarN_mulI (u v:Int) : scalarN q (u*v)=scalarN q u*scalarN q v := by
  change scalarN q (u*v)=mulN q (scalarN q u) (scalarN q v)
  rw [scalarN_mul]
  apply Subtype.ext; funext t
  change (u*v)*(oneN q).val t=u*(v*(oneN q).val t)
  grind only []
theorem normalRegularPellInt (hq:q%3≠0) (beta betabar:Normal q) (k z T:Int)
    (hprod:beta*betabar=scalarN q k) (hK:2*k=9*(z*z)+3*z+2) (hT:T*T=3*(z*z)+1) :
    ∀ s:Normal q,(beta+betabar-1-3*scalarN q z)*s=0→s=0 := by
  apply normalRegularPell q hq beta betabar (scalarN q k) (scalarN q z) (scalarN q T) hprod
  · have h:=congrArg (scalarN q) hK
    simp only [scalarN_addI,scalarN_mulI] at h
    exact h
  · have h:=congrArg (scalarN q) hT
    simp only [scalarN_addI,scalarN_mulI] at h
    exact h
#print axioms normalThreeTF
#print axioms normalRegularPell
#print axioms scalarN_addI
#print axioms scalarN_mulI
#print axioms normalRegularPellInt
end HallNormalizedConv

namespace HallIncidence
open HallFrob FourfoldStructural
theorem tallyAsTotal (P:α→Bool) (U:List α) : tally P U=total U (fun a=>if P a then 1 else 0) := by
  induction U with
  | nil=>rfl
  | cons a U ih=> simp only [tally,total,ih]
theorem pairAsTotal (P:α→α→Bool) (U V:List α) : FourfoldSums.pairTally P U V=total U (fun a=>total V (fun b=>if P a b then 1 else 0)) := by
  induction U with
  | nil=>rfl
  | cons a U ih=>simp only [FourfoldSums.pairTally,total,tallyAsTotal,ih]
theorem tripleRows (U:List α) (P:α→α→α→Bool) :
 tripleN U (fun a b c=>if P a b c then 1 else 0)=total U (fun c=>FourfoldSums.pairTally (fun a b=>P a b c) U U) := by
  rw [←tripleCycle U (fun a b c=>if P a b c then 1 else 0)]
  unfold tripleN
  apply totalCongr; intro c
  exact (pairAsTotal (fun a b=>P a b c) U U).symm
#print axioms tallyAsTotal
#print axioms pairAsTotal
#print axioms tripleRows
end HallIncidence

namespace FourfoldKOneCases
open FourfoldStructural FourfoldSums FourfoldCentering HallFrob
variable {v w:Nat} [NeZero v] [NeZero w] [NeZero (3*w)]
theorem castThirdInKernel (hv:v=3*w) (q:Fin v) (hq0:q≠0) (hq3:q+q+q=0) : Quotient3.proj w (Fin.cast hv q)=0 := by
  subst v
  change Quotient3.proj w q=0
  have hval:=FourfoldConcrete.fixedValAlternatives (3*w) q hq3
  have hn:q.val≠0:=by intro e; exact hq0 (Fin.ext e)
  have hw:q.val=w∨q.val=2*w:=by omega
  apply (Quotient3.proj_eq_zero_iff w q).mpr
  right
  rcases hw with h|h
  · exact Or.inl (Fin.ext h)
  · right; rw [Quotient3.neg_p]; exact Fin.ext h

theorem projectActualCast (hv:v=3*w) (k:Nat) (A:List (Fin v)) (q d:Fin v) (C:List (Fin (3*w))) (hk:7≤k) (hwodd:w%2=1)
 (hq:Quotient3.proj w (Fin.cast hv q)=0)
 (hp:(A.map (Fin.cast hv)).Perm (Quotient3.p w:: -(Quotient3.p w)::C))
 (hn:(translateList A q).Nodup) (hzero:(0:Fin v)∈translateList A q)
 (hdi:∀x:Fin v,doubleIdx (d*x)=x) (hid:∀x:Fin v,d*doubleIdx x=x)
 (hI:∀t:Fin v, conv (List.finRange v) (coeff (symmetricX (eraseZero (translateList A q)))) (coeff (symmetricX (eraseZero (translateList A q)))) t+push (fun x=>d*x) (coeff (symmetricX (eraseZero (translateList A q)))) t=(2*k-2)*delta t+4) :
 let B:=C.map (Quotient3.proj w)
 let U:=fun t=>coeff B t+coeff B (-t)
 ∃ j:Fin w, (∀x:Fin w,doubleIdx (j*x)=x) ∧ (∀x:Fin w,j*doubleIdx x=x) ∧ ∀ t:Fin w,conv (List.finRange w) U U t+6*U t+push (fun x=>j*x) U t=(2*k-14)*delta t+12 := by
  subst v
  change Quotient3.proj w q=0 at hq
  have hmap : A.map (Fin.cast (rfl:3*w=3*w))=A := by
    have e:Fin.cast (rfl:3*w=3*w)=(id : Fin (3*w)→Fin (3*w)) := by funext x; exact Fin.ext rfl
    rw [e,List.map_id]
  rw [hmap] at hp
  let F:=translateList A q
  let E:=eraseZero F
  let X:=symmetricX E
  let B:=C.map (Quotient3.proj w)
  let U:=fun t=>coeff B t+coeff B (-t)
  let ks:=List.finRange (3*w)
  let ls:=List.finRange w
  have hkn:ks.Nodup:=List.nodup_finRange _
  have hka:∀a:Fin (3*w),a∈ks:=by intro a; simp [ks]
  have hln:ls.Nodup:=List.nodup_finRange _
  have hla:∀a:Fin w,a∈ls:=by intro a; simp [ls]
  have hf:=translateProjectPerm w A C q hq hp
  have he:=eraseZeroPerm w F hn hzero
  obtain ⟨j,hj⟩:=inverseTwoFin w hwodd
  have hji:=doubleMulInverse j hj
  have hδ:∀t:Fin w,push (fun x=>j*x) delta t=delta t := by
    intro t
    unfold push delta
    have iff0:j*t=0 ↔ t=0 := by
      constructor
      · intro h; have h' := hji.1 t; rw [h] at h'; unfold doubleIdx at h'; grind only []
      · intro h; rw [h]; grind only []
    simp only [iff0]
  have hSup : ∀t:Fin w,proj ks (Quotient3.proj w) (coeff X) t=3*delta t+U t := by
    intro t
    have h:=projSupportQ ks F E B hkn hka (Quotient3.proj w) (Quotient3.proj_zero w) (Quotient3.proj_neg w) hf he t
    dsimp [X,U] at h ⊢
    omega
  refine ⟨j,hji.1,hji.2,?_⟩
  intro t
  apply projectedK1 ls hln hla (fun x=>j*x) (hδ) (proj ks (Quotient3.proj w) (coeff X)) U k hk hSup
  intro s
  exact projectExact ks ls hkn hka hln hla (Quotient3.proj w) (Quotient3.proj_add w) (Quotient3.proj_zero w) (Quotient3.totalFiberThree w) doubleIdx (fun x=>d*x) doubleIdx (fun x=>j*x) hdi hid hji.1 hji.2 (by intro x; unfold doubleIdx; exact Quotient3.proj_add w x x) (coeff X) k hI s
#print axioms castThirdInKernel
#print axioms projectActualCast
end FourfoldKOneCases

namespace HallNormalizedConv
variable (w q:Nat) [NeZero w] [NeZero q]
def projI (π:Fin w→Fin q) (u:Fin w→Int) (t:Fin q) : Int := totalI (List.finRange w) (fun a=>if π a=t then u a else 0)
theorem projIWeighted (π:Fin w→Fin q) (u:Fin w→Int) (v:Fin q→Int) : totalI (List.finRange q) (fun t=>projI w q π u t*v t)=totalI (List.finRange w) (fun a=>u a*v (π a)) := by
  calc
    _ = totalI (List.finRange q) (fun t=>totalI (List.finRange w) (fun a=>if π a=t then u a*v t else 0)) := by
      apply totalICongr; intro t; unfold projI; rw [←totalIMulRight]
      apply totalICongr; intro a; by_cases h:π a=t <;> simp [h]
    _ = totalI (List.finRange w) (fun a=>totalI (List.finRange q) (fun t=>if π a=t then u a*v t else 0)) := totalISwap _ _ _
    _ = _ := by
      apply totalICongr; intro a
      have e : totalI (List.finRange q) (fun t=>if π a=t then u a*v t else 0)=totalI (List.finRange q) (fun t=>if t=π a then u a*v t else 0) := by
        apply totalICongr; intro t
        have h : π a=t ↔ t=π a := eq_comm
        simp only [h]
      rw [e,totalIOne (List.finRange q) (π a) (fun t=>u a*v t) (List.nodup_finRange _) (by simp)]
theorem convIDouble (u v:Fin w→Int) (t:Fin w) : convI w u v t=totalI (List.finRange w) (fun a=>totalI (List.finRange w) (fun b=>if a+b=t then u a*v b else 0)) := by
  unfold convI; apply totalICongr; intro a
  have he : ∀ b:Fin w,a+b=t ↔ b=t-a := by intro b; grind only []
  simp only [he]
  exact (totalIOne (List.finRange w) (t-a) (fun b=>u a*v b) (List.nodup_finRange _) (by simp)).symm
theorem projIConv (π:Fin w→Fin q) (hadd:∀a b,π (a+b)=π a+π b) (u v:Fin w→Int) (t:Fin q) : projI w q π (convI w u v) t=convI q (projI w q π u) (projI w q π v) t := by
  calc
    _ = totalI (List.finRange w) (fun s=>totalI (List.finRange w) (fun a=>totalI (List.finRange w) (fun b=>if a+b=s then (if π s=t then u a*v b else 0) else 0))) := by
      unfold projI; apply totalICongr; intro s; rw [convIDouble]
      by_cases h:π s=t
      · simp only [h,if_true]
      · simp only [h,if_false,ite_self,totalIZero]
    _ = totalI (List.finRange w) (fun a=>totalI (List.finRange w) (fun b=>totalI (List.finRange w) (fun s=>if a+b=s then (if π s=t then u a*v b else 0) else 0))) := by
      rw [totalISwap]; apply totalICongr; intro a; rw [totalISwap]
    _ = totalI (List.finRange w) (fun a=>totalI (List.finRange w) (fun b=>if π a+π b=t then u a*v b else 0)) := by
      apply totalICongr; intro a; apply totalICongr; intro b
      have e : (fun s:Fin w=>if a+b=s then (if π s=t then u a*v b else 0) else 0)=(fun s=>if s=a+b then (if π s=t then u a*v b else 0) else 0) := by
        funext s
        have h : a+b=s ↔ s=a+b := eq_comm
        simp only [h]
      rw [e,totalIOne (List.finRange w) (a+b) (fun s=>if π s=t then u a*v b else 0) (List.nodup_finRange _) (by simp),hadd]
    _ = _ := by
      unfold convI; rw [projIWeighted w q π u (fun t'=>projI w q π v (t-t'))]
      apply totalICongr; intro a; unfold projI; rw [←totalIMulLeft]
      apply totalICongr; intro b
      have he : π a+π b=t ↔ π b=t-π a := by grind only []
      by_cases h:π b=t-π a
      · have hp:=he.mpr h; rw [if_pos hp,if_pos h] <;> simp
      · have hp:¬π a+π b=t := fun hh=>h (he.mp hh); rw [if_neg hp,if_neg h] <;> simp
def projectN (π:Fin w→Fin q) (a:Normal w) : Normal q := mkN q (projI w q π a.val)
theorem projINorm (π:Fin w→Fin q) (c:Int) (hFib:∀t,totalI (List.finRange w) (fun a=>if π a=t then (1:Int) else 0)=c) (f:Fin w→Int) : normI q (projI w q π (normI w f))=normI q (projI w q π f) := by
  have h (t:Fin q) : projI w q π (normI w f) t=projI w q π f t-f 0*c := by
    unfold projI normI
    calc
      _=totalI (List.finRange w) (fun a=>(if π a=t then f a else 0)-f 0*(if π a=t then (1:Int) else 0)) := by
        apply totalICongr; intro a; by_cases h:π a=t <;> simp [h]
      _=_ := by rw [totalISub,totalIMulLeft,hFib]
  funext t
  change projI w q π (normI w f) t-projI w q π (normI w f) 0=projI w q π f t-projI w q π f 0
  rw [h,h]
  omega
theorem projectN_mul (π:Fin w→Fin q) (c:Int) (hFib:∀t,totalI (List.finRange w) (fun a=>if π a=t then (1:Int) else 0)=c) (hadd:∀a b,π (a+b)=π a+π b) (a b:Normal w) : projectN w q π (a*b)=projectN w q π a*projectN w q π b := by
  apply Subtype.ext
  change normI q (projI w q π (normI w (convI w a.val b.val)))=normI q (convI q (normI q (projI w q π a.val)) (normI q (projI w q π b.val)))
  rw [projINorm w q π c hFib,normConv]
  apply congrArg (normI q)
  funext t; exact projIConv w q π hadd _ _ t
#print axioms projIWeighted
#print axioms convIDouble
#print axioms projIConv
#print axioms projINorm
#print axioms projectN_mul
end HallNormalizedConv

namespace FourfoldKOneCases
open FourfoldStructural FourfoldBridge FourfoldConcrete FourfoldSums FourfoldCentering HallFrob FourfoldKOne
def QuotientGeometry (w k : Nat) [NeZero w] : Prop :=
  ∃ B : List (Fin w),B.Nodup ∧ (0:Fin w)∉B ∧ B.length=k-1 ∧
    (∀ z:Fin w,z∈B→-z∉B) ∧
    (∀ z:Fin w, diffCoeff B z=if z=0 then k-1 else if z∈B∨-z∈B then 1 else 3) ∧
    let U:=fun t=>coeff B t+coeff B (-t)
    ∃ j:Fin w, (∀x:Fin w,doubleIdx (j*x)=x) ∧ (∀x:Fin w,j*doubleIdx x=x) ∧
      ∀ t:Fin w,conv (List.finRange w) U U t+6*U t+push (fun x=>j*x) U t=(2*k-14)*delta t+12

local instance nzV (k:Nat) : NeZero (V k) := ⟨by unfold V; omega⟩
theorem quotientGeometryFromHole (k:Nat) (D:List (Fin (V k))) (p t:Fin (V k))
    (hk:6≤k) (hkmod:k%3=1) (hp:p∈D) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (V k),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hh:¬FourSum (Deleted (fun x=>x∈D) p) t) :
    ∃ w:Nat, V k=3*w ∧ w%3=1 ∧ ∃ hw:0<w,@QuotientGeometry w k ⟨by omega⟩ := by
  classical
  let c:=canonicalCenter k D
  let C:=translateList D c
  let q:=p-c
  let F:=translateList C q
  let E:=eraseZero F
  obtain ⟨w,hv,hwmod,halign,hq0,hq3,hqC,hfixed,hfN,hfS,hf0,hfU,hfCover,hhF,hclosed,hfClosed,hcN,hcS,hcU,hcCover,hqnegC⟩ := setupFromHole k D p t hk hkmod hp dn ds hu cover hh
  have hw:0<w := by unfold V at hv; omega
  letI : NeZero w := ⟨by omega⟩
  letI : NeZero (3*w) := ⟨by omega⟩
  obtain ⟨hAN,hAS,hAU,hACover,hAp,hAm⟩:=castPerfectToThree (V k) w k hv C q hcN hcS hcU hcCover hq0 hq3 hqC hqnegC
  obtain ⟨A,hPerm,hMem,hBN,hB0,hBL,hBDis,hBcoeff⟩ := quotientFromList w k (C.map (Fin.cast hv)) hAN hAS hAp hAm hAU hACover
  have hqker:=castThirdInKernel hv q hq0 hq3
  have hhole : ¬FourSum (Deleted (fun x=>x∈F) 0) 0 := by
    intro h
    apply hhF
    obtain ⟨a,b,d,e,ha,hb,hd,he,hs⟩:=h
    exact ⟨a,b,d,e,(eraseZeroMem F a).mpr ha,(eraseZeroMem F b).mpr hb,(eraseZeroMem F d).mpr hd,(eraseZeroMem F e).mpr he,hs⟩
  obtain ⟨d,hdi,hid,hI⟩:=FourfoldKOneExact.puncturedIdentityFin k F hk hfN hfS hf0 hfU hfCover hhole
  have hk7 : 7≤k := by omega
  have hwodd : w%2=1 := by have h:=hallOdd k; unfold V at hv; omega
  have hproject := projectActualCast hv k C q d A hk7 hwodd hqker hPerm hfN hf0 hdi hid hI
  exact ⟨w,hv,hwmod,hw,A.map (Quotient3.proj w),hBN,hB0,hBL,hBDis,hBcoeff,hproject⟩
#print axioms quotientGeometryFromHole
end FourfoldKOneCases

namespace HallQuadraticPair
variable {R:Type} [Lean.Grind.CommRing R]
def pairProduct (x y:R×R) : R×R := mulPair x.1 x.2 y.1 y.2
theorem piProductCommute (x y:R×R) :
    piAct (pairProduct x y)=pairProduct x (piAct y) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  unfold piAct pairProduct mulPair
  apply Prod.ext <;> grind only []
theorem piAtZero : piAct ((0:R),0)=(0,0) := by
  unfold piAct
  apply Prod.ext <;> grind only []
theorem piEvenCommute (n:Nat) (p:R×R) :
    piEven n (piAct p)=piAct (piEven n p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [piEven,ih]
theorem piRegularUnit
    (cancel : ∀ x y:R,HallThreeDescent.three*x=HallThreeDescent.three*y→x=y)
    (sep:∀ x:R,(∀ n,∃ y,x=HallThreeDescent.pow3 n*y)→x=0)
    (a:R×R)
    (unit : ∃ r s:R,(a.1+a.2)*r=1+HallThreeDescent.three*s)
    (z:R×R) (hz:pairProduct a z=(0,0)) : z=(0,0) := by
  have step : ∀ z:R×R,pairProduct a z=(0,0)→∃ p:R×R,piAct p=z ∧ pairProduct a p=(0,0) := by
    intro z hz
    have h : ∃ p:R×R,piAct p=mulPair a.1 a.2 z.1 z.2 := by
      refine ⟨(0,0),?_⟩
      change piAct ((0:R),0)=pairProduct a z
      rw [hz,piAtZero]
    obtain ⟨p,hp⟩:=piCancelUnit a.1 a.2 z.1 z.2 unit h
    have hpe : piAct p=z := by exact hp
    refine ⟨p,hpe,?_⟩
    have hh : piAct (pairProduct a p)=piAct ((0:R),0) := by rw [piProductCommute,hpe,hz,piAtZero]
    exact piRegular cancel (pairProduct a p).1 (pairProduct a p).2 0 0 hh
  apply piSeparated sep z
  have hl : ∀ n:Nat,∃ p:R×R,piEven n p=z ∧ pairProduct a p=(0,0) := by
    intro n
    induction n with
    | zero => exact ⟨z,rfl,hz⟩
    | succ n ih =>
      obtain ⟨p,hp,hp0⟩:=ih
      obtain ⟨u,hu,hu0⟩:=step p hp0
      obtain ⟨v,hv,hv0⟩:=step u hu0
      refine ⟨v,?_,hv0⟩
      rw [piEven,←piEvenCommute,←piEvenCommute,hv,hu,hp]
  intro n
  obtain ⟨p,hp,_⟩:=hl n
  exact ⟨p,hp⟩
#print axioms piProductCommute
#print axioms piEvenCommute
#print axioms piRegularUnit
end HallQuadraticPair

namespace HallFrob
open FourfoldSums
variable {R:Type} [Lean.Grind.CommRing R] [DecidableEq R]
theorem diffAsConv (ks D:List R) (hn:ks.Nodup) (hc:∀ a:R,a∈ks) (g:R) :
    conv ks (coeff D) (coeff (D.map (fun a=>-a))) g=diffCoeff D g := by
  rw [convPair ks D _ hn hc g, pairMapRight]
  unfold diffCoeff
  have e : (fun a b:R=>decide (a+(-b)=g))=(fun a b:R=>decide (a-b=g)) := by
    funext a b
    have h:a+(-b)=a-b:=by grind only []
    rw [h]
  rw [e]
theorem quotientDDbar (ks B:List R) (hn:ks.Nodup) (hc:∀ a:R,a∈ks)
    (hBN:B.Nodup) (h0:(0:R)∉B) (k:Nat) (hk:1≤k)
    (hD:∀ z:R,z∈B→-z∉B)
    (hC:∀ z:R,diffCoeff B z=if z=0 then k-1 else if z∈B∨-z∈B then 1 else 3) (t:R) :
    conv ks (fun z=>2*delta z+coeff B z) (fun z=>2*delta z+coeff B (-z)) t=k*delta t+3 := by
  have hNeg : (fun z:R=>coeff B (-z)) = coeff (B.map (fun a=>-a)) := by
    funext z; exact (coeffNeg B z).symm
  have hDiff : conv ks (coeff B) (fun z=>coeff B (-z)) t=diffCoeff B t := by rw [hNeg,diffAsConv ks B hn hc]
  rw [convAddLeft,convAddRight,convAddRight,convScaleLeft,convScaleRight,deltaLeft ks hn hc,convScaleLeft,deltaLeft ks hn hc,convScaleRight]
  have hr : conv ks (coeff B) delta t=coeff B t := by rw [convComm ks hn hc,deltaLeft ks hn hc]
  rw [hr,hDiff,hC,coeffIndicator B hBN t,coeffIndicator B hBN (-t)]
  unfold delta
  by_cases hz:t=0
  · subst t
    have hneg : -(0:R)=0:=by grind only []
    simp [hneg,h0]
    omega
  · by_cases hp:t∈B
    · have hm:=hD t hp
      simp [hz,hp,hm]
    · by_cases hm:-t∈B
      · simp [hz,hp,hm]
      · simp [hz,hp,hm]
#print axioms diffAsConv
#print axioms quotientDDbar
end HallFrob

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem mkN_mul (f g:Fin q→Int) : mkN q (convI q f g)=mkN q f*mkN q g := by
  apply Subtype.ext
  change normI q (convI q f g)=normI q (convI q (normI q f) (normI q g))
  exact (normConv q f g).symm
theorem mkN_add (f g:Fin q→Int) : mkN q (fun t=>f t+g t)=mkN q f+mkN q g := by
  apply Subtype.ext
  exact normAdd q f g
theorem mkN_const (c:Int) : mkN q (fun _=>c)=0 := by
  apply Subtype.ext
  funext t
  change c-c=(scalarN q 0).val t
  rw [scalarN_zero]
  change c-c=0
  omega
theorem mkN_scalar (z c:Int) : mkN q (fun t=>z*deltaI q t+c)=scalarN q z := by
  apply Subtype.ext
  funext t
  change z*deltaI q t+c-(z*deltaI q 0+c)=z*(deltaI q t-deltaI q 0)
  grind only []
theorem mkN_auto (inv:Fin q→Fin q) (h0:inv 0=0) (f:Fin q→Int) :
    autoN q inv h0 (mkN q f)=mkN q (fun t=>f (inv t)) := by
  apply Subtype.ext; funext t
  change f (inv t)-f 0=f (inv t)-f (inv 0)
  rw [h0]
theorem normalBetaProduct (B:List (Fin q)) (hBN:B.Nodup) (h0:(0:Fin q)∉B)
    (k:Nat) (hk:1≤k) (hD:∀ z:Fin q,z∈B→-z∉B)
    (hC:∀ z:Fin q,FourfoldSums.diffCoeff B z=if z=0 then k-1 else if z∈B∨-z∈B then 1 else 3) :
    let D := fun t:Fin q=>2*HallFrob.delta t+HallFrob.coeff B t
    let beta := mkN q (fun t=>Int.ofNat (D t))
    let betabar := mkN q (fun t=>Int.ofNat (2*HallFrob.delta t+HallFrob.coeff B (-t)))
    beta*betabar=scalarN q (Int.ofNat k) := by
  dsimp only
  rw [←mkN_mul]
  have h : convI q (fun t=>Int.ofNat (2*HallFrob.delta t+HallFrob.coeff B t)) (fun t=>Int.ofNat (2*HallFrob.delta t+HallFrob.coeff B (-t)))=(fun t=>Int.ofNat k*deltaI q t+3) := by
    funext t
    rw [convICastNat]
    have he:=HallFrob.quotientDDbar (List.finRange q) B (List.nodup_finRange _) (fun _=>by simp) hBN h0 k hk hD hC t
    rw [he]
    by_cases hz:t=0 <;> simp [HallFrob.delta,deltaI,hz] <;> rfl
  rw [h,mkN_scalar]
#print axioms mkN_mul
#print axioms mkN_add
#print axioms mkN_const
#print axioms mkN_scalar
#print axioms mkN_auto
#print axioms normalBetaProduct
end HallNormalizedConv

namespace HallSecant
variable {R S : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S]
def step (c x : R) : R := c-x*x
def iter (c x : R) : Nat → R
| 0 => x
| n+1 => step c (iter c x n)
def secant (c a b : R) : Nat → R
| 0 => 1
| n+1 => -(iter c a n+iter c b n)*secant c a b n
theorem secantIdentity (c a b : R) (n : Nat) : iter c a n-iter c b n=(a-b)*secant c a b n := by
  induction n with
  | zero => simp [iter,secant]; grind only []
  | succ n ih =>
    simp only [iter,secant,step]
    calc
      c-iter c a n*iter c a n-(c-iter c b n*iter c b n) = (iter c a n-iter c b n)*(-(iter c a n+iter c b n)) := by grind only []
      _ = (a-b)* (-(iter c a n+iter c b n)*secant c a b n) := by rw [ih]; grind only []
theorem iterFixed (c b : R) (hb : step c b=b) (n : Nat) : iter c b n=b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter]; rw [ih,hb]

theorem secantFirstFactor (c a b:R) (n:Nat) :
    ∃ u:R,secant c a b (n+1)=(a+b)*u := by
  induction n with
  | zero =>
    refine ⟨-1,?_⟩
    simp only [secant,iter]
    grind only []
  | succ n ih =>
    obtain ⟨u,hu⟩:=ih
    refine ⟨-(iter c a (n+1)+iter c b (n+1))*u,?_⟩
    rw [secant,hu]
    grind only []
theorem periodicRegularUnit (c a b z:R) (n:Nat)
    (hreg:∀ x:R,(a-b)*x=0→x=0)
    (ha:iter c a (n+1)=a) (hb:step c b=b)
    (hB:b=HallThreeDescent.three*z) :
    ∃ u v:R,a*u=1+HallThreeDescent.three*v := by
  have h:=secantIdentity c a b (n+1)
  rw [ha,iterFixed c b hb] at h
  have hx:(a-b)*(secant c a b (n+1)-1)=0 := by grind only []
  have hs:=hreg _ hx
  obtain ⟨u,hu⟩:=secantFirstFactor c a b n
  refine ⟨u,-(z*u),?_⟩
  grind only []
#print axioms secantIdentity
#print axioms iterFixed
#print axioms secantFirstFactor
#print axioms periodicRegularUnit
end HallSecant

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem normalPeriodicUnitPell (hq:q%3≠0) (beta betabar K Z T:Normal q)
    (hprod:beta*betabar=K) (hK:2*K=9*(Z*Z)+3*Z+2) (hT:T*T=3*(Z*Z)+1)
    (n:Nat) (hper:HallSecant.iter (2*K-2) (beta+betabar-1) (n+1)=beta+betabar-1) :
    ∃ u v:Normal q,(beta+betabar-1)*u=1+HallThreeDescent.three*v := by
  apply HallSecant.periodicRegularUnit (2*K-2) (beta+betabar-1) (3*Z) Z n
  · exact normalRegularPell q hq beta betabar K Z T hprod hK hT
  · exact hper
  · unfold HallSecant.step
    grind only []
  · unfold HallThreeDescent.three
    grind only []
#print axioms normalPeriodicUnitPell
end HallNormalizedConv

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem iterInj {α:Type} (f:α→α) (hf:Function.Injective f) (n:Nat) : Function.Injective (HallPeriod.iter f n) := by
  induction n with
  | zero => intro a b h; exact h
  | succ n ih => intro a b h; exact ih (hf h)
theorem finiteOrbitPeriod (f:Fin q→Fin q) (hf:Function.Injective f) (a:Fin q) :
    ∃ n:Nat,0<n ∧ HallPeriod.iter f n a=a := by
  classical
  by_cases hp : ∃ n:Nat,0<n ∧ HallPeriod.iter f n a=a
  · exact hp
  · let L:List (Fin q) := (List.range (q+1)).map (fun n=>HallPeriod.iter f n a)
    have noLt : ∀ i j:Nat,i<j→HallPeriod.iter f i a=HallPeriod.iter f j a→False := by
      intro i j hij he
      have hsplit : j=(j-i)+i := by omega
      have h : HallPeriod.iter f i a=HallPeriod.iter f i (HallPeriod.iter f (j-i) a) := by rw [←HallPeriod.iterAdd,←hsplit]; exact he
      exact hp ⟨j-i,by omega,(iterInj f hf i h).symm⟩
    have hN:L.Nodup := by
      apply HallCount.nodupMapOfInjOn _ _ List.nodup_range
      intro i hi j hj he
      by_cases h:i=j
      · exact h
      · by_cases hlt:i<j
        · exact (noLt i j hlt he).elim
        · exact (noLt j i (by omega) he.symm).elim
    have hle:=HallFull.subsetLength L (List.finRange q) hN (List.nodup_finRange _) (by intro x hx; simp)
    have hlen:L.length=q+1:=by simp [L]
    rw [hlen,List.length_finRange] at hle
    omega
theorem iterMulFin (j t:Fin q) (n:Nat) : HallPeriod.iter (fun x=>j*x) n t=HallPeriod.iter (fun x=>j*x) n 1*t := by
  induction n with
  | zero => simp [HallPeriod.iter]; grind only []
  | succ n ih => simp only [HallPeriod.iter]; rw [ih]; grind only []
theorem finiteMulPeriod (j:Fin q) (hj:Function.Injective (fun x:Fin q=>j*x)) :
    ∃ n:Nat,0<n ∧ ∀ x:Fin q,HallPeriod.iter (fun t=>j*t) n x=x := by
  obtain ⟨n,hn,h1⟩:=finiteOrbitPeriod q (fun t=>j*t) hj 1
  refine ⟨n,hn,?_⟩
  intro x; rw [iterMulFin,h1]; grind only []
#print axioms finiteOrbitPeriod
#print axioms iterMulFin
#print axioms finiteMulPeriod
end HallNormalizedConv

namespace HallNormalizedConv
variable (w q:Nat) [NeZero w] [NeZero q]
def modProj (x:Fin w):Fin q := ⟨x.val%q,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))⟩
theorem modProj_add (hd:q∣w) (a b:Fin w) : modProj w q (a+b)=modProj w q a+modProj w q b := by
  apply Fin.ext
  change ((a.val+b.val)%w)%q=(a.val%q+b.val%q)%q
  rw [Nat.mod_mod_of_dvd _ hd]
  exact Nat.add_mod _ _ _
theorem modProj_zero : modProj w q (0:Fin w)=0 := by apply Fin.ext; simp [modProj]
theorem modProj_onto (hq:q≤w) (t:Fin q) : ∃ x:Fin w,modProj w q x=t := by
  refine ⟨⟨t.val,by have ht:=t.isLt; omega⟩,?_⟩
  apply Fin.ext
  change t.val%q=t.val
  exact Nat.mod_eq_of_lt t.isLt
theorem fiberConst (π:Fin w→Fin q) (hadd:∀a b,π (a+b)=π a+π b) (honto:∀t,∃ a,π a=t) : ∃ c:Int,∀t,totalI (List.finRange w) (fun a=>if π a=t then (1:Int) else 0)=c := by
  refine ⟨totalI (List.finRange w) (fun a=>if π a=0 then 1 else 0),?_⟩
  intro t
  obtain ⟨b,hb⟩:=honto t
  have e:=totalIReindex (List.finRange w) (List.nodup_finRange _) (fun _=>by simp) (fun a:Fin w=>a+b) (fun a:Fin w=>a-b) (by intro a; grind only []) (by intro a; grind only []) (fun a=>if π a=t then (1:Int) else 0)
  rw [←e]
  apply totalICongr
  intro a
  change (if π (a+b)=t then (1:Int) else 0)=(if π a=0 then 1 else 0)
  rw [hadd,hb]
  have hh:π a+t=t ↔ π a=0:=by constructor <;> intro h <;> grind only []
  by_cases h:π a=0
  · rw [if_pos h,if_pos (hh.mpr h)]
  · rw [if_neg h,if_neg (fun e=>h (hh.mp e))]
#print axioms modProj_add
#print axioms modProj_zero
#print axioms modProj_onto
#print axioms fiberConst
end HallNormalizedConv

namespace HallQuadraticPair
variable {R:Type} [Lean.Grind.CommRing R]
theorem pairSumMulMod (x y:R×R) :
 (pairProduct x y).1+(pairProduct x y).2=(x.1+x.2)*(y.1+y.2)-HallThreeDescent.three*(x.2*y.2) := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  unfold pairProduct mulPair HallThreeDescent.three
  grind only []
theorem secantMinusRegular
 (cancel:∀ x y:R,HallThreeDescent.three*x=HallThreeDescent.three*y→x=y)
 (sep:∀ x:R,(∀ n,∃ y,x=HallThreeDescent.pow3 n*y)→x=0)
 (s z:R×R) (r:R) (hs:s.1+s.2= -1+HallThreeDescent.three*r)
 (hz:pairProduct (s.1-1,s.2) z=(0,0)) : z=(0,0) := by
  apply piRegularUnit cancel sep (s.1-1,s.2) _ z hz
  refine ⟨1,r-1,?_⟩
  unfold HallThreeDescent.three at hs ⊢
  grind only []
theorem secantPlusRegular
 (cancel:∀ x y:R,HallThreeDescent.three*x=HallThreeDescent.three*y→x=y)
 (sep:∀ x:R,(∀ n,∃ y,x=HallThreeDescent.pow3 n*y)→x=0)
 (s z:R×R) (r:R) (hs:s.1+s.2=1+HallThreeDescent.three*r)
 (hz:pairProduct (s.1+1,s.2) z=(0,0)) : z=(0,0) := by
  apply piRegularUnit cancel sep (s.1+1,s.2) _ z hz
  refine ⟨-1,-1-r,?_⟩
  unfold HallThreeDescent.three at hs ⊢
  grind only []
theorem modThreeUnitCancel (x s t:R)
 (hu:∃ u v:R,x*u=1+HallThreeDescent.three*v)
 (h:∃ w:R,x*(s-t)=HallThreeDescent.three*w) :
 ∃ r:R,s-t=HallThreeDescent.three*r := by
  obtain ⟨u,v,hu⟩:=hu
  obtain ⟨w,hw⟩:=h
  refine ⟨u*w-v*(s-t),?_⟩
  have h1:=congrArg (fun a:R=>u*a) hw
  have h2:=congrArg (fun a:R=>a*(s-t)) hu
  grind only []
#print axioms pairSumMulMod
#print axioms secantMinusRegular
#print axioms secantPlusRegular
#print axioms modThreeUnitCancel
end HallQuadraticPair

namespace HallIncidence
open HallFrob
variable {R:Type} [Lean.Grind.CommRing R] [DecidableEq R]
theorem distinctColorZero (i j l:Fin 3) (hij:i≠j) (hjl:j≠l) (hli:l≠i) : i+j+l=0 := by
  rcases FourfoldColorCounts.fin3Cases i with rfl|rfl|rfl <;> rcases FourfoldColorCounts.fin3Cases j with rfl|rfl|rfl <;> rcases FourfoldColorCounts.fin3Cases l with rfl|rfl|rfl <;> first | contradiction | decide
theorem allColorZero (i:Fin 3) : i+i+i=0 := by
  apply Fin.ext
  change ((i.val+i.val)%3+i.val)%3=0
  omega
def majorTriple (r:R→Fin 3) (a b c:R) : Bool := decide (a+b+c=0 ∧ r a≠r b)
def minorTriple (r:R→Fin 3) (a b c:R) : Bool := decide (a+b+c=0 ∧ r a=r b ∧ r a≠r c)
theorem actualCyclicBalance (U:List R) (r:R→Fin 3)
 (hL:∀ a∈U,∀ b∈U,∀ c∈U,a+b+c=0→r a+r b+r c=0→r a=r b ∧ r a=r c) :
 total U (fun c=>FourfoldSums.pairTally (majP r (-c)) U U)=2*total U (fun c=>FourfoldSums.pairTally (minP r (-c)) U U) := by
  have hh:=globalCycleBalance U (fun a b c=>if majorTriple r a b c then 1 else 0) (fun a b c=>if minorTriple r a b c then 1 else 0) (by
    intro a ha b hb c hc
    by_cases hs:a+b+c=0
    · have hs1:b+c+a=0:=by grind only []
      have hs2:c+a+b=0:=by grind only []
      by_cases hab:r a=r b
      · by_cases hbc:r b=r c
        · have hca:r c=r a:=by grind only []
          simp [majorTriple,minorTriple,hs,hs1,hs2,hab,hbc]
        · have hca:r c≠r a:=by grind only []
          simp [majorTriple,minorTriple,hs,hs1,hs2,hab,hbc,hca]
      · by_cases hbc:r b=r c
        · have hca:r c≠r a:=by grind only []
          simp [majorTriple,minorTriple,hs,hs1,hs2,hab,hbc,hca,Ne.symm hab,Ne.symm hca]
        · have hca:r c=r a:=by
            by_cases hca:r c=r a
            · exact hca
            · exact False.elim (hab (hL a ha b hb c hc hs (distinctColorZero _ _ _ hab hbc hca)).1)
          simp [majorTriple,minorTriple,hs,hs1,hs2,hab,hbc,hca,Ne.symm hbc]
    · have hs1:b+c+a≠0:=by grind only []
      have hs2:c+a+b≠0:=by grind only []
      simp [majorTriple,minorTriple,hs,hs1,hs2])
  rw [tripleRows,tripleRows] at hh
  have eM : ∀ c:R, (fun a b=>majorTriple r a b c)=majP r (-c) := by
    intro c; funext a b
    have he:a+b+c=0↔a+b= -c:=by grind only []
    simp [majorTriple,majP,he]
  have em : ∀ c:R, (fun a b=>minorTriple r a b c)=minP r (-c) := by
    intro c; funext a b
    have he:a+b+c=0↔a+b= -c:=by grind only []
    have hn: -(-c)=c:=by grind only []
    simp [minorTriple,minP,he,hn]
  simpa only [eM,em] using hh
theorem totalSumOver (U:List α) (f:α→Nat) : total U f=FourfoldTriangleCount.sumOver U f := by
  induction U with
  | nil=>rfl
  | cons a U ih=>simp only [total,FourfoldTriangleCount.sumOver,ih]
theorem actualLambdaFive (U:List R) (r:R→Fin 3)
 (hneg:∀ g∈U,-g∈U)
 (hL:∀ a∈U,∀ b∈U,∀ c∈U,a+b+c=0→r a+r b+r c=0→r a=r b ∧ r a=r c)
 (hl:∀ g∈U,FourfoldSums.pairTally (liftP r g) U U=2)
 (hm:∀ g∈U,FourfoldSums.pairTally (majP r g) U U=2)
 (hge:∀ g∈U,5≤FourfoldSums.pairTally (fun a b=>decide (a+b=g)) U U) :
 ∀ g∈U, FourfoldSums.pairTally (fun a b=>decide (a+b=g)) U U=5 := by
  let m:R→Nat:=fun c=>FourfoldSums.pairTally (minP r (-c)) U U
  have hp : ∀ g∈U, FourfoldSums.pairTally (fun a b=>decide (a+b=g)) U U=4+FourfoldSums.pairTally (minP r g) U U := by
    intro g hg
    have e:=fixedEdgePartition U r g (by
      intro a b ha hb hs hcol
      exact hL a ha b hb (-g) (hneg g hg) (by grind only []) hcol) allColorZero
    rw [hl g hg,hm g hg] at e
    exact e
  have hmin:∀ c∈U,1≤m c:=by
    intro c hc
    have e:=hp (-c) (hneg c hc)
    have e':=hge (-c) (hneg c hc)
    change 1≤FourfoldSums.pairTally (minP r (-c)) U U
    omega
  have hbal:=actualCyclicBalance U r hL
  have hsum := totalCongrMemN U (fun c=>FourfoldSums.pairTally (majP r (-c)) U U) (fun _=>2) (fun c hc=>hm (-c) (hneg c hc))
  rw [hsum,totalSumOver,FourfoldTriangleCount.sumConst] at hbal
  have heq:total U m=U.length:=by
    change U.length*2=2*total U m at hbal
    omega
  rw [totalSumOver] at heq
  have hone:=FourfoldTriangleCount.eachOne U m hmin heq
  intro g hg
  have h1:=hone (-g) (hneg g hg)
  change FourfoldSums.pairTally (minP r (-(-g))) U U=1 at h1
  rw [show -(-g)=g from by grind only []] at h1
  rw [hp g hg,h1]
#print axioms distinctColorZero
#print axioms allColorZero
#print axioms actualCyclicBalance
#print axioms totalSumOver
#print axioms actualLambdaFive
end HallIncidence

namespace HallNormalizedConv
open HallFrob
variable (q:Nat) [NeZero q]
theorem mkN_scaleI (c:Int) (u:Fin q→Int) : mkN q (fun t=>c*u t)=scalarN q c*mkN q u := by
  change mkN q (fun t=>c*u t)=mulN q (scalarN q c) (mkN q u)
  rw [scalarN_mul]
  apply Subtype.ext
  exact normIScale q c u
theorem normalURecurrence (B:List (Fin q)) (k:Nat) (hk:7≤k) (j:Fin q)
    (hji:∀t:Fin q,doubleIdx (j*t)=t)
    (hI:∀t:Fin q,conv (List.finRange q) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t+6*(coeff B t+coeff B (-t))+push (fun t=>j*t) (fun t=>coeff B t+coeff B (-t)) t=(2*k-14)*delta t+12) :
  let U:= fun t:Fin q=>coeff B t+coeff B (-t)
  let y:=mkN q (fun t=>Int.ofNat (U t))
  let h0 : j*(0:Fin q)=0 := by grind only []
  let x:Normal q:=3+y
  autoN q (fun t=>j*t) h0 x=2*scalarN q (Int.ofNat k)-2-x*x := by
  dsimp only
  let U:=fun t:Fin q=>coeff B t+coeff B (-t)
  let u:=fun t:Fin q=>Int.ofNat (U t)
  let y:=mkN q u
  have h0 : j*(0:Fin q)=0 := by grind only []
  have hI' : (fun t=>convI q u u t+6*u t+u (j*t))=(fun t=>Int.ofNat (2*k-14)*deltaI q t+12) := by
    funext t
    change convI q (fun a=>Int.ofNat (U a)) (fun a=>Int.ofNat (U a)) t+6*Int.ofNat (U t)+Int.ofNat (U (j*t))=_
    rw [convICastNat]
    have h:=hI t
    change conv (List.finRange q) U U t+6*U t+U (j*t)=(2*k-14)*delta t+12 at h
    have hi:=congrArg Int.ofNat h
    by_cases hz:t=0 <;> simp [delta,deltaI,hz] at hi ⊢ <;> omega
  have h:=congrArg (mkN q) hI'
  rw [mkN_add,mkN_add,mkN_mul,mkN_scaleI,←mkN_auto q (fun t=>j*t) h0 u,mkN_scalar] at h
  change y*y+6*y+autoN q (fun t=>j*t) h0 y=scalarN q (Int.ofNat (2*k-14)) at h
  have hs:scalarN q (Int.ofNat (2*k-14))=2*scalarN q (Int.ofNat k)-14 := by
    have hN : 2*k-14+14=2*k := by omega
    have he:Int.ofNat (2*k-14)+14=2*Int.ofNat k:=by exact congrArg Int.ofNat hN
    have hse:=congrArg (scalarN q) he
    simp only [scalarN_addI,scalarN_mulI] at hse
    change scalarN q (Int.ofNat (2*k-14))+14=2*scalarN q (Int.ofNat k) at hse
    grind only []
  rw [hs] at h
  change autoN q (fun t=>j*t) h0 (3+y)=2*scalarN q (Int.ofNat k)-2-(3+y)*(3+y)
  rw [autoN_add]
  have ha:autoN q (fun t=>j*t) h0 (3:Normal q)=3:=autoN_int q doubleIdx (fun t=>j*t) hji h0 (by unfold doubleIdx; grind only []) 3
  rw [ha]
  grind only []
theorem normalBetaX (B:List (Fin q)) :
  mkN q (fun t=>Int.ofNat (2*HallFrob.delta t+HallFrob.coeff B t)) + mkN q (fun t=>Int.ofNat (2*HallFrob.delta t+HallFrob.coeff B (-t))) - 1 = 3+mkN q (fun t=>Int.ofNat (HallFrob.coeff B t+HallFrob.coeff B (-t))) := by
  have hB (f:Fin q→Nat) : mkN q (fun t=>Int.ofNat (2*HallFrob.delta t+f t))=2+mkN q (fun t=>Int.ofNat (f t)) := by
    have e:(fun t=>Int.ofNat (2*HallFrob.delta t+f t))=(fun t=>2*deltaI q t+0+Int.ofNat (f t)) := by
      funext t; by_cases hz:t=0 <;> simp [HallFrob.delta,deltaI,hz] <;> rfl
    rw [e,mkN_add,mkN_scalar]
    rfl
  rw [hB,hB]
  have hu:(fun t=>Int.ofNat (HallFrob.coeff B t+HallFrob.coeff B (-t)))=(fun t=>Int.ofNat (HallFrob.coeff B t)+Int.ofNat (HallFrob.coeff B (-t))) := by funext t; rfl
  rw [hu,mkN_add]
  grind only []
theorem autoIterVal (inv:Fin q→Fin q) (h0:inv 0=0) (x:Normal q) (n:Nat) (t:Fin q) :
    (HallPeriod.iter (autoN q inv h0) n x).val t=x.val (HallPeriod.iter inv n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change (HallPeriod.iter (autoN q inv h0) n x).val (inv t)=x.val (HallPeriod.iter inv (n+1) t)
    rw [ih]
    have e:HallPeriod.iter inv n (inv t)=HallPeriod.iter inv (1+n) t:=by rw [HallPeriod.iterAdd]; rfl
    rw [e,show 1+n=n+1 by omega]
theorem secantPeriodFromAuto (j:Fin q) (h0:j*0=0) (hfi:∀x:Fin q,HallFrob.doubleIdx (j*x)=x) (hif:∀x:Fin q,j*HallFrob.doubleIdx x=x)
    (x:Normal q) (c:Int) (hrec:autoN q (fun a=>j*a) h0 x=HallSecant.step (scalarN q c) x) :
    ∃ n:Nat,HallSecant.iter (scalarN q c) x (n+1)=x := by
  let f:=autoN q (fun a=>j*a) h0
  let C:=scalarN q c
  have hstep (y:Normal q) : f (HallSecant.step C y)=HallSecant.step C (f y) := by
    unfold HallSecant.step
    have hs : f (C-y*y)=f C-f (y*y) := rfl
    rw [hs]
    have hC:f C=C :=autoN_int q HallFrob.doubleIdx (fun a=>j*a) hfi h0 (by unfold HallFrob.doubleIdx; grind only []) c
    have hm:f (y*y)=f y*f y:=autoN_mul q HallFrob.doubleIdx (fun a=>j*a) hfi hif (by intro a b; grind only []) h0 y y
    rw [hC,hm]
  have hNext (n:Nat) : HallSecant.iter C x (n+1)=f (HallSecant.iter C x n) := by
    induction n with
    | zero => exact hrec.symm
    | succ n ih =>
      change HallSecant.step C (HallSecant.iter C x (n+1))=f (HallSecant.step C (HallSecant.iter C x n))
      rw [ih,hstep]
  have hEach (n:Nat) : HallSecant.iter C x n=HallPeriod.iter f n x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hNext,HallPeriod.iter,ih]
  have hj : Function.Injective (fun a:Fin q=>j*a) := by intro a b h; change j*a=j*b at h; rw [←hfi a,←hfi b,h]
  obtain ⟨m,hm,hall⟩:=finiteMulPeriod q j hj
  refine ⟨m-1,?_⟩
  rw [show m-1+1=m by omega,hEach]
  apply Subtype.ext; funext t
  change (HallPeriod.iter (autoN q (fun a=>j*a) h0) m x).val t=x.val t
  rw [autoIterVal,hall]
#print axioms mkN_scaleI
#print axioms normalURecurrence
#print axioms normalBetaX
#print axioms autoIterVal
#print axioms secantPeriodFromAuto
end HallNormalizedConv

namespace HallFrob
variable {R S:Type} [Lean.Grind.CommRing R] [DecidableEq R] [Lean.Grind.CommRing S] [DecidableEq S]
theorem projectExactW (ks:List R)(ls:List S)(hk:ks.Nodup)(ck:∀ a:R,a∈ks)(hl:ls.Nodup)(cl:∀a:S,a∈ls) (π:R→S)(hadd:∀a b,π (a+b)=π a+π b)(h0:π 0=0)(m:Nat)(hFib:∀t:S,total ks (fun a=>if π a=t then 1 else 0)=m) (f inv:R→R)(g j:S→S)(hfi:∀a,f (inv a)=a)(hif:∀a,inv (f a)=a)(hgj:∀b,g (j b)=b)(hjg:∀b,j (g b)=b)(hComm:∀a,π (f a)=g (π a)) (X:R→Nat)(k:Nat)(hI:∀t,conv ks X X t+push inv X t=(2*k-2)*delta t+4)(t:S) : conv ls (proj ks π X) (proj ks π X) t+push j (proj ks π X) t=(2*k-2)*delta t+4*m := by
  have H : (fun a=>conv ks X X a+push inv X a)=(fun a=>(2*k-2)*delta a+4*ones a) := by funext a; simpa [ones] using hI a
  have e:=congrArg (fun u=>proj ks π u t) H
  have hO : proj ks π ones t=m := by simpa [proj,ones] using hFib t
  rw [projAdd,projConv ks ls hk ck hl cl π hadd,projPush ks hk ck π f inv g j hfi hif hgj hjg hComm,projAdd,projScale,projDelta ks hk ck π h0,projScale,hO] at e
  simpa using e

theorem conv3zero (u v:Fin 3→Nat) : conv (List.finRange 3) u v 0=u 0*v 0+u 1*v 2+u 2*v 1 := by
  rw [show List.finRange 3=[(0:Fin 3),1,2] from by decide]
  simp only [conv,total,show (0:Fin 3)-0=0 from by decide,show (0:Fin 3)-1=2 from by decide,show (0:Fin 3)-2=1 from by decide,Nat.add_zero,Nat.add_assoc]
theorem conv3one (u v:Fin 3→Nat) : conv (List.finRange 3) u v 1=u 0*v 1+u 1*v 0+u 2*v 2 := by
  rw [show List.finRange 3=[(0:Fin 3),1,2] from by decide]
  simp only [conv,total,show (1:Fin 3)-0=1 from by decide,show (1:Fin 3)-1=0 from by decide,show (1:Fin 3)-2=2 from by decide,Nat.add_zero,Nat.add_assoc]
#print axioms projectExactW
#print axioms conv3zero
#print axioms conv3one
end HallFrob

namespace FourfoldColorCounts
open HallFrob FourfoldSums FourfoldStructural
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem projDActual (k:Nat) (F:List (Fin (3*w))) (hn:F.Nodup) (hs:F.length=k+1)
 (hu:DifferenceUnique (fun x=>x∈F)) (hc:∀g:Fin (3*w),g≠0→∃a b,a∈F∧b∈F∧g=a-b) (t:Fin 3) :
 let u:=fun s=>coeff (F.map (HallLiftCRT.rawColor w)) s
 conv (List.finRange 3) u (fun s=>u (-s)) t=k*delta t+w := by
  let ks:=List.finRange (3*w)
  let ls:=List.finRange 3
  let π:=HallLiftCRT.rawColor w
  have hkn:ks.Nodup:=List.nodup_finRange _
  have hka:∀a:Fin (3*w),a∈ks:=by intro a; simp [ks]
  have hln:ls.Nodup:=List.nodup_finRange _
  have hla:∀a:Fin 3,a∈ls:=by intro a; simp [ls]
  have hi : (fun g=>conv ks (coeff F) (coeff (F.map (fun a=>-a))) g)=(fun g=>k*delta g+ones g) := by
    funext g
    rw [diffAsConv ks F hkn hka]
    by_cases hz:g=0
    · subst g; rw [diffCoeffZero F hn,hs]; simp [delta,ones]
    · obtain ⟨a,b,ha,hb,he⟩:=hc g hz
      rw [diffCoeffOne (fun x=>x∈F) hu F hn (fun _ h=>h) g a b hz ha hb he.symm]
      simp [delta,ones,hz]
  have e:=congrArg (fun f=>proj ks π f t) hi
  have hfib:proj ks π ones t=w:=by
    change total ks (fun a=>if π a=t then 1 else 0)=w
    exact (colorTotal π ks t).symm.trans (actualColorFiber w t)
  rw [projConv ks ls hkn hka hln hla π (HallLiftCRT.colorAdd w),projAdd,projScale,projDelta ks hkn hka π (HallLiftCRT.colorZero w),hfib] at e
  have hp : (fun s=>proj ks π (coeff F) s)=coeff (F.map π) := by funext s; exact projCoeff ks F hkn hka π s
  have hq : (fun s=>proj ks π (coeff (F.map (fun a=>-a))) s)=(fun s=>coeff (F.map π) (-s)) := by
    funext s
    rw [projCoeff ks _ hkn hka π]
    have hm : (F.map (fun a=>-a)).map π=(F.map π).map (fun a=>-a) := by
      simp only [List.map_map]; congr 1; funext a; exact HallLiftCRT.colorNeg w a
    rw [hm,coeffNeg]
  rw [show proj ks π (coeff F)=_ from hp,show proj ks π (coeff (F.map (fun a=>-a)))=_ from hq] at e
  exact e

theorem projXActual (k:Nat) (F:List (Fin (3*w))) (d:Fin (3*w))
    (hdi:∀x:Fin (3*w),doubleIdx (d*x)=x) (hid:∀x:Fin (3*w),d*doubleIdx x=x)
    (hI:∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff (symmetricX (eraseZero F))) (coeff (symmetricX (eraseZero F))) t+push (fun x=>d*x) (coeff (symmetricX (eraseZero F))) t=(2*k-2)*delta t+4) (t:Fin 3) :
    let u:=coeff ((symmetricX (eraseZero F)).map (HallLiftCRT.rawColor w))
    conv (List.finRange 3) u u t+u (doubleIdx t)=(2*k-2)*delta t+4*w := by
  let ks:=List.finRange (3*w)
  let ls:=List.finRange 3
  let π:=HallLiftCRT.rawColor w
  let X:=symmetricX (eraseZero F)
  have hkn:ks.Nodup:=List.nodup_finRange _
  have hka:∀a:Fin (3*w),a∈ks:=by intro a; simp [ks]
  have hln:ls.Nodup:=List.nodup_finRange _
  have hla:∀a:Fin 3,a∈ls:=by intro a; simp [ls]
  have hfib : ∀s:Fin 3,total ks (fun a=>if π a=s then 1 else 0)=w := by
    intro s
    exact (colorTotal π ks s).symm.trans (actualColorFiber w s)
  have h3 : ∀ s:Fin 3,doubleIdx (doubleIdx s)=s := by
    intro s
    rcases fin3Cases s with h|h|h <;> subst s <;> decide
  have e:=projectExactW ks ls hkn hka hln hla π (HallLiftCRT.colorAdd w) (HallLiftCRT.colorZero w) w hfib doubleIdx (fun x=>d*x) doubleIdx doubleIdx hdi hid h3 h3 (by intro a; unfold doubleIdx; exact HallLiftCRT.colorAdd w a a) (coeff X) k hI t
  have hp : proj ks π (coeff X)=coeff (X.map π) := by funext s; exact projCoeff ks X hkn hka π s
  rw [hp] at e
  exact e

theorem colorXProfile (F:List (Fin (3*w))) (hn:F.Nodup) (h0:(0:Fin (3*w))∈F) :
    let u:=coeff (F.map (HallLiftCRT.rawColor w))
    let x:=coeff ((symmetricX (eraseZero F)).map (HallLiftCRT.rawColor w))
    x 0+1=2*u 0 ∧ x 1=u 1+u 2 ∧ x 2=u 1+u 2 := by
  let E:=eraseZero F
  let π:=HallLiftCRT.rawColor w
  have hP := (FourfoldKOneCases.eraseZeroPerm w F hn h0).map π
  have hc (t:Fin 3) : (if (0:Fin 3)=t then 1 else 0)+coeff (E.map π) t=coeff (F.map π) t := by
    have e:=coeffPermQ _ _ hP t
    simp only [List.map_cons,HallLiftCRT.colorZero] at e
    exact e
  have hn : (E.map (fun a:Fin (3*w)=>-a)).map π=(E.map π).map (fun a:Fin 3=>-a) := by
    simp only [List.map_map]; congr 1; funext a; exact HallLiftCRT.colorNeg w a
  have he (t:Fin 3) : coeff ((symmetricX E).map π) t=(if (0:Fin 3)=t then 1 else 0)+coeff (E.map π) t+coeff (E.map π) (-t) := by
    change coeff ((0::(E++E.map (fun a:Fin (3*w)=>-a))).map π) t=_
    rw [List.map_cons,show π 0=0 from HallLiftCRT.colorZero w,List.map_append,hn]
    change (if (0:Fin 3)=t then 1 else 0)+coeff (E.map π++(E.map π).map (fun a:Fin 3=>-a)) t=_
    rw [coeffAppendCopies,coeffNeg]
    omega
  have e0:=he 0
  have e1:=he 1
  have e2:=he 2
  have h0':=hc 0
  have h1':=hc 1
  have h2':=hc 2
  simp only [show -(0:Fin 3)=0 from by decide,show -(1:Fin 3)=2 from by decide,show -(2:Fin 3)=1 from by decide] at e0 e1 e2
  change coeff ((symmetricX E).map π) 0+1=2*coeff (F.map π) 0 ∧ coeff ((symmetricX E).map π) 1=coeff (F.map π) 1+coeff (F.map π) 2 ∧ coeff ((symmetricX E).map π) 2=coeff (F.map π) 1+coeff (F.map π) 2
  simp at e0 e1 e2 h0' h1' h2'
  omega
#print axioms projDActual
#print axioms projXActual
#print axioms colorXProfile
end FourfoldColorCounts

namespace HallOdd
open HallThreeDescent
variable {R:Type} [Lean.Grind.CommRing R]
def Eq3 (a b:R) : Prop := ∃ e:R,a=b+three*e
theorem refl3 (a:R) : Eq3 a a := ⟨0,by grind only []⟩
theorem symm3 {a b:R} (h:Eq3 a b) : Eq3 b a := by obtain ⟨e,he⟩:=h; exact ⟨-e,by grind only []⟩
theorem trans3 {a b c:R} (h:Eq3 a b) (g:Eq3 b c) : Eq3 a c := by obtain ⟨e,he⟩:=h; obtain ⟨f,hf⟩:=g; exact ⟨e+f,by grind only []⟩
theorem add3 {a b c d:R} (h:Eq3 a b) (g:Eq3 c d) : Eq3 (a+c) (b+d) := by obtain ⟨e,he⟩:=h; obtain ⟨f,hf⟩:=g; exact ⟨e+f,by grind only []⟩
theorem neg3 {a b:R} (h:Eq3 a b) : Eq3 (-a) (-b) := by obtain ⟨e,he⟩:=h; exact ⟨-e,by grind only []⟩
theorem mul3 {a b c d:R} (h:Eq3 a b) (g:Eq3 c d) : Eq3 (a*c) (b*d) := by obtain ⟨e,he⟩:=h; obtain ⟨f,hf⟩:=g; exact ⟨e*c+b*f,by grind only []⟩
theorem cancelUnit3 (a b i:R) (hu:Eq3 (a*i) 1) (h:Eq3 (a*b) 0) : Eq3 b 0 := by
  obtain ⟨u,hu⟩:=hu; obtain ⟨v,hv⟩:=h
  refine ⟨i*v-u*b,?_⟩
  grind only []
theorem negFixed3 (a:R) (h:Eq3 a (-a)) : Eq3 a 0 := by
  obtain ⟨e,he⟩:=h; refine ⟨a-e,?_⟩
  unfold three at he ⊢; grind only []
def itN (σ:R→R) (a:R) : Nat→R | 0=>a | n+1=>σ (itN σ a n)
theorem oddSign3 (σ:R→R) (hmap:∀ a b:R,Eq3 a b→Eq3 (σ a) (σ b)) (hneg:∀a:R,σ (-a)= -(σ a)) (a:R) (h:Eq3 (σ a) (-a)) (n:Nat) : Eq3 (itN σ a n) (if n%2=0 then a else -a) := by
  induction n with
  | zero => exact refl3 a
  | succ n ih =>
    by_cases hp:n%2=0
    · have hh:(n+1)%2≠0:=by omega
      rw [if_pos hp] at ih
      rw [if_neg hh,itN]
      exact trans3 (hmap _ _ ih) h
    · have hh:(n+1)%2=0:=by omega
      rw [if_neg hp] at ih
      rw [if_pos hh,itN]
      have he:=hmap _ _ ih
      rw [hneg] at he
      have he2:=neg3 h
      have h'' : -(-a)=a := by grind only []
      rw [h''] at he2
      exact trans3 he he2
theorem oddAntiZero3 (σ:R→R) (hmap:∀ a b:R,Eq3 a b→Eq3 (σ a) (σ b)) (hneg:∀a:R,σ (-a)= -(σ a)) (a:R) (h:Eq3 (σ a) (-a)) (n:Nat) (hn:n%2=1) (hper:itN σ a n=a) : Eq3 a 0 := by
  have hh:=oddSign3 σ hmap hneg a h n
  rw [hper,if_neg (by omega)] at hh
  exact negFixed3 a hh
theorem oddDerivative3 (σ:R→R)
 (hmap:∀ a b:R,Eq3 a b→Eq3 (σ a) (σ b))
 (hmul:∀a b:R,σ (a*b)=σ a*σ b) (hadd:∀a b:R,σ (a+b)=σ a+σ b)
 (hneg:∀a:R,σ (-a)= -(σ a)) (h1:σ 1=1)
 (U P Q i:R) (hu:Eq3 (U*i) 1)
 (hsu:Eq3 (σ U) (-(U*U))) (hsp:Eq3 (σ P) (-(U*P)))
 (hsq:Eq3 (σ Q) (P*P+U*Q))
 (n:Nat) (hn:n%2=1) (hp:∀a:R,itN σ a n=a) : Eq3 (P*P) (U*Q) := by
  have hsui:=hmap _ _ hu
  rw [hmul,h1] at hsui
  have hi0:=trans3 (symm3 (mul3 hsu (refl3 (σ i)))) hsui
  have hi1:=mul3 hi0 (refl3 (i*i))
  have hh:=mul3 (neg3 (mul3 hu hu)) (refl3 (σ i))
  have ex1: -(U*U)*σ i*(i*i)= -(U*i*(U*i))*σ i := by grind only []
  have ex2: -(1*1)*σ i= -(σ i) := by grind only []
  have ex3: 1*(i*i)=i*i := by grind only []
  rw [ex1,ex3] at hi1
  rw [ex2] at hh
  have hi2:=trans3 (symm3 hh) hi1
  have hsi:=neg3 hi2
  have hnegneg: -(-(σ i))=σ i := by grind only []
  rw [hnegneg] at hsi
  let Z:=P*i
  let H:=Q*i
  have hZ:=mul3 hsp hsi
  have eZ: (-(U*P))*(-(i*i))=(U*i)*Z := by dsimp [Z]; grind only []
  rw [eZ] at hZ
  have hZ1:=mul3 hu (refl3 Z)
  have ez1:1*Z=Z := by grind only []
  rw [ez1] at hZ1
  have hZ2:=trans3 hZ hZ1
  have hH:=mul3 hsq hsi
  have eH:(P*P+U*Q)*(-(i*i))= -(Z*Z+(U*i)*H) := by dsimp [Z,H]; grind only []
  rw [eH] at hH
  have hH2:=mul3 hu (refl3 H)
  have eh1:1*H=H := by grind only []
  rw [eh1] at hH2
  have hH3:=trans3 hH (neg3 (add3 (refl3 (Z*Z)) hH2))
  have hZ3:Eq3 (σ Z) Z := by unfold Z; rw [hmul]; exact hZ2
  have hH4:Eq3 (σ H) (-(Z*Z+H)) := by unfold H; rw [hmul]; exact hH3
  let W:=H+ -(Z*Z)
  have hW:=add3 hH4 (neg3 (mul3 hZ3 hZ3))
  have eW: -(Z*Z+H)+ -(Z*Z)= -W+three*(-(Z*Z)) := by unfold W three; grind only []
  have hW2:Eq3 (-(Z*Z+H)+ -(Z*Z)) (-W) := ⟨-(Z*Z),eW⟩
  have hσW: Eq3 (σ W) (-W) := by change Eq3 (σ (H+ -(Z*Z))) (-W); rw [hadd H (-(Z*Z)),hneg (Z*Z),hmul Z Z]; exact trans3 hW hW2
  have hw:=oddAntiZero3 σ hmap hneg W hσW n hn (hp W)
  have hw2:=mul3 hw (refl3 (U*U))
  have he: W*(U*U)=(U*Q)*(U*i)-(P*P)*(U*i*(U*i)) := by dsimp [W,H,Z]; grind only []
  rw [he,show (0:R)*(U*U)=0 by grind only []] at hw2
  have hq2:=mul3 (refl3 (U*Q)) hu
  have hp2:=mul3 (refl3 (P*P)) (mul3 hu hu)
  have hcomb:=add3 hq2 (neg3 hp2)
  have ec:U*Q*(U*i)+ -(P*P*(U*i*(U*i)))=U*Q*(U*i)-P*P*(U*i*(U*i)) := by grind only []
  rw [ec,show U*Q*1+ -(P*P*(1*1))=U*Q-P*P by grind only []] at hcomb
  have hzero:=trans3 (symm3 hcomb) hw2
  obtain ⟨z,hz⟩:=hzero
  exact ⟨-z,by grind only []⟩
theorem supportFull3 (U i:R) (hu:Eq3 (U*i) 1) (h:Eq3 (U*U) (-U)) : Eq3 U (-1) := by
  obtain ⟨u,hu⟩:=hu
  obtain ⟨v,hv⟩:=h
  refine ⟨v*i-u*U-u,?_⟩
  grind only []
#print axioms refl3
#print axioms symm3
#print axioms trans3
#print axioms add3
#print axioms neg3
#print axioms mul3
#print axioms cancelUnit3
#print axioms negFixed3
#print axioms oddSign3
#print axioms oddAntiZero3
#print axioms oddDerivative3
#print axioms supportFull3
end HallOdd

namespace FourfoldColorCounts
open HallFrob FourfoldSums FourfoldStructural
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem colorPellActual (k:Nat) (hk:6≤k) (hkmod:k%3=1) (F:List (Fin (3*w))) (d:Fin (3*w))
    (hn:F.Nodup) (hs:F.length=k+1) (h0:(0:Fin (3*w))∈F)
    (hu:DifferenceUnique (fun x=>x∈F)) (hc:∀g:Fin (3*w),g≠0→∃a b,a∈F∧b∈F∧g=a-b)
    (hdi:∀x:Fin (3*w),doubleIdx (d*x)=x) (hid:∀x:Fin (3*w),d*doubleIdx x=x)
    (hI:∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff (symmetricX (eraseZero F))) (coeff (symmetricX (eraseZero F))) t+push (fun x=>d*x) (coeff (symmetricX (eraseZero F))) t=(2*k-2)*delta t+4) :
    ∃ z T:Int, 2*(k:Int)=9*(z*z)+3*z+2 ∧ T*T=3*(z*z)+1 := by
  let π:=HallLiftCRT.rawColor w
  let u:=coeff (F.map π)
  let x:=coeff ((symmetricX (eraseZero F)).map π)
  let a:=u 1
  let b:=u 0
  let c:=u 2
  let p:=x 0
  let r:=x 1
  have eD0:=projDActual w k F hn hs hu hc 0
  have eD1:=projDActual w k F hn hs hu hc 1
  change conv (List.finRange 3) u (fun s=>u (-s)) 0=k*delta 0+w at eD0
  change conv (List.finRange 3) u (fun s=>u (-s)) 1=k*delta 1+w at eD1
  rw [conv3zero] at eD0
  rw [conv3one] at eD1
  simp only [show -(0:Fin 3)=0 from by decide,show -(1:Fin 3)=2 from by decide,show -(2:Fin 3)=1 from by decide,delta,if_pos rfl,Nat.mul_one,Nat.mul_zero] at eD0 eD1
  have d0 : a*a+b*b+c*c=k+w := by dsimp [a,b,c]; simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using eD0
  have d1 : a*b+b*c+c*a=w := by dsimp [a,b,c]; simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm] using eD1
  have eX0:=projXActual w k F d hdi hid hI 0
  have eX1:=projXActual w k F d hdi hid hI 1
  have hprof:=colorXProfile w F hn h0
  change x 0+1=2*u 0 ∧ x 1=u 1+u 2 ∧ x 2=u 1+u 2 at hprof
  have ep : p+1=2*b := hprof.1
  have er : r=a+c := hprof.2.1
  have er2 : x 2=r := hprof.2.2.trans hprof.2.1.symm
  change conv (List.finRange 3) x x 0+x (doubleIdx 0)=(2*k-2)*delta 0+4*w at eX0
  change conv (List.finRange 3) x x 1+x (doubleIdx 1)=(2*k-2)*delta 1+4*w at eX1
  rw [conv3zero] at eX0
  rw [conv3one] at eX1
  rw [show doubleIdx (0:Fin 3)=0 from by decide,er2] at eX0
  rw [show doubleIdx (1:Fin 3)=2 from by decide,er2] at eX1
  have x0 : p*p+2*(r*r)+p=2*k-2+4*w := by
    simp [delta] at eX0
    change p*p+r*r+r*r+p=2*k-2+4*w at eX0
    omega
  have x1 : 2*p*r+r*r+r=4*w := by
    simp [delta] at eX1
    change p*r+r*p+r*r+r=4*w at eX1
    have e:r*p=p*r := Nat.mul_comm _ _
    rw [e] at eX1
    have ee : 2*p*r=p*r+p*r := by rw [Nat.mul_assoc]; omega
    rw [ee]
    exact eX1
  have hcnt (t:Fin 3):coeff (F.map π) t=colorCount π F t:=by rw [coeffTally,Quotient3.tally_mapQ]; rfl
  have hCard := colorCard π F
  have hCardNat:a+b+c=k+1 := by
    dsimp [a,b,c,u]
    rw [hcnt,hcnt,hcnt]
    omega
  have hCardI : (a:Int)+(b:Int)+(c:Int)=(k:Int)+1 := by exact congrArg Int.ofNat hCardNat
  have hd0 : (a:Int)*(a:Int)+(b:Int)*(b:Int)+(c:Int)*(c:Int)=(k:Int)+(w:Int) := by exact congrArg Int.ofNat d0
  have hd1 : (a:Int)*(b:Int)+(b:Int)*(c:Int)+(c:Int)*(a:Int)=(w:Int) := by exact congrArg Int.ofNat d1
  have hpI : (p:Int)=2*(b:Int)-1 := by
    have h : (p:Int)+1=2*(b:Int) := congrArg Int.ofNat ep
    omega
  have hrI : (r:Int)=(a:Int)+(c:Int) := congrArg Int.ofNat er
  have hx0 : (p:Int)*(p:Int)+2*((r:Int)*(r:Int))+(p:Int)=Int.ofNat (2*k-2)+4*(w:Int) := congrArg Int.ofNat x0
  have hx1 : 2*(p:Int)*(r:Int)+(r:Int)*(r:Int)+(r:Int)=4*(w:Int) := congrArg Int.ofNat x1
  have hkN : 2*k-2+2=2*k := by omega
  have hkI : Int.ofNat (2*k-2)+2=2*(k:Int) := congrArg Int.ofNat hkN
  have hX0 : (2*(b:Int)-1)*(2*(b:Int)-1)+2*(((a:Int)+(c:Int))*((a:Int)+(c:Int)))+(2*(b:Int)-1)=2*(k:Int)-2+4*(w:Int) := by rw [hpI,hrI] at hx0; omega
  have hX1 : 2*(2*(b:Int)-1)*((a:Int)+(c:Int))+((a:Int)+(c:Int))*((a:Int)+(c:Int))+((a:Int)+(c:Int))=4*(w:Int) := by rw [hpI,hrI] at hx1; exact hx1
  have hm : (k:Int)=3*(k/3:Nat)+1 := by omega
  obtain ⟨z,hz,hkz,hT,hS⟩:=derive (a:Int) (b:Int) (c:Int) (k:Int) (w:Int) (k/3:Nat) hCardI hm hd0 hd1 hX0 hX1
  exact ⟨z,(a:Int)-(c:Int),hkz,hT⟩
#print axioms colorPellActual
end FourfoldColorCounts

namespace FourfoldColorCounts
open HallFrob FourfoldSums FourfoldStructural
theorem colorPellCast (v w:Nat) [NeZero v] [NeZero w] [NeZero (3*w)] (hv:v=3*w)
    (k:Nat) (hk:6≤k) (hkmod:k%3=1) (F:List (Fin v)) (d:Fin v)
    (hn:F.Nodup) (hs:F.length=k+1) (h0:(0:Fin v)∈F)
    (hu:DifferenceUnique (fun x=>x∈F)) (hc:∀g:Fin v,g≠0→∃a b,a∈F∧b∈F∧g=a-b)
    (hdi:∀x:Fin v,doubleIdx (d*x)=x) (hid:∀x:Fin v,d*doubleIdx x=x)
    (hI:∀t:Fin v,conv (List.finRange v) (coeff (symmetricX (eraseZero F))) (coeff (symmetricX (eraseZero F))) t+push (fun x=>d*x) (coeff (symmetricX (eraseZero F))) t=(2*k-2)*delta t+4) :
    ∃ z T:Int, 2*(k:Int)=9*(z*z)+3*z+2 ∧ T*T=3*(z*z)+1 := by
  subst v
  exact colorPellActual w k hk hkmod F d hn hs h0 hu hc hdi hid hI
open FourfoldBridge FourfoldConcrete FourfoldCentering FourfoldKOne
local instance nzV (k:Nat) : NeZero (V k) := ⟨by unfold V; omega⟩
theorem colorPellFromHole (k:Nat) (D:List (Fin (V k))) (p t:Fin (V k))
    (hk:6≤k) (hkmod:k%3=1) (hp:p∈D) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (V k),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hh:¬FourSum (Deleted (fun x=>x∈D) p) t) :
    ∃ z T:Int, 2*(k:Int)=9*(z*z)+3*z+2 ∧ T*T=3*(z*z)+1 := by
  classical
  let c:=canonicalCenter k D
  let C:=translateList D c
  let q:=p-c
  let F:=translateList C q
  obtain ⟨w,hv,hwmod,halign,hq0,hq3,hqC,hfixed,hfN,hfS,hf0,hfU,hfCover,hhF,hclosed,hfClosed,hcN,hcS,hcU,hcCover,hqnegC⟩:=setupFromHole k D p t hk hkmod hp dn ds hu cover hh
  have hw:0<w:=by unfold V at hv; omega
  letI : NeZero w := ⟨by omega⟩
  letI : NeZero (3*w) := ⟨by omega⟩
  have hhole : ¬FourSum (Deleted (fun x=>x∈F) 0) 0 := by
    intro h; apply hhF
    obtain ⟨a,b,d,e,ha,hb,hd,he,hs⟩:=h
    exact ⟨a,b,d,e,(eraseZeroMem F a).mpr ha,(eraseZeroMem F b).mpr hb,(eraseZeroMem F d).mpr hd,(eraseZeroMem F e).mpr he,hs⟩
  obtain ⟨d,hdi,hid,hI⟩:=FourfoldKOneExact.puncturedIdentityFin k F hk hfN hfS hf0 hfU hfCover hhole
  exact colorPellCast (V k) w hv k hk hkmod F d hfN hfS hf0 hfU hfCover hdi hid hI
#print axioms colorPellCast
#print axioms colorPellFromHole
end FourfoldColorCounts

namespace HallNormalizedConv
open HallFrob HallThreeDescent
variable (q:Nat) [NeZero q]
theorem scalarN_negI (z:Int):scalarN q (-z)= -(scalarN q z) := by
  apply Subtype.ext; funext t
  change (-z)*(oneN q).val t= -(z*(oneN q).val t)
  grind only []
theorem scalarN_2k2 (k:Nat):scalarN q (2*Int.ofNat k-2)=2*scalarN q (Int.ofNat k)-2 := by
  have he : 2*Int.ofNat k-2=2*Int.ofNat k+ -2 := by omega
  rw [he,scalarN_addI,scalarN_mulI,show (-2:Int)= -(2:Int) from rfl,scalarN_negI]
  change 2*scalarN q (Int.ofNat k)+ -(2:Normal q)=_
  grind only []
theorem normalUnitFromGeometry (B:List (Fin q)) (k:Nat) (hk:7≤k) (hq:q%3≠0)
    (z T:Int) (hK:2*(k:Int)=9*(z*z)+3*z+2) (hT:T*T=3*(z*z)+1)
    (hn:B.Nodup) (h0:(0:Fin q)∉B) (hD:∀ t:Fin q,t∈B→-t∉B)
    (hC:∀ t:Fin q,FourfoldSums.diffCoeff B t=if t=0 then k-1 else if t∈B∨-t∈B then 1 else 3)
    (j:Fin q) (hji:∀t:Fin q,doubleIdx (j*t)=t) (hij:∀t:Fin q,j*doubleIdx t=t)
    (hI:∀t:Fin q,conv (List.finRange q) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t+6*(coeff B t+coeff B (-t))+push (fun t=>j*t) (fun t=>coeff B t+coeff B (-t)) t=(2*k-14)*delta t+12) :
    let U:=mkN q (fun t=>Int.ofNat (coeff B t+coeff B (-t)))
    ∃ i v:Normal q,U*i=1+three*v := by
  let beta := mkN q (fun t=>Int.ofNat (2*delta t+coeff B t))
  let betabar := mkN q (fun t=>Int.ofNat (2*delta t+coeff B (-t)))
  let U := mkN q (fun t=>Int.ofNat (coeff B t+coeff B (-t)))
  let x := beta+betabar-1
  have hx:x=3+U:=normalBetaX q B
  have hprod:beta*betabar=scalarN q (Int.ofNat k):=normalBetaProduct q B hn h0 k (by omega) hD hC
  have hzero:j*(0:Fin q)=0:=by grind only []
  have hrec:=normalURecurrence q B k hk j hji hI
  change autoN q (fun t=>j*t) hzero (3+U)=2*scalarN q (Int.ofNat k)-2-(3+U)*(3+U) at hrec
  rw [←hx] at hrec
  have hstep : autoN q (fun a=>j*a) hzero x=HallSecant.step (scalarN q (2*Int.ofNat k-2)) x := by
    unfold HallSecant.step
    rw [scalarN_2k2]
    exact hrec
  obtain ⟨n,hnper⟩:=secantPeriodFromAuto q j hzero hji hij x (2*Int.ofNat k-2) hstep
  rw [scalarN_2k2] at hnper
  have hper : HallSecant.iter (2*scalarN q (Int.ofNat k)-2) (beta+betabar-1) (n+1)=beta+betabar-1 := hnper
  obtain ⟨i,v,hunit⟩:=normalPeriodicUnitPell q hq beta betabar (scalarN q (Int.ofNat k)) (scalarN q z) (scalarN q T) hprod (by
    have h:=congrArg (scalarN q) hK
    simp only [scalarN_addI,scalarN_mulI] at h
    exact h) (by
    have h:=congrArg (scalarN q) hT
    simp only [scalarN_addI,scalarN_mulI] at h
    exact h) n hper
  refine ⟨i,v-i,?_⟩
  change U*i=1+three*(v-i)
  have hux:(3+U)*i=1+three*v:=by rw [←hx]; exact hunit
  unfold three at hux ⊢
  grind only []
#print axioms scalarN_negI
#print axioms scalarN_2k2
#print axioms normalUnitFromGeometry
end HallNormalizedConv

namespace FourfoldKOneCases
open FourfoldStructural FourfoldBridge FourfoldConcrete FourfoldSums FourfoldCentering FourfoldKOne HallFrob
open HallNormalizedConv HallThreeDescent
def UnitQuotientGeometry (w k:Nat) [NeZero w] : Prop :=
  ∃ B:List (Fin w), B.Nodup ∧ (0:Fin w)∉B ∧ B.length=k-1 ∧
    (∀ z:Fin w,z∈B→-z∉B) ∧
    (∀ z:Fin w,diffCoeff B z=if z=0 then k-1 else if z∈B∨-z∈B then 1 else 3) ∧
    (∃ z T:Int,2*(k:Int)=9*(z*z)+3*z+2 ∧ T*T=3*(z*z)+1) ∧
    (let y:=mkN w (fun t=>Int.ofNat (coeff B t+coeff B (-t)))
     ∃ i v:Normal w,y*i=1+three*v) ∧
    let U:=fun t=>coeff B t+coeff B (-t)
    ∃ j:Fin w, (∀x:Fin w,doubleIdx (j*x)=x) ∧ (∀x:Fin w,j*doubleIdx x=x) ∧
      ∀ t:Fin w,conv (List.finRange w) U U t+6*U t+push (fun x=>j*x) U t=(2*k-14)*delta t+12
theorem unitQuotientGeometryFromHole (k:Nat) (D:List (Fin (V k))) (p t:Fin (V k))
    (hk:6≤k) (hkmod:k%3=1) (hp:p∈D) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (V k),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hh:¬FourSum (Deleted (fun x=>x∈D) p) t) :
    ∃ w:Nat, V k=3*w ∧ w%3=1 ∧ ∃ hw:0<w,@UnitQuotientGeometry w k ⟨by omega⟩ := by
  classical
  obtain ⟨w,hv,hwmod,hw,hG⟩:=quotientGeometryFromHole k D p t hk hkmod hp dn ds hu cover hh
  letI : NeZero w := ⟨by omega⟩
  obtain ⟨B,hn,h0,hL,hD,hC,j,hji,hij,hI⟩:=hG
  obtain ⟨z,T,hK,hT⟩:=FourfoldColorCounts.colorPellFromHole k D p t hk hkmod hp dn ds hu cover hh
  have hk7 : 7≤k := by omega
  have hunit:=normalUnitFromGeometry w B k hk7 (by omega) z T hK hT hn h0 hD hC j hji hij hI
  exact ⟨w,hv,hwmod,hw,B,hn,h0,hL,hD,hC,⟨z,T,hK,hT⟩,hunit,j,hji,hij,hI⟩
#print axioms unitQuotientGeometryFromHole
end FourfoldKOneCases

namespace FourfoldColorCounts
theorem pellWFactor (k w:Nat) (z T:Int) (hv:k*k+k+1=3*w)
    (hK:2*(k:Int)=9*(z*z)+3*z+2) (hT:T*T=3*(z*z)+1) :
    4*(w:Int)=(T*T)*((3*z+1)*(3*z+1)+3) := by
  have hV : (k:Int)*(k:Int)+(k:Int)+1=3*(w:Int) := congrArg Int.ofNat hv
  have e : 12*(w:Int)=(2*(k:Int))*(2*(k:Int))+2*(2*(k:Int))+4 := by grind only []
  rw [hK] at e
  have e' : 12*(w:Int)=3*((3*(z*z)+1)*((3*z+1)*(3*z+1)+3)) := by
    calc
      _ = (9*(z*z)+3*z+2)*(9*(z*z)+3*z+2)+2*(9*(z*z)+3*z+2)+4 := e
      _ = _ := by grind only []
  rw [←hT] at e'
  omega
#print axioms pellWFactor
end FourfoldColorCounts

namespace HallNormalizedConv
variable (w q:Nat) [NeZero w] [NeZero q]
theorem projIAdd (π:Fin w→Fin q) (u v:Fin w→Int) : projI w q π (fun x=>u x+v x)=fun t=>projI w q π u t+projI w q π v t := by
  funext t; unfold projI; rw [←totalIAdd]
  apply totalICongr; intro a; by_cases h:π a=t <;> simp [h]
theorem projectN_add (π:Fin w→Fin q) (a b:Normal w) : projectN w q π (a+b)=projectN w q π a+projectN w q π b := by
  apply Subtype.ext
  change normI q (projI w q π (fun x=>a.val x+b.val x))=(fun t=>normI q (projI w q π a.val) t+normI q (projI w q π b.val) t)
  rw [projIAdd,normAdd]
theorem projIDelta (π:Fin w→Fin q) (h0:π 0=0) : projI w q π (deltaI w)=deltaI q := by
  funext t
  unfold projI deltaI
  have e : totalI (List.finRange w) (fun a=>if π a=t then (if a=0 then 1 else 0) else 0)=totalI (List.finRange w) (fun a=>if a=0 then (if π 0=t then 1 else 0) else 0) := by
    apply totalICongr; intro a; by_cases ha:a=0
    · subst a; simp
    · simp [ha]
  rw [e,totalIOne (List.finRange w) 0 (fun _=>if π 0=t then 1 else 0) (List.nodup_finRange _) (by simp),h0]
  by_cases ht:t=0 <;> simp [ht,eq_comm]
theorem projIScale (π:Fin w→Fin q) (z:Int) (u:Fin w→Int) : projI w q π (fun x=>z*u x)=fun t=>z*projI w q π u t := by
  funext t; unfold projI; rw [←totalIMulLeft]
  apply totalICongr; intro a; by_cases h:π a=t <;> simp [h]
theorem projectN_scale (π:Fin w→Fin q) (z:Int) (a:Normal w) : projectN w q π (scaleN w z a)=scaleN q z (projectN w q π a) := by
  apply Subtype.ext
  change normI q (projI w q π (fun x=>z*a.val x))=(fun t=>z*normI q (projI w q π a.val) t)
  rw [projIScale,normIScale]
theorem projectN_scalar (π:Fin w→Fin q) (c:Int) (hFib:∀t,totalI (List.finRange w) (fun a=>if π a=t then (1:Int) else 0)=c) (h0:π 0=0) (z:Int) : projectN w q π (scalarN w z)=scalarN q z := by
  unfold scalarN
  rw [projectN_scale]
  have h : projectN w q π (oneN w)=oneN q := by
    apply Subtype.ext
    change normI q (projI w q π (normI w (deltaI w)))=normI q (deltaI q)
    rw [projINorm w q π c hFib,projIDelta w q π h0]
  rw [h]
theorem projIAuto (π:Fin w→Fin q) (f inv:Fin w→Fin w) (g j:Fin q→Fin q) (hfi:∀x,f (inv x)=x) (hif:∀x,inv (f x)=x) (hjg:∀x,j (g x)=x) (hgj:∀x,g (j x)=x) (hc:∀x,π (f x)=g (π x)) (u:Fin w→Int) (t:Fin q) : projI w q π (fun x=>u (inv x)) t=projI w q π u (j t) := by
  unfold projI
  rw [←totalIReindex (List.finRange w) (List.nodup_finRange _) (fun _=>by simp) f inv hif hfi (fun a=>if π a=t then u (inv a) else 0)]
  apply totalICongr; intro a
  rw [hc,hif]
  have he:g (π a)=t ↔ π a=j t := by
    constructor
    · intro h; have h':=congrArg j h; simpa only [hjg] using h'
    · intro h; rw [h,hgj]
  simp only [he]
theorem projectN_auto (π:Fin w→Fin q) (f inv:Fin w→Fin w) (g j:Fin q→Fin q) (hfi:∀x,f (inv x)=x) (hif:∀x,inv (f x)=x) (hjg:∀x,j (g x)=x) (hgj:∀x,g (j x)=x) (hc:∀x,π (f x)=g (π x)) (h0:inv 0=0) (hj0:j 0=0) (a:Normal w) : projectN w q π (autoN w inv h0 a)=autoN q j hj0 (projectN w q π a) := by
  apply Subtype.ext; funext t
  change projI w q π (fun x=>a.val (inv x)) t-projI w q π (fun x=>a.val (inv x)) 0=projI w q π a.val (j t)-projI w q π a.val 0
  simp only [projIAuto w q π f inv g j hfi hif hjg hgj hc,hj0]
open HallThreeDescent
theorem projectN_one (π:Fin w→Fin q) (c:Int) (hFib:∀t,totalI (List.finRange w) (fun a=>if π a=t then (1:Int) else 0)=c) (h0:π 0=0) : projectN w q π (1:Normal w)=(1:Normal q) := by
  change projectN w q π (scalarN w 1)=scalarN q 1
  exact projectN_scalar w q π c hFib h0 1
theorem projectN_three (π:Fin w→Fin q) (c:Int) (hFib:∀t,totalI (List.finRange w) (fun a=>if π a=t then (1:Int) else 0)=c) (h0:π 0=0) : projectN w q π (three:Normal w)=(three:Normal q) := by
  unfold three
  simp only [projectN_add,projectN_one w q π c hFib h0]
theorem projectN_neg (π:Fin w→Fin q) (a:Normal w) : projectN w q π (-a)= -(projectN w q π a) := by
  have h : (-a)=scaleN w (-1) a := by apply Subtype.ext;funext t; change -(a.val t)=(-1:Int)*a.val t; grind only []
  rw [h,projectN_scale]
  apply Subtype.ext;funext t
  change (-1:Int)*(projectN w q π a).val t= -(projectN w q π a).val t
  grind only []
theorem projectN_sub (π:Fin w→Fin q) (a b:Normal w) : projectN w q π (a-b)=projectN w q π a-projectN w q π b := by
  change projectN w q π (a+ -b)=projectN w q π a+ -(projectN w q π b)
  rw [projectN_add,projectN_neg]
theorem projectN_unit (π:Fin w→Fin q) (c:Int) (hFib:∀t,totalI (List.finRange w) (fun a=>if π a=t then (1:Int) else 0)=c) (h0:π 0=0) (hadd:∀a b,π (a+b)=π a+π b) (x:Normal w) (hunit:∃ i v:Normal w,x*i=1+three*v) : ∃ i v:Normal q,projectN w q π x*i=1+three*v := by
  obtain ⟨i,v,h⟩:=hunit
  refine ⟨projectN w q π i,projectN w q π v,?_⟩
  have e:=congrArg (projectN w q π) h
  simp only [projectN_mul w q π c hFib hadd,projectN_add,projectN_one w q π c hFib h0,projectN_three w q π c hFib h0] at e
  exact e
theorem projectN_iter (π:Fin w→Fin q) (c:Int) (hFib:∀t,totalI (List.finRange w) (fun a=>if π a=t then (1:Int) else 0)=c) (hadd:∀a b,π (a+b)=π a+π b) (C x:Normal w) (n:Nat) : projectN w q π (HallSecant.iter C x n)=HallSecant.iter (projectN w q π C) (projectN w q π x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [HallSecant.iter,HallSecant.step,projectN_sub,projectN_mul w q π c hFib hadd,ih]
theorem projectN_modUnitPeriodic (hd:q∣w) (x C:Normal w) (n:Nat) (hunit:∃i v:Normal w,x*i=1+three*v) (hp:HallSecant.iter C x n=x) : (∃i v:Normal q,projectN w q (modProj w q) x*i=1+three*v) ∧ HallSecant.iter (projectN w q (modProj w q) C) (projectN w q (modProj w q) x) n=projectN w q (modProj w q) x := by
  let π:=modProj w q
  have hqle:q≤w:=Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne w)) hd
  have hadd:=modProj_add w q hd
  obtain ⟨c,hfib⟩:=fiberConst w q π hadd (modProj_onto w q hqle)
  refine ⟨projectN_unit w q π c hfib (modProj_zero w q) hadd x hunit,?_⟩
  have e:=congrArg (projectN w q π) hp
  rw [projectN_iter w q π c hfib hadd] at e
  exact e
#print axioms projIAdd
#print axioms projectN_add
#print axioms projIDelta
#print axioms projIScale
#print axioms projectN_scale
#print axioms projectN_scalar
#print axioms projIAuto
#print axioms projectN_auto
#print axioms projectN_one
#print axioms projectN_three
#print axioms projectN_neg
#print axioms projectN_sub
#print axioms projectN_unit
#print axioms projectN_iter
#print axioms projectN_modUnitPeriodic
end HallNormalizedConv

namespace HallQuadraticPair
open HallOdd HallThreeDescent
variable {R:Type} [Lean.Grind.CommRing R]
def pSum (a:R×R):R := a.1+a.2
def pAdd (a b:R×R):R×R := (a.1+b.1,a.2+b.2)
def pNeg (a:R×R):R×R := (-a.1,-a.2)
def pSub (a b:R×R):R×R := (a.1-b.1,a.2-b.2)
theorem pSumAdd (a b:R×R):pSum (pAdd a b)=pSum a+pSum b := by unfold pSum pAdd; grind only []
theorem pSumNeg (a:R×R):pSum (pNeg a)= -(pSum a) := by unfold pSum pNeg; grind only []
theorem pSumSub (a b:R×R):pSum (pSub a b)=pSum a-(pSum b) := by unfold pSum pSub; grind only []
theorem pSumMul3 (a b:R×R):Eq3 (pSum (pairProduct a b)) (pSum a*pSum b) := by
  refine ⟨-(a.2*b.2),?_⟩
  unfold pSum
  rw [pairSumMulMod]
  grind only []
def pIter (c a:R×R):Nat→R×R | 0=>a | n+1=>pSub c (pairProduct (pIter c a n) (pIter c a n))
def pSecant (c a b:R×R):Nat→R×R | 0=>(1,0) | n+1=>pairProduct (pNeg (pAdd (pIter c a n) (pIter c b n))) (pSecant c a b n)
def rIter (a:R):Nat→R | 0=>a | n+1=> -(rIter a n*rIter a n)
def rWeight (a:R):Nat→R | 0=>1 | n+1=>rIter a n*rWeight a n
theorem pIterMod (c a:R×R) (hc:Eq3 (pSum c) 0) (n:Nat):Eq3 (pSum (pIter c a n)) (rIter (pSum a) n) := by
  induction n with
  | zero=>exact refl3 _
  | succ n ih=>
    rw [pIter,pSumSub,rIter]
    have hp := trans3 (pSumMul3 (pIter c a n) (pIter c a n)) (mul3 ih ih)
    have h := add3 hc (neg3 hp)
    simpa only [show ∀ x y:R,x+(-y)=x-y by intros; grind only [],show ∀ x:R,0-x= -x by intros; grind only []] using h
theorem rIterCongr {a b:R} (h:Eq3 a b) (n:Nat):Eq3 (rIter a n) (rIter b n) := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact neg3 (mul3 ih ih)
theorem negDouble3 (x:R):Eq3 (-(x+x)) x := by
  refine ⟨-x,?_⟩
  unfold three; grind only []
theorem pSecantMod (c a b:R×R) (hc:Eq3 (pSum c) 0) (hab:Eq3 (pSum a) (pSum b)) (n:Nat):Eq3 (pSum (pSecant c a b n)) (rWeight (pSum a) n) := by
  induction n with
  | zero=>
    change Eq3 ((1:R)+0) 1
    have h:((1:R)+0)=1:=by grind only []
    rw [h]
    exact refl3 _
  | succ n ih=>
    rw [pSecant,rWeight]
    apply trans3 (pSumMul3 _ _)
    rw [pSumNeg,pSumAdd]
    have ha:=pIterMod c a hc n
    have hb:=trans3 (pIterMod c b hc n) (rIterCongr (symm3 hab) n)
    have hneg:=trans3 (neg3 (add3 ha hb)) (negDouble3 (rIter (pSum a) n))
    exact mul3 hneg ih
theorem rSign (x:R) (n:Nat):rIter x n=if n%2=0 then x*rWeight x n else -(x*rWeight x n) := by
  induction n with
  | zero=>simp [rIter,rWeight]; grind only []
  | succ n ih=>
    change -(rIter x n*rIter x n)=if (n+1)%2=0 then x*(rIter x n*rWeight x n) else -(x*(rIter x n*rWeight x n))
    by_cases h:n%2=0
    · have h':(n+1)%2≠0:=by omega
      have hi:rIter x n=x*rWeight x n:=by simpa [h] using ih
      rw [if_neg h',hi]; grind only []
    · have h':(n+1)%2=0:=by omega
      have hi:rIter x n= -(x*rWeight x n):=by simpa [h] using ih
      rw [if_pos h',hi]; grind only []
theorem rWeightSign (x i:R) (n:Nat) (hu:Eq3 (x*i) 1) (hp:Eq3 (rIter x n) x):Eq3 (rWeight x n) (if n%2=0 then 1 else -1) := by
  have h:=rSign x n
  rw [h] at hp
  obtain ⟨u,hu⟩:=hu
  obtain ⟨v,hv⟩:=hp
  by_cases he:n%2=0
  · rw [if_pos he] at hv ⊢
    refine ⟨i*v-u*(rWeight x n-1),?_⟩
    have h1:=congrArg (fun z:R=>i*z) hv
    have h2:=congrArg (fun z:R=>z*(rWeight x n-1)) hu
    grind only []
  · rw [if_neg he] at hv ⊢
    refine ⟨-(i*v)-u*(rWeight x n+1),?_⟩
    have h1:=congrArg (fun z:R=>i*z) hv
    have h2:=congrArg (fun z:R=>z*(rWeight x n+1)) hu
    grind only []
theorem pSecantSign (c a b:R×R) (i:R) (n:Nat) (hc:Eq3 (pSum c) 0) (hab:Eq3 (pSum a) (pSum b)) (hu:Eq3 (pSum a*i) 1) (hp:Eq3 (pSum (pIter c a n)) (pSum a)) : Eq3 (pSum (pSecant c a b n)) (if n%2=0 then 1 else -1) :=
  trans3 (pSecantMod c a b hc hab n) (rWeightSign _ i n hu (trans3 (symm3 (pIterMod c a hc n)) hp))
theorem pairAssoc (a b c:R×R):pairProduct (pairProduct a b) c=pairProduct a (pairProduct b c) := by
  rcases a with ⟨a1,a2⟩; rcases b with ⟨b1,b2⟩; rcases c with ⟨c1,c2⟩
  unfold pairProduct mulPair; apply Prod.ext <;> grind only []
theorem pairComm (a b:R×R):pairProduct a b=pairProduct b a := by
  rcases a with ⟨a1,a2⟩; rcases b with ⟨b1,b2⟩
  unfold pairProduct mulPair; apply Prod.ext <;> grind only []
theorem pairOne (a:R×R):pairProduct a (1,0)=a := by
  rcases a with ⟨a1,a2⟩; unfold pairProduct mulPair; apply Prod.ext <;> grind only []
theorem pDiffSquares (c a b:R×R):pSub (pSub c (pairProduct a a)) (pSub c (pairProduct b b))=pairProduct (pSub a b) (pNeg (pAdd a b)) := by
  rcases a with ⟨a1,a2⟩; rcases b with ⟨b1,b2⟩; rcases c with ⟨c1,c2⟩
  unfold pSub pairProduct mulPair pNeg pAdd; apply Prod.ext <;> grind only []
theorem pSecantIdentity (c a b:R×R) (n:Nat):pSub (pIter c a n) (pIter c b n)=pairProduct (pSub a b) (pSecant c a b n) := by
  induction n with
  | zero=>rw [pIter,pIter,pSecant,pairOne]
  | succ n ih=>rw [pIter,pIter,pSecant,pDiffSquares,ih,pairAssoc,pairComm (pSecant c a b n) (pNeg (pAdd (pIter c a n) (pIter c b n)))]
theorem pFixedFactor (a b s:R×R) (h:pSub a b=pairProduct (pSub a b) s):pairProduct (s.1-1,s.2) (pSub a b)=(0,0) := by
  have h1:=congrArg Prod.fst h; have h2:=congrArg Prod.snd h
  unfold pSub pairProduct mulPair at h1 h2 ⊢
  apply Prod.ext <;> grind only []
theorem pSwappedFactor (a b s:R×R) (h:pSub b a=pairProduct (pSub a b) s):pairProduct (s.1+1,s.2) (pSub a b)=(0,0) := by
  have h1:=congrArg Prod.fst h; have h2:=congrArg Prod.snd h
  unfold pSub pairProduct mulPair at h1 h2 ⊢
  apply Prod.ext <;> grind only []
theorem pSubZero (a b:R×R) (h:pSub a b=(0,0)):a=b := by
  have h1:=congrArg Prod.fst h; have h2:=congrArg Prod.snd h
  unfold pSub at h1 h2
  apply Prod.ext <;> grind only []
theorem pOddFixedEqual (cancel:∀ x y:R,three*x=three*y→x=y) (sep:∀ x:R,(∀ n,∃ y,x=pow3 n*y)→x=0)
 (c a b:R×R) (i:R) (n:Nat) (hc:Eq3 (pSum c) 0) (hab:Eq3 (pSum a) (pSum b)) (hu:Eq3 (pSum a*i) 1) (hn:n%2=1) (ha:pIter c a n=a) (hb:pIter c b n=b):a=b := by
  have hs:=pSecantSign c a b i n hc hab hu (by rw [ha]; exact refl3 _)
  rw [if_neg (by omega)] at hs
  obtain ⟨r,hr⟩:=hs
  have hf:=pSecantIdentity c a b n
  rw [ha,hb] at hf
  exact pSubZero a b (secantMinusRegular cancel sep (pSecant c a b n) (pSub a b) r hr (pFixedFactor a b _ hf))
theorem pEvenSwapEqual (cancel:∀ x y:R,three*x=three*y→x=y) (sep:∀ x:R,(∀ n,∃ y,x=pow3 n*y)→x=0)
 (c a b:R×R) (i:R) (n:Nat) (hc:Eq3 (pSum c) 0) (hab:Eq3 (pSum a) (pSum b)) (hu:Eq3 (pSum a*i) 1) (hn:n%2=0) (ha:pIter c a n=b) (hb:pIter c b n=a):a=b := by
  have hs:=pSecantSign c a b i n hc hab hu (by rw [ha]; exact symm3 hab)
  rw [if_pos hn] at hs
  obtain ⟨r,hr⟩:=hs
  have hf:=pSecantIdentity c a b n
  rw [ha,hb] at hf
  exact pSubZero a b (secantPlusRegular cancel sep (pSecant c a b n) (pSub a b) r hr (pSwappedFactor a b _ hf))
#print axioms pSumAdd
#print axioms pSumNeg
#print axioms pSumSub
#print axioms pSumMul3
#print axioms pIterMod
#print axioms rIterCongr
#print axioms negDouble3
#print axioms pSecantMod
#print axioms rSign
#print axioms rWeightSign
#print axioms pSecantSign
#print axioms pairAssoc
#print axioms pairComm
#print axioms pairOne
#print axioms pDiffSquares
#print axioms pSecantIdentity
#print axioms pFixedFactor
#print axioms pSwappedFactor
#print axioms pSubZero
#print axioms pOddFixedEqual
#print axioms pEvenSwapEqual
end HallQuadraticPair

namespace HallNormalizedConv
open HallThreeDescent HallFrob FourfoldSums
theorem totalIConst (xs:List α) (c:Int) : totalI xs (fun _=>c)=Int.ofNat xs.length*c := by
  induction xs with
  | nil => simp [totalI]
  | cons a xs ih =>
    simp only [totalI,List.length_cons,ih]
    have h : Int.ofNat (xs.length+1)=Int.ofNat xs.length+1 := rfl
    rw [h]; grind only []
variable (q:Nat) [NeZero q]
theorem normalizedEq3Raw (f:Fin q→Int) (h:HallOdd.Eq3 (mkN q f) 0) : ∀t:Fin q,f t%3=f 0%3 := by
  obtain ⟨a,ha⟩:=h
  rw [threeScalar q] at ha
  change mkN q f=0+mulN q (scalarN q 3) a at ha
  rw [scalarN_mul] at ha
  intro t
  have he:=congrArg (fun z:Normal q=>z.val t) ha
  change f t-f 0=0*(deltaI q t-deltaI q 0)+3*a.val t at he
  omega
theorem normalizedAugLift (f:Fin q→Int) (hq:q%3=1) (h:HallOdd.Eq3 (mkN q f) 0) (hAug:totalI (List.finRange q) f%3=0) : ∀t:Fin q,f t%3=0 := by
  have he:=normalizedEq3Raw q f h
  rw [totalIMod3] at hAug
  have hh:(fun t=>f t%3)=(fun _=>f 0%3):=funext he
  rw [hh,totalIConst,List.length_finRange,Int.mul_emod] at hAug
  have hqI:(Int.ofNat q)%3=1 := by
    have h := congrArg Int.ofNat (Nat.mod_add_div q 3)
    rw [hq] at h
    change 1+3*Int.ofNat (q/3)=Int.ofNat q at h
    omega
  simp only [hqI,Int.one_mul,Int.emod_emod] at hAug
  intro t; exact (he t).trans hAug
theorem fullSupportRaw (f:Fin q→Int) (h0:f 0=0) (hbin:∀ t,f t=0∨f t=1)
 (h:HallOdd.Eq3 (mkN q f) (-1)) : ∀t:Fin q,t≠0→f t=1 := by
  obtain ⟨a,ha⟩:=h
  rw [threeScalar q] at ha
  change mkN q f= -1+mulN q (scalarN q 3) a at ha
  rw [scalarN_mul] at ha
  intro t ht
  have he:=congrArg (fun b:Normal q=>b.val t) ha
  change f t-f 0= -(1*(deltaI q t-deltaI q 0))+3*a.val t at he
  simp [deltaI,h0,ht] at he
  rcases hbin t with hb|hb <;> omega
theorem fullSupportCard (B:List (Fin q)) (hn:B.Nodup) (hz:(0:Fin q)∉B) (hd:∀ t:Fin q,t∈B→-t∉B)
 (h:HallOdd.Eq3 (mkN q (fun t=>Int.ofNat (coeff B t+coeff B (-t)))) (-1)) : q=2*B.length+1 := by
  let f:=fun t:Fin q=>Int.ofNat (coeff B t+coeff B (-t))
  have h0:f 0=0 := by
    dsimp [f]; rw [show -(0:Fin q)=0 by grind only [],coeffIndicator B hn]; simp [hz]
  have hbin:∀ t,f t=0∨f t=1 := by
    intro t; dsimp [f]; rw [coeffIndicator B hn,coeffIndicator B hn]
    by_cases h1:t∈B
    · have h2:=hd t h1; simp [h1,h2]
    · by_cases h2:-t∈B <;> simp [h1,h2]
  have hf:=fullSupportRaw q f h0 hbin h
  have ha:∀t:Fin q,t∈symmetricX B := by
    intro t; apply (symmetricXMem B t).mpr
    by_cases ht:t=0
    · exact Or.inl ht
    · right; have he:=hf t ht
      dsimp [f] at he; rw [coeffIndicator B hn,coeffIndicator B hn] at he
      by_cases h1:t∈B
      · exact Or.inl h1
      · right; by_cases h2:-t∈B
        · exact h2
        · simp [h1,h2] at he
  have hp:=HallCount.permFromNodupMem (symmetricX B) (List.finRange q) (symmetricXNodup B hn hz hd) (List.nodup_finRange _) (by
    intro t; constructor
    · intro _; simp
    · intro _; exact ha t)
  have he:=hp.length_eq
  rw [symmetricXLength,List.length_finRange] at he
  exact he.symm
#print axioms totalIConst
#print axioms normalizedEq3Raw
#print axioms normalizedAugLift
#print axioms fullSupportRaw
#print axioms fullSupportCard
end HallNormalizedConv

namespace FourfoldOrderSplit
theorem bezoutFactors (bound a b:Nat) (hb:b≤bound) : ∃ g A B:Nat, a=g*A ∧ b=g*B ∧ ∃ u v:Int,(g:Int)=u*(a:Int)+v*(b:Int) := by
  induction bound generalizing a b with
  | zero =>
    have e:b=0:=by omega
    subst b
    exact ⟨a,1,0,by simp,by simp,1,0,by simp⟩
  | succ n ih =>
    by_cases hz:b=0
    · subst b; exact ⟨a,1,0,by simp,by simp,1,0,by simp⟩
    · have hlt:a%b<b:=Nat.mod_lt _ (by omega)
      obtain ⟨g,A,B,ha,hr,u,v,hg⟩:=ih b (a%b) (by omega)
      have hmul : b*(a/b)=g*A*(a/b) := congrArg (fun x:Nat=>x*(a/b)) ha
      have hA : a=g*(B+A*(a/b)) := by
        calc
          a = a%b+b*(a/b) := (Nat.mod_add_div a b).symm
          _ = g*B+g*A*(a/b) := by rw [←hr,←hmul]
          _ = _ := by rw [Nat.mul_add,Nat.mul_assoc]
      have eI := congrArg Int.ofNat (Nat.mod_add_div a b)
      change (Int.ofNat (a%b))+(Int.ofNat b)*(Int.ofNat (a/b))=Int.ofNat a at eI
      refine ⟨g,B+A*(a/b),A,hA,ha,v,u-v*(Int.ofNat (a/b)),?_⟩
      grind only []
theorem splitWitness (w x:Nat) (hw:0<w) (hx:0<x)
 (hprod:∃ c:Int,((x:Int)+1)*((x:Int)-1)=(w:Int)*c)
 (hnoper:¬∃ c:Int,(x:Int)-1=(w:Int)*c) :
 ∃ Q W A:Nat, 1<Q ∧ 0<W ∧ w=Q*W ∧ x+1=Q*A ∧ ∃ b:Int,(x:Int)-1=(W:Int)*b := by
  obtain ⟨Q,W,A,hW,hA,u,v,hg⟩:=bezoutFactors (x+1) w (x+1) (by omega)
  have hQ:0<Q := by
    by_cases h:Q=0
    · simp [h] at hW; omega
    · omega
  have hWp:0<W := by
    by_cases h:W=0
    · simp [h] at hW; omega
    · omega
  have hWI := congrArg Int.ofNat hW
  have hAI := congrArg Int.ofNat hA
  change (w:Int)=(Q:Int)*(W:Int) at hWI
  change (x:Int)+1=(Q:Int)*(A:Int) at hAI
  have hg':(Q:Int)*(1-(u*(W:Int)+v*(A:Int)))=0 := by grind only []
  have hqI:(Q:Int)≠0 := by omega
  have hBez:1=u*(W:Int)+v*(A:Int) := by
    rcases Int.mul_eq_zero.mp hg' with h|h
    · exact False.elim (hqI h)
    · omega
  obtain ⟨c,hc⟩:=hprod
  have heq:(Q:Int)*((A:Int)*((x:Int)-1)-(W:Int)*c)=0 := by grind only []
  have hAc:(A:Int)*((x:Int)-1)=(W:Int)*c := by
    rcases Int.mul_eq_zero.mp heq with h|h
    · exact False.elim (hqI h)
    · omega
  let b:=u*((x:Int)-1)+v*c
  have hb:(x:Int)-1=(W:Int)*b := by dsimp [b]; grind only []
  have hQgt:1<Q := by
    by_cases h:Q=1
    · have he:w=W:=by simpa [h] using hW
      rw [←he] at hb
      exact False.elim (hnoper ⟨b,hb⟩)
    · omega
  exact ⟨Q,W,A,hQgt,hWp,hW,hA,b,hb⟩
theorem pellSplitImpossible (Q W x:Nat) (T M:Int)
 (hQ:1<Q) (hW:0<W) (hOdd:Q%2=1)
 (hPlus:∃ a:Int,(x:Int)+1=(Q:Int)*a)
 (hMinus:∃ b:Int,(x:Int)-1=(W:Int)*b)
 (hPell:4*(Q:Int)*(W:Int)=T*T*M) (hDiv:∃ s:Int,T=(Q:Int)*s) : False := by
  obtain ⟨a,ha⟩:=hPlus
  obtain ⟨b,hb⟩:=hMinus
  obtain ⟨s,hs⟩:=hDiv
  let r:Int:=Int.ofNat (Q/2)
  have hr:(Q:Int)=2*r+1:=by dsimp [r]; omega
  have hqI:(Q:Int)≠0:=by omega
  have e:(Q:Int)*(4*(W:Int)-(Q:Int)*s*s*M)=0:=by grind only []
  have e':4*(W:Int)=(Q:Int)*s*s*M:=by
    rcases Int.mul_eq_zero.mp e with h|h
    · exact False.elim (hqI h)
    · omega
  let c:=((Q:Int)-4*r)*(W:Int)+r*r*s*s*M
  have hc:(W:Int)=(Q:Int)*c:=by
    dsimp [c]
    have hh:1=(Q:Int)*((Q:Int)-4*r)+4*r*r:=by grind only []
    have ee:=congrArg (fun t:Int=>t*(W:Int)) hh
    have ff:=congrArg (fun t:Int=>r*r*t) e'
    grind only []
  have h2:2=(Q:Int)*(a-c*b):=by grind only []
  have hm:=congrArg (fun z:Int=>z%(Q:Int)) h2
  have hmod:(2:Int)%(Q:Int)=2:=Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod] at hm
  simp at hm
#print axioms bezoutFactors
#print axioms splitWitness
#print axioms pellSplitImpossible
end FourfoldOrderSplit

namespace HallActualLift
open HallFrob FourfoldSums FourfoldStructural
variable (w:Nat) [NeZero w] [NeZero (3*w)]
def signedU (B:List (Fin w)) := B++B.map (fun x=>-x)
theorem signedUMem (B:List (Fin w)) (z:Fin w) : z∈signedU w B ↔ z∈B∨-z∈B := by
  simp only [signedU,List.mem_append,negListMem]
theorem actualFiberOne (B:List (Fin w)) (X:List (Fin (3*w))) (hn:B.Nodup) (h0:(0:Fin w)∉B)
 (hd:∀z∈B,-z∉B) (hc:∀z,coeff (X.map (Quotient3.proj w)) z=3*delta z+coeff B z+coeff B (-z))
 (g:Fin w) (hg:g∈signedU w B) : ∃ x, x∈X ∧ Quotient3.proj w x=g ∧ ∀ y∈X, Quotient3.proj w y=g→y=x := by
  have hmem := (signedUMem w B g).mp hg
  have hg0:g≠0:=by
    intro e; subst g
    rcases hmem with h|h
    · exact h0 h
    · have e : -(0:Fin w)=0:=by grind only []
      rw [e] at h
      exact h0 h
  have hcount:coeff (X.map (Quotient3.proj w)) g=1:=by
    rw [hc,coeffIndicator B hn,coeffIndicator B hn]
    unfold delta
    rcases hmem with h|h
    · simp [hg0,h,hd g h]
    · have hh:g∉B:=fun h'=>hd g h' h
      simp [hg0,h,hh]
  have hgmem:g∈X.map (Quotient3.proj w):=by
    by_cases he:g∈X.map (Quotient3.proj w)
    · exact he
    · have ez:=HallFrob.keyAbsent (X.map (Quotient3.proj w)) g (fun _=>1) he
      have e:coeff (X.map (Quotient3.proj w)) g=total (X.map (Quotient3.proj w)) (fun a=>if g=a then 1 else 0):=by
        unfold coeff; apply totalCongr;intro a; simp only [eq_comm]
      rw [e] at hcount
      rw [ez] at hcount
      omega
  obtain ⟨x,hx,hgx⟩:=List.mem_map.mp hgmem
  refine ⟨x,hx,hgx,?_⟩
  intro y hy hgy
  by_cases e:y=x
  · exact e
  · have ht:=tallyTwo (fun a:Fin (3*w)=>decide (Quotient3.proj w a=g)) X y x hy hx e (by simp [hgy]) (by simp [hgx])
    rw [coeffTally,Quotient3.tally_mapQ] at hcount
    omega
open HallLiftCRT
theorem labelAntisym (F:List (Fin (3*w))) (U:List (Fin w)) (L:Fin w→Fin (3*w))
 (hs:∀g∈U,-g∈U)
 (hl:∀g∈U,L g∈symmetricX (eraseZero F)∧Quotient3.proj w (L g)=g)
 (hu:∀x∈symmetricX (eraseZero F),∀g∈U,Quotient3.proj w x=g→x=L g) :
 ∀g∈U,rawColor w (L (-g))= -(rawColor w (L g)) := by
  intro g hg
  have h := hl g hg
  have hn : -L g∈symmetricX (eraseZero F) := (symmetricXNeg _ _).mp h.1
  have hp : Quotient3.proj w (-L g)= -g := by rw [Quotient3.proj_neg,h.2]
  rw [←hu (-L g) hn (-g) (hs g hg) hp,colorNeg]
theorem actualZeroTriangle (F:List (Fin (3*w))) (U:List (Fin w)) (L:Fin w→Fin (3*w))
 (hw:w%3=1) (hu:DifferenceUnique (fun x=>x∈F)) (h0:(0:Fin (3*w))∈F)
 (σ:Fin (3*w)→Fin (3*w)) (hc:∀x,x∈F→σ x∈F) (hz:∀x,x+σ x+σ (σ x)=0)
 (hr:∀x,rawColor w (σ x)=rawColor w x)
 (hU0:(0:Fin w)∉U)
 (hl:∀g∈U,L g∈symmetricX (eraseZero F)∧Quotient3.proj w (L g)=g) :
 ∀a∈U,∀b∈U,∀c∈U,a+b+c=0→rawColor w (L a)+rawColor w (L b)+rawColor w (L c)=0→rawColor w (L a)=rawColor w (L b)∧rawColor w (L a)=rawColor w (L c) := by
  have hN : ∀g∈U,L g≠0:=by
    intro g hg hh
    have he:Quotient3.proj w (L g)=g:=(hl g hg).2
    rw [hh,Quotient3.proj_zero] at he
    exact hU0 (by rw [he]; exact hg)
  have hF : ∀g∈U,L g∈F∨-L g∈F:=by
    intro g hg
    rcases (symmetricXMem _ _).mp (hl g hg).1 with he|he|he
    · exact False.elim (hN g hg he)
    · exact Or.inl ((eraseZeroMem _ _).mp he).1
    · exact Or.inr ((eraseZeroMem _ _).mp he).1
  intro a ha b hb c hc' hs hcol
  have hp:Quotient3.proj w (L a)+Quotient3.proj w (L b)+Quotient3.proj w (L c)=0:=by rw [(hl a ha).2,(hl b hb).2,(hl c hc').2];exact hs
  have hsum: L a+L b+L c=0 := (triangleLift w hw _ _ _ hp).mpr hcol
  have h:=HallLiftActual.signedLiftLabels (fun x=>x∈F) hu h0 σ hc hz (rawColor w) hr (colorNeg w) (L a) (L b) (L c) (hN a ha) (hN b hb) (hN c hc') (hF a ha) (hF b hb) (hF c hc') hsum
  exact ⟨h.1,h.1.trans h.2⟩
#print axioms signedUMem
#print axioms actualFiberOne
#print axioms labelAntisym
#print axioms actualZeroTriangle
end HallActualLift

namespace HallLiftCRT
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem colorMul (x y:Fin (3*w)) : rawColor w (x*y)=rawColor w x*rawColor w y := by
  apply Fin.ext
  simp only [rawColor,Fin.val_mul]
  change ((x.val*y.val)%(3*w))%3=((x.val%3)*(y.val%3))%3
  rw [Nat.mod_mod_of_dvd _ (show 3∣3*w from ⟨w,rfl⟩)]
  exact Nat.mul_mod _ _ _
theorem colorHall (k:Nat) (hk:k%3=1) (x:Fin (3*w)) : rawColor w (Fin.ofNat (3*w) k*x)=rawColor w x := by
  rw [colorMul]
  have e:rawColor w (Fin.ofNat (3*w) k)=1:=by
    apply Fin.ext
    change (k%(3*w))%3=1
    rw [Nat.mod_mod_of_dvd _ (show 3∣3*w from ⟨w,rfl⟩),hk]
  rw [e]
  grind only []
#print axioms colorMul
#print axioms colorHall
end HallLiftCRT

namespace HallNormalizedConv
variable (n q:Nat) [NeZero n] [NeZero q]
theorem weightedConvPairs (π:Fin n→Fin q) (u v r:Fin n→Int) (t:Fin q) :
 projI n q π (fun x=>convI n u v x*r x) t = totalI (List.finRange n) (fun a=>totalI (List.finRange n) (fun b=>if π (a+b)=t then u a*v b*r (a+b) else 0)) := by
  calc
    _=totalI (List.finRange n) (fun s=>totalI (List.finRange n) (fun a=>totalI (List.finRange n) (fun b=>if a+b=s then (if π s=t then u a*v b*r s else 0) else 0))) := by
      unfold projI; apply totalICongr; intro s
      change (if π s=t then convI n u v s*r s else 0)=_
      rw [convIDouble]
      by_cases h:π s=t
      · simp only [h,if_true]; rw [←totalIMulRight]; apply totalICongr; intro a; rw [←totalIMulRight]; apply totalICongr; intro b; by_cases e:a+b=s <;> simp [e]
      · simp only [h,if_false,ite_self,totalIZero]
    _=totalI (List.finRange n) (fun a=>totalI (List.finRange n) (fun b=>totalI (List.finRange n) (fun s=>if a+b=s then (if π s=t then u a*v b*r s else 0) else 0))) := by
      rw [totalISwap]; apply totalICongr; intro a; rw [totalISwap]
    _=_ := by
      apply totalICongr; intro a; apply totalICongr; intro b
      have e : (fun s:Fin n=>if a+b=s then (if π s=t then u a*v b*r s else 0) else 0)=(fun s=>if s=a+b then (if π s=t then u a*v b*r s else 0) else 0) := by
        funext s
        have h : a+b=s ↔ s=a+b := eq_comm
        simp only [h]
      rw [e,totalIOne (List.finRange n) (a+b) (fun s=>if π s=t then u a*v b*r s else 0) (List.nodup_finRange _) (by simp)]
theorem totalIModCongr (xs:List α) (f g:α→Int) (h:∀a,f a%3=g a%3) : totalI xs f%3=totalI xs g%3 := by
  calc
    _=totalI xs (fun x=>f x%3)%3 := totalIMod3 xs f
    _=totalI xs (fun x=>g x%3)%3 := by rw [show (fun x=>f x%3)=(fun x=>g x%3) from funext h]
    _=_ := (totalIMod3 xs g).symm
theorem weightedDoubleProj (π:Fin n→Fin q) (f inv:Fin n→Fin n) (g j:Fin q→Fin q)
 (hfi:∀x,f (inv x)=x) (hif:∀x,inv (f x)=x) (hjg:∀x,j (g x)=x) (hgj:∀x,g (j x)=x) (hc:∀x,π (f x)=g (π x)) (u r:Fin n→Int) (t:Fin q) :
 projI n q π (fun x=>u (inv x)*r x) t=projI n q π (fun x=>u x*r (f x)) (j t) := by
  unfold projI
  rw [←totalIReindex (List.finRange n) (List.nodup_finRange _) (fun _=>by simp) f inv hif hfi (fun a=>if π a=t then u (inv a)*r a else 0)]
  apply totalICongr; intro a
  rw [hc,hif]
  have he:g (π a)=t ↔ π a=j t := by
    constructor
    · intro h; have h':=congrArg j h; simpa only [hjg] using h'
    · intro h; rw [h,hgj]
  simp only [he]
#print axioms weightedConvPairs
#print axioms totalIModCongr
#print axioms weightedDoubleProj
end HallNormalizedConv
namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem mkN_eq3 (f g:Fin q→Int) (h:∀t,f t%3=g t%3) : HallOdd.Eq3 (mkN q f) (mkN q g) := by
  let a:=fun t=> (f t-g t)/3
  have he : f=(fun t=>g t+3*a t) := by
    funext t; dsimp [a]; have ht:=h t; omega
  refine ⟨mkN q a,?_⟩
  rw [he,mkN_add,mkN_scaleI,←threeScalar]
#print axioms mkN_eq3
end HallNormalizedConv

namespace HallLiftActual
open FourfoldStructural
variable {R:Type} [Lean.Grind.CommRing R]
theorem signedOrbitPair (F:R→Prop) (hU:DifferenceUnique F) (h0:F 0) (σ:R→R)
  (hc:∀ x,F x→F (σ x)) (hz:∀ x,x+σ x+σ (σ x)=0) (hn:∀x,σ (-x)= -(σ x))
  (a b c:R) (ha:a≠0) (hb:b≠0) (hc0:c≠0)
  (pa:F a∨F (-a)) (pb:F b∨F (-b)) (pc:F c∨F (-c)) (h:a+b+c=0) :
  (a=σ c∧b=σ (σ c))∨(a=σ (σ c)∧b=σ c) := by
  rcases pa with pa|pa <;> rcases pb with pb|pb <;> rcases pc with pc|pc
  · exact positiveOrbit F hU σ hc hz c a b pc pa pb (by grind only [])
  · exact False.elim (noMixed F hU h0 a b (-c) pa pb pc ha hb (by grind only []))
  · exact False.elim (noMixed F hU h0 a c (-b) pa pc pb ha hc0 (by grind only []))
  · exact False.elim (noMixed F hU h0 (-b) (-c) a pb pc pa (by grind only []) (by grind only []) (by grind only []))
  · exact False.elim (noMixed F hU h0 b c (-a) pb pc pa hb hc0 (by grind only []))
  · exact False.elim (noMixed F hU h0 (-a) (-c) b pa pc pb (by grind only []) (by grind only []) (by grind only []))
  · exact False.elim (noMixed F hU h0 (-a) (-b) c pa pb pc (by grind only []) (by grind only []) (by grind only []))
  · have hh:=positiveOrbit F hU σ hc hz (-c) (-a) (-b) pc pa pb (by grind only [])
    simp only [hn] at hh
    rcases hh with h1|h2
    · exact Or.inl ⟨by grind only [],by grind only []⟩
    · exact Or.inr ⟨by grind only [],by grind only []⟩
#print axioms signedOrbitPair
end HallLiftActual

namespace HallIncidence
open FourfoldStructural HallFrob FourfoldSums
variable {R:Type} [Lean.Grind.CommRing R] [DecidableEq R]
theorem pairTwoOrbit (U:List R) (hn:U.Nodup) (P:R→R→Bool) (u v:R) (hu:u∈U) (hv:v∈U) (hne:u≠v)
    (h:∀ a∈U,∀ b∈U,P a b=true↔(a=u∧b=v)∨(a=v∧b=u)) : pairTally P U U=2 := by
  rw [pairAsTotal]
  have he : total U (fun a=>total U (fun b=>if P a b then 1 else 0))=total U (fun a=>(if a=u then 1 else 0)+(if a=v then 1 else 0)) := by
    apply totalCongrMemN
    intro a ha
    by_cases h1:a=u
    · subst a
      rw [show total U (fun b=>if P u b then 1 else 0)=coeff U v from by
        unfold coeff
        apply totalCongrMemN; intro b hb
        have hh:=h u hu b hb
        simp [hne] at hh
        by_cases e:b=v <;> simp [e] at hh ⊢ <;> simp [hh]]
      simp [coeffIndicator U hn v,hv,hne]
    · by_cases h2:a=v
      · subst a
        rw [show total U (fun b=>if P v b then 1 else 0)=coeff U u from by
          unfold coeff
          apply totalCongrMemN; intro b hb
          have hh:=h v hv b hb
          simp [h1] at hh
          by_cases e:b=u <;> simp [e] at hh ⊢ <;> simp [hh]]
        simp [coeffIndicator U hn u,hu,h1]
      · have hFalse : total U (fun b=>if P a b then 1 else 0)=total U (fun _=>0) := by
          apply totalCongrMemN; intro b hb
          have hh:=h a ha b hb
          simp [h1,h2] at hh
          simp [hh]
        rw [hFalse,totalZero]
        simp [h1,h2]
  rw [he,totalAdd]
  change coeff U u+coeff U v=2
  simp [coeffIndicator U hn u,coeffIndicator U hn v,hu,hv]
#print axioms pairTwoOrbit
end HallIncidence

namespace HallIncidence
open FourfoldSums HallLiftActual
variable {R S:Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S] [DecidableEq R]
theorem liftRowsTwo (U:List R) (hn:U.Nodup) (hneg:∀g∈U,-g∈U) (r:R→Fin 3) (L:R→S) (σ:S→S)
 (hσ:∀ c∈U,∃ u v:R,u∈U∧v∈U∧u≠v∧u+v+c=0∧L u=σ (L c)∧L v=σ (σ (L c)))
 (hzero:∀ c∈U,L c+σ (L c)+σ (σ (L c))=0)
 (hCRT:∀ a∈U,∀ b∈U,∀ c∈U,a+b+c=0→(L a+L b+L c=0↔r a+r b+r c=0))
 (hUnique:∀ a∈U,∀ b∈U,L a=L b→a=b)
 (hOrb:∀ a∈U,∀ b∈U,∀ c∈U,L a+L b+L c=0→(L a=σ (L c)∧L b=σ (σ (L c)))∨(L a=σ (σ (L c))∧L b=σ (L c))) :
 ∀g∈U,pairTally (liftP r g) U U=2 := by
  intro g hg
  have hc:=hneg g hg
  obtain ⟨u,v,hu,hv,hne,hs,huL,hvL⟩:=hσ (-g) hc
  apply pairTwoOrbit U hn (liftP r g) u v hu hv hne
  intro a ha b hb
  simp only [liftP,decide_eq_true_eq]
  constructor
  · rintro ⟨hsum,hcolor⟩
    have hsum0:a+b+(-g)=0:=by grind only []
    have H: L a+L b+L (-g)=0:=(hCRT a ha b hb (-g) hc hsum0).mpr hcolor
    rcases hOrb a ha b hb (-g) hc H with e|e
    · exact Or.inl ⟨hUnique a ha u hu (e.1.trans huL.symm),hUnique b hb v hv (e.2.trans hvL.symm)⟩
    · exact Or.inr ⟨hUnique a ha v hv (e.1.trans hvL.symm),hUnique b hb u hu (e.2.trans huL.symm)⟩
  · rintro (⟨ea,eb⟩|⟨ea,eb⟩)
    · rw [ea,eb]
      refine ⟨by grind only [],(hCRT u hu v hv (-g) hc hs).mp ?_⟩
      rw [huL,hvL]; have h:=hzero (-g) hc; grind only []
    · rw [ea,eb]
      have hs':v+u+(-g)=0:=by grind only []
      refine ⟨by grind only [],(hCRT v hv u hu (-g) hc hs').mp ?_⟩
      rw [huL,hvL]; have h:=hzero (-g) hc; grind only []
#print axioms liftRowsTwo
end HallIncidence

namespace HallIncidence
open FourfoldStructural FourfoldSums HallFrob Quotient3
variable (w:Nat) [NeZero w]
theorem majEven (U:List (Fin w)) (r:Fin w→Fin 3) (g:Fin w) : ∃ n:Nat,pairTally (majP r g) U U=2*n := by
  let L : Fin w→Fin w→Bool:=fun a b=>decide (a+b=g ∧ r a≠r b ∧ a.val<b.val)
  let R : Fin w→Fin w→Bool:=fun a b=>decide (a+b=g ∧ r a≠r b ∧ b.val<a.val)
  have hpart:=pairAdd3Mem (majP r g) L R (fun _ _=>false) U U (by
    intro a ha b hb
    by_cases h:a+b=g
    · by_cases hn:r a≠r b
      · have hne:a.val≠b.val:=by intro e; exact hn (congrArg r (Fin.ext e))
        by_cases hlt:a.val<b.val
        · have hgt:¬b.val<a.val:=by omega
          simp [bitNat,L,R,majP,h,hn,hlt,hgt]
        · have hgt:b.val<a.val:=by omega
          simp [bitNat,L,R,majP,h,hn,hlt,hgt]
      · simp [bitNat,L,R,majP,h,hn]
    · simp [bitNat,L,R,majP,h])
  have hzero:pairTally (fun _ _=>false) U U=0:=by rw [pairAsTotal]; simp [totalZero]
  rw [hzero] at hpart
  have he:pairTally L U U=pairTally R U U:=by
    rw [pairAsTotal,pairAsTotal,totalSwap]
    apply totalCongr; intro a; apply totalCongr; intro b
    have hsum:b+a=g↔a+b=g:=by grind only []
    have hneq:r b≠r a↔r a≠r b:=by exact ⟨Ne.symm,Ne.symm⟩
    simp only [L,R,hsum,hneq]
  exact ⟨pairTally L U U,by omega⟩
#print axioms majEven
end HallIncidence

namespace HallLayerBridge
open HallThreeDescent HallOdd HallQuadraticPair
variable {R:Type} [Lean.Grind.CommRing R]
theorem cubeMinusReduced
 (rad:∀ x:R,(∃ y,x*x=three*y)→∃ y,x=three*y)
 (cancel:∀ x y:R,three*x=three*y→x=y)
 (sep:∀ x:R,(∀ n,∃ y,x=pow3 n*y)→x=0)
 (a aa:R) (h:a*a*a+aa*aa*aa=0):a+aa=0 := by
  let z:=a+aa
  have hz:z*(a*a-a*aa+aa*aa)=0:=by dsimp [z]; grind only []
  have hq:(a*z)*(a*z)-(a*z)*(aa*z)+(aa*z)*(aa*z)=0 := by
    calc
      _ = z*(z*(a*a-a*aa+aa*aa)) := by grind only []
      _ = 0 := by rw [hz]; grind only []
  obtain ⟨ha,hb⟩:=quadraticZero rad cancel sep (a*z) (aa*z) hq
  have hzz:z*z-z*0+0*0=0:=by dsimp [z] at ha hb ⊢; grind only []
  exact (quadraticZero rad cancel sep z 0 hzz).1
theorem oddLayersEqual
 (rad:∀ x:R,(∃ y,x*x=three*y)→∃ y,x=three*y)
 (cancel:∀ x y:R,three*x=three*y→x=y)
 (sep:∀ x:R,(∀ n,∃ y,x=pow3 n*y)→x=0)
 (a aa b bb c cc:R) (hc:c+aa=0) (hcc:a+cc=0)
 (h:b*aa+c*bb+a*cc=0) (hbar:bb*a+cc*b+aa*c=0):a=c := by
  have h1:a*a=aa*(b-bb):=by grind only []
  have h2:aa*aa=a*(bb-b):=by grind only []
  have h3:a*a*a=(a*aa)*(b-bb):=by calc
    _=a*(a*a):=by grind only []
    _=a*(aa*(b-bb)):=by rw [h1]
    _=_:=by grind only []
  have h4:aa*aa*aa=(a*aa)*(bb-b):=by calc
    _=aa*(aa*aa):=by grind only []
    _=aa*(a*(bb-b)):=by rw [h2]
    _=_:=by grind only []
  have h5:a*a*a+aa*aa*aa=0:=by rw [h3,h4]; grind only []
  have h6:=cubeMinusReduced rad cancel sep a aa h5
  grind only []
def Unit3 (a:R):Prop:=∃ i:R,Eq3 (a*i) 1
theorem unit3Congr {a b:R} (h:Eq3 a b) (u:Unit3 a):Unit3 b := by
  obtain ⟨i,hi⟩:=u; exact ⟨i,trans3 (symm3 (mul3 h (refl3 i))) hi⟩
theorem unit3Mul {a b:R} (u:Unit3 a) (v:Unit3 b):Unit3 (a*b) := by
  obtain ⟨i,hi⟩:=u; obtain ⟨j,hj⟩:=v
  refine ⟨i*j,?_⟩
  have h:=mul3 hi hj
  simpa only [show (a*i)*(b*j)=a*b*(i*j) by grind only [],show (1:R)*1=1 by grind only []] using h
theorem unit3Factor (a b:R) (h:Unit3 (a*b)):Unit3 a := by
  obtain ⟨i,hi⟩:=h
  refine ⟨b*i,?_⟩
  simpa only [show a*b*i=a*(b*i) by grind only []] using hi
theorem iterZero (x:R) (n:Nat):HallSecant.iter 0 x n=rIter x n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [HallSecant.iter,HallSecant.step,rIter,ih]; grind only []
theorem rIterOne (n:Nat):rIter (1:R) (n+1)= -1 := by
  induction n with
  | zero=>change -(1*1:R)= -1; grind only []
  | succ n ih=>rw [rIter,ih]; grind only []
theorem periodicMinusOneUnit (x:R) (n:Nat) (hp:Eq3 (rIter x (n+1)) x):Unit3 (x-1) := by
  have h:=HallSecant.secantIdentity (0:R) x 1 (n+1)
  rw [iterZero,iterZero,rIterOne] at h
  obtain ⟨v,hv⟩:=hp
  let s:=HallSecant.secant (0:R) x 1 (n+1)
  refine ⟨1-s,-1-v,?_⟩
  unfold s three at *
  grind only []
theorem ringCommIso (a b:R):a*b=b*a := by grind only []
theorem evenLayersEqual
 (tf:∀ x:R,three*x=0→x=0) (sep:∀ x:R,(∀ n,∃ y,x=pow3 n*y)→x=0)
 (a aa b bb c cc:R) (hi:a-aa=c-cc)
 (h:b*aa+c*bb+a*cc=0) (hbar:bb*a+cc*b+aa*c=0)
 (hNorm:Eq3 ((a+b+c)*(aa+bb+cc)) 1)
 (hUnit:Unit3 (a+b+c+(aa+bb+cc)-1))
 (hMinus:Unit3 (a+b+c+(aa+bb+cc)-1-1)) : a=c := by
  let beta:=a+b+c; let betabar:=aa+bb+cc
  let x:=beta+betabar-1
  change Eq3 (beta*betabar) 1 at hNorm
  change Unit3 x at hUnit
  change Unit3 (x-1) at hMinus
  have huBeta:Unit3 beta:=⟨betabar,hNorm⟩
  obtain ⟨e,he⟩:=hNorm
  have hp:Eq3 ((beta+1)*(beta+1)) (beta*x) := by
    refine ⟨beta-e,?_⟩; unfold x three at *; grind only []
  have hm:Eq3 ((beta-1)*(beta-1)) (beta*(x-1)) := by
    refine ⟨-e,?_⟩; unfold x three at *; grind only []
  have hpu:=unit3Factor (beta+1) (beta+1) (unit3Congr (symm3 hp) (unit3Mul huBeta hUnit))
  have hmu:=unit3Factor (beta-1) (beta-1) (unit3Congr (symm3 hm) (unit3Mul huBeta hMinus))
  let bracket:=beta-betabar-three*(a-aa)
  have hB:Eq3 (bracket*beta) ((beta-1)*(beta+1)):=by
    refine ⟨-e-beta*(a-aa),?_⟩; unfold bracket; grind only []
  obtain ⟨i,v,hiv⟩:=unit3Factor bracket beta (unit3Congr (symm3 hB) (unit3Mul hmu hpu))
  change bracket*i=1+three*v at hiv
  have hComm : i*bracket=bracket*i:=ringCommIso i bracket
  have hreg:=HallRegular.regularModThree bracket tf sep ⟨i,v,hComm.trans hiv⟩
  have hd:aa-cc=a-c:=by grind only []
  have hz:(a-c)*((b-bb)-(c-cc))=0:=by
    calc
      _=(aa-cc)*b-(a-c)*bb+(a-c)*cc-(aa-cc)*c:=by rw [hd]; grind only []
      _=(b*aa+c*bb+a*cc)-(bb*a+cc*b+aa*c):=by grind only []
      _=0:=by rw [h,hbar]; grind only []
  have hbr:bracket=(b-bb)-(c-cc):=by
    unfold bracket beta betabar three
    clear h hbar hp hm he hB hiv hz hreg
    grind only []
  have hz2:bracket*(a-c)=0:=by
    rw [hbr]
    have eq:((b-bb)-(c-cc))*(a-c)=(a-c)*((b-bb)-(c-cc)):=by
      clear h hbar hi hp hm he hB hiv hreg
      grind only []
    exact eq.trans hz
  have hz3:=hreg (a-c) hz2
  clear h hbar hp hm he hB hiv hreg
  grind only []
#print axioms cubeMinusReduced
#print axioms oddLayersEqual
#print axioms unit3Congr
#print axioms unit3Mul
#print axioms unit3Factor
#print axioms iterZero
#print axioms rIterOne
#print axioms periodicMinusOneUnit
#print axioms evenLayersEqual
end HallLayerBridge

namespace HallLayerBridge
open HallQuadraticPair HallOdd HallThreeDescent
variable {R:Type} [Lean.Grind.CommRing R]
def alphaPlus (a aa b bb c cc:R):R×R := (b+bb-1-(a+cc),(c+aa)-(a+cc))
def alphaMinus (a aa b bb c cc:R):R×R := (b+bb-1-(c+aa),(a+cc)-(c+aa))
def alphaZero (a aa b bb c cc:R):R×R := (a+b+c+(aa+bb+cc)-1,0)
theorem alphaPlusResidue (a aa b bb c cc:R):Eq3 (pSum (alphaPlus a aa b bb c cc)) (pSum (alphaZero a aa b bb c cc)):=by refine ⟨-(a+cc),?_⟩; unfold pSum alphaPlus alphaZero three; grind only []
theorem alphaMinusResidue (a aa b bb c cc:R):Eq3 (pSum (alphaMinus a aa b bb c cc)) (pSum (alphaZero a aa b bb c cc)):=by refine ⟨-(c+aa),?_⟩; unfold pSum alphaMinus alphaZero three; grind only []
theorem oddAlphaLayers (cancel:∀ x y:R,three*x=three*y→x=y) (sep:∀ x:R,(∀ n,∃ y,x=pow3 n*y)→x=0)
 (a aa b bb c cc C i:R) (n:Nat) (hn:n%2=1) (hC:Eq3 (pSum (C,0)) 0)
 (hu:Eq3 (pSum (alphaZero a aa b bb c cc)*i) 1)
 (hp:pIter (C,0) (alphaPlus a aa b bb c cc) n=alphaPlus a aa b bb c cc)
 (hz:pIter (C,0) (alphaZero a aa b bb c cc) n=alphaZero a aa b bb c cc) : c+aa=0 ∧ a+cc=0 := by
  have hs:=alphaPlusResidue a aa b bb c cc
  have hu':=trans3 (mul3 hs (refl3 i)) hu
  have he:=pOddFixedEqual cancel sep (C,0) _ _ i n hC hs hu' hn hp hz
  have h1:=congrArg Prod.fst he; have h2:=congrArg Prod.snd he
  unfold alphaPlus alphaZero at h1 h2
  have ht:three*(a+cc)=three*0:=by unfold three; grind only []
  have h3:=cancel _ _ ht
  constructor <;> grind only []
theorem evenAlphaLayers (cancel:∀ x y:R,three*x=three*y→x=y) (sep:∀ x:R,(∀ n,∃ y,x=pow3 n*y)→x=0)
 (a aa b bb c cc C i:R) (n:Nat) (hn:n%2=0) (hC:Eq3 (pSum (C,0)) 0)
 (hu:Eq3 (pSum (alphaZero a aa b bb c cc)*i) 1)
 (hp:pIter (C,0) (alphaPlus a aa b bb c cc) n=alphaMinus a aa b bb c cc)
 (hm:pIter (C,0) (alphaMinus a aa b bb c cc) n=alphaPlus a aa b bb c cc):a-aa=c-cc := by
  have hs:=alphaPlusResidue a aa b bb c cc
  have ht:=alphaMinusResidue a aa b bb c cc
  have hu':=trans3 (mul3 hs (refl3 i)) hu
  have he:=pEvenSwapEqual cancel sep (C,0) _ _ i n hC (trans3 hs (symm3 ht)) hu' hn hp hm
  have h1:=congrArg Prod.fst he
  unfold alphaPlus alphaMinus at h1
  grind only []
theorem scalarIterMod (C x:R) (hc:Eq3 C 0) (n:Nat):Eq3 (HallSecant.iter C x n) (rIter x n):=by
  induction n with
  | zero=>exact refl3 _
  | succ n ih=>
    rw [HallSecant.iter,HallSecant.step,rIter]
    have h:=add3 hc (neg3 (mul3 ih ih))
    simpa only [show ∀ a b:R,a+(-b)=a-b by intros; grind only [],show ∀ a:R,0-a= -a by intros; grind only []] using h
theorem projectedPeriodicUnitMinus (C x:R) (hc:Eq3 C 0) (n:Nat) (hp:HallSecant.iter C x (n+1)=x):Unit3 (x-1):=by
  have h:=scalarIterMod C x hc (n+1)
  rw [hp] at h
  exact periodicMinusOneUnit x n (symm3 h)
#print axioms alphaPlusResidue
#print axioms alphaMinusResidue
#print axioms oddAlphaLayers
#print axioms evenAlphaLayers
#print axioms scalarIterMod
#print axioms projectedPeriodicUnitMinus
end HallLayerBridge

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem layerCardDiv (f g:Fin q→Int) (h:mkN q f=mkN q g) (T:Int)
 (hT:totalI (List.finRange q) f-totalI (List.finRange q) g=T) : ∃ u:Int,T=(q:Int)*u := by
  have he:∀t:Fin q,f t-g t=f 0-g 0:=by
    intro t
    have h' := congrArg (fun z:Normal q=>z.val t) h
    change f t-f 0=g t-g 0 at h'
    omega
  have hs:totalI (List.finRange q) f-totalI (List.finRange q) g=Int.ofNat q*(f 0-g 0):=by
    rw [←totalISub]
    have e:(fun t=>f t-g t)=(fun _=>f 0-g 0):=funext he
    rw [e,totalIConst,List.length_finRange]
  exact ⟨f 0-g 0,hT.symm.trans hs⟩
#print axioms layerCardDiv
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob FourfoldOrderSplit
variable (w:Nat) [NeZero w]
theorem leastDoublePeriod (hw:w%2=1) : ∃ n:Nat,0<n ∧ (∀x:Fin w,HallPeriod.iter doubleIdx n x=x) ∧ (∀r,0<r→r<n→HallPeriod.iter (doubleIdx : Fin w→Fin w) r 1≠1) := by
  obtain ⟨j,hj⟩:=inverseTwoFin w hw
  have hi:=doubleMulInverse j hj
  have hinj:Function.Injective (doubleIdx : Fin w→Fin w) := by
    intro a b h; have e:=congrArg (fun x=>j*x) h; simpa only [hi.2] using e
  let f : Fin w→Fin w := fun x=>(2:Fin w)*x
  have hf : f=doubleIdx := by funext x; unfold f doubleIdx; grind only []
  obtain ⟨N,hN,hp⟩:=finiteMulPeriod w (2:Fin w) (by rw [show (fun x:Fin w=> (2:Fin w)*x)=doubleIdx from hf]; exact hinj)
  change ∀x:Fin w,HallPeriod.iter f N x=x at hp
  obtain ⟨n,hn,_,hper,hmin⟩:=HallPeriod.boundedMin (fun r=>HallPeriod.iter f r 1=1) N ⟨N,hN,by omega,hp 1⟩
  refine ⟨n,hn,?_,?_⟩
  · intro x; rw [←hf]; change HallPeriod.iter (fun x:Fin w=>(2:Fin w)*x) n x=x
    rw [iterMulFin w (2:Fin w) x n]
    change HallPeriod.iter (fun x:Fin w=>(2:Fin w)*x) n 1=1 at hper
    rw [hper]; grind only []
  · rw [←hf]; exact hmin
theorem evenLeastDoubleSplit (hw:1<w) (n:Nat) (hn:0<n) (heven:n%2=0)
 (hper:∀x:Fin w,HallPeriod.iter doubleIdx n x=x)
 (hmin:∀r,0<r→r<n→HallPeriod.iter (doubleIdx : Fin w→Fin w) r 1≠1) :
 let m:=n/2
 let a:=HallPeriod.iter (doubleIdx : Fin w→Fin w) m 1
 ∃ Q W A:Nat,1<Q ∧ 0<W ∧ w=Q*W ∧ a.val+1=Q*A ∧ ∃ b:Int,(a.val:Int)-1=(W:Int)*b := by
  let m:=n/2
  let a:=HallPeriod.iter (doubleIdx : Fin w→Fin w) m 1
  have hm:0<m:=by dsimp [m]; omega
  have hmn:m<n:=by dsimp [m]; omega
  have hnn:n=m+m:=by dsimp [m]; omega
  have hne:a≠1:=hmin m hm hmn
  have hmul (t:Fin w) : HallPeriod.iter (doubleIdx:Fin w→Fin w) m t=a*t := by
    have hf:(doubleIdx:Fin w→Fin w)=(fun x=>(2:Fin w)*x):=by funext x; unfold doubleIdx; grind only []
    rw [hf,iterMulFin w]
    change (HallPeriod.iter (fun x:Fin w=>(2:Fin w)*x) m 1)*t= a*t
    dsimp [a]
    rw [hf]
  have hsq:a*a=1:=by
    have h:=hper 1
    rw [hnn,HallPeriod.iterAdd] at h
    change HallPeriod.iter doubleIdx m a=1 at h
    rwa [hmul] at h
  have ha0:0<a.val:=by
    by_cases h:a.val=0
    · have h0:a=0:=Fin.ext h
      rw [h0] at hsq
      have h01:(0:Fin w)=1:=by grind only []
      have e:=congrArg Fin.val h01
      change 0=1%w at e
      rw [Nat.mod_eq_of_lt hw] at e
      omega
    · omega
  have ha1:a.val≠1:=by
    intro e; apply hne; apply Fin.ext
    change a.val=1%w
    rw [Nat.mod_eq_of_lt hw,e]
  have hmod:(a.val*a.val)%w=1:=by
    have h:=congrArg Fin.val hsq
    simp only [Fin.val_mul] at h
    change (a.val*a.val)%w=1%w at h
    rwa [Nat.mod_eq_of_lt hw] at h
  have e:=Nat.mod_add_div (a.val*a.val) w
  rw [hmod] at e
  have eI:(a.val:Int)*(a.val:Int)=1+(w:Int)*((a.val*a.val)/w:Nat):=(congrArg Int.ofNat e).symm
  have hprod:∃ c:Int,((a.val:Int)+1)*((a.val:Int)-1)=(w:Int)*c:=by
    refine ⟨((a.val*a.val)/w:Nat),?_⟩
    grind only []
  have hnoper:¬∃ c:Int,(a.val:Int)-1=(w:Int)*c:=by
    rintro ⟨c,hc⟩
    have e:=congrArg (fun x:Int=>x%(w:Int)) hc
    have haLt:=a.isLt
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    simp at e
    omega
  exact splitWitness w a.val (by omega) ha0 hprod hnoper
theorem oddLeastDoubleIfSplitDiv (hw:1<w) (hwodd:w%2=1) (T M:Int) (hP:4*(w:Int)=T*T*M)
 (n:Nat) (hn:0<n) (hper:∀x:Fin w,HallPeriod.iter doubleIdx n x=x)
 (hmin:∀r,0<r→r<n→HallPeriod.iter (doubleIdx:Fin w→Fin w) r 1≠1)
 (hdiv:∀ Q W A:Nat,1<Q→0<W→w=Q*W→(HallPeriod.iter (doubleIdx:Fin w→Fin w) (n/2) 1).val+1=Q*A→(∃ b:Int,((HallPeriod.iter (doubleIdx:Fin w→Fin w) (n/2) 1).val:Int)-1=(W:Int)*b)→∃u:Int,T=(Q:Int)*u) : n%2=1 := by
  by_cases h:n%2=1
  · exact h
  have he:n%2=0:=by omega
  obtain ⟨Q,W,A,hQ,hW,hww,hplus,hminus⟩:=evenLeastDoubleSplit w hw n hn he hper hmin
  let a:=HallPeriod.iter (doubleIdx:Fin w→Fin w) (n/2) 1
  change a.val+1=Q*A at hplus
  change ∃ b:Int,(a.val:Int)-1=(W:Int)*b at hminus
  have hQodd:Q%2=1:=by
    by_cases hQe:Q%2=0
    · have e:=hwodd; rw [hww,Nat.mul_mod,hQe,Nat.zero_mul,Nat.zero_mod] at e; omega
    · omega
  have hPI:4*(Q:Int)*(W:Int)=T*T*M:=by
    have e:(w:Int)=(Q:Int)*(W:Int):=congrArg Int.ofNat hww
    rw [e] at hP; grind only []
  have hplusI:(a.val:Int)+1=(Q:Int)*(A:Int):=congrArg Int.ofNat hplus
  exact False.elim (pellSplitImpossible Q W a.val T M hQ hW hQodd ⟨A,hplusI⟩ hminus hPI (hdiv Q W A hQ hW hww hplus hminus))
variable (q:Nat) [NeZero q]
theorem modProj_iterDouble (hd:q∣w) (n:Nat) (x:Fin w) : modProj w q (HallPeriod.iter doubleIdx n x)=HallPeriod.iter doubleIdx n (modProj w q x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [HallPeriod.iter,doubleIdx,modProj_add w q hd,ih]
theorem modProj_mul (hd:q∣w) (a b:Fin w):modProj w q (a*b)=modProj w q a*modProj w q b:=by
  apply Fin.ext
  simp only [modProj,Fin.val_mul]
  change ((a.val*b.val)%w)%q=((a.val%q)*(b.val%q))%q
  rw [Nat.mod_mod_of_dvd _ hd]
  exact Nat.mul_mod _ _ _
theorem modProj_one (hd:q∣w):modProj w q (1:Fin w)=(1:Fin q):=by
  apply Fin.ext
  change (1%w)%q=1%q
  exact Nat.mod_mod_of_dvd _ hd
theorem modProj_halfNeg (hd:q∣w) (m A:Nat) (hPlus:(HallPeriod.iter (doubleIdx:Fin w→Fin w) m 1).val+1=q*A) : ∀t:Fin q,HallPeriod.iter doubleIdx m t= -t:=by
  let a:=HallPeriod.iter (doubleIdx:Fin w→Fin w) m 1
  have hp:modProj w q a+1=0:=by
    apply Fin.ext
    change ((a.val%q)+(1%q))%q=0
    rw [←Nat.add_mod,hPlus]
    simp
  have hneg:modProj w q a= -(1:Fin q):=by grind only []
  intro t
  obtain ⟨x,hx⟩:=modProj_onto w q (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne w)) hd) t
  rw [←hx,←modProj_iterDouble w q hd]
  have hmul:HallPeriod.iter (doubleIdx:Fin w→Fin w) m x=a*x:=by
    have hf:(doubleIdx:Fin w→Fin w)=(fun x=>(2:Fin w)*x):=by funext y; unfold doubleIdx; grind only []
    rw [hf,iterMulFin w]
    dsimp [a]
    rw [hf]
  rw [hmul,modProj_mul w q hd,hneg]
  grind only []
#print axioms leastDoublePeriod
#print axioms evenLeastDoubleSplit
#print axioms oddLeastDoubleIfSplitDiv
#print axioms modProj_iterDouble
#print axioms modProj_mul
#print axioms modProj_one
#print axioms modProj_halfNeg
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob FourfoldSums
variable (q:Nat) [NeZero q]
theorem supportPushFromLambda (B:List (Fin q)) (k:Nat) (j:Fin q)
 (hn:B.Nodup) (hz:(0:Fin q)∉B) (hd:∀ t:Fin q,t∈B→-t∉B)
 (hji:∀t:Fin q,doubleIdx (j*t)=t)
 (hI:∀t:Fin q,conv (List.finRange q) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t+6*(coeff B t+coeff B (-t))+push (fun t=>j*t) (fun t=>coeff B t+coeff B (-t)) t=(2*k-14)*delta t+12)
 (hl:∀g∈B++B.map (fun t=>-t),pairTally (fun a b=>decide (a+b=g)) (B++B.map (fun t=>-t)) (B++B.map (fun t=>-t))=5) : ∀t:Fin q,coeff B (j*t)+coeff B (-(j*t))=coeff B t+coeff B (-t) := by
  let L:=B++B.map (fun t=>-t)
  have hN':(0::L).Nodup:=symmetricXNodup B hn hz hd
  obtain ⟨hL0,hLN⟩:=List.nodup_cons.mp hN'
  have hcoeff:∀t:Fin q,coeff L t=coeff B t+coeff B (-t) := by intro t; dsimp [L]; rw [coeffAppendCopies,coeffNeg]
  have hcf:(coeff L)=(fun t=>coeff B t+coeff B (-t)) := funext hcoeff
  have hclose:∀t∈L,j*t∈L := by
    intro t ht
    have htz:t≠0:=fun e=>hL0 (e ▸ ht)
    have he:=hI t
    simp only [←hcf,←hcoeff,HallFrob.push] at he
    change conv (List.finRange q) (coeff L) (coeff L) t+6*coeff L t+coeff L (j*t)=(2*k-14)*delta t+12 at he
    rw [convPair (List.finRange q) L L (List.nodup_finRange _) (fun _=>by simp),hl t ht,coeffIndicator L hLN t] at he
    simp [ht,delta,htz] at he
    have hbit:=coeffIndicator L hLN (j*t)
    by_cases hh:j*t∈L
    · exact hh
    · simp [hh] at hbit; omega
  have hi : Function.Injective (fun t:Fin q=>j*t) := by intro a b h; rw [←hji a,←hji b]; exact congrArg doubleIdx h
  obtain ⟨m,hm,hper⟩:=finiteMulPeriod q j hi
  have hmem:∀t:Fin q,j*t∈L↔t∈L := by
    intro t; constructor
    · intro ht
      have h:=HallOrbitCount.iterClosed (fun x:Fin q=>j*x) L hclose (j*t) ht (m-1)
      have he:HallPeriod.iter (fun x:Fin q=>j*x) (m-1) (j*t)=t:=by
        change HallPeriod.iter (fun x:Fin q=>j*x) (m-1) (HallPeriod.iter (fun x:Fin q=>j*x) 1 t)=t
        rw [←HallPeriod.iterAdd,show 1+(m-1)=m by omega,hper]
      rwa [he] at h
    · exact hclose t
  intro t; simp only [←hcoeff,coeffIndicator L hLN,hmem]
theorem finishSupportCard (B:List (Fin q)) (k:Nat) (hk:7≤k) (hkm:k%3=1) (j:Fin q)
 (hn:B.Nodup) (hz:(0:Fin q)∉B) (hd:∀t:Fin q,t∈B→-t∉B)
 (hji:∀t:Fin q,doubleIdx (j*t)=t)
 (hI:∀t:Fin q,conv (List.finRange q) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t+6*(coeff B t+coeff B (-t))+push (fun t=>j*t) (fun t=>coeff B t+coeff B (-t)) t=(2*k-14)*delta t+12)
 (hPush:∀t:Fin q,coeff B (j*t)+coeff B (-(j*t))=coeff B t+coeff B (-t))
 (hunit:∃ i v:Normal q,mkN q (fun t=>Int.ofNat (coeff B t+coeff B (-t)))*i=1+HallThreeDescent.three*v) : q=2*B.length+1 := by
  let U:=mkN q (fun t=>Int.ofNat (coeff B t+coeff B (-t)))
  let h0 : j*(0:Fin q)=0:=by grind only []
  have hAuto:autoN q (fun t=>j*t) h0 U=U := by
    unfold U; rw [mkN_auto]; congr 1; funext t; rw [hPush]
  have hRec:=normalURecurrence q B k hk j hji hI
  change autoN q (fun t=>j*t) h0 (3+U)=2*scalarN q (Int.ofNat k)-2-(3+U)*(3+U) at hRec
  rw [autoN_add,hAuto] at hRec
  have h3:autoN q (fun t=>j*t) h0 (3:Normal q)=3:=autoN_int q doubleIdx (fun t=>j*t) hji h0 (by unfold doubleIdx; grind only []) 3
  rw [h3] at hRec
  have hki:Int.ofNat k=3*Int.ofNat (k/3)+1 := by
    have hNat:k=3*(k/3)+1:=by omega
    exact congrArg Int.ofNat hNat
  have hK:=congrArg (scalarN q) hki
  rw [scalarN_addI,scalarN_mulI] at hK
  change scalarN q (Int.ofNat k)=3*scalarN q (Int.ofNat (k/3))+1 at hK
  rw [hK] at hRec
  have he:HallOdd.Eq3 (U*U) (-U) := by
    refine ⟨2*scalarN q (Int.ofNat (k/3))-4-2*U,?_⟩
    unfold HallThreeDescent.three
    grind only []
  obtain ⟨i,v,hi⟩:=hunit
  exact fullSupportCard q B hn hz hd (HallOdd.supportFull3 U i ⟨v,hi⟩ he)
#print axioms supportPushFromLambda
#print axioms finishSupportCard
end HallNormalizedConv

namespace FourfoldOrderSplit
theorem impossibleCard (k w l:Nat) (hk:7≤k) (hv:k*k+k+1=3*w) (hl:l=k-1) (hw:w=2*l+1) : False := by
  have hlin:w+1=2*k := by omega
  have hVI : (k:Int)*(k:Int)+(k:Int)+1=3*(w:Int) := congrArg Int.ofNat hv
  have hLI : (w:Int)+1=2*(k:Int) := congrArg Int.ofNat hlin
  have he : ((k:Int)-1)*((k:Int)-4)=0 := by grind only []
  rcases Int.mul_eq_zero.mp he with h|h <;> omega
#print axioms impossibleCard
end FourfoldOrderSplit

namespace FourfoldColorCounts
open HallFrob FourfoldSums FourfoldStructural
variable (w:Nat) [NeZero w] [NeZero (3*w)]

theorem colorPellActualCount (k:Nat) (hk:6≤k) (hkmod:k%3=1) (F:List (Fin (3*w))) (d:Fin (3*w))
    (hn:F.Nodup) (hs:F.length=k+1) (h0:(0:Fin (3*w))∈F)
    (hu:DifferenceUnique (fun x=>x∈F)) (hc:∀g:Fin (3*w),g≠0→∃a b,a∈F∧b∈F∧g=a-b)
    (hdi:∀x:Fin (3*w),doubleIdx (d*x)=x) (hid:∀x:Fin (3*w),d*doubleIdx x=x)
    (hI:∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff (symmetricX (eraseZero F))) (coeff (symmetricX (eraseZero F))) t+push (fun x=>d*x) (coeff (symmetricX (eraseZero F))) t=(2*k-2)*delta t+4) :
    ∃ z T:Int, T=Int.ofNat (coeff (F.map (HallLiftCRT.rawColor w)) 1)-Int.ofNat (coeff (F.map (HallLiftCRT.rawColor w)) 2) ∧ 2*(k:Int)=9*(z*z)+3*z+2 ∧ T*T=3*(z*z)+1 := by
  let π:=HallLiftCRT.rawColor w
  let u:=coeff (F.map π)
  let x:=coeff ((symmetricX (eraseZero F)).map π)
  let a:=u 1
  let b:=u 0
  let c:=u 2
  let p:=x 0
  let r:=x 1
  have eD0:=projDActual w k F hn hs hu hc 0
  have eD1:=projDActual w k F hn hs hu hc 1
  change conv (List.finRange 3) u (fun s=>u (-s)) 0=k*delta 0+w at eD0
  change conv (List.finRange 3) u (fun s=>u (-s)) 1=k*delta 1+w at eD1
  rw [conv3zero] at eD0
  rw [conv3one] at eD1
  simp only [show -(0:Fin 3)=0 from by decide,show -(1:Fin 3)=2 from by decide,show -(2:Fin 3)=1 from by decide,delta,if_pos rfl,Nat.mul_one,Nat.mul_zero] at eD0 eD1
  have d0 : a*a+b*b+c*c=k+w := by dsimp [a,b,c]; simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using eD0
  have d1 : a*b+b*c+c*a=w := by dsimp [a,b,c]; simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm] using eD1
  have eX0:=projXActual w k F d hdi hid hI 0
  have eX1:=projXActual w k F d hdi hid hI 1
  have hprof:=colorXProfile w F hn h0
  change x 0+1=2*u 0 ∧ x 1=u 1+u 2 ∧ x 2=u 1+u 2 at hprof
  have ep : p+1=2*b := hprof.1
  have er : r=a+c := hprof.2.1
  have er2 : x 2=r := hprof.2.2.trans hprof.2.1.symm
  change conv (List.finRange 3) x x 0+x (doubleIdx 0)=(2*k-2)*delta 0+4*w at eX0
  change conv (List.finRange 3) x x 1+x (doubleIdx 1)=(2*k-2)*delta 1+4*w at eX1
  rw [conv3zero] at eX0
  rw [conv3one] at eX1
  rw [show doubleIdx (0:Fin 3)=0 from by decide,er2] at eX0
  rw [show doubleIdx (1:Fin 3)=2 from by decide,er2] at eX1
  have x0 : p*p+2*(r*r)+p=2*k-2+4*w := by
    simp [delta] at eX0
    change p*p+r*r+r*r+p=2*k-2+4*w at eX0
    omega
  have x1 : 2*p*r+r*r+r=4*w := by
    simp [delta] at eX1
    change p*r+r*p+r*r+r=4*w at eX1
    have e:r*p=p*r := Nat.mul_comm _ _
    rw [e] at eX1
    have ee : 2*p*r=p*r+p*r := by rw [Nat.mul_assoc]; omega
    rw [ee]
    exact eX1
  have hcnt (t:Fin 3):coeff (F.map π) t=colorCount π F t:=by rw [coeffTally,Quotient3.tally_mapQ]; rfl
  have hCard := colorCard π F
  have hCardNat:a+b+c=k+1 := by
    dsimp [a,b,c,u]
    rw [hcnt,hcnt,hcnt]
    omega
  have hCardI : (a:Int)+(b:Int)+(c:Int)=(k:Int)+1 := by exact congrArg Int.ofNat hCardNat
  have hd0 : (a:Int)*(a:Int)+(b:Int)*(b:Int)+(c:Int)*(c:Int)=(k:Int)+(w:Int) := by exact congrArg Int.ofNat d0
  have hd1 : (a:Int)*(b:Int)+(b:Int)*(c:Int)+(c:Int)*(a:Int)=(w:Int) := by exact congrArg Int.ofNat d1
  have hpI : (p:Int)=2*(b:Int)-1 := by
    have h : (p:Int)+1=2*(b:Int) := congrArg Int.ofNat ep
    omega
  have hrI : (r:Int)=(a:Int)+(c:Int) := congrArg Int.ofNat er
  have hx0 : (p:Int)*(p:Int)+2*((r:Int)*(r:Int))+(p:Int)=Int.ofNat (2*k-2)+4*(w:Int) := congrArg Int.ofNat x0
  have hx1 : 2*(p:Int)*(r:Int)+(r:Int)*(r:Int)+(r:Int)=4*(w:Int) := congrArg Int.ofNat x1
  have hkN : 2*k-2+2=2*k := by omega
  have hkI : Int.ofNat (2*k-2)+2=2*(k:Int) := congrArg Int.ofNat hkN
  have hX0 : (2*(b:Int)-1)*(2*(b:Int)-1)+2*(((a:Int)+(c:Int))*((a:Int)+(c:Int)))+(2*(b:Int)-1)=2*(k:Int)-2+4*(w:Int) := by rw [hpI,hrI] at hx0; omega
  have hX1 : 2*(2*(b:Int)-1)*((a:Int)+(c:Int))+((a:Int)+(c:Int))*((a:Int)+(c:Int))+((a:Int)+(c:Int))=4*(w:Int) := by rw [hpI,hrI] at hx1; exact hx1
  have hm : (k:Int)=3*(k/3:Nat)+1 := by omega
  obtain ⟨z,hz,hkz,hT,hS⟩:=derive (a:Int) (b:Int) (c:Int) (k:Int) (w:Int) (k/3:Nat) hCardI hm hd0 hd1 hX0 hX1
  exact ⟨z,(a:Int)-(c:Int),rfl,hkz,hT⟩
#print axioms colorPellActualCount
end FourfoldColorCounts

namespace FourfoldKOneCases
open FourfoldStructural FourfoldSums FourfoldCentering HallFrob FourfoldBridge FourfoldConcrete FourfoldKOne FourfoldFixedness HallNormalizedConv HallThreeDescent
variable (w k:Nat) [NeZero w] [NeZero (3*w)]
def ActualLiftGeometry (B:List (Fin w)) : Prop :=
  ∃ F:List (Fin (3*w)), ∃ d:Fin (3*w),
    F.Nodup ∧ F.length=k+1 ∧ (0:Fin (3*w))∈F ∧
    DifferenceUnique (fun x=>x∈F) ∧
    (∀ x:Fin (3*w),x≠0→∃a b,a∈F∧b∈F∧x=a-b) ∧
    (∀x:Fin (3*w),x∈F→Fin.ofNat (3*w) k*x∈F) ∧
    (∀x:Fin (3*w),doubleIdx (d*x)=x) ∧ (∀x:Fin (3*w),d*doubleIdx x=x) ∧
    (let X:=symmetricX (eraseZero F)
     X.Nodup ∧
      (∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff X) (coeff X) t+push (fun x=>d*x) (coeff X) t=(2*k-2)*delta t+4) ∧
      (∀t:Fin w,coeff (X.map (Quotient3.proj w)) t=3*delta t+coeff B t+coeff B (-t))) ∧
    (∃ z T:Int,T=Int.ofNat (coeff (F.map (HallLiftCRT.rawColor w)) 1)-Int.ofNat (coeff (F.map (HallLiftCRT.rawColor w)) 2) ∧ 2*(k:Int)=9*(z*z)+3*z+2 ∧ T*T=3*(z*z)+1)

theorem actualLiftGeometryCast (v:Nat) [NeZero v] (hv:v=3*w) (A:List (Fin v)) (q d:Fin v) (C:List (Fin (3*w)))
 (hk:6≤k) (hkm:k%3=1)
 (hq:Quotient3.proj w (Fin.cast hv q)=0)
 (hp:(A.map (Fin.cast hv)).Perm (Quotient3.p w:: -(Quotient3.p w)::C))
 (hn:(translateList A q).Nodup) (hLen:(translateList A q).length=k+1) (hzero:(0:Fin v)∈translateList A q)
 (hu:DifferenceUnique (fun x=>x∈translateList A q))
 (hCover:∀x:Fin v,x≠0→∃a b,a∈translateList A q∧b∈translateList A q∧x=a-b)
 (hClosed:∀x:Fin v,x∈translateList A q→Fin.ofNat v k*x∈translateList A q)
 (hdi:∀x:Fin v,doubleIdx (d*x)=x) (hid:∀x:Fin v,d*doubleIdx x=x)
 (hI:∀t:Fin v,conv (List.finRange v) (coeff (symmetricX (eraseZero (translateList A q)))) (coeff (symmetricX (eraseZero (translateList A q)))) t+push (fun x=>d*x) (coeff (symmetricX (eraseZero (translateList A q)))) t=(2*k-2)*delta t+4) :
 ActualLiftGeometry w k (C.map (Quotient3.proj w)) := by
  subst v
  change Quotient3.proj w q=0 at hq
  have hmap : A.map (Fin.cast (rfl:3*w=3*w))=A := by
    have e:Fin.cast (rfl:3*w=3*w)=(id : Fin (3*w)→Fin (3*w)) := by funext x; exact Fin.ext rfl
    rw [e,List.map_id]
  rw [hmap] at hp
  let F:=translateList A q
  let E:=eraseZero F
  let X:=symmetricX E
  let B:=C.map (Quotient3.proj w)
  have hf:=translateProjectPerm w A C q hq hp
  have he:=eraseZeroPerm w F hn hzero
  have hX : X.Nodup := symmetricXNodup E (eraseZeroNodup F hn) (fun hm=>((eraseZeroMem F 0).mp hm).2 rfl) (eraseZeroNegDisjoint (fun x=>x∈F) hu F hzero (fun a ha=>ha))
  have hprofile : ∀t:Fin w,coeff (X.map (Quotient3.proj w)) t=3*delta t+coeff B t+coeff B (-t) := by
    intro t
    have h:=projSupportQ (List.finRange (3*w)) F E B (List.nodup_finRange _) (fun _=>by simp) (Quotient3.proj w) (Quotient3.proj_zero w) (Quotient3.proj_neg w) hf he t
    rw [projCoeff _ _ (List.nodup_finRange _) (fun _=>by simp)] at h
    exact h
  have hPell:=FourfoldColorCounts.colorPellActualCount w k hk hkm F d hn hLen hzero hu hCover hdi hid hI
  exact ⟨F,d,hn,hLen,hzero,hu,hCover,hClosed,hdi,hid,⟨hX,hI,hprofile⟩,hPell⟩
#print axioms actualLiftGeometryCast
end FourfoldKOneCases

namespace FourfoldKOneCases
open FourfoldStructural FourfoldSums FourfoldCentering HallFrob FourfoldBridge FourfoldConcrete FourfoldKOne FourfoldFixedness
local instance nzV2 (k:Nat) : NeZero (V k) := ⟨by unfold V; omega⟩
theorem actualQuotientFromHole (k:Nat) (D:List (Fin (V k))) (p t:Fin (V k))
    (hk:6≤k) (hkmod:k%3=1) (hp:p∈D) (dn:D.Nodup) (ds:D.length=k+1)
    (hu:DifferenceUnique (fun x=>x∈D))
    (cover:∀ x:Fin (V k),x≠0→∃ a b,a∈D∧b∈D∧x=a-b)
    (hh:¬FourSum (Deleted (fun x=>x∈D) p) t) :
    ∃ w:Nat, V k=3*w ∧ w%3=1 ∧ ∃ hw:0<w, letI : NeZero w := ⟨by omega⟩; letI : NeZero (3*w) := ⟨by omega⟩; ∃ B:List (Fin w), B.Nodup ∧ (0:Fin w)∉B ∧ B.length=k-1 ∧ (∀z:Fin w,z∈B→-z∉B) ∧ (∀z:Fin w,diffCoeff B z=if z=0 then k-1 else if z∈B∨-z∈B then 1 else 3) ∧ @ActualLiftGeometry w k ⟨by omega⟩ ⟨by omega⟩ B ∧ (let U:=fun t=>coeff B t+coeff B (-t); ∃ j:Fin w, (∀x:Fin w,doubleIdx (j*x)=x) ∧ (∀x:Fin w,j*doubleIdx x=x) ∧ ∀t:Fin w,conv (List.finRange w) U U t+6*U t+push (fun x=>j*x) U t=(2*k-14)*delta t+12) := by
  classical
  let c:=canonicalCenter k D
  let C:=translateList D c
  let q:=p-c
  let F:=translateList C q
  let E:=eraseZero F
  obtain ⟨w,hv,hwmod,halign,hq0,hq3,hqC,hfixed,hfN,hfS,hf0,hfU,hfCover,hhF,hclosed,hfClosed,hcN,hcS,hcU,hcCover,hqnegC⟩ := setupFromHole k D p t hk hkmod hp dn ds hu cover hh
  have hw:0<w := by unfold V at hv; omega
  letI : NeZero w := ⟨by omega⟩
  letI : NeZero (3*w) := ⟨by omega⟩
  obtain ⟨hAN,hAS,hAU,hACover,hAp,hAm⟩:=castPerfectToThree (V k) w k hv C q hcN hcS hcU hcCover hq0 hq3 hqC hqnegC
  obtain ⟨A,hPerm,hMem,hBN,hB0,hBL,hBDis,hBcoeff⟩ := quotientFromList w k (C.map (Fin.cast hv)) hAN hAS hAp hAm hAU hACover
  have hqker:=castThirdInKernel hv q hq0 hq3
  have hhole : ¬FourSum (Deleted (fun x=>x∈F) 0) 0 := by
    intro h
    apply hhF
    obtain ⟨a,b,d,e,ha,hb,hd,he,hs⟩:=h
    exact ⟨a,b,d,e,(eraseZeroMem F a).mpr ha,(eraseZeroMem F b).mpr hb,(eraseZeroMem F d).mpr hd,(eraseZeroMem F e).mpr he,hs⟩
  obtain ⟨d,hdi,hid,hI⟩:=FourfoldKOneExact.puncturedIdentityFin k F hk hfN hfS hf0 hfU hfCover hhole
  have hk7 : 7≤k := by omega
  have hwodd : w%2=1 := by have h:=hallOdd k; unfold V at hv; omega
  have hproject := projectActualCast hv k C q d A hk7 hwodd hqker hPerm hfN hf0 hdi hid hI
  have hactual:=actualLiftGeometryCast w k (V k) hv C q d A hk hkmod hqker hPerm hfN hfS hf0 hfU hfCover hfClosed hdi hid hI
  exact ⟨w,hv,hwmod,hw,A.map (Quotient3.proj w),hBN,hB0,hBL,hBDis,hBcoeff,hactual,hproject⟩
#print axioms actualQuotientFromHole
end FourfoldKOneCases

namespace HallNormalizedConv
variable (n q:Nat) [NeZero n] [NeZero q]
def pairAt (π:Fin n→Fin q) (u v:Fin n→Int) (t:Fin q) : Int :=
  totalI (List.finRange n) (fun a=>totalI (List.finRange n) (fun b=>if π (a+b)=t then u a*v b else 0))
theorem pairAtConv (π:Fin n→Fin q) (hadd:∀a b,π (a+b)=π a+π b) (u v:Fin n→Int) (t:Fin q) :
 pairAt n q π u v t=convI q (projI n q π u) (projI n q π v) t := by
  have h:=weightedConvPairs n q π u v (fun _=>1) t
  simp only [Int.mul_one] at h
  exact h.symm.trans (projIConv n q π hadd u v t)
theorem totalIPairAdd (L:List α) (f g:α→α→Int) : totalI L (fun a=>totalI L (fun b=>f a b+g a b))=totalI L (fun a=>totalI L (f a))+totalI L (fun a=>totalI L (g a)) := by
  have e:(fun a=>totalI L (fun b=>f a b+g a b))=(fun a=>totalI L (f a)+totalI L (g a)):=by
    funext a; exact totalIAdd L (f a) (g a)
  rw [e,totalIAdd]
theorem totalIPairScale (L:List α) (c:Int) (f:α→α→Int) : totalI L (fun a=>totalI L (fun b=>c*f a b))=c*totalI L (fun a=>totalI L (f a)) := by
  have e:(fun a=>totalI L (fun b=>c*f a b))=(fun a=>c*totalI L (f a)):=by
    funext a; exact totalIMulLeft L c (f a)
  rw [e,totalIMulLeft]
theorem intMulResidue (a b c:Int) (h:b%3=c%3) : (a*b)%3=(a*c)%3 := by
  rw [Int.mul_emod a b 3,Int.mul_emod a c 3,h]
theorem intSquareResidue (b c:Int) (h:b%3=c%3) : (b*b)%3=(c*c)%3 := by
  rw [Int.mul_emod b b 3,Int.mul_emod c c 3,h]
theorem weightedFirstConv (π:Fin n→Fin q) (hadd:∀a b,π (a+b)=π a+π b) (u r:Fin n→Int)
 (hr:∀a b,r (a+b)%3=(r a+r b)%3) (t:Fin q) :
 projI n q π (fun x=>convI n u u x*r x) t%3=(2*convI q (projI n q π u) (projI n q π (fun x=>u x*r x)) t)%3 := by
  let L:=List.finRange n
  let f:=fun a b:Fin n=>if π (a+b)=t then (u a*r a)*u b else 0
  let g:=fun a b:Fin n=>if π (a+b)=t then u a*(u b*r b) else 0
  rw [weightedConvPairs]
  have e : totalI L (fun a=>totalI L (fun b=>if π (a+b)=t then u a*u b*r (a+b) else 0))%3=totalI L (fun a=>totalI L (fun b=>f a b+g a b))%3 := by
    apply totalIModCongr; intro a
    apply totalIModCongr; intro b
    by_cases h:π (a+b)=t
    · simp only [f,g,h,if_true]
      have he:=intMulResidue (u a*u b) (r (a+b)) (r a+r b) (hr a b)
      have he' : u a*u b*(r a+r b)=u a*r a*u b+u a*(u b*r b):=by grind only []
      rwa [he'] at he
    · simp [f,g,h]
  rw [e,totalIPairAdd]
  change (pairAt n q π (fun x=>u x*r x) u t+pairAt n q π u (fun x=>u x*r x) t)%3=_
  rw [pairAtConv n q π hadd,pairAtConv n q π hadd,convIComm q (projI n q π (fun x=>u x*r x)) (projI n q π u)]
  omega
theorem weightedSecondConv (π:Fin n→Fin q) (hadd:∀a b,π (a+b)=π a+π b) (u r:Fin n→Int)
 (hr:∀a b,r (a+b)%3=(r a+r b)%3) (t:Fin q) :
 projI n q π (fun x=>convI n u u x*(r x*r x)) t%3=
 (2*convI q (projI n q π u) (projI n q π (fun x=>u x*(r x*r x))) t+2*convI q (projI n q π (fun x=>u x*r x)) (projI n q π (fun x=>u x*r x)) t)%3 := by
  let L:=List.finRange n
  let f:=fun a b:Fin n=>if π (a+b)=t then (u a*(r a*r a))*u b else 0
  let g:=fun a b:Fin n=>if π (a+b)=t then u a*(u b*(r b*r b)) else 0
  let z:=fun a b:Fin n=>if π (a+b)=t then (u a*r a)*(u b*r b) else 0
  rw [weightedConvPairs]
  have e : totalI L (fun a=>totalI L (fun b=>if π (a+b)=t then u a*u b*(r (a+b)*r (a+b)) else 0))%3=totalI L (fun a=>totalI L (fun b=>f a b+g a b+2*z a b))%3 := by
    apply totalIModCongr; intro a
    apply totalIModCongr; intro b
    by_cases h:π (a+b)=t
    · simp only [f,g,z,h,if_true]
      have he:=intMulResidue (u a*u b) (r (a+b)*r (a+b)) ((r a+r b)*(r a+r b)) (intSquareResidue _ _ (hr a b))
      have he' : u a*u b*((r a+r b)*(r a+r b))=u a*(r a*r a)*u b+u a*(u b*(r b*r b))+2*(u a*r a*(u b*r b)):=by grind only []
      rwa [he'] at he
    · simp [f,g,z,h]
  rw [e,totalIPairAdd,totalIPairAdd,totalIPairScale]
  change (pairAt n q π (fun x=>u x*(r x*r x)) u t+pairAt n q π u (fun x=>u x*(r x*r x)) t+2*pairAt n q π (fun x=>u x*r x) (fun x=>u x*r x) t)%3=_
  rw [pairAtConv n q π hadd,pairAtConv n q π hadd,pairAtConv n q π hadd,convIComm q (projI n q π (fun x=>u x*(r x*r x))) (projI n q π u)]
  omega
#print axioms pairAtConv
#print axioms totalIPairAdd
#print axioms totalIPairScale
#print axioms intMulResidue
#print axioms intSquareResidue
#print axioms weightedFirstConv
#print axioms weightedSecondConv
end HallNormalizedConv

namespace HallIncidence
open FourfoldStructural FourfoldSums HallFrob
variable {R:Type} [Lean.Grind.CommRing R] [DecidableEq R]
theorem weightedPairConv (ks U:List R) (hn:ks.Nodup) (hc:∀ x:R,x∈ks) (f g:R→Nat) (t:R) :
 conv ks (fun a=>coeff U a*f a) (fun b=>coeff U b*g b) t = total U (fun a=>total U (fun b=>if a+b=t then f a*g b else 0)) := by
  rw [convDouble ks hn hc]
  calc
    _ = total ks (fun a=>coeff U a*total ks (fun b=>coeff U b*(if a+b=t then f a*g b else 0))) := by
      apply totalCongr; intro a
      rw [←totalMulLeft]
      apply totalCongr; intro b
      by_cases h:a+b=t <;> simp [h,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ = _ := by
      rw [coeffWeighted ks U hn hc]
      apply totalCongr; intro a
      exact coeffWeighted ks U hn hc _
#print axioms weightedPairConv
end HallIncidence
namespace HallIncidence
open FourfoldStructural FourfoldSums HallFrob
variable (w:Nat) [NeZero w]
theorem totalModCongrN (L:List α) (f g:α→Nat) (h:∀a,f a%3=g a%3) : total L f%3=total L g%3 := by
  rw [totalMod3 L f,totalMod3 L g]
  apply congrArg (fun n:Nat=>n%3)
  exact totalCongr L _ _ h
theorem majResidue (U:List (Fin w)) (r:Fin w→Fin 3) (t:Fin w) :
 let C:=coeff U
 let P:=fun a=>C a*(r a).val
 let Q:=fun a=>C a*((r a).val*(r a).val)
 pairTally (majP r t) U U%3=(2*conv (List.finRange w) C Q t+conv (List.finRange w) P P t)%3 := by
  dsimp only
  let ks:=List.finRange w
  let f:=fun a:Fin w=>(r a).val
  let A:=fun a b:Fin w=>if a+b=t then f a*f a else 0
  let B:=fun a b:Fin w=>if a+b=t then f b*f b else 0
  let D:=fun a b:Fin w=>if a+b=t then f a*f b else 0
  have hres:pairTally (majP r t) U U%3=total U (fun a=>total U (fun b=>A a b+B a b+D a b))%3:=by
    rw [pairAsTotal]
    apply totalModCongrN; intro a
    apply totalModCongrN; intro b
    by_cases hs:a+b=t
    · rcases FourfoldColorCounts.fin3Cases (r a) with ha|ha|ha <;> rcases FourfoldColorCounts.fin3Cases (r b) with hb|hb|hb <;> simp [A,B,D,f,majP,hs,ha,hb] <;> decide
    · simp [A,B,D,majP,hs]
  have hsum:total U (fun a=>total U (fun b=>A a b+B a b+D a b))=total U (fun a=>total U (A a))+total U (fun a=>total U (B a))+total U (fun a=>total U (D a)):=by
    have e:total U (fun a=>total U (fun b=>A a b+B a b+D a b))=total U (fun a=>total U (A a)+total U (B a)+total U (D a)):=by
      apply totalCongr; intro a; rw [totalAdd,totalAdd]
    rw [e,totalAdd,totalAdd]
  have hn:=List.nodup_finRange w
  have hc:∀x:Fin w,x∈ks:=by intro x; simp [ks]
  have hA:=weightedPairConv ks U hn hc (fun a=>f a*f a) (fun _=>1) t
  have hB:=weightedPairConv ks U hn hc (fun _=>1) (fun a=>f a*f a) t
  have hD:=weightedPairConv ks U hn hc f f t
  simp only [Nat.mul_one,Nat.one_mul] at hA hB
  change conv ks (fun a=>coeff U a*(f a*f a)) (coeff U) t=total U (fun a=>total U (A a)) at hA
  change conv ks (coeff U) (fun a=>coeff U a*(f a*f a)) t=total U (fun a=>total U (B a)) at hB
  change conv ks (fun a=>coeff U a*f a) (fun a=>coeff U a*f a) t=total U (fun a=>total U (D a)) at hD
  rw [hres,hsum,←hA,←hB,←hD,convComm ks hn hc (fun a=>coeff U a*(f a*f a)) (coeff U)]
  change (conv ks (coeff U) (fun a=>coeff U a*(f a*f a)) t+conv ks (coeff U) (fun a=>coeff U a*(f a*f a)) t+conv ks (fun a=>coeff U a*f a) (fun a=>coeff U a*f a) t)%3 = (2*conv ks (coeff U) (fun a=>coeff U a*(f a*f a)) t+conv ks (fun a=>coeff U a*f a) (fun a=>coeff U a*f a) t)%3
  omega
theorem majorTwoFullMoments (U:List (Fin w)) (hn:U.Nodup) (r:Fin w→Fin 3)
 (PF QF:Fin w→Nat)
 (hP:∀a,PF a%3=(coeff U a*(r a).val)%3)
 (hQ:∀a,QF a%3=(coeff U a*((r a).val*(r a).val)+2*delta a)%3)
 (hEq:∀a,conv (List.finRange w) PF PF a%3=conv (List.finRange w) (coeff U) QF a%3)
 (hneg:∀ g∈U,-g∈U)
 (hL:∀ a∈U,∀ b∈U,∀ c∈U,a+b+c=0→r a+r b+r c=0→r a=r b ∧ r a=r c)
 (hLe:∀g∈U,pairTally (fun a b=>decide (a+b=g)) U U≤6) :
 ∀g∈U,pairTally (majP r g) U U=2 := by
  intro g hg
  let ks:=List.finRange w
  let C:=coeff U
  let P:=fun a:Fin w=>C a*(r a).val
  let Q:=fun a:Fin w=>C a*((r a).val*(r a).val)
  have hk:=List.nodup_finRange w
  have hc:∀a:Fin w,a∈ks:=by intro a; simp [ks]
  have hEq' : conv ks P P g%3=conv ks C (fun a=>Q a+2*delta a) g%3 := by
    calc
      _=conv ks PF PF g%3 := (convModCongr ks PF P PF P g hP hP).symm
      _=conv ks C QF g%3 := hEq g
      _=_ := convModCongr ks C C QF (fun a=>Q a+2*delta a) g (fun _=>rfl) hQ
  rw [convAddRight,convScaleRight,convComm ks hk hc C delta,deltaLeft ks hk hc] at hEq'
  have hCg:C g=1 := by simp [C,coeffIndicator U hn g,hg]
  rw [hCg] at hEq'
  have hres:=majResidue w U r g
  change pairTally (majP r g) U U%3=(2*conv ks C Q g+conv ks P P g)%3 at hres
  have hmod : pairTally (majP r g) U U%3=2 := by omega
  obtain ⟨n,hn'⟩:=majEven w U r g
  have hpart:=fixedEdgePartition U r g (by intro a b ha hb hs hcol; exact hL a ha b hb (-g) (hneg g hg) (by grind only []) hcol) allColorZero
  have hle:=hLe g hg
  omega
theorem actualLambdaBounds (U:List (Fin w)) (hn:U.Nodup) (h0:(0:Fin w)∉U) (k:Nat) (j:Fin w)
 (hI:∀ t:Fin w,conv (List.finRange w) (coeff U) (coeff U) t+6*coeff U t+coeff U (j*t)=(2*k-14)*delta t+12) :
 ∀g∈U,5≤pairTally (fun a b=>decide (a+b=g)) U U∧pairTally (fun a b=>decide (a+b=g)) U U≤6 := by
  intro g hg
  have h:=hI g
  rw [convPair (List.finRange w) U U (List.nodup_finRange _) (fun _=>by simp),coeffIndicator U hn g] at h
  have hgz:g≠0:=by intro h; exact h0 (h ▸ hg)
  have hle:=coeffLeOne U hn (j*g)
  simp [hg,delta,hgz] at h
  omega
#print axioms totalModCongrN
#print axioms majResidue
#print axioms majorTwoFullMoments
#print axioms actualLambdaBounds
end HallIncidence

namespace HallActualLift
open FourfoldStructural FourfoldSums HallFrob Quotient3 HallLiftCRT
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem nonkernelInU (B:List (Fin w)) (X:List (Fin (3*w))) (hn:B.Nodup)
 (hc:∀z,coeff (X.map (Quotient3.proj w)) z=3*delta z+coeff B z+coeff B (-z))
 (x:Fin (3*w)) (hx:x∈X) (hp:Quotient3.proj w x≠0) : Quotient3.proj w x∈signedU w B := by
  let g:=Quotient3.proj w x
  by_cases he:g∈signedU w B
  · exact he
  · have h1:g∉B:=fun h=>he ((signedUMem w B g).mpr (Or.inl h))
    have h2:-g∉B:=fun h=>he ((signedUMem w B g).mpr (Or.inr h))
    have e:=hc g
    rw [coeffIndicator B hn,coeffIndicator B hn] at e
    have hg:g≠0:=hp
    simp [delta,hg,h1,h2] at e
    have hpos:=tallyOne (fun a:Fin (3*w)=>decide (Quotient3.proj w a=g)) X x hx (by simp [g])
    rw [coeffTally,Quotient3.tally_mapQ] at e
    omega
theorem signedFacts (B:List (Fin w)) (hn:B.Nodup) (h0:(0:Fin w)∉B) (hd:∀g∈B,-g∉B) :
 (signedU w B).Nodup ∧ (0:Fin w)∉signedU w B ∧ (∀g∈signedU w B,-g∈signedU w B) ∧ (signedU w B).length=2*B.length := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold signedU
    exact FourfoldSums.appendNodup _ _ hn (negListNodup B hn) (by intro g hg hh; exact hd g hg ((negListMem B g).mp hh))
  · intro he
    rcases (signedUMem w B 0).mp he with h|h
    · exact h0 h
    · have e:-(0:Fin w)=0:=by grind only []
      rw [e] at h
      exact h0 h
  · intro g hg
    apply (signedUMem w B (-g)).mpr
    rcases (signedUMem w B g).mp hg with h|h
    · right; rw [show -(-g)=g from by grind only []]; exact h
    · exact Or.inl h
  · simp [signedU]; omega
theorem sigmaSignedClosed (F:List (Fin (3*w))) (σ:Fin (3*w)→Fin (3*w))
 (hc:∀x,x∈F→σ x∈F) (h0:σ 0=0) (hn:∀x,σ (-x)= -(σ x))
 (hcyc:∀x,σ (σ (σ x))=x) : ∀x∈symmetricX (eraseZero F),σ x∈symmetricX (eraseZero F) := by
  have hE : ∀x∈eraseZero F,σ x∈eraseZero F:=by
    intro x hx
    have he:σ x≠0:=by
      intro e
      have h:=hcyc x
      rw [e,h0,h0] at h
      exact ((eraseZeroMem F x).mp hx).2 h.symm
    exact (eraseZeroMem F _).mpr ⟨hc _ ((eraseZeroMem F x).mp hx).1,he⟩
  intro x hx
  rcases (symmetricXMem _ _).mp hx with e|e|e
  · subst x; rw [h0]; exact (symmetricXMem _ 0).mpr (Or.inl rfl)
  · exact (symmetricXMem _ _).mpr (Or.inr (Or.inl (hE x e)))
  · have he:=hE (-x) e
    rw [hn] at he
    exact (symmetricXMem _ _).mpr (Or.inr (Or.inr he))
open Lean.Grind
theorem hallFixesThird (k:Nat) (hk:k%3=1) (x:Fin (3*w)) (hx:x+x+x=0) : Fin.ofNat (3*w) k*x=x := by
  have hnat:k=3*(k/3)+1:=by omega
  have h3:(3:Fin (3*w))*x=0:=by grind only []
  have he:=congrArg Fin.val h3
  simp only [Fin.val_mul] at he
  change ((3%(3*w))*x.val)%(3*w)=0 at he
  have hm:=Nat.mul_mod 3 x.val (3*w)
  rw [Nat.mod_eq_of_lt x.isLt,he] at hm
  have hkx:k*x.val=(3*x.val)*(k/3)+x.val:=by
    calc
      _=(3*(k/3)+1)*x.val:=congrArg (fun n:Nat=>n*x.val) hnat
      _=_:=by grind only []
  apply Fin.ext
  simp only [Fin.val_mul]
  change ((k%(3*w))*x.val)%(3*w)=x.val
  have e:=Nat.mul_mod k x.val (3*w)
  rw [Nat.mod_eq_of_lt x.isLt] at e
  rw [←e,hkx,Nat.add_mod,Nat.mul_mod (3*x.val),hm]
  simp [Nat.mod_eq_of_lt x.isLt]

theorem kernelThird (x:Fin (3*w)) (hx:Quotient3.proj w x=0) : x+x+x=0 := by
  rcases (Quotient3.proj_eq_zero_iff w x).mp hx with rfl|rfl|rfl
  · grind only []
  · have h:=Quotient3.two_p w; grind only []
  · have h:=Quotient3.two_p w; grind only []
theorem hallFixedIffKernel (k:Nat) (hk:k%3=1) (σ:Fin (3*w)→Fin (3*w))
 (hm:∀x,σ x=Fin.ofNat (3*w) k*x) (hf:∀x,σ x=x→x+x+x=0) (x:Fin (3*w)) : σ x=x ↔ Quotient3.proj w x=0 := by
  constructor
  · intro h
    by_cases h0:x=0
    · subst x; exact Quotient3.proj_zero w
    · exact FourfoldKOneCases.castThirdInKernel (v:=3*w) (w:=w) rfl x h0 (hf x h)
  · intro h
    rw [hm]; exact hallFixesThird w k hk x (kernelThird w x h)
theorem actualOrbitTransport (U:List (Fin w)) (X:List (Fin (3*w))) (L:Fin w→Fin (3*w))
 (hU0:(0:Fin w)∉U) (hl:∀g∈U,L g∈X∧proj w (L g)=g)
 (hu:∀x∈X,∀g∈U,proj w x=g→x=L g)
 (hsupp:∀x∈X,proj w x≠0→proj w x∈U)
 (σ:Fin (3*w)→Fin (3*w)) (hcl:∀x∈X,σ x∈X)
 (hcyc:∀x,σ (σ (σ x))=x) (hzero:∀x,x+σ x+σ (σ x)=0)
 (hfix:∀x,σ x=x↔proj w x=0) :
 (∀c∈U,∃u v:Fin w,u∈U∧v∈U∧u≠v∧u+v+c=0∧L u=σ (L c)∧L v=σ (σ (L c))) ∧
 (∀a∈U,∀b∈U,L a=L b→a=b) := by
  constructor
  · intro c hc
    let x:=L c
    have hx:x∈X:=(hl c hc).1
    have hpx:proj w x=c:=(hl c hc).2
    have hnf:σ x≠x:=by
      intro e
      have h:proj w x=0:=(hfix x).mp e
      rw [hpx] at h
      exact hU0 (h ▸ hc)
    obtain ⟨h01,h02,h12⟩:=FourfoldOrbits.nonfixedDistinct σ hcyc x hnf
    let u:=proj w (σ x)
    let v:=proj w (σ (σ x))
    have hux:σ x∈X:=hcl x hx
    have hvx:σ (σ x)∈X:=hcl _ hux
    have hu0:u≠0:=by intro e; exact h12 ((hfix (σ x)).mpr e).symm
    have hv0:v≠0:=by
      intro e
      have h:σ (σ (σ x))=σ (σ x):=(hfix (σ (σ x))).mpr e
      rw [hcyc x] at h
      exact h02 h
    have hUu:u∈U:=hsupp _ hux hu0
    have hUv:v∈U:=hsupp _ hvx hv0
    have hLu:L u=σ x:=(hu _ hux u hUu rfl).symm
    have hLv:L v=σ (σ x):=(hu _ hvx v hUv rfl).symm
    refine ⟨u,v,hUu,hUv,?_,?_,hLu,hLv⟩
    · intro e
      exact h12 ((hLu.symm.trans (congrArg L e)).trans hLv)
    · have h:=congrArg (proj w) (hzero x)
      rw [proj_add,proj_add,proj_zero,hpx] at h
      change u+v+c=0; change c+u+v=0 at h
      grind only []
  · intro a ha b hb e
    exact ((hl a ha).2).symm.trans ((congrArg (proj w) e).trans (hl b hb).2)
theorem kernelColorProfile (X:List (Fin (3*w))) (hw:w%3=1)
 (h0:(0:Fin (3*w))∈X) (hp:p w∈X) (hn:-(p w)∈X) :
 (∀x:Fin (3*w),x∈X∧proj w x=0 ↔ x=0∨x=p w∨x= -(p w)) ∧
 rawColor w 0=0 ∧ rawColor w (p w)=1 ∧ rawColor w (-(p w))=2 := by
  refine ⟨?_,colorZero w,?_,?_⟩
  · intro x; constructor
    · intro h; exact (proj_eq_zero_iff w x).mp h.2
    · intro h
      refine ⟨?_,(proj_eq_zero_iff w x).mpr h⟩
      rcases h with rfl|rfl|rfl
      · exact h0
      · exact hp
      · exact hn
  · apply Fin.ext; change w%3=1; exact hw
  · rw [neg_p]; apply Fin.ext;change (2*w)%3=2; omega
#print axioms nonkernelInU
#print axioms signedFacts
#print axioms sigmaSignedClosed
#print axioms hallFixesThird
#print axioms kernelThird
#print axioms hallFixedIffKernel
#print axioms actualOrbitTransport
#print axioms kernelColorProfile
end HallActualLift

namespace HallNormalizedConv
open HallFrob FourfoldSums Quotient3 HallLiftCRT
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem fiberEvalI (f:Fin (3*w)→Int) (t:Fin w) : totalI (List.finRange (3*w)) (fun x=>if Quotient3.proj w x=t then f x else 0)=f (Quotient3.lift0 w t)+f (Quotient3.lift1 w t)+f (Quotient3.lift2 w t) := by
  let ks:=List.finRange (3*w)
  have hh : (fun x=>if Quotient3.proj w x=t then f x else 0)=(fun x=>(if x=Quotient3.lift0 w t then f x else 0)+(if x=Quotient3.lift1 w t then f x else 0)+(if x=Quotient3.lift2 w t then f x else 0)) := by
    funext x
    by_cases hp:Quotient3.proj w x=t
    · rcases (Quotient3.proj_eq_iff_lifts w x t).mp hp with e|e|e
      · subst x; simp [Quotient3.proj_lift0,Quotient3.lift01,Quotient3.lift02]
      · subst x; simp [Quotient3.proj_lift1,Ne.symm (Quotient3.lift01 w t),Quotient3.lift12]
      · subst x; simp [Quotient3.proj_lift2,Ne.symm (Quotient3.lift02 w t),Ne.symm (Quotient3.lift12 w t)]
    · have h0:x≠Quotient3.lift0 w t:=by intro e; exact hp ((Quotient3.proj_eq_iff_lifts w x t).mpr (Or.inl e))
      have h1:x≠Quotient3.lift1 w t:=by intro e; exact hp ((Quotient3.proj_eq_iff_lifts w x t).mpr (Or.inr (Or.inl e)))
      have h2:x≠Quotient3.lift2 w t:=by intro e; exact hp ((Quotient3.proj_eq_iff_lifts w x t).mpr (Or.inr (Or.inr e)))
      simp [hp,h0,h1,h2]
  change totalI ks _=_
  rw [hh,totalIAdd,totalIAdd]
  repeat rw [totalIOne ks _ _ (List.nodup_finRange _) (by simp [ks])]
theorem projICoeff (X:List (Fin (3*w))) (t:Fin w) :
 projI (3*w) w (Quotient3.proj w) (fun a=>Int.ofNat (coeff X a)) t=Int.ofNat (coeff (X.map (Quotient3.proj w)) t) := by
  unfold projI
  have e:(fun a:Fin (3*w)=>if Quotient3.proj w a=t then Int.ofNat (coeff X a) else 0)=(fun a:Fin (3*w)=>Int.ofNat (if Quotient3.proj w a=t then coeff X a else 0)):=by
    funext a; by_cases h:Quotient3.proj w a=t <;> simp [h]
  rw [e,totalICastNat]
  exact congrArg Int.ofNat (projCoeff (List.finRange (3*w)) X (List.nodup_finRange _) (fun _=>by simp) (Quotient3.proj w) t)
theorem fiberZeroLifts : Quotient3.lift0 w 0=0 ∧ Quotient3.lift1 w 0=Quotient3.p w ∧ Quotient3.lift2 w 0= -(Quotient3.p w) := by
  refine ⟨?_,?_,?_⟩
  · apply Fin.ext; rfl
  · apply Fin.ext; change (0:Nat)+w=w; omega
  · rw [Quotient3.neg_p]; apply Fin.ext; change (0:Nat)+2*w=2*w; omega
theorem kernelMembersByCount (X:List (Fin (3*w))) (hn:X.Nodup) (h:coeff (X.map (Quotient3.proj w)) 0=3) :
 (0:Fin (3*w))∈X ∧ Quotient3.p w∈X ∧ -(Quotient3.p w)∈X := by
  have he:=projICoeff w X 0
  rw [h] at he
  change totalI (List.finRange (3*w)) (fun a=>if Quotient3.proj w a=0 then Int.ofNat (coeff X a) else 0)=3 at he
  rw [fiberEvalI w] at he
  have hz:=fiberZeroLifts w
  rw [hz.1,hz.2.1,hz.2.2] at he
  rw [coeffIndicator X hn,coeffIndicator X hn,coeffIndicator X hn] at he
  by_cases h0:(0:Fin (3*w))∈X <;> by_cases hp:Quotient3.p w∈X <;> by_cases hm:-(Quotient3.p w)∈X <;> simp [h0,hp,hm] at he ⊢
theorem actualMomentProfile (B:List (Fin w)) (X:List (Fin (3*w))) (hn:B.Nodup) (h0:(0:Fin w)∉B) (hX:X.Nodup)
 (hc:∀z,coeff (X.map (Quotient3.proj w)) z=3*delta z+coeff B z+coeff B (-z))
 (L:Fin w→Fin (3*w)) (hl:∀g∈HallActualLift.signedU w B,L g∈X∧Quotient3.proj w (L g)=g)
 (hu:∀x∈X,∀g∈HallActualLift.signedU w B,Quotient3.proj w x=g→x=L g)
 (r:Fin (3*w)→Int) (t:Fin w) :
 projI (3*w) w (Quotient3.proj w) (fun x=>Int.ofNat (coeff X x)*r x) t =
 if t=0 then r 0+r (Quotient3.p w)+r (-(Quotient3.p w)) else if t∈HallActualLift.signedU w B then r (L t) else 0 := by
  let π:=Quotient3.proj w
  let ks:=List.finRange (3*w)
  by_cases ht:t=0
  · subst t
    have hz:=hc 0
    rw [show -(0:Fin w)=0 by grind only []] at hz
    rw [coeffIndicator B hn] at hz
    simp [delta,h0] at hz
    obtain ⟨hzero,hp,hm⟩:=kernelMembersByCount w X hX hz
    unfold projI
    rw [fiberEvalI]
    have e:=fiberZeroLifts w
    rw [e.1,e.2.1,e.2.2,coeffIndicator X hX,coeffIndicator X hX,coeffIndicator X hX]
    simp [hzero,hp,hm]
  · rw [if_neg ht]
    by_cases hU:t∈HallActualLift.signedU w B
    · rw [if_pos hU]
      have he : (fun x:Fin (3*w)=>if π x=t then Int.ofNat (coeff X x)*r x else 0)=(fun x=>if x=L t then r x else 0) := by
        funext x
        rw [coeffIndicator X hX]
        by_cases hx:x∈X <;> by_cases hp:π x=t
        · have e:=hu x hx t hU hp
          simp [e,(hl t hU).1,show π (L t)=t from (hl t hU).2]
        · have e:x≠L t:=by intro e; apply hp; rw [e]; exact (hl t hU).2
          simp [hx,hp,e]
        · have e:x≠L t:=by intro e; apply hx; rw [e]; exact (hl t hU).1
          simp [hx,hp,e]
        · have e:x≠L t:=by intro e; apply hx; rw [e]; exact (hl t hU).1
          simp [hx,hp,e]
      change totalI ks (fun x=>if π x=t then Int.ofNat (coeff X x)*r x else 0)=_
      rw [he,totalIOne ks _ _ (List.nodup_finRange _) (by simp [ks])]
    · rw [if_neg hU]
      unfold projI
      have hnone:∀x∈X,π x≠t:=by
        intro x hx hp
        have hx0:π x≠0:=by rw [hp]; exact ht
        exact hU (hp ▸ HallActualLift.nonkernelInU w B X hn hc x hx hx0)
      have e:(fun x:Fin (3*w)=>if π x=t then Int.ofNat (coeff X x)*r x else 0)=fun _=>0 := by
        funext x; rw [coeffIndicator X hX]
        by_cases hx:x∈X
        · simp [hx,hnone x hx]
        · by_cases hp:π x=t <;> simp [hx,hp]
      rw [e,totalIZero]
#print axioms fiberEvalI
#print axioms projICoeff
#print axioms fiberZeroLifts
#print axioms kernelMembersByCount
#print axioms actualMomentProfile
end HallNormalizedConv

namespace HallNormalizedConv
variable (n q:Nat) [NeZero n] [NeZero q]
def colMask (col:Fin n→Fin 3) (i:Fin 3) (f:Fin n→Int) (t:Fin n):Int:=if col t=i then f t else 0
def layerI (π:Fin n→Fin q) (col:Fin n→Fin 3) (i:Fin 3) (f:Fin n→Int):Fin q→Int:=projI n q π (colMask n col i f)
def layerN (π:Fin n→Fin q) (col:Fin n→Fin 3) (i:Fin 3) (f:Fin n→Int):Normal q:=mkN q (layerI n q π col i f)
theorem colMaskConv (col:Fin n→Fin 3) (hadd:∀a b,col (a+b)=col a+col b) (i:Fin 3) (u v:Fin n→Int):
 colMask n col i (convI n u v)=(fun t=>convI n (colMask n col 0 u) (colMask n col (i-0) v) t+convI n (colMask n col 1 u) (colMask n col (i-1) v) t+convI n (colMask n col 2 u) (colMask n col (i-2) v) t):=by
  funext t
  have he (a:Fin n):col (t-a)=col t-col a:=by
    have h:=hadd (t-a) a
    rw [show t-a+a=t by grind only []] at h
    grind only []
  unfold convI colMask
  rw [←totalIAdd,←totalIAdd]
  have point (a:Fin n): (if col t=i then u a*v (t-a) else 0)=
    (if col a=0 then u a else 0)*(if col (t-a)=i-0 then v (t-a) else 0)+
    (if col a=1 then u a else 0)*(if col (t-a)=i-1 then v (t-a) else 0)+
    (if col a=2 then u a else 0)*(if col (t-a)=i-2 then v (t-a) else 0):=by
    rcases FourfoldColorCounts.fin3Cases (col a) with h|h|h
    · have hh:col (t-a)=i-0↔col t=i:=by rw [he,h]; grind only []
      by_cases ht:col t=i <;> simp [h,hh,ht,show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide]
    · have hh:col (t-a)=i-1↔col t=i:=by rw [he,h]; grind only []
      by_cases ht:col t=i <;> simp [h,hh,ht,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide]
    · have hh:col (t-a)=i-2↔col t=i:=by rw [he,h]; grind only []
      by_cases ht:col t=i <;> simp [h,hh,ht,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  by_cases h:col t=i
  · rw [if_pos h]
    apply totalICongr; intro a
    simpa only [h,if_true] using point a
  · rw [if_neg h,←totalIZero (List.finRange n)]
    apply totalICongr; intro a
    simpa only [h,if_false,totalIZero] using point a
theorem layerNConv (π:Fin n→Fin q) (col:Fin n→Fin 3) (hp:∀a b,π (a+b)=π a+π b) (hc:∀a b,col (a+b)=col a+col b) (i:Fin 3) (u v:Fin n→Int):
 layerN n q π col i (convI n u v)=layerN n q π col 0 u*layerN n q π col (i-0) v+layerN n q π col 1 u*layerN n q π col (i-1) v+layerN n q π col 2 u*layerN n q π col (i-2) v:=by
  unfold layerN layerI
  rw [colMaskConv n col hc,projIAdd,projIAdd]
  have e (f g:Fin n→Int) : projI n q π (convI n f g)=convI q (projI n q π f) (projI n q π g):=funext (projIConv n q π hp f g)
  simp only [e,mkN_add,mkN_mul]
theorem layerNAdd (π:Fin n→Fin q) (col:Fin n→Fin 3) (i:Fin 3) (u v:Fin n→Int):layerN n q π col i (fun t=>u t+v t)=layerN n q π col i u+layerN n q π col i v:=by
  unfold layerN layerI
  have e:colMask n col i (fun t=>u t+v t)=(fun t=>colMask n col i u t+colMask n col i v t):=by funext t; unfold colMask; by_cases h:col t=i <;> simp [h]
  rw [e,projIAdd,mkN_add]
theorem layerNScale (π:Fin n→Fin q) (col:Fin n→Fin 3) (i:Fin 3) (z:Int) (u:Fin n→Int):layerN n q π col i (fun t=>z*u t)=scalarN q z*layerN n q π col i u:=by
  unfold layerN layerI
  have e:colMask n col i (fun t=>z*u t)=(fun t=>z*colMask n col i u t):=by funext t; unfold colMask; by_cases h:col t=i <;> simp [h]
  rw [e,projIScale,mkN_scaleI]
theorem layerNConst (π:Fin n→Fin q) (col:Fin n→Fin 3) (i:Fin 3) (m z:Int) (hFib:∀t:Fin q,layerI n q π col i (fun _=>1) t=m):layerN n q π col i (fun _=>z)=0:=by
  unfold layerN layerI
  have e:colMask n col i (fun _=>z)=(fun t=>z*colMask n col i (fun _=>1) t):=by funext t; unfold colMask; by_cases h:col t=i <;> simp [h]
  rw [e,projIScale]
  have he:projI n q π (colMask n col i (fun _=>1))=(fun _=>m):=funext hFib
  rw [he,mkN_const]
theorem layerNDelta (π:Fin n→Fin q) (col:Fin n→Fin 3) (i:Fin 3) (hp:π 0=0) (hc:col 0=0):layerN n q π col i (deltaI n)=if i=0 then (1:Normal q) else 0:=by
  unfold layerN layerI
  by_cases h:i=0
  · subst i
    have e:colMask n col 0 (deltaI n)=deltaI n:=by funext t; unfold colMask deltaI; by_cases e:t=0 <;> simp [e,hc]
    rw [e,projIDelta n q π hp,if_pos rfl]
    change mkN q (deltaI q)=scalarN q 1
    rw [scalarN_one]
    rfl
  · have e:colMask n col i (deltaI n)=(fun _=>0):=by funext t; unfold colMask deltaI; by_cases e:t=0 <;> simp [e,hc,Ne.symm h,h]
    rw [e,if_neg h]
    have hz:projI n q π (fun _=>0)=(fun _=>0):=by funext t; unfold projI; simp only [ite_self,totalIZero]
    rw [hz,mkN_const]
theorem layerNRhs (π:Fin n→Fin q) (col:Fin n→Fin 3) (i:Fin 3) (m C z:Int) (hp:π 0=0) (hc:col 0=0) (hFib:∀t:Fin q,layerI n q π col i (fun _=>1) t=m):layerN n q π col i (fun t=>C*deltaI n t+z)=if i=0 then scalarN q C else 0:=by
  rw [layerNAdd,layerNScale,layerNConst n q π col i m z hFib,layerNDelta n q π col i hp hc]
  by_cases h:i=0 <;> simp only [h,if_true,if_false] <;> grind only []
#print axioms colMaskConv
#print axioms layerNConv
#print axioms layerNAdd
#print axioms layerNScale
#print axioms layerNConst
#print axioms layerNDelta
#print axioms layerNRhs
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob FourfoldSums FourfoldStructural
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem rawFFbar (F:List (Fin (3*w))) (k:Nat) (hn:F.Nodup) (hs:F.length=k+1) (hu:DifferenceUnique (fun x=>x∈F)) (hc:∀g:Fin (3*w),g≠0→∃a b,a∈F∧b∈F∧g=a-b) (t:Fin (3*w)):
 convI (3*w) (fun s=>Int.ofNat (coeff F s)) (fun s=>Int.ofNat (coeff F (-s))) t=(k:Int)*deltaI (3*w) t+1:=by
  rw [convICastNat]
  have hneg:coeff (F.map (fun a:Fin (3*w)=>-a))=(fun s=>coeff F (-s)):=funext (coeffNeg F)
  rw [←hneg,diffAsConv (List.finRange (3*w)) F (List.nodup_finRange _) (fun _=>by simp)]
  by_cases h:t=0
  · subst t; rw [diffCoeffZero F hn,hs]; simp [deltaI] <;> rfl
  · obtain ⟨a,b,ha,hb,hab⟩:=hc t h
    rw [diffCoeffOne (fun x=>x∈F) hu F hn (by intro a ha; exact ha) t a b h ha hb hab.symm]
    simp [deltaI,h]
theorem rawXAddDelta (F:List (Fin (3*w))) (hn:F.Nodup) (h0:(0:Fin (3*w))∈F) (t:Fin (3*w)):
 Int.ofNat (coeff (symmetricX (eraseZero F)) t)+deltaI (3*w) t=Int.ofNat (coeff F t)+Int.ofNat (coeff F (-t)):=by
  let E:=eraseZero F
  have hP:=FourfoldKOneCases.eraseZeroPerm w F hn h0
  have hF (u:Fin (3*w)):(if (0:Fin (3*w))=u then 1 else 0)+coeff E u=coeff F u:=by
    have h:=coeffPermQ _ _ hP u
    change (if (0:Fin (3*w))=u then 1 else 0)+coeff E u=coeff F u at h
    exact h
  have hX:coeff (symmetricX E) t=(if (0:Fin (3*w))=t then 1 else 0)+coeff E t+coeff E (-t):=by
    change coeff (0::(E++E.map (fun a:Fin (3*w)=>-a))) t=_
    change (if (0:Fin (3*w))=t then 1 else 0)+coeff (E++E.map (fun a:Fin (3*w)=>-a)) t=_
    rw [coeffAppendCopies,coeffNeg]; omega
  have ha:=hF t; have hb:=hF (-t)
  change Int.ofNat (coeff (symmetricX E) t)+deltaI (3*w) t=Int.ofNat (coeff F t)+Int.ofNat (coeff F (-t))
  unfold deltaI
  have hz:(0:Fin (3*w))= -t↔t=0:=by grind only []
  by_cases ht:t=0
  · subst t
    have hneg:-(0:Fin (3*w))=0:=by grind only []
    rw [hneg] at hb hX ⊢
    simp at ha hb hX ⊢
    omega
  · have hnz:(0:Fin (3*w))≠t:=Ne.symm ht
    simp [ht,hnz,hz] at ha hb hX ⊢; omega
#print axioms rawFFbar
#print axioms rawXAddDelta
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob FourfoldSums
variable (n:Nat) [NeZero n]
theorem rawXSquare (X:List (Fin n)) (k:Nat) (hk:1≤k) (inv:Fin n→Fin n)
 (hI:∀t:Fin n,conv (List.finRange n) (coeff X) (coeff X) t+push inv (coeff X) t=(2*k-2)*delta t+4):
 ∀t:Fin n,convI n (fun s=>Int.ofNat (coeff X s)) (fun s=>Int.ofNat (coeff X s)) t+Int.ofNat (coeff X (inv t))=(2*(k:Int)-2)*deltaI n t+4:=by
  intro t
  rw [convICastNat]
  have he:=congrArg Int.ofNat (hI t)
  have hnat:2*k-2+2=2*k:=by omega
  have hh: Int.ofNat (2*k-2)+2=2*(k:Int):=congrArg Int.ofNat hnat
  by_cases ht:t=0
  · subst t; simp [delta,deltaI,push] at he ⊢; omega
  · simp [delta,deltaI,push,ht] at he ⊢; omega
#print axioms rawXSquare
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem weightedActualRecurrence (X:List (Fin (3*w))) (d:Fin (3*w)) (k:Nat) (hk:1≤k)
 (hI:∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff X) (coeff X) t+push (fun x=>d*x) (coeff X) t=(2*k-2)*delta t+4)
 (r:Fin (3*w)→Int) (hr0:r 0=0) (t:Fin w) :
 let A:=fun x=>Int.ofNat (coeff X x)
 projI (3*w) w (Quotient3.proj w) (fun x=>convI (3*w) A A x*r x) t + projI (3*w) w (Quotient3.proj w) (fun x=>A (d*x)*r x) t = 4*projI (3*w) w (Quotient3.proj w) r t := by
  let A:=fun x=>Int.ofNat (coeff X x)
  let π:=Quotient3.proj w
  let ks:=List.finRange (3*w)
  calc
    _=projI (3*w) w π (fun x=>(convI (3*w) A A x+A (d*x))*r x) t := by
      unfold projI; rw [←totalIAdd]; apply totalICongr; intro x
      by_cases hx:π x=t <;> simp [hx] <;> grind only []
    _=projI (3*w) w π (fun x=>4*r x) t := by
      unfold projI; apply totalICongr; intro x
      have hc:=rawXSquare (3*w) X k hk (fun x=>d*x) hI x
      change (if π x=t then (convI (3*w) A A x+A (d*x))*r x else 0)=(if π x=t then 4*r x else 0)
      change convI (3*w) A A x+A (d*x)=(2*(k:Int)-2)*deltaI (3*w) x+4 at hc
      rw [hc]
      by_cases hx:x=0
      · subst x; simp [hr0]
      · simp [deltaI,hx]
    _=_ := by
      unfold projI; rw [←totalIMulLeft]; apply totalICongr; intro x; change (if π x=t then 4*r x else 0)=4*(if π x=t then r x else 0); by_cases hx:π x=t <;> simp [hx]
def rI (x:Fin (3*w)) : Int := Int.ofNat (HallLiftCRT.rawColor w x).val
theorem rIAdd (a b:Fin (3*w)) : rI w (a+b)%3=(rI w a+rI w b)%3 := by
  have h:=congrArg Fin.val (HallLiftCRT.colorAdd w a b)
  change (HallLiftCRT.rawColor w (a+b)).val=((HallLiftCRT.rawColor w a).val+(HallLiftCRT.rawColor w b).val)%3 at h
  have e:=Nat.mod_add_div ((HallLiftCRT.rawColor w a).val+(HallLiftCRT.rawColor w b).val) 3
  rw [←h] at e
  have he:=congrArg Int.ofNat e
  change rI w (a+b)+3*Int.ofNat (((HallLiftCRT.rawColor w a).val+(HallLiftCRT.rawColor w b).val)/3)=rI w a+rI w b at he
  omega
theorem rIDouble (a:Fin (3*w)) : rI w (doubleIdx a)%3=(-rI w a)%3 := by
  unfold doubleIdx
  have h:=rIAdd w a a
  omega
#print axioms weightedActualRecurrence
#print axioms rIAdd
#print axioms rIDouble
end HallNormalizedConv

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem augConvI (u v:Fin q→Int) : totalI (List.finRange q) (convI q u v)=totalI (List.finRange q) u*totalI (List.finRange q) v := by
  unfold convI
  rw [totalISwap]
  calc
    _=totalI (List.finRange q) (fun a=>u a*totalI (List.finRange q) v) := by
      apply totalICongr; intro a; rw [totalIMulLeft]
      have he : totalI (List.finRange q) (fun t=>v (t-a))=totalI (List.finRange q) v := by
        apply totalIReindex (List.finRange q) (List.nodup_finRange _) (fun _=>by simp) (fun t=>t-a) (fun t=>t+a) <;> intro t <;> grind only []
      rw [he]
    _=_ := totalIMulRight _ _ _
theorem mkN_sub (f g:Fin q→Int) : mkN q (fun t=>f t-g t)=mkN q f-mkN q g := by
  apply Subtype.ext; funext t
  change (f t-g t)-(f 0-g 0)=(f t-f 0)-(g t-g 0)
  omega
theorem mkN_neg (f:Fin q→Int) : mkN q (fun t=> -f t)= -(mkN q f) := by
  apply Subtype.ext; funext t
  change -f t-(-f 0)= -(f t-f 0)
  omega
#print axioms augConvI
#print axioms mkN_sub
#print axioms mkN_neg
end HallNormalizedConv

namespace HallNormalizedConv
variable (n q:Nat) [NeZero n] [NeZero q]
theorem layerAutoI (π:Fin n→Fin q) (ρ:Fin n→Fin 3) (f inv:Fin n→Fin n) (g j:Fin q→Fin q) (h i:Fin 3→Fin 3)
 (hfi:∀a,f (inv a)=a) (hif:∀a,inv (f a)=a) (hgj:∀b,g (j b)=b) (hjg:∀b,j (g b)=b) (hhi:∀b,h (i b)=b) (hih:∀b,i (h b)=b)
 (hπ:∀a,π (f a)=g (π a)) (hρ:∀a,ρ (f a)=h (ρ a)) (X:Fin n→Int) (r:Fin 3) (t:Fin q):
 layerI n q π ρ r (fun a=>X (inv a)) t=layerI n q π ρ (i r) X (j t):=by
  unfold layerI
  have e: colMask n ρ r (fun a=>X (inv a))=(fun a=>colMask n ρ (i r) X (inv a)):=by
    funext a
    have he:=hρ (inv a)
    rw [hfi] at he
    have e:ρ a=r↔ρ (inv a)=i r:=by
      constructor
      · intro hh; rw [hh] at he; have e:=congrArg i he; rw [hih] at e; exact e.symm
      · intro hh; rw [he,hh,hhi]
    simp only [colMask,e]
  rw [e,projIAuto n q π f inv g j hfi hif hjg hgj hπ]
theorem layerNAuto (π:Fin n→Fin q) (ρ:Fin n→Fin 3) (f inv:Fin n→Fin n) (g j:Fin q→Fin q) (h i:Fin 3→Fin 3)
 (hfi:∀a,f (inv a)=a) (hif:∀a,inv (f a)=a) (hgj:∀b,g (j b)=b) (hjg:∀b,j (g b)=b) (hhi:∀b,h (i b)=b) (hih:∀b,i (h b)=b)
 (hπ:∀a,π (f a)=g (π a)) (hρ:∀a,ρ (f a)=h (ρ a)) (hj0:j 0=0) (X:Fin n→Int) (r:Fin 3):
 layerN n q π ρ r (fun a=>X (inv a))=autoN q j hj0 (layerN n q π ρ (i r) X):=by
  unfold layerN
  rw [mkN_auto]
  apply congrArg (mkN q)
  funext t
  exact layerAutoI n q π ρ f inv g j h i hfi hif hgj hjg hhi hih hπ hρ X r t
theorem layerSymI (π:Fin n→Fin q) (ρ:Fin n→Fin 3) (hπ:∀a,π (-a)= -π a) (hρ:∀a,ρ (-a)= -ρ a) (X:Fin n→Int) (hX:∀a,X (-a)=X a) (r:Fin 3) (t:Fin q): layerI n q π ρ (-r) X (-t)=layerI n q π ρ r X t:=by
  have H:=layerAutoI n q π ρ Neg.neg Neg.neg Neg.neg Neg.neg Neg.neg Neg.neg (by intro a; grind only []) (by intro a; grind only []) (by intro a; grind only []) (by intro a; grind only []) (by intro a; grind only []) (by intro a; grind only []) hπ hρ X r t
  rw [show (fun a:Fin n=>X (-a))=X from funext hX] at H
  exact H.symm
#print axioms layerAutoI
#print axioms layerNAuto
#print axioms layerSymI
end HallNormalizedConv
namespace HallNormalizedConv
variable (n w q:Nat) [NeZero n] [NeZero w] [NeZero q]
theorem projICompose (π:Fin n→Fin w) (ψ:Fin w→Fin q) (u:Fin n→Int):
 projI w q ψ (projI n w π u)=projI n q (fun a=>ψ (π a)) u := by
  funext t
  unfold projI
  change totalI (List.finRange w) (fun a=>if ψ a=t then projI n w π u a else 0)=_
  have e:(fun a:Fin w=>if ψ a=t then projI n w π u a else 0)=(fun a=>projI n w π u a*(if ψ a=t then 1 else 0)):=by
    funext a; by_cases h:ψ a=t <;> simp [h]
  rw [e,projIWeighted n w π u]
  apply totalICongr; intro a; by_cases h:ψ (π a)=t <;> simp [h]
theorem projectN_layerN (π:Fin n→Fin w) (ψ:Fin w→Fin q) (ρ:Fin n→Fin 3) (r:Fin 3) (u:Fin n→Int) (c:Int)
 (hFib:∀t,totalI (List.finRange w) (fun a=>if ψ a=t then (1:Int) else 0)=c):
 projectN w q ψ (layerN n w π ρ r u)=layerN n q (fun a=>ψ (π a)) ρ r u := by
  apply Subtype.ext
  change normI q (projI w q ψ (normI w (layerI n w π ρ r u)))=normI q (layerI n q (fun a=>ψ (π a)) ρ r u)
  rw [projINorm w q ψ c hFib]
  unfold layerI
  rw [projICompose]
#print axioms projICompose
#print axioms projectN_layerN
end HallNormalizedConv

namespace HallQuadraticPair
variable {R:Type} [Lean.Grind.CommRing R]
def evalPlus (a0 a1 a2:R):R×R := (a0-a1,a2-a1)
def evalMinus (a0 a1 a2:R):R×R := (a0-a2,a1-a2)
theorem evalPlusConv (a0 a1 a2 b0 b1 b2:R):
 evalPlus (a0*b0+a1*b2+a2*b1) (a0*b1+a1*b0+a2*b2) (a0*b2+a1*b1+a2*b0)=pairProduct (evalPlus a0 a1 a2) (evalPlus b0 b1 b2) := by
  unfold evalPlus pairProduct mulPair; apply Prod.ext <;> grind only []
theorem evalMinusConv (a0 a1 a2 b0 b1 b2:R):
 evalMinus (a0*b0+a1*b2+a2*b1) (a0*b1+a1*b0+a2*b2) (a0*b2+a1*b1+a2*b0)=pairProduct (evalMinus a0 a1 a2) (evalMinus b0 b1 b2) := by
  unfold evalMinus pairProduct mulPair; apply Prod.ext <;> grind only []
def pMap (σ:R→R) (a:R×R):R×R:=(σ a.1,σ a.2)
theorem layerStepPlus (σ:R→R) (hs:∀a b:R,σ (a-b)=σ a-σ b) (C x0 x1 x2:R)
 (h0:x0*x0+x1*x2+x2*x1+σ x0=C)
 (h1:x0*x1+x1*x0+x2*x2+σ x2=0)
 (h2:x0*x2+x1*x1+x2*x0+σ x1=0):
 pSub (C,0) (pairProduct (evalPlus x0 x1 x2) (evalPlus x0 x1 x2))=pMap σ (evalMinus x0 x1 x2):=by
  rw [←evalPlusConv]
  unfold pSub pMap evalPlus evalMinus
  rw [hs,hs]
  apply Prod.ext <;> grind only []
theorem layerStepMinus (σ:R→R) (hs:∀a b:R,σ (a-b)=σ a-σ b) (C x0 x1 x2:R)
 (h0:x0*x0+x1*x2+x2*x1+σ x0=C)
 (h1:x0*x1+x1*x0+x2*x2+σ x2=0)
 (h2:x0*x2+x1*x1+x2*x0+σ x1=0):
 pSub (C,0) (pairProduct (evalMinus x0 x1 x2) (evalMinus x0 x1 x2))=pMap σ (evalPlus x0 x1 x2):=by
  rw [←evalMinusConv]
  unfold pSub pMap evalPlus evalMinus
  rw [hs,hs]
  apply Prod.ext <;> grind only []
def pStep (C x:R×R):R×R:=pSub C (pairProduct x x)
def pMapIter (σ:R→R) (x:R×R):Nat→R×R |0=>x|n+1=>pMap σ (pMapIter σ x n)
theorem pStepMap (σ:R→R) (hs:∀a b:R,σ (a-b)=σ a-σ b) (ha:∀a b:R,σ (a+b)=σ a+σ b) (hm:∀a b:R,σ (a*b)=σ a*σ b) (C x:R×R) (hC:pMap σ C=C):pStep C (pMap σ x)=pMap σ (pStep C x):=by
  unfold pStep
  have hp:pMap σ (pairProduct x x)=pairProduct (pMap σ x) (pMap σ x):=by
    unfold pMap pairProduct mulPair
    apply Prod.ext <;> simp only [hs,ha,hm]
  have hsub:pMap σ (pSub C (pairProduct x x))=pSub (pMap σ C) (pMap σ (pairProduct x x)):=by unfold pMap pSub; apply Prod.ext <;> simp only [hs]
  rw [hsub,hp,hC]
theorem pStepMapIter (σ:R→R) (hs:∀a b:R,σ (a-b)=σ a-σ b) (ha:∀a b:R,σ (a+b)=σ a+σ b) (hm:∀a b:R,σ (a*b)=σ a*σ b) (C x:R×R) (hC:pMap σ C=C) (n:Nat):pStep C (pMapIter σ x n)=pMapIter σ (pStep C x) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pMapIter,pStepMap σ hs ha hm C _ hC,ih,pMapIter]
theorem pMapIterShift (σ:R→R) (x:R×R) (n:Nat):pMapIter σ (pMap σ x) n=pMapIter σ x (n+1):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pMapIter,ih,pMapIter]; rfl
theorem pIterTwist (σ:R→R) (hs:∀a b:R,σ (a-b)=σ a-σ b) (ha:∀a b:R,σ (a+b)=σ a+σ b) (hm:∀a b:R,σ (a*b)=σ a*σ b) (C a b:R×R) (hC:pMap σ C=C) (hab:pStep C a=pMap σ b) (hba:pStep C b=pMap σ a) (n:Nat):pIter C a n=pMapIter σ (if n%2=0 then a else b) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change pStep C (pIter C a n)=_
    rw [ih,pStepMapIter σ hs ha hm C _ hC]
    by_cases h:n%2=0
    · have h':(n+1)%2≠0:=by omega
      rw [if_pos h,if_neg h',hab,pMapIterShift]
    · have h':(n+1)%2=0:=by omega
      rw [if_neg h,if_pos h',hba,pMapIterShift]
theorem pMapIterCoords (σ:R→R) (x:R×R) (n:Nat):pMapIter σ x n=(HallOdd.itN σ x.1 n,HallOdd.itN σ x.2 n):=by
  induction n with
  | zero=>cases x; rfl
  | succ n ih=>rw [pMapIter,ih]; rfl
#print axioms evalPlusConv
#print axioms evalMinusConv
#print axioms layerStepPlus
#print axioms layerStepMinus
#print axioms pStepMap
#print axioms pStepMapIter
#print axioms pMapIterShift
#print axioms pIterTwist
#print axioms pMapIterCoords
end HallQuadraticPair

namespace HallActualLift
open FourfoldStructural FourfoldSums HallFrob HallLiftCRT
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem actualLiftRows (B:List (Fin w)) (F:List (Fin (3*w))) (L:Fin w→Fin (3*w))
 (hn:B.Nodup) (h0:(0:Fin w)∉B) (hd:∀g∈B,-g∉B)
 (hw:w%3=1) (hu:DifferenceUnique (fun x=>x∈F)) (hf0:(0:Fin (3*w))∈F)
 (σ:Fin (3*w)→Fin (3*w)) (hc:∀x,x∈F→σ x∈F) (hz:∀x,x+σ x+σ (σ x)=0)
 (hσ0:σ 0=0) (hσneg:∀x,σ (-x)= -(σ x)) (hcyc:∀x,σ (σ (σ x))=x)
 (hfix:∀x,σ x=x↔Quotient3.proj w x=0)
 (hprofile:∀z,coeff ((symmetricX (eraseZero F)).map (Quotient3.proj w)) z=3*delta z+coeff B z+coeff B (-z))
 (hLift:∀g∈signedU w B,L g∈symmetricX (eraseZero F)∧Quotient3.proj w (L g)=g)
 (hUnique:∀x∈symmetricX (eraseZero F),∀g∈signedU w B,Quotient3.proj w x=g→x=L g) :
 ∀g∈signedU w B,pairTally (HallIncidence.liftP (fun a=>rawColor w (L a)) g) (signedU w B) (signedU w B)=2 := by
  let U:=signedU w B
  let X:=symmetricX (eraseZero F)
  obtain ⟨hUn,hU0,hneg,hLen⟩:=signedFacts w B hn h0 hd
  have hcl:=sigmaSignedClosed w F σ hc hσ0 hσneg hcyc
  have hsupp:=nonkernelInU w B X hn hprofile
  obtain ⟨horb,huniq⟩:=actualOrbitTransport w U X L hU0 hLift hUnique hsupp σ hcl hcyc hz hfix
  have hN:∀a∈U,L a≠0:=by
    intro a ha h
    have he:Quotient3.proj w (L a)=a:=(hLift a ha).2
    rw [h,Quotient3.proj_zero] at he
    exact hU0 (he ▸ ha)
  have hF:∀a∈U,L a∈F∨-L a∈F:=by
    intro a ha
    rcases (symmetricXMem _ _).mp (hLift a ha).1 with he|he|he
    · exact False.elim (hN a ha he)
    · exact Or.inl ((eraseZeroMem _ _).mp he).1
    · exact Or.inr ((eraseZeroMem _ _).mp he).1
  have hCRT:∀a∈U,∀b∈U,∀c∈U,a+b+c=0→(L a+L b+L c=0↔rawColor w (L a)+rawColor w (L b)+rawColor w (L c)=0):=by
    intro a ha b hb c hc' hsum
    apply HallLiftCRT.triangleLift w hw
    rw [(hLift a ha).2,(hLift b hb).2,(hLift c hc').2]; exact hsum
  have hOrb:∀a∈U,∀b∈U,∀c∈U,L a+L b+L c=0→(L a=σ (L c)∧L b=σ (σ (L c)))∨(L a=σ (σ (L c))∧L b=σ (L c)):=by
    intro a ha b hb c hc' hsum
    exact HallLiftActual.signedOrbitPair (fun x=>x∈F) hu hf0 σ hc hz hσneg (L a) (L b) (L c) (hN a ha) (hN b hb) (hN c hc') (hF a ha) (hF b hb) (hF c hc') hsum
  exact HallIncidence.liftRowsTwo U hUn hneg (fun a=>rawColor w (L a)) L σ horb (fun c _=>hz (L c)) hCRT huniq hOrb
#print axioms actualLiftRows
end HallActualLift

namespace HallIncidence
open FourfoldStructural FourfoldSums HallFrob HallActualLift HallLiftCRT
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem actualLambdaFiveFromLifts (B:List (Fin w)) (hn:B.Nodup) (h0:(0:Fin w)∉B) (hd:∀z∈B,-z∉B) (k:Nat) (j:Fin w)
 (hw:w%3=1) (F:List (Fin (3*w))) (hu:DifferenceUnique (fun x=>x∈F)) (hf0:(0:Fin (3*w))∈F)
 (σ:Fin (3*w)→Fin (3*w)) (hc:∀x,x∈F→σ x∈F) (hz:∀x,x+σ x+σ (σ x)=0) (hr:∀x,rawColor w (σ x)=rawColor w x)
 (L:Fin w→Fin (3*w)) (hLift:∀g∈signedU w B,L g∈symmetricX (eraseZero F)∧Quotient3.proj w (L g)=g)
 (hl:∀g∈signedU w B,pairTally (liftP (fun a=>rawColor w (L a)) g) (signedU w B) (signedU w B)=2)
 (hI:∀t:Fin w,conv (List.finRange w) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t+6*(coeff B t+coeff B (-t))+push (fun a=>j*a) (fun t=>coeff B t+coeff B (-t)) t=(2*k-14)*delta t+12)
 (PF QF:Fin w→Nat)
 (hP:∀a,PF a%3=((coeff B a+coeff B (-a))*(rawColor w (L a)).val)%3)
 (hQ:∀a,QF a%3=((coeff B a+coeff B (-a))*((rawColor w (L a)).val*(rawColor w (L a)).val)+2*delta a)%3)
 (hEq:∀a,conv (List.finRange w) PF PF a%3=conv (List.finRange w) (fun a=>coeff B a+coeff B (-a)) QF a%3) :
 ∀g∈signedU w B,pairTally (fun a b=>decide (a+b=g)) (signedU w B) (signedU w B)=5 := by
  let U:=signedU w B
  let r:=fun a:Fin w=>rawColor w (L a)
  obtain ⟨hUn,hU0,hneg,hLen⟩:=signedFacts w B hn h0 hd
  have hcoeff:coeff U=(fun a=>coeff B a+coeff B (-a)):=by
    funext a; change coeff (B++B.map (fun x=>-x)) a=_
    rw [coeffAppendCopies,coeffNeg]
  have hI':∀t:Fin w,conv (List.finRange w) (coeff U) (coeff U) t+6*coeff U t+coeff U (j*t)=(2*k-14)*delta t+12:=by simpa only [hcoeff,push] using hI
  have hP':∀a,PF a%3=(coeff U a*(r a).val)%3:=by simpa only [hcoeff,r] using hP
  have hQ':∀a,QF a%3=(coeff U a*((r a).val*(r a).val)+2*delta a)%3:=by simpa only [hcoeff,r] using hQ
  have hEq':∀a,conv (List.finRange w) PF PF a%3=conv (List.finRange w) (coeff U) QF a%3:=by simpa only [hcoeff] using hEq
  have hL:=actualZeroTriangle w F U L hw hu hf0 σ hc hz hr hU0 hLift
  have hBounds:=actualLambdaBounds w U hUn hU0 k j hI'
  have hMaj:=majorTwoFullMoments w U hUn r PF QF hP' hQ' hEq' hneg hL (fun g hg=>(hBounds g hg).2)
  exact actualLambdaFive U r hneg hL hl hMaj (fun g hg=>(hBounds g hg).1)
#print axioms actualLambdaFiveFromLifts
end HallIncidence

namespace HallActualLift
open FourfoldFixedness
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem castHallPoly (v:Nat) [NeZero v] (hv:v=3*w) (a:Fin v) (hP:1+a+a*a=0) :
 (1:Fin (3*w))+Fin.cast hv a+Fin.cast hv a*Fin.cast hv a=0:=by
  subst v
  have e:Fin.cast (rfl:3*w=3*w) a=a:=Fin.ext rfl
  rw [e]
  exact hP
theorem hallPolyActual (k:Nat) (hv:k*k+k+1=3*w) : (1:Fin (3*w))+Fin.ofNat (3*w) k+Fin.ofNat (3*w) k*Fin.ofNat (3*w) k=0:=by
  letI : NeZero (k*k+k+1) := ⟨by omega⟩
  have h:=castHallPoly w (k*k+k+1) hv (Fin.ofNat (k*k+k+1) k) (hallPolyFin k)
  have he:Fin.cast hv (Fin.ofNat (k*k+k+1) k)=Fin.ofNat (3*w) k:=by
    apply Fin.ext
    change k%(k*k+k+1)=k%(3*w)
    rw [hv]
  rwa [he] at h
theorem hallActualActions (k:Nat) (hv:k*k+k+1=3*w) (hk:k%3=1) :
 let σ:=fun x:Fin (3*w)=>Fin.ofNat (3*w) k*x
 σ 0=0 ∧ (∀x,σ (-x)= -(σ x)) ∧ (∀x,σ (σ (σ x))=x) ∧ (∀x,x+σ x+σ (σ x)=0) ∧ (∀x,σ x=x↔Quotient3.proj w x=0) := by
  let a:=Fin.ofNat (3*w) k
  let σ:=fun x:Fin (3*w)=>a*x
  have hp:1+a+a*a=0:=hallPolyActual w k hv
  have hcube:a*a*a=1:=by have h:=congrArg (fun z:Fin (3*w)=>z*(a-1)) hp; grind only []
  have hz:∀x:Fin (3*w),x+σ x+σ (σ x)=0:=by
    intro x
    calc
      _=(1+a+a*a)*x:=by unfold σ; grind only []
      _=0:=by rw [hp]; grind only []
  have hcycle:∀x:Fin (3*w),σ (σ (σ x))=x:=by
    intro x
    calc
      _=(a*a*a)*x:=by unfold σ; grind only []
      _=x:=by rw [hcube]; grind only []
  exact ⟨by change a*0=0; grind only [],by intro x; change a*(-x)= -(a*x); grind only [],hcycle,hz,hallFixedIffKernel w k hk σ (fun _=>rfl) (by intro x he; have h:=hz x; rwa [he,he] at h)⟩
#print axioms castHallPoly
#print axioms hallPolyActual
#print axioms hallActualActions
end HallActualLift

namespace HallNormalizedConv
open HallLiftCRT Quotient3
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem colorLiftOne (hw:w%3=1) (t:Fin w) : rawColor w (lift1 w t)=rawColor w (lift0 w t)+1 := by
  apply Fin.ext
  change (t.val+w)%3=(t.val%3+1)%3
  rw [Nat.add_mod t.val w,hw]
theorem colorLiftTwo (hw:w%3=1) (t:Fin w) : rawColor w (lift2 w t)=rawColor w (lift0 w t)+2 := by
  apply Fin.ext
  change (t.val+2*w)%3=(t.val%3+2)%3
  have he:(2*w)%3=2:=by omega
  rw [Nat.add_mod t.val (2*w),he]
theorem jointFiberOne (hw:w%3=1) (i:Fin 3) (t:Fin w) :
 layerI (3*w) w (proj w) (rawColor w) i (fun _=>1) t=1:=by
  unfold layerI projI
  rw [fiberEvalI w]
  unfold colMask
  rw [colorLiftOne w hw,colorLiftTwo w hw]
  change ((if rawColor w (lift0 w t)=i then (1:Int) else 0)+(if rawColor w (lift0 w t)+1=i then (1:Int) else 0)+(if rawColor w (lift0 w t)+2=i then (1:Int) else 0))=1
  rcases FourfoldColorCounts.fin3Cases (rawColor w (lift0 w t)) with h|h|h <;> rcases FourfoldColorCounts.fin3Cases i with e|e|e <;> rw [h,e] <;> decide
#print axioms colorLiftOne
#print axioms colorLiftTwo
#print axioms jointFiberOne
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob FourfoldSums FourfoldStructural HallLiftCRT Quotient3
variable (w:Nat) [NeZero w] [NeZero (3*w)]
def actualLayer (F:List (Fin (3*w))) (i:Fin 3):Normal w:=layerN (3*w) w (Quotient3.proj w) (rawColor w) i (fun s=>Int.ofNat (coeff F s))
def invertN (x:Normal w):Normal w:=autoN w Neg.neg (by grind only []) x
theorem actualLayerNeg (F:List (Fin (3*w))) (i:Fin 3):layerN (3*w) w (Quotient3.proj w) (rawColor w) i (fun s=>Int.ofNat (coeff F (-s)))=invertN w (actualLayer w F (-i)):=by
  unfold invertN actualLayer
  exact layerNAuto (3*w) w (Quotient3.proj w) (rawColor w) Neg.neg Neg.neg Neg.neg Neg.neg Neg.neg Neg.neg (by intro a; grind only []) (by intro a; grind only []) (by intro a; grind only []) (by intro a; grind only []) (by intro a; grind only []) (by intro a; grind only []) (proj_neg w) (colorNeg w) (by grind only []) (fun s:Fin (3*w)=>Int.ofNat (coeff F s)) i
theorem actualFFbarLayers (F:List (Fin (3*w))) (k:Nat) (hw:w%3=1) (hn:F.Nodup) (hs:F.length=k+1) (hu:DifferenceUnique (fun x=>x∈F)) (hc:∀g:Fin (3*w),g≠0→∃a b,a∈F∧b∈F∧g=a-b):
 let a:=actualLayer w F 1; let b:=actualLayer w F 0; let c:=actualLayer w F 2
 let aa:=invertN w a; let bb:=invertN w b; let cc:=invertN w c
 a*aa+b*bb+c*cc=scalarN w (Int.ofNat k) ∧ b*aa+c*bb+a*cc=0 ∧ bb*a+cc*b+aa*c=0 ∧ (a+b+c)*(aa+bb+cc)=scalarN w (Int.ofNat k):=by
  let a:=actualLayer w F 1; let b:=actualLayer w F 0; let c:=actualLayer w F 2
  let aa:=invertN w a; let bb:=invertN w b; let cc:=invertN w c
  let u:=fun s:Fin (3*w)=>Int.ofNat (coeff F s)
  let v:=fun s:Fin (3*w)=>Int.ofNat (coeff F (-s))
  have rows (i:Fin 3):actualLayer w F 0*invertN w (actualLayer w F (-(i-0)))+actualLayer w F 1*invertN w (actualLayer w F (-(i-1)))+actualLayer w F 2*invertN w (actualLayer w F (-(i-2)))=(if i=0 then scalarN w (Int.ofNat k) else 0):=by
    have e:=congrArg (layerN (3*w) w (Quotient3.proj w) (rawColor w) i) (funext (rawFFbar w F k hn hs hu hc))
    change layerN (3*w) w (Quotient3.proj w) (rawColor w) i (convI (3*w) u v)=layerN (3*w) w (Quotient3.proj w) (rawColor w) i (fun t=>Int.ofNat k*deltaI (3*w) t+1) at e
    rw [layerNConv (3*w) w (Quotient3.proj w) (rawColor w) (proj_add w) (colorAdd w),layerNRhs (3*w) w (Quotient3.proj w) (rawColor w) i 1 (Int.ofNat k) 1 (proj_zero w) (colorZero w) (jointFiberOne w hw i)] at e
    change actualLayer w F 0*layerN (3*w) w (Quotient3.proj w) (rawColor w) (i-0) (fun s=>Int.ofNat (coeff F (-s)))+actualLayer w F 1*layerN (3*w) w (Quotient3.proj w) (rawColor w) (i-1) (fun s=>Int.ofNat (coeff F (-s)))+actualLayer w F 2*layerN (3*w) w (Quotient3.proj w) (rawColor w) (i-2) (fun s=>Int.ofNat (coeff F (-s)))=_ at e
    rw [actualLayerNeg,actualLayerNeg,actualLayerNeg] at e
    exact e
  have h0:=rows 0
  have h1:=rows 1
  have h2:=rows 2
  rw [show -((0:Fin 3)-0)=0 by decide,show -((0:Fin 3)-1)=1 by decide,show -((0:Fin 3)-2)=2 by decide,if_pos rfl] at h0
  rw [show -((1:Fin 3)-0)=2 by decide,show -((1:Fin 3)-1)=0 by decide,show -((1:Fin 3)-2)=1 by decide,if_neg (by decide: (1:Fin 3)≠0)] at h1
  rw [show -((2:Fin 3)-0)=1 by decide,show -((2:Fin 3)-1)=2 by decide,show -((2:Fin 3)-2)=0 by decide,if_neg (by decide: (2:Fin 3)≠0)] at h2
  change b*bb+a*aa+c*cc=_ at h0
  change b*cc+a*bb+c*aa=0 at h1
  change b*aa+a*cc+c*bb=0 at h2
  refine ⟨?_,?_,?_,?_⟩ <;> grind only []
theorem actualXLayers (F:List (Fin (3*w))) (hn:F.Nodup) (h0:(0:Fin (3*w))∈F):
 let X:=symmetricX (eraseZero F)
 let a:=actualLayer w F 1;let b:=actualLayer w F 0;let c:=actualLayer w F 2
 actualLayer w X 0=b+invertN w b-1 ∧ actualLayer w X 1=a+invertN w c ∧ actualLayer w X 2=c+invertN w a:=by
  let X:=symmetricX (eraseZero F)
  have rows (i:Fin 3):actualLayer w X i+(if i=0 then (1:Normal w) else 0)=actualLayer w F i+invertN w (actualLayer w F (-i)):=by
    have e:=congrArg (layerN (3*w) w (Quotient3.proj w) (rawColor w) i) (funext (rawXAddDelta w F hn h0))
    simp only [layerNAdd] at e
    rw [layerNDelta (3*w) w (Quotient3.proj w) (rawColor w) i (proj_zero w) (colorZero w),actualLayerNeg] at e
    exact e
  have e0:=rows 0;have e1:=rows 1;have e2:=rows 2
  rw [if_pos rfl,show -(0:Fin 3)=0 by decide] at e0
  rw [if_neg (by decide:(1:Fin 3)≠0),show -(1:Fin 3)=2 by decide] at e1
  rw [if_neg (by decide:(2:Fin 3)≠0),show -(2:Fin 3)=1 by decide] at e2
  exact ⟨by grind only [],by grind only [],by grind only []⟩
#print axioms actualLayerNeg
#print axioms actualFFbarLayers
#print axioms actualXLayers
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob HallLiftCRT Quotient3
variable (n q:Nat) [NeZero n] [NeZero q]
theorem layerNSum (π:Fin n→Fin q) (col:Fin n→Fin 3) (u:Fin n→Int):layerN n q π col 0 u+layerN n q π col 1 u+layerN n q π col 2 u=mkN q (projI n q π u):=by
  unfold layerN layerI
  rw [←mkN_add,←mkN_add]
  have he:projI n q π (fun t=>colMask n col 0 u t+colMask n col 1 u t+colMask n col 2 u t)=(fun t=>projI n q π (colMask n col 0 u) t+projI n q π (colMask n col 1 u) t+projI n q π (colMask n col 2 u) t):=by rw [projIAdd,projIAdd]
  rw [←he]
  apply congrArg (mkN q)
  apply congrArg (projI n q π)
  funext t
  unfold colMask
  rcases FourfoldColorCounts.fin3Cases (col t) with h|h|h <;> simp [h,show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
theorem projICastNat (π:Fin n→Fin q) (u:Fin n→Nat) (t:Fin q):projI n q π (fun s=>Int.ofNat (u s)) t=Int.ofNat (HallFrob.proj (List.finRange n) π u t):=by
  unfold projI HallFrob.proj
  rw [←totalICastNat]
  apply totalICongr; intro a; by_cases h:π a=t <;> simp [h]
#print axioms layerNSum
#print axioms projICastNat
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob HallLiftCRT Quotient3 FourfoldSums
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem actualXSum (X:List (Fin (3*w))) (B:List (Fin w)) (hprofile:∀t:Fin w,coeff (X.map (Quotient3.proj w)) t=3*delta t+coeff B t+coeff B (-t)):
 actualLayer w X 0+actualLayer w X 1+actualLayer w X 2=3+mkN w (fun t=>Int.ofNat (coeff B t+coeff B (-t))):=by
  unfold actualLayer
  rw [layerNSum]
  have he:projI (3*w) w (Quotient3.proj w) (fun s=>Int.ofNat (coeff X s))=(fun t=>3*deltaI w t+Int.ofNat (coeff B t+coeff B (-t))):=by
    funext t
    rw [projICastNat,projCoeff _ _ (List.nodup_finRange _) (fun _=>by simp),hprofile]
    by_cases h:t=0 <;> simp [delta,deltaI,h] <;> omega
  rw [he,mkN_add]
  have hh:mkN w (fun t=>3*deltaI w t)=(3:Normal w):=by
    have e:=mkN_scalar w 3 0
    change mkN w (fun t=>3*deltaI w t)=scalarN w 3
    simpa only [Int.add_zero] using e
  rw [hh]
#print axioms actualXSum
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob
variable (n q:Nat) [NeZero n] [NeZero q]
theorem threeXRows (π:Fin n→Fin q) (ρ:Fin n→Fin 3) (hp:∀a b,π (a+b)=π a+π b) (hc:∀a b,ρ (a+b)=ρ a+ρ b) (hp0:π 0=0) (hc0:ρ 0=0)
 (fib:∀i:Fin 3,∃m:Int,∀t:Fin q,layerI n q π ρ i (fun _=>1) t=m)
 (d:Fin n) (j:Fin q) (hdi:∀a:Fin n,doubleIdx (d*a)=a) (hid:∀a:Fin n,d*doubleIdx a=a) (hji:∀a:Fin q,doubleIdx (j*a)=a) (hij:∀a:Fin q,j*doubleIdx a=a) (hj0:j*0=0)
 (X:Fin n→Int) (C:Int) (hI:∀t,convI n X X t+X (d*t)=C*deltaI n t+4):
 let L:=fun i=>layerN n q π ρ i X
 let σ:=autoN q (fun a=>j*a) hj0
 (L 0*L 0+L 1*L 2+L 2*L 1+σ (L 0)=scalarN q C) ∧
 (L 0*L 1+L 1*L 0+L 2*L 2+σ (L 2)=0) ∧
 (L 0*L 2+L 1*L 1+L 2*L 0+σ (L 1)=0):=by
  let L:=fun i=>layerN n q π ρ i X
  let σ:=autoN q (fun a=>j*a) hj0
  have hneg3:∀a:Fin 3,doubleIdx a= -a:=by intro a;rcases FourfoldColorCounts.fin3Cases a with h|h|h <;> rw [h] <;> decide
  have hh (i:Fin 3): L 0*L (i-0)+L 1*L (i-1)+L 2*L (i-2)+σ (L (-i))=if i=0 then scalarN q C else 0:=by
    obtain ⟨m,hm⟩:=fib i
    have e:=congrArg (layerN n q π ρ i) (funext hI)
    rw [layerNAdd,layerNConv n q π ρ hp hc,layerNAuto n q π ρ doubleIdx (fun a=>d*a) doubleIdx (fun a=>j*a) Neg.neg Neg.neg hdi hid hji hij (by intro x;grind only []) (by intro x;grind only []) (by intro x;exact hp x x) (by intro x;change ρ (x+x)= -(ρ x);rw [hc];exact hneg3 (ρ x)) hj0,layerNRhs n q π ρ i m C 4 hp0 hc0 hm] at e
    exact e
  refine ⟨?_,?_,?_⟩
  · have e:=hh 0
    rw [show (0:Fin 3)-0=0 from by decide,show (0:Fin 3)-1=2 from by decide,show (0:Fin 3)-2=1 from by decide,show -(0:Fin 3)=0 from by decide,if_pos rfl] at e
    exact e
  · have e:=hh 1
    rw [show (1:Fin 3)-0=1 from by decide,show (1:Fin 3)-1=0 from by decide,show (1:Fin 3)-2=2 from by decide,show -(1:Fin 3)=2 from by decide,if_neg (by decide: (1:Fin 3)≠0)] at e
    exact e
  · have e:=hh 2
    rw [show (2:Fin 3)-0=2 from by decide,show (2:Fin 3)-1=1 from by decide,show (2:Fin 3)-2=0 from by decide,show -(2:Fin 3)=1 from by decide,if_neg (by decide: (2:Fin 3)≠0)] at e
    exact e
#print axioms threeXRows
end HallNormalizedConv

namespace HallNormalizedConv
theorem iterInverseCancel {α:Type} (f g:α→α) (hfg:∀a,f (g a)=a) (n:Nat) (x:α) : HallPeriod.iter f n (HallPeriod.iter g n x)=x := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    calc
      _=HallPeriod.iter f n (f (HallPeriod.iter g (n+1) x)):=by
        have h:=HallPeriod.iterAdd f 1 n (HallPeriod.iter g (n+1) x)
        rw [show 1+n=n+1 by omega] at h
        exact h
      _=HallPeriod.iter f n (HallPeriod.iter g n x):=by rw [HallPeriod.iter,hfg]
      _=x:=ih
open HallFrob HallOdd HallQuadraticPair
variable (q:Nat) [NeZero q]
theorem inversePeriodFromDouble (j:Fin q) (hji:∀t:Fin q,doubleIdx (j*t)=t) (n:Nat)
 (hper:∀t:Fin q,HallPeriod.iter doubleIdx n t=t) : ∀t:Fin q,HallPeriod.iter (fun t:Fin q=>j*t) n t=t := by
  intro t
  have h:=iterInverseCancel doubleIdx (fun t:Fin q=>j*t) hji n t
  rw [hper] at h; exact h
theorem inverseHalfFromDouble (j:Fin q) (hji:∀t:Fin q,doubleIdx (j*t)=t) (n:Nat)
 (hper:∀t:Fin q,HallPeriod.iter doubleIdx n t= -t) : ∀t:Fin q,HallPeriod.iter (fun t:Fin q=>j*t) n t= -t := by
  intro t
  have h:=iterInverseCancel doubleIdx (fun t:Fin q=>j*t) hji n t
  rw [hper] at h; grind only []
theorem itNEqIter {α:Type} [Lean.Grind.CommRing α] (f:α→α) (a:α) (n:Nat) : HallOdd.itN f a n=HallPeriod.iter f n a := by
  induction n with | zero=>rfl | succ n ih=>simp only [HallOdd.itN,HallPeriod.iter,ih]
theorem autoOddPeriod (j:Fin q) (h0:j*0=0) (n:Nat) (hp:∀t:Fin q,HallPeriod.iter (fun t:Fin q=>j*t) n t=t) : ∀a:Normal q,HallOdd.itN (autoN q (fun t=>j*t) h0) a n=a := by
  intro a; rw [itNEqIter]; apply Subtype.ext; funext t; rw [autoIterVal,hp]
theorem itNAutoHalfNeg (j:Fin q) (hj0:j*0=0) (hji:∀a:Fin q,doubleIdx (j*a)=a) (m:Nat) (h:∀a:Fin q,HallPeriod.iter doubleIdx m a= -a) (a:Normal q):
 itN (autoN q (fun x=>j*x) hj0) a m=autoN q Neg.neg (by grind only []) a:=by
  rw [itNEqIter]
  apply Subtype.ext;funext t
  rw [autoIterVal,inverseHalfFromDouble q j hji m h]
  rfl
theorem layerReflectN (n:Nat) [NeZero n] (π:Fin n→Fin q) (ρ:Fin n→Fin 3) (hp:∀x,π (-x)= -π x) (hc:∀x,ρ (-x)= -ρ x) (X:Fin n→Int) (hX:∀x,X (-x)=X x) (r:Fin 3):
 autoN q Neg.neg (by grind only []) (layerN n q π ρ r X)=layerN n q π ρ (-r) X:=by
  unfold layerN
  rw [mkN_auto]
  apply congrArg (mkN q)
  funext t
  have e:=layerSymI n q π ρ hp hc X hX (-r) t
  rw [show -(-r)=r by grind only []] at e
  exact e
theorem pairHalfPeriod (j:Fin q) (h0:j*0=0) (hji:∀x:Fin q,doubleIdx (j*x)=x) (hij:∀x:Fin q,j*doubleIdx x=x) (m:Nat) (hhalf:∀t:Fin q,HallPeriod.iter doubleIdx m t= -t)
 (C:Int) (x0 x1 x2:Normal q)
 (r0:autoN q Neg.neg (by grind only []) x0=x0) (r1:autoN q Neg.neg (by grind only []) x1=x2) (r2:autoN q Neg.neg (by grind only []) x2=x1)
 (hR0:x0*x0+x1*x2+x2*x1+autoN q (fun x=>j*x) h0 x0=scalarN q C)
 (hR1:x0*x1+x1*x0+x2*x2+autoN q (fun x=>j*x) h0 x2=0)
 (hR2:x0*x2+x1*x1+x2*x0+autoN q (fun x=>j*x) h0 x1=0):
 let a:=evalPlus x0 x1 x2
 let b:=evalMinus x0 x1 x2
 let z:Normal q×Normal q:=(scalarN q C,0)
 (m%2=0→pIter z a m=b ∧ pIter z b m=a) ∧ (m%2=1→pIter z a m=a ∧ pIter z b m=b) ∧ pIter z (x0+x1+x2,0) m=(x0+x1+x2,0):=by
  let σ:=autoN q (fun x=>j*x) h0
  let ι:=autoN q Neg.neg (by grind only [])
  change ι x0=x0 at r0
  change ι x1=x2 at r1
  change ι x2=x1 at r2
  have hσ0:σ (0:Normal q)=0:=autoN_int q doubleIdx (fun x=>j*x) hji h0 (by unfold doubleIdx;grind only []) 0
  have hι0:ι (0:Normal q)=0:=autoN_int q Neg.neg Neg.neg (by intro x;grind only []) (by grind only []) (by grind only []) 0
  let a:=evalPlus x0 x1 x2
  let b:=evalMinus x0 x1 x2
  let z:Normal q×Normal q:=(scalarN q C,0)
  have hs:∀u v:Normal q,σ (u-v)=σ u-σ v:=by intros;rfl
  have ha:∀u v:Normal q,σ (u+v)=σ u+σ v:=by intros;rfl
  have hm:∀u v:Normal q,σ (u*v)=σ u*σ v:=autoN_mul q doubleIdx (fun x=>j*x) hji hij (by intro a b;grind only []) h0
  have hz:pMap σ z=z:=by
    apply Prod.ext
    · exact autoN_int q doubleIdx (fun x=>j*x) hji h0 (by unfold doubleIdx;grind only []) C
    · exact hσ0
  have hab:pStep z a=pMap σ b:=layerStepPlus σ hs (scalarN q C) x0 x1 x2 hR0 hR1 hR2
  have hba:pStep z b=pMap σ a:=layerStepMinus σ hs (scalarN q C) x0 x1 x2 hR0 hR1 hR2
  have eA:=pIterTwist σ hs ha hm z a b hz hab hba m
  have eB:=pIterTwist σ hs ha hm z b a hz hba hab m
  have hx (u:Normal q):itN σ u m=ι u:=itNAutoHalfNeg q j h0 hji m hhalf u
  have ra:pMap ι a=b:=by
    unfold a b evalPlus evalMinus pMap
    apply Prod.ext
    · change ι x0-ι x1=x0-x2
      rw [r0,r1]
    · change ι x2-ι x1=x1-x2
      rw [r2,r1]
  have rb:pMap ι b=a:=by
    unfold a b evalPlus evalMinus pMap
    apply Prod.ext
    · change ι x0-ι x2=x0-x1;rw [r0,r2]
    · change ι x1-ι x2=x2-x1;rw [r1,r2]
  have ex (v:Normal q×Normal q):pMapIter σ v m=pMap ι v:=by rw [pMapIterCoords,hx,hx];rfl
  rw [ex] at eA eB
  refine ⟨?_,?_,?_⟩
  · intro h;rw [if_pos h,ra] at eA;rw [if_pos h,rb] at eB;exact ⟨eA,eB⟩
  · intro h
    have hn:m%2≠0:=by omega
    rw [if_neg hn,rb] at eA
    rw [if_neg hn,ra] at eB
    exact ⟨eA,eB⟩
  · let c0:Normal q×Normal q:=(x0+x1+x2,0)
    have hc0:pStep z c0=pMap σ c0:=by
      unfold z c0 pStep pMap pSub pairProduct mulPair
      apply Prod.ext
      · change scalarN q C-((x0+x1+x2)*(x0+x1+x2)-(0:Normal q)*0)=σ (x0+x1+x2)
        rw [ha,ha]; grind only []
      · change 0-((x0+x1+x2)*0+0*(x0+x1+x2)-(0:Normal q)*0)=σ 0
        rw [hσ0]; grind only []
    have hzero:=pIterTwist σ hs ha hm z c0 c0 hz hc0 hc0 m
    have e: (if m%2=0 then c0 else c0)=c0:=by split <;> rfl
    rw [e,ex] at hzero
    have er:pMap ι c0=c0:=by
      unfold pMap c0
      apply Prod.ext
      · change ι x0+ι x1+ι x2=x0+x1+x2
        rw [r0,r1,r2]; grind only []
      · exact hι0
    rwa [er] at hzero
#print axioms iterInverseCancel
#print axioms inversePeriodFromDouble
#print axioms inverseHalfFromDouble
#print axioms itNEqIter
#print axioms autoOddPeriod
#print axioms itNAutoHalfNeg
#print axioms layerReflectN
#print axioms pairHalfPeriod
end HallNormalizedConv

namespace HallNormalizedConv
open Quotient3 HallLiftCRT HallFrob
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem fiberRawMoments (hw:w%3=1) (t:Fin w) :
 projI (3*w) w (Quotient3.proj w) (rI w) t=3 ∧ projI (3*w) w (Quotient3.proj w) (fun x=>rI w x*rI w x) t=5 := by
  constructor <;> unfold projI <;> rw [fiberEvalI w] <;> unfold rI <;> rw [colorLiftOne w hw,colorLiftTwo w hw] <;> rcases FourfoldColorCounts.fin3Cases (rawColor w (lift0 w t)) with h|h|h <;> rw [h] <;> decide
theorem momentRecurrences (X:List (Fin (3*w))) (k:Nat) (hk:1≤k) (hw:w%3=1) (d:Fin (3*w)) (j:Fin w)
 (hdi:∀x:Fin (3*w),doubleIdx (d*x)=x) (hid:∀x:Fin (3*w),d*doubleIdx x=x) (hji:∀x:Fin w,doubleIdx (j*x)=x) (hij:∀x:Fin w,j*doubleIdx x=x)
 (hI:∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff X) (coeff X) t+push (fun x=>d*x) (coeff X) t=(2*k-2)*delta t+4) (t:Fin w):
 let A:=fun x:Fin (3*w)=>Int.ofNat (coeff X x)
 let R:=rI w
 let π:=Quotient3.proj w
 let M0:=projI (3*w) w π A
 let P:=projI (3*w) w π (fun x=>A x*R x)
 let Q:=projI (3*w) w π (fun x=>A x*(R x*R x))
 (2*convI w M0 P t-P (j*t))%3=0 ∧ (2*convI w M0 Q t+2*convI w P P t+Q (j*t))%3=2 := by
  let π:=Quotient3.proj w
  let A:=fun x:Fin (3*w)=>Int.ofNat (coeff X x)
  let R:=rI w
  let M0:=projI (3*w) w π A
  let P:=projI (3*w) w π (fun x=>A x*R x)
  let Q:=projI (3*w) w π (fun x=>A x*(R x*R x))
  have hcomm : ∀ x:Fin (3*w),π (doubleIdx x)=doubleIdx (π x) := by intro x; unfold doubleIdx; exact proj_add w x x
  have hr0:R 0=0 := by unfold R rI; rw [HallLiftCRT.colorZero]; decide
  have e1:=weightedActualRecurrence w X d k hk hI R hr0 t
  have e2:=weightedActualRecurrence w X d k hk hI (fun x=>R x*R x) (by rw [hr0]; decide) t
  have hF:=weightedFirstConv (3*w) w π (proj_add w) A R (rIAdd w) t
  have hS:=weightedSecondConv (3*w) w π (proj_add w) A R (rIAdd w) t
  have hfib:=fiberRawMoments w hw t
  have hp1:=weightedDoubleProj (3*w) w π doubleIdx (fun x=>d*x) doubleIdx (fun x=>j*x) hdi hid hij hji hcomm A R t
  have hp2:=weightedDoubleProj (3*w) w π doubleIdx (fun x=>d*x) doubleIdx (fun x=>j*x) hdi hid hij hji hcomm A (fun x=>R x*R x) t
  have r1 : projI (3*w) w π (fun x=>A x*R (doubleIdx x)) (j*t)%3=(-P (j*t))%3 := by
    unfold projI P
    have e:=totalIModCongr (List.finRange (3*w)) (fun x=>if π x=j*t then A x*R (doubleIdx x) else 0) (fun x=>if π x=j*t then A x*(-R x) else 0) (by
      intro x; by_cases h:π x=j*t
      · simp only [h,if_true]; exact intMulResidue _ _ _ (rIDouble w x)
      · simp [h])
    have e' : totalI (List.finRange (3*w)) (fun x=>if π x=j*t then A x*(-R x) else 0)= -(totalI (List.finRange (3*w)) (fun x=>if π x=j*t then A x*R x else 0)) := by
      calc
        _=totalI (List.finRange (3*w)) (fun x=>(-1)*(if π x=j*t then A x*R x else 0)) := by apply totalICongr; intro x; by_cases h:π x=j*t <;> simp [h] <;> grind only []
        _=_ := by rw [totalIMulLeft]; grind only []
    rw [e'] at e; exact e
  have r2 : projI (3*w) w π (fun x=>A x*(R (doubleIdx x)*R (doubleIdx x))) (j*t)%3=Q (j*t)%3 := by
    unfold Q projI
    apply totalIModCongr; intro x
    by_cases h:π x=j*t
    · simp only [h,if_true]
      have hsq:=intSquareResidue _ _ (rIDouble w x)
      have e : (-R x)*(-R x)=R x*R x:=by grind only []
      rw [e] at hsq
      exact intMulResidue _ _ _ hsq
    · simp [h]
  change projI (3*w) w π (fun x=>convI (3*w) A A x*R x) t+projI (3*w) w π (fun x=>A (d*x)*R x) t=4*projI (3*w) w π R t at e1
  change projI (3*w) w π (fun x=>convI (3*w) A A x*(R x*R x)) t+projI (3*w) w π (fun x=>A (d*x)*(R x*R x)) t=4*projI (3*w) w π (fun x=>R x*R x) t at e2
  rw [hp1,hfib.1] at e1; rw [hp2,hfib.2] at e2
  change _%3=(2*convI w M0 P t)%3 at hF
  change _%3=(2*convI w M0 Q t+2*convI w P P t)%3 at hS
  change (2*convI w M0 P t-P (j*t))%3=0 ∧ (2*convI w M0 Q t+2*convI w P P t+Q (j*t))%3=2
  exact ⟨by omega,by omega⟩
#print axioms fiberRawMoments
#print axioms momentRecurrences
end HallNormalizedConv

namespace HallNormalizedConv
variable (q:Nat) [NeZero q]
theorem augAntiResidue (P:Fin q→Int) (h:∀t,P (-t)%3=(-P t)%3) : totalI (List.finRange q) P%3=0 := by
  have e:=totalIModCongr (List.finRange q) (fun t=>P (-t)) (fun t=> -P t) h
  have ha : totalI (List.finRange q) (fun t=>P (-t))=totalI (List.finRange q) P := by
    apply totalIReindex (List.finRange q) (List.nodup_finRange _) (fun _=>by simp) Neg.neg Neg.neg <;> intro t <;> grind only []
  have hb : totalI (List.finRange q) (fun t=> -P t)= -(totalI (List.finRange q) P) := by
    rw [show (fun t=> -P t)=(fun t=>(-1)*P t) from by funext t; grind only [],totalIMulLeft]; grind only []
  rw [ha,hb] at e
  omega
theorem augMomDiff (U P Q:Fin q→Int) (hu:totalI (List.finRange q) U%3=0) (hp:totalI (List.finRange q) P%3=0) : totalI (List.finRange q) (fun t=>convI q P P t-convI q U Q t)%3=0 := by
  rw [totalISub,augConvI,augConvI]
  have hpp:=intMulResidue (totalI (List.finRange q) P) (totalI (List.finRange q) P) 0 (by simpa using hp)
  have huq:=intMulResidue (totalI (List.finRange q) Q) (totalI (List.finRange q) U) 0 (by simpa using hu)
  simp only [Int.mul_zero,Int.zero_emod] at hpp huq
  have e : totalI (List.finRange q) U * totalI (List.finRange q) Q = totalI (List.finRange q) Q * totalI (List.finRange q) U := by grind only []
  rw [e]; omega
#print axioms augAntiResidue
#print axioms augMomDiff
end HallNormalizedConv

namespace FourfoldKOneCases
open HallNormalizedConv HallActualLift HallLiftCRT HallFrob FourfoldSums FourfoldStructural FourfoldKOne FourfoldBridge FourfoldConcrete
variable (w:Nat) [NeZero w] [NeZero (3*w)]
def RawMomentEqActual (B:List (Fin w)) (X:List (Fin (3*w))) : Prop :=
 let A:=fun x=>Int.ofNat (coeff X x)
 let P:=projI (3*w) w (Quotient3.proj w) (fun x=>A x*rI w x)
 let Q:=projI (3*w) w (Quotient3.proj w) (fun x=>A x*(rI w x*rI w x))
 ∀t:Fin w,convI w P P t%3=convI w (fun t=>Int.ofNat (coeff B t+coeff B (-t))) Q t%3

theorem actualRawToNatMoments (B:List (Fin w)) (X:List (Fin (3*w))) (hn:B.Nodup) (h0:(0:Fin w)∉B) (hd:∀g∈B,-g∉B) (hX:X.Nodup) (hw:w%3=1)
 (hprofile:∀t,coeff (X.map (Quotient3.proj w)) t=3*delta t+coeff B t+coeff B (-t))
 (L:Fin w→Fin (3*w)) (hLift:∀g∈signedU w B,L g∈X∧Quotient3.proj w (L g)=g)
 (hUnique:∀x∈X,∀g∈signedU w B,Quotient3.proj w x=g→x=L g)
 (hRaw:RawMomentEqActual w B X) :
 ∃ PF QF:Fin w→Nat,
 (∀a,PF a%3=((coeff B a+coeff B (-a))*(rawColor w (L a)).val)%3) ∧
 (∀a,QF a%3=((coeff B a+coeff B (-a))*((rawColor w (L a)).val*(rawColor w (L a)).val)+2*delta a)%3) ∧
 (∀a,conv (List.finRange w) PF PF a%3=conv (List.finRange w) (fun a=>coeff B a+coeff B (-a)) QF a%3) := by
  let U:=signedU w B
  let C:=fun a:Fin w=>coeff B a+coeff B (-a)
  let r:=fun a:Fin w=>(rawColor w (L a)).val
  let PF:=fun a:Fin w=>3*delta a+C a*r a
  let QF:=fun a:Fin w=>5*delta a+C a*(r a*r a)
  obtain ⟨hUn,hU0,hNeg,hLen⟩:=signedFacts w B hn h0 hd
  have hC (t:Fin w):C t=(if t∈U then 1 else 0):=by
    rw [←coeffIndicator U hUn t]
    change coeff B t+coeff B (-t)=coeff (B++B.map (fun x=>-x)) t
    rw [coeffAppendCopies,coeffNeg]
  have hcount:coeff (X.map (Quotient3.proj w)) 0=3:=by
    rw [hprofile,show -(0:Fin w)=0 by grind only [],coeffIndicator B hn]; simp [delta,h0]
  obtain ⟨hx0,hxp,hxm⟩:=kernelMembersByCount w X hX hcount
  obtain ⟨_,hr0,hrp,hrm⟩:=kernelColorProfile w X hw hx0 hxp hxm
  have hP:(projI (3*w) w (Quotient3.proj w) (fun x=>Int.ofNat (coeff X x)*rI w x))=(fun t=>Int.ofNat (PF t)):=by
    funext t; rw [actualMomentProfile w B X hn h0 hX hprofile L hLift hUnique (rI w) t]
    by_cases ht:t=0
    · subst t; simp [PF,hC,delta,hU0,rI,hr0,hrp,hrm,U]
    · by_cases hu:t∈U <;> simp [PF,hC,delta,ht,hu,rI,r,U]
  have hQ:(projI (3*w) w (Quotient3.proj w) (fun x=>Int.ofNat (coeff X x)*(rI w x*rI w x)))=(fun t=>Int.ofNat (QF t)):=by
    funext t; rw [actualMomentProfile w B X hn h0 hX hprofile L hLift hUnique (fun x=>rI w x*rI w x) t]
    by_cases ht:t=0
    · subst t; simp [QF,hC,delta,hU0,rI,hr0,hrp,hrm,U]
    · by_cases hu:t∈U <;> simp [QF,hC,delta,ht,hu,rI,r,U] <;> rfl
  refine ⟨PF,QF,?_,?_,?_⟩
  · intro a; change (3*delta a+C a*r a)%3=(C a*r a)%3; rw [Nat.add_mod]; simp
  · intro a; change (5*delta a+C a*(r a*r a))%3=(C a*(r a*r a)+2*delta a)%3; omega
  · intro a; have e:=hRaw a
    change convI w (projI (3*w) w (Quotient3.proj w) (fun x=>Int.ofNat (coeff X x)*rI w x)) (projI (3*w) w (Quotient3.proj w) (fun x=>Int.ofNat (coeff X x)*rI w x)) a%3=convI w (fun t=>Int.ofNat (C t)) (projI (3*w) w (Quotient3.proj w) (fun x=>Int.ofNat (coeff X x)*(rI w x*rI w x))) a%3 at e
    rw [hP,hQ,convICastNat,convICastNat] at e
    change Int.ofNat (conv (List.finRange w) PF PF a%3)=Int.ofNat (conv (List.finRange w) C QF a%3) at e
    change conv (List.finRange w) PF PF a%3=conv (List.finRange w) C QF a%3
    exact Int.ofNat.inj e
def OddDoublePeriod : Prop := ∃ n:Nat,n%2=1 ∧ ∀x:Fin w,HallPeriod.iter doubleIdx n x=x
def RawOddBridge (k:Nat) (B:List (Fin w)) (j:Fin w) : Prop :=
 ∀ (X:List (Fin (3*w))) (d:Fin (3*w)),X.Nodup→
 (∀x:Fin (3*w),doubleIdx (d*x)=x)→(∀x:Fin (3*w),d*doubleIdx x=x)→
 (∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff X) (coeff X) t+push (fun x=>d*x) (coeff X) t=(2*k-2)*delta t+4)→
 (∀t:Fin w,coeff (X.map (Quotient3.proj w)) t=3*delta t+coeff B t+coeff B (-t))→
 (∃i v:Normal w,mkN w (fun t=>Int.ofNat (coeff B t+coeff B (-t)))*i=1+HallThreeDescent.three*v)→
 OddDoublePeriod w→RawMomentEqActual w B X
theorem closeActualKOneConditional (k:Nat) (hk:6≤k) (hkm:k%3=1) (hv:V k=3*w) (hw:w%3=1)
 (B:List (Fin w)) (hn:B.Nodup) (h0:(0:Fin w)∉B) (hL:B.length=k-1) (hd:∀t∈B,-t∉B)
 (hC:∀t:Fin w,diffCoeff B t=if t=0 then k-1 else if t∈B∨-t∈B then 1 else 3)
 (geom:ActualLiftGeometry w k B)
 (j:Fin w) (hji:∀t:Fin w,doubleIdx (j*t)=t) (hij:∀t:Fin w,j*doubleIdx t=t)
 (hI:∀t:Fin w,conv (List.finRange w) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t+6*(coeff B t+coeff B (-t))+push (fun a=>j*a) (fun t=>coeff B t+coeff B (-t)) t=(2*k-14)*delta t+12)
 (hOdd:OddDoublePeriod w) (hBridge:RawOddBridge w k B j) : False := by
  classical
  obtain ⟨F,d,hFN,hFL,hF0,hFU,hFCov,hFC,hdi,hid,⟨hX,hFull,hprof⟩,⟨z,T,hTcount,hK,hT⟩⟩:=geom
  let X:=symmetricX (eraseZero F)
  let U:=signedU w B
  let σ:=fun x:Fin (3*w)=>Fin.ofNat (3*w) k*x
  have hk7:7≤k:=by omega
  have hv':k*k+k+1=3*w:=hv
  have hunit:=normalUnitFromGeometry w B k hk7 (by omega) z T hK hT hn h0 hd hC j hji hij hI
  have hRaw:=hBridge X d hX hdi hid hFull hprof hunit hOdd
  let L:=fun g:Fin w=>if hg:g∈U then Classical.choose (actualFiberOne w B X hn h0 hd hprof g hg) else 0
  have hLift:∀g∈U,L g∈X∧Quotient3.proj w (L g)=g:=by
    intro g hg
    have h:=Classical.choose_spec (actualFiberOne w B X hn h0 hd hprof g hg)
    simpa only [L,dif_pos hg] using And.intro h.1 h.2.1
  have hUnique:∀x∈X,∀g∈U,Quotient3.proj w x=g→x=L g:=by
    intro x hx g hg he
    have h:=Classical.choose_spec (actualFiberOne w B X hn h0 hd hprof g hg)
    simpa only [L,dif_pos hg] using h.2.2 x hx he
  obtain ⟨hσ0,hσneg,hcyc,hzero,hfix⟩:=hallActualActions w k hv' hkm
  have hl:=actualLiftRows w B F L hn h0 hd hw hFU hF0 σ hFC hzero hσ0 hσneg hcyc hfix hprof hLift hUnique
  obtain ⟨PF,QF,hP,hQ,hEq⟩:=actualRawToNatMoments w B X hn h0 hd hX hw hprof L hLift hUnique hRaw
  have hLam:=HallIncidence.actualLambdaFiveFromLifts w B hn h0 hd k j hw F hFU hF0 σ hFC hzero (colorHall w k hkm) L hLift hl hI PF QF hP hQ hEq
  have hPush:=supportPushFromLambda w B k j hn h0 hd hji hI hLam
  have hCard:=finishSupportCard w B k hk7 hkm j hn h0 hd hji hI hPush hunit
  exact FourfoldOrderSplit.impossibleCard k w B.length hk7 hv' hL hCard
#print axioms actualRawToNatMoments
#print axioms closeActualKOneConditional
end FourfoldKOneCases

namespace HallNormalizedConv
open HallFrob FourfoldSums FourfoldColorCounts
variable (n q:Nat) [NeZero n] [NeZero q]
theorem layerIAugCoeff (π:Fin n→Fin q) (ρ:Fin n→Fin 3) (F:List (Fin n)) (i:Fin 3) :
 totalI (List.finRange q) (layerI n q π ρ i (fun t=>Int.ofNat (coeff F t))) = Int.ofNat (colorCount ρ F i) := by
  unfold layerI
  have h:=projIWeighted n q π (colMask n ρ i (fun t=>Int.ofNat (coeff F t))) (fun _=>1)
  simp only [Int.mul_one] at h
  rw [h]
  have he:(colMask n ρ i (fun t=>Int.ofNat (coeff F t)))=(fun t=>Int.ofNat (coeff F t*(if ρ t=i then 1 else 0))) := by
    funext t; unfold colMask; by_cases ht:ρ t=i <;> simp [ht]
  rw [he,totalICastNat,coeffWeighted (List.finRange n) F (List.nodup_finRange _) (fun _=>by simp),←colorTotal]
theorem actualLayerCardDiv (π:Fin n→Fin q) (ρ:Fin n→Fin 3) (F:List (Fin n))
 (h:layerN n q π ρ 1 (fun t=>Int.ofNat (coeff F t))=layerN n q π ρ 2 (fun t=>Int.ofNat (coeff F t))) :
 ∃ v:Int,(Int.ofNat (colorCount ρ F 1)-Int.ofNat (colorCount ρ F 2))=(q:Int)*v := by
  apply layerCardDiv q (layerI n q π ρ 1 (fun t=>Int.ofNat (coeff F t))) (layerI n q π ρ 2 (fun t=>Int.ofNat (coeff F t))) h
  rw [layerIAugCoeff,layerIAugCoeff]
#print axioms layerIAugCoeff
#print axioms actualLayerCardDiv
end HallNormalizedConv

namespace HallQuadraticPair
open HallOdd
variable {R:Type} [Lean.Grind.CommRing R]
theorem pIterScalar (C x:R) (m:Nat):pIter (C,0) (x,0) m=(HallSecant.iter C x m,0):=by
  induction m with
  | zero=>rfl
  | succ n ih=>
    rw [pIter,ih,HallSecant.iter]
    unfold pSub pairProduct mulPair HallSecant.step
    apply Prod.ext <;> grind only []
#print axioms pIterScalar
end HallQuadraticPair

namespace HallLayerBridge
open HallThreeDescent HallOdd HallQuadraticPair
variable {R:Type} [Lean.Grind.CommRing R]
theorem layersEqualFromHalf
 (rad:∀ x:R,(∃ y,x*x=three*y)→∃ y,x=three*y)
 (cancel:∀ x y:R,three*x=three*y→x=y)
 (sep:∀ x:R,(∀ n,∃ y,x=pow3 n*y)→x=0)
 (a aa b bb c cc C i:R) (m:Nat) (hm:0<m)
 (hC:Eq3 C 0) (hNorm:Eq3 ((a+b+c)*(aa+bb+cc)) 1)
 (hu:Eq3 ((a+b+c+(aa+bb+cc)-1)*i) 1)
 (hcross:b*aa+c*bb+a*cc=0) (hcrossbar:bb*a+cc*b+aa*c=0)
 (hEven:m%2=0→pIter (C,0) (alphaPlus a aa b bb c cc) m=alphaMinus a aa b bb c cc ∧ pIter (C,0) (alphaMinus a aa b bb c cc) m=alphaPlus a aa b bb c cc)
 (hOdd:m%2=1→pIter (C,0) (alphaPlus a aa b bb c cc) m=alphaPlus a aa b bb c cc ∧ pIter (C,0) (alphaMinus a aa b bb c cc) m=alphaMinus a aa b bb c cc)
 (hzero:pIter (C,0) (alphaZero a aa b bb c cc) m=alphaZero a aa b bb c cc):a=c:=by
  let x:=a+b+c+(aa+bb+cc)-1
  have hcz:Eq3 (pSum (C,0)) 0:=by
    have e:pSum (C,0)=C:=by unfold pSum; grind only []
    rwa [e]
  have hux:Eq3 (pSum (alphaZero a aa b bb c cc)*i) 1:=by
    have e:pSum (alphaZero a aa b bb c cc)=x:=by unfold pSum alphaZero x; grind only []
    rwa [e]
  by_cases h:m%2=1
  · obtain ⟨hp,hq⟩:=hOdd h
    obtain ⟨h1,h2⟩:=oddAlphaLayers cancel sep a aa b bb c cc C i m h hcz hux hp hzero
    exact oddLayersEqual rad cancel sep a aa b bb c cc h1 h2 hcross hcrossbar
  · have he:m%2=0:=by omega
    obtain ⟨hp,hq⟩:=hEven he
    have hrel:=evenAlphaLayers cancel sep a aa b bb c cc C i m he hcz hux hp hq
    have hp0:HallSecant.iter C x m=x:=by
      change pIter (C,0) (x,0) m=(x,0) at hzero
      rw [pIterScalar] at hzero
      exact congrArg Prod.fst hzero
    have hpm:HallSecant.iter C x (m-1+1)=x:=by rw [show m-1+1=m by omega]; exact hp0
    have hu0:Unit3 x:=⟨i,hu⟩
    have hminus:=projectedPeriodicUnitMinus C x hC (m-1) hpm
    exact evenLayersEqual (fun y hy=>cancel y 0 (by rw [hy]; grind only [])) sep a aa b bb c cc hrel hcross hcrossbar hNorm hu0 hminus
#print axioms layersEqualFromHalf
end HallLayerBridge

namespace HallNormalizedConv
open HallFrob FourfoldSums HallOdd HallThreeDescent HallActualLift HallLiftCRT
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem rawOddMoments (k:Nat) (hk:7≤k) (hkm:k%3=1) (hw:w%3=1)
 (B:List (Fin w)) (hLen:B.length=k-1) (X:List (Fin (3*w))) (hX:X.Nodup)
 (d:Fin (3*w)) (j:Fin w) (hdi:∀t:Fin (3*w),doubleIdx (d*t)=t) (hid:∀t:Fin (3*w),d*doubleIdx t=t)
 (hji:∀t:Fin w,doubleIdx (j*t)=t) (hij:∀t:Fin w,j*doubleIdx t=t)
 (hFull:∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff X) (coeff X) t+push (fun a=>d*a) (coeff X) t=(2*k-2)*delta t+4)
 (hprof:∀t:Fin w,coeff (X.map (Quotient3.proj w)) t=3*delta t+coeff B t+coeff B (-t))
 (hI:∀t:Fin w,conv (List.finRange w) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t+6*(coeff B t+coeff B (-t))+push (fun a=>j*a) (fun t=>coeff B t+coeff B (-t)) t=(2*k-14)*delta t+12)
 (hunit:∃i v:Normal w,mkN w (fun t=>Int.ofNat (coeff B t+coeff B (-t)))*i=1+three*v)
 (n:Nat) (hn:n%2=1) (hper:∀t:Fin w,HallPeriod.iter doubleIdx n t=t) : FourfoldKOneCases.RawMomentEqActual w B X := by
  let π:=Quotient3.proj w
  let A:=fun x:Fin (3*w)=>Int.ofNat (coeff X x)
  let U:=fun t:Fin w=>Int.ofNat (coeff B t+coeff B (-t))
  let R:=rI w
  let M0:=projI (3*w) w π A
  let P:=projI (3*w) w π (fun x=>A x*R x)
  let Q:=projI (3*w) w π (fun x=>A x*(R x*R x))
  let H:=fun t=>convI w P P t-convI w U Q t
  let hj0:j*(0:Fin w)=0:=by grind only []
  let σ:=autoN w (fun t=>j*t) hj0
  have h0:∀t,M0 t%3=U t%3:=by
    intro t
    change projI (3*w) w π A t%3=U t%3
    rw [projICoeff w X,hprof]
    change Int.ofNat (3*delta t+coeff B t+coeff B (-t))%3=Int.ofNat (coeff B t+coeff B (-t))%3
    change (3*Int.ofNat (delta t)+Int.ofNat (coeff B t)+Int.ofNat (coeff B (-t)))%3=(Int.ofNat (coeff B t)+Int.ofNat (coeff B (-t)))%3
    omega
  have hrec:=momentRecurrences w X k (by omega) hw d j hdi hid hji hij hFull
  have hpRaw:∀t,P (j*t)%3=(-convI w U P t)%3 := by
    intro t; have a:=(hrec t).1
    change (2*convI w M0 P t-P (j*t))%3=0 at a
    have b:=convIModCongr w M0 U P P t h0 (fun _=>rfl)
    omega
  have hqRaw:∀t,Q (j*t)%3=(convI w P P t+convI w U Q t+2)%3 := by
    intro t; have a:=(hrec t).2
    change (2*convI w M0 Q t+2*convI w P P t+Q (j*t))%3=2 at a
    have b:=convIModCongr w M0 U Q Q t h0 (fun _=>rfl)
    omega
  have hsuRaw:∀t,U (j*t)%3=(-convI w U U t)%3:=by
    intro t
    have e:=congrArg Int.ofNat (hI t)
    change Int.ofNat (conv (List.finRange w) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t)+6*U t+U (j*t)=Int.ofNat (2*k-14)*Int.ofNat (delta t)+12 at e
    have he:convI w U U t=Int.ofNat (conv (List.finRange w) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t):=convICastNat w _ _ t
    rw [←he] at e
    by_cases ht:t=0
    · have hδ : delta t = 1 := by simp [delta,ht]
      rw [hδ] at e
      have hsub : Int.ofNat (2*k-14)+14=2*Int.ofNat k := congrArg Int.ofNat (show 2*k-14+14=2*k by omega)
      have hk3 : Int.ofNat k=3*Int.ofNat (k/3)+1 := congrArg Int.ofNat (show k=3*(k/3)+1 by omega)
      change convI w U U t + 6*U t + U (j*t) = Int.ofNat (2*k-14)*1+12 at e
      omega
    · simp [delta,ht] at e; omega
  have hsu:Eq3 (σ (mkN w U)) (-(mkN w U*mkN w U)) := by
    change Eq3 (autoN w (fun t=>j*t) hj0 (mkN w U)) _
    rw [mkN_auto,←mkN_mul w U U,←mkN_neg w (convI w U U)]
    exact mkN_eq3 w _ _ hsuRaw
  have hsp:Eq3 (σ (mkN w P)) (-(mkN w U*mkN w P)) := by
    change Eq3 (autoN w (fun t=>j*t) hj0 (mkN w P)) _
    rw [mkN_auto,←mkN_mul w U P,←mkN_neg w (convI w U P)]
    exact mkN_eq3 w _ _ hpRaw
  have hsq:Eq3 (σ (mkN w Q)) (mkN w P*mkN w P+mkN w U*mkN w Q) := by
    have e:=mkN_eq3 w (fun t=>Q (j*t)) (fun t=>convI w P P t+convI w U Q t+2) hqRaw
    rw [mkN_add,mkN_add,mkN_const] at e
    rw [mkN_mul,mkN_mul] at e
    have e0:mkN w P*mkN w P+mkN w U*mkN w Q+0=mkN w P*mkN w P+mkN w U*mkN w Q:=by grind only []
    rw [e0] at e
    change Eq3 (autoN w (fun t=>j*t) hj0 (mkN w Q)) _
    rw [mkN_auto]; exact e
  have hmul:∀a b:Normal w,σ (a*b)=σ a*σ b:=autoN_mul w doubleIdx (fun t=>j*t) hji hij (by intro a b; grind only []) hj0
  have hadd:∀a b:Normal w,σ (a+b)=σ a+σ b:=by intros; rfl
  have hneg:∀a:Normal w,σ (-a)= -(σ a):=by intros; rfl
  have h1:σ (1:Normal w)=1:=autoN_int w doubleIdx (fun t=>j*t) hji hj0 (by unfold doubleIdx; grind only []) 1
  have hthree:σ (three:Normal w)=three:=by unfold three; rw [hadd,hadd,h1]
  have hmap:∀a b:Normal w,Eq3 a b→Eq3 (σ a) (σ b):=by
    intro a b h
    obtain ⟨e,he⟩:=h
    refine ⟨σ e,?_⟩
    rw [he,hadd,hmul,hthree]
  have hperiod:=autoOddPeriod w j hj0 n (inversePeriodFromDouble w j hji n hper)
  obtain ⟨i,v,hi⟩:=hunit
  have hder:=oddDerivative3 σ hmap hmul hadd hneg h1 (mkN w U) (mkN w P) (mkN w Q) i ⟨v,hi⟩ hsu hsp hsq n hn hperiod
  have hH:Eq3 (mkN w H) 0:=by
    obtain ⟨e,he⟩:=hder
    refine ⟨e,?_⟩
    change mkN w (fun t=>convI w P P t-convI w U Q t)=0+three*e
    rw [mkN_sub,mkN_mul,mkN_mul,he]; grind only []
  have hUaug:totalI (List.finRange w) U%3=0:=by
    let L:=B++B.map (fun x=>-x)
    have e:U=(fun t=>Int.ofNat (coeff L t)):=by
      funext t; unfold U L; rw [coeffAppendCopies,coeffNeg]
    rw [e,totalICastNat,coeffAug (List.finRange w) L (List.nodup_finRange _) (fun _=>by simp)]
    have hL:L.length=2*(k-1):=by simp [L,hLen]; omega
    rw [hL]
    have hNat : (2 * (k - 1)) % 3 = 0 := by omega
    exact congrArg Int.ofNat hNat
  have hPaug:totalI (List.finRange w) P%3=0:=by
    have hf:∀t,(2*convI w M0 P t-P (j*t))%3=0:=fun t=>(hrec t).1
    have e:=totalIModCongr (List.finRange w) (fun t=>2*convI w M0 P t-P (j*t)) (fun _=>0) hf
    rw [totalISub,totalIMulLeft,augConvI,totalIZero] at e
    have er:totalI (List.finRange w) (fun t=>P (j*t))=totalI (List.finRange w) P:=totalIReindex (List.finRange w) (List.nodup_finRange _) (fun _=>by simp) (fun t=>j*t) doubleIdx hji hij P
    rw [er] at e
    have hM:=totalIModCongr (List.finRange w) M0 U h0
    have hM0:totalI (List.finRange w) M0%3=0:=hM.trans hUaug
    have em:=intMulResidue (2*totalI (List.finRange w) P) (totalI (List.finRange w) M0) 0 (by simpa using hM0)
    have re:2*(totalI (List.finRange w) M0*totalI (List.finRange w) P)=(2*totalI (List.finRange w) P)*totalI (List.finRange w) M0:=by grind only []
    rw [re] at e
    simp at em
    omega
  have hAug:=augMomDiff w U P Q hUaug hPaug
  have hh:=normalizedAugLift w H hw hH hAug
  intro t
  have e:=hh t
  change (convI w P P t-convI w U Q t)%3=0 at e
  change convI w P P t%3=convI w U Q t%3
  omega
#print axioms rawOddMoments
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob FourfoldSums FourfoldStructural HallLiftCRT Quotient3 HallOdd HallThreeDescent HallLayerBridge HallQuadraticPair
variable (w q:Nat) [NeZero w] [NeZero (3*w)] [NeZero q]
theorem projectedActualLayers (F:List (Fin (3*w))) (B:List (Fin w)) (k:Nat) (hw:w%3=1) (hkm:k%3=1)
 (hn:F.Nodup) (hLen:F.length=k+1) (hF0:(0:Fin (3*w))∈F)
 (hu:DifferenceUnique (fun x=>x∈F)) (hc:∀g:Fin (3*w),g≠0→∃a b,a∈F∧b∈F∧g=a-b)
 (hprofile:∀t:Fin w,coeff ((symmetricX (eraseZero F)).map (Quotient3.proj w)) t=3*delta t+coeff B t+coeff B (-t))
 (hunit:∃ i v:Normal w,mkN w (fun t=>Int.ofNat (coeff B t+coeff B (-t)))*i=1+three*v)
 (hd:q∣w):
 let π:=fun t:Fin (3*w)=>modProj w q (Quotient3.proj w t)
 let A:=fun r=>layerN (3*w) q π (rawColor w) r (fun t=>Int.ofNat (coeff F t))
 let X:=fun r=>layerN (3*w) q π (rawColor w) r (fun t=>Int.ofNat (coeff (symmetricX (eraseZero F)) t))
 ∃ aa bb cc:Normal q,
  (A 0)*aa+(A 2)*bb+(A 1)*cc=0 ∧ bb*(A 1)+cc*(A 0)+aa*(A 2)=0 ∧
  Eq3 ((A 1+A 0+A 2)*(aa+bb+cc)) 1 ∧
  X 0=A 0+bb-1 ∧ X 1=A 1+cc ∧ X 2=A 2+aa ∧ Unit3 (X 0+X 1+X 2) := by
  let ψ:=modProj w q
  let π:=fun t:Fin (3*w)=>ψ (Quotient3.proj w t)
  let f:=fun t:Fin (3*w)=>Int.ofNat (coeff F t)
  let x:=fun t:Fin (3*w)=>Int.ofNat (coeff (symmetricX (eraseZero F)) t)
  let A:=fun r=>layerN (3*w) q π (rawColor w) r f
  let X:=fun r=>layerN (3*w) q π (rawColor w) r x
  have hp:=modProj_add w q hd
  obtain ⟨c,hfib⟩:=fiberConst w q ψ hp (modProj_onto w q (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne w)) hd))
  let J:=projectN w q ψ
  have hJadd (a b : Normal w) : J (a+b)=J a+J b := projectN_add w q ψ a b
  have hJmul (a b : Normal w) : J (a*b)=J a*J b := projectN_mul w q ψ c hfib hp a b
  have hJs (z : Int) : J (scalarN w z)=scalarN q z := projectN_scalar w q ψ c hfib (modProj_zero w q) z
  have hJ0:J (0:Normal w)=0:=hJs 0
  have hJ1:J (1:Normal w)=1:=hJs 1
  have hJsub (a b : Normal w) : J (a-b)=J a-J b := projectN_sub w q ψ a b
  have hF (r:Fin 3):J (actualLayer w F r)=A r:=projectN_layerN (3*w) w q (Quotient3.proj w) ψ (rawColor w) r f c hfib
  have hX (r:Fin 3):J (actualLayer w (symmetricX (eraseZero F)) r)=X r:=projectN_layerN (3*w) w q (Quotient3.proj w) ψ (rawColor w) r x c hfib
  let aa:=J (invertN w (actualLayer w F 1))
  let bb:=J (invertN w (actualLayer w F 0))
  let cc:=J (invertN w (actualLayer w F 2))
  obtain ⟨hN,hCross,hBar,hProd⟩:=actualFFbarLayers w F k hw hn hLen hu hc
  have eCross:=congrArg J hCross
  have eBar:=congrArg J hBar
  have eProd:=congrArg J hProd
  simp only [hJadd,hJmul,hF,hJ0,aa,bb,cc,hJs] at eCross eBar eProd
  obtain ⟨h0,h1,h2⟩:=actualXLayers w F hn hF0
  have ex0:=congrArg J h0
  have ex1:=congrArg J h1
  have ex2:=congrArg J h2
  simp only [hJsub,hJadd,hF,hX,hJ1,aa,bb,cc] at ex0 ex1 ex2
  let U:=mkN w (fun t=>Int.ofNat (coeff B t+coeff B (-t)))
  have eSum:=congrArg J (actualXSum w (symmetricX (eraseZero F)) B hprofile)
  change J (actualLayer w (symmetricX (eraseZero F)) 0+actualLayer w (symmetricX (eraseZero F)) 1+actualLayer w (symmetricX (eraseZero F)) 2)=J (3+U) at eSum
  simp only [hJadd,hX,show J (3:Normal w)=3 from hJs 3] at eSum
  have hProjUnit:=projectN_unit w q ψ c hfib (modProj_zero w q) hp U hunit
  obtain ⟨i,v,hi⟩:=hProjUnit
  have hsumUnit:Unit3 (X 0+X 1+X 2):=by
    refine ⟨i,v+i,?_⟩
    rw [eSum]
    change J U*i = 1+three*v at hi
    unfold three at hi ⊢
    grind only []
  have hnorm:Eq3 ((A 1+A 0+A 2)*(aa+bb+cc)) 1:=by
    rw [show (A 1+A 0+A 2)*(aa+bb+cc)=scalarN q (Int.ofNat k) from eProd]
    refine ⟨scalarN q (Int.ofNat (k/3)),?_⟩
    have he : Int.ofNat k=1+3*Int.ofNat (k/3) := congrArg Int.ofNat (show k=1+3*(k/3) by omega)
    rw [he,scalarN_addI,scalarN_mulI,←threeScalar]
    rfl
  exact ⟨aa,bb,cc,eCross,eBar,hnorm,ex0,ex1,ex2,hsumUnit⟩
#print axioms projectedActualLayers
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob FourfoldSums HallLiftCRT Quotient3
variable (w q:Nat) [NeZero w] [NeZero (3*w)] [NeZero q]
theorem composedJointFiber (hw:w%3=1) (hd:q∣w) (i:Fin 3):∃m:Int,∀t:Fin q,layerI (3*w) q (fun a=>modProj w q (proj w a)) (rawColor w) i (fun _=>1) t=m:=by
  let ψ:=modProj w q
  obtain ⟨m,hm⟩:=fiberConst w q ψ (modProj_add w q hd) (modProj_onto w q (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne w)) hd))
  refine ⟨m,?_⟩
  intro t
  have he:layerI (3*w) w (proj w) (rawColor w) i (fun _=>1)=fun _=>1:=funext (jointFiberOne w hw i)
  unfold layerI at he ⊢
  rw [←projICompose (3*w) w q (proj w) ψ,he]
  exact hm t
theorem coeffSymmetricXNeg (E:List (Fin (3*w))) (t:Fin (3*w)) : coeff (symmetricX E) (-t)=coeff (symmetricX E) t:=by
  change (if (0:Fin (3*w))= -t then 1 else 0)+coeff (E++E.map (fun a:Fin (3*w)=>-a)) (-t)=(if (0:Fin (3*w))=t then 1 else 0)+coeff (E++E.map (fun a:Fin (3*w)=>-a)) t
  simp only [coeffAppendCopies,coeffNeg]
  have e:-(-t)=t:=by grind only []
  rw [e]
  have h:(0:Fin (3*w))= -t↔(0:Fin (3*w))=t:=by constructor <;> intro h <;> grind only []
  simp only [h]
  omega
def projectedActualLayer (F:List (Fin (3*w))) (i:Fin 3):Normal q:=layerN (3*w) q (fun a=>modProj w q (proj w a)) (rawColor w) i (fun t=>Int.ofNat (coeff F t))
theorem projectedActualXRows (hw:w%3=1) (hd:q∣w) (hqodd:q%2=1) (F:List (Fin (3*w))) (d:Fin (3*w)) (k:Nat) (hk:1≤k)
 (hdi:∀a:Fin (3*w),doubleIdx (d*a)=a) (hid:∀a:Fin (3*w),d*doubleIdx a=a)
 (hI:∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff (symmetricX (eraseZero F))) (coeff (symmetricX (eraseZero F))) t+push (fun a=>d*a) (coeff (symmetricX (eraseZero F))) t=(2*k-2)*delta t+4):
 let X:=symmetricX (eraseZero F)
 let x:=projectedActualLayer w q X
 ∃ j:Fin q,∃ hj0:j*0=0,(∀a:Fin q,doubleIdx (j*a)=a) ∧ (∀a:Fin q,j*doubleIdx a=a) ∧
 (autoN q Neg.neg (by grind only []) (x 0)=x 0) ∧ (autoN q Neg.neg (by grind only []) (x 1)=x 2) ∧ (autoN q Neg.neg (by grind only []) (x 2)=x 1) ∧
 (x 0*x 0+x 1*x 2+x 2*x 1+autoN q (fun a=>j*a) hj0 (x 0)=scalarN q (2*(k:Int)-2)) ∧
 (x 0*x 1+x 1*x 0+x 2*x 2+autoN q (fun a=>j*a) hj0 (x 2)=0) ∧
 (x 0*x 2+x 1*x 1+x 2*x 0+autoN q (fun a=>j*a) hj0 (x 1)=0):=by
  let X:=symmetricX (eraseZero F)
  let x:=projectedActualLayer w q X
  let π:=fun a:Fin (3*w)=>modProj w q (proj w a)
  let ρ:=rawColor w
  let A:=fun t:Fin (3*w)=>Int.ofNat (coeff X t)
  have hp:∀a b,π (a+b)=π a+π b:=by intro a b;unfold π;rw [proj_add,modProj_add w q hd]
  have hp0:π 0=0:=by unfold π;rw [proj_zero,modProj_zero]
  have hpneg:∀a,π (-a)= -π a:=by
    intro a;have e:=hp a (-a)
    rw [show a+(-a)=0 by grind only [],hp0] at e
    grind only []
  have hX:∀a,A (-a)=A a:=by intro a;unfold A X;rw [coeffSymmetricXNeg]
  obtain ⟨j,hj⟩:=inverseTwoFin q hqodd
  obtain ⟨hji,hij⟩:=doubleMulInverse j hj
  have hj0:j*0=0:=by grind only []
  have hr (i:Fin 3):autoN q Neg.neg (by grind only []) (x i)=x (-i):=layerReflectN q (3*w) π ρ hpneg (colorNeg w) A hX i
  have hR0:=hr 0;have hR1:=hr 1;have hR2:=hr 2
  rw [show -(0:Fin 3)=0 by decide] at hR0
  rw [show -(1:Fin 3)=2 by decide] at hR1
  rw [show -(2:Fin 3)=1 by decide] at hR2
  have hRows:=threeXRows (3*w) q π ρ hp (colorAdd w) hp0 (colorZero w) (composedJointFiber w q hw hd) d j hdi hid hji hij hj0 A (2*(k:Int)-2) (rawXSquare (3*w) X k hk (fun a=>d*a) hI)
  exact ⟨j,hj0,hji,hij,hR0,hR1,hR2,hRows⟩
#print axioms composedJointFiber
#print axioms coeffSymmetricXNeg
#print axioms projectedActualXRows
end HallNormalizedConv

namespace HallNormalizedConv
open HallLayerBridge HallQuadraticPair HallOdd HallThreeDescent HallFrob
variable (q:Nat) [NeZero q]
theorem scalarKmod3 (k:Nat) (hk:k%3=1):Eq3 (scalarN q (Int.ofNat k)) 1:=by
  refine ⟨scalarN q (Int.ofNat (k/3)),?_⟩
  have he:Int.ofNat k=1+3*Int.ofNat (k/3):=by
    have e:k=1+3*(k/3):=by omega
    exact congrArg Int.ofNat e
  rw [he,scalarN_addI,scalarN_mulI,←threeScalar]
  rfl
theorem scalarCmod3 (k:Nat) (hk:k%3=1):Eq3 (scalarN q (2*Int.ofNat k-2)) 0:=by
  refine ⟨scalarN q (2*Int.ofNat (k/3)),?_⟩
  have he:Int.ofNat k=1+3*Int.ofNat (k/3):=by
    have e:k=1+3*(k/3):=by omega
    exact congrArg Int.ofNat e
  have e:2*Int.ofNat k-2=3*(2*Int.ofNat (k/3)):=by omega
  rw [e,scalarN_mulI,←threeScalar]
  grind only []
theorem projectedCloseLayers (k:Nat) (hk:k%3=1) (hq:q%3≠0)
 (j:Fin q) (hj0:j*0=0) (hji:∀x:Fin q,doubleIdx (j*x)=x) (hij:∀x:Fin q,j*doubleIdx x=x)
 (m:Nat) (hm:0<m) (hhalf:∀t:Fin q,HallPeriod.iter doubleIdx m t= -t)
 (a aa b bb c cc x0 x1 x2:Normal q)
 (hX0:x0=b+bb-1) (hX1:x1=a+cc) (hX2:x2=c+aa)
 (hNorm:Eq3 ((a+b+c)*(aa+bb+cc)) 1)
 (hUnit:Unit3 (x0+x1+x2))
 (hcross:b*aa+c*bb+a*cc=0) (hcrossbar:bb*a+cc*b+aa*c=0)
 (r0:autoN q Neg.neg (by grind only []) x0=x0) (r1:autoN q Neg.neg (by grind only []) x1=x2) (r2:autoN q Neg.neg (by grind only []) x2=x1)
 (hR0:x0*x0+x1*x2+x2*x1+autoN q (fun x=>j*x) hj0 x0=scalarN q (2*Int.ofNat k-2))
 (hR1:x0*x1+x1*x0+x2*x2+autoN q (fun x=>j*x) hj0 x2=0)
 (hR2:x0*x2+x1*x1+x2*x0+autoN q (fun x=>j*x) hj0 x1=0):a=c:=by
  have hAP:evalPlus x0 x1 x2=alphaPlus a aa b bb c cc:=by unfold evalPlus alphaPlus; rw [hX0,hX1,hX2]
  have hAM:evalMinus x0 x1 x2=alphaMinus a aa b bb c cc:=by unfold evalMinus alphaMinus; rw [hX0,hX1,hX2]
  have hSum:x0+x1+x2=a+b+c+(aa+bb+cc)-1:=by rw [hX0,hX1,hX2]; grind only []
  have hAZ:(x0+x1+x2,0)=alphaZero a aa b bb c cc:=by unfold alphaZero; rw [hSum]
  obtain ⟨he,ho,hz⟩:=pairHalfPeriod q j hj0 hji hij m hhalf (2*Int.ofNat k-2) x0 x1 x2 r0 r1 r2 hR0 hR1 hR2
  rw [hAP,hAM] at he ho
  rw [hAZ] at hz
  obtain ⟨i,v,hiv⟩:=hUnit
  rw [hSum] at hiv
  have hu:Eq3 ((a+b+c+(aa+bb+cc)-1)*i) 1:=⟨v,hiv⟩
  have rad (x:Normal q) (h:∃ y:Normal q,x*x=three*y):∃ y:Normal q,x=three*y:=by rw [threeScalar q] at h ⊢; exact normalRadNonzero q hq x h
  exact layersEqualFromHalf rad (normalCancelThree q) (normalSeparated q) a aa b bb c cc (scalarN q (2*Int.ofNat k-2)) i m hm (scalarCmod3 q k hk) hNorm hu hcross hcrossbar he ho hz
#print axioms scalarKmod3
#print axioms scalarCmod3
#print axioms projectedCloseLayers
end HallNormalizedConv

namespace HallNormalizedConv
open HallFrob HallLiftCRT FourfoldSums FourfoldStructural HallThreeDescent
variable (w q:Nat) [NeZero w] [NeZero (3*w)] [NeZero q]
theorem actualHalfLayerEq (F:List (Fin (3*w))) (B:List (Fin w)) (k:Nat) (hk:7≤k) (hw:w%3=1) (hwodd:w%2=1) (hkm:k%3=1)
 (hn:F.Nodup) (hLen:F.length=k+1) (hF0:(0:Fin (3*w))∈F)
 (hu:DifferenceUnique (fun x=>x∈F)) (hc:∀g:Fin (3*w),g≠0→∃a b,a∈F∧b∈F∧g=a-b)
 (d:Fin (3*w)) (hdi:∀a:Fin (3*w),doubleIdx (d*a)=a) (hid:∀a:Fin (3*w),d*doubleIdx a=a)
 (hFull:∀t:Fin (3*w),conv (List.finRange (3*w)) (coeff (symmetricX (eraseZero F))) (coeff (symmetricX (eraseZero F))) t+push (fun a=>d*a) (coeff (symmetricX (eraseZero F))) t=(2*k-2)*delta t+4)
 (hprofile:∀t:Fin w,coeff ((symmetricX (eraseZero F)).map (Quotient3.proj w)) t=3*delta t+coeff B t+coeff B (-t))
 (hunit:∃i v:Normal w,mkN w (fun t=>Int.ofNat (coeff B t+coeff B (-t)))*i=1+three*v)
 (hd:q∣w) (m A:Nat) (hm:0<m) (hPlus:(HallPeriod.iter (doubleIdx:Fin w→Fin w) m 1).val+1=q*A):
 projectN w q (modProj w q) (actualLayer w F 1)=projectN w q (modProj w q) (actualLayer w F 2):=by
  have hqodd:q%2=1:=by
    by_cases h:q%2=0
    · have h2:2∣q:=Nat.dvd_of_mod_eq_zero h
      have e:=Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2 hd)
      omega
    · omega
  have hq3:q%3≠0:=by
    intro h
    have h3:3∣q:=Nat.dvd_of_mod_eq_zero h
    have e:=Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3 hd)
    omega
  let ψ:=modProj w q
  let f:=fun i=>projectedActualLayer w q F i
  let x:=projectedActualLayer w q (symmetricX (eraseZero F))
  obtain ⟨aa,bb,cc,hcross,hcrossbar,hNorm,hX0,hX1,hX2,hUnit⟩:=projectedActualLayers w q F B k hw hkm hn hLen hF0 hu hc hprofile hunit hd
  obtain ⟨j,hj0,hji,hij,r0,r1,r2,hR0,hR1,hR2⟩:=projectedActualXRows w q hw hd hqodd F d k (by omega) hdi hid hFull
  have hhalf:=modProj_halfNeg w q hd m A hPlus
  have he:f 1=f 2:=projectedCloseLayers q k hkm hq3 j hj0 hji hij m hm hhalf (f 1) aa (f 0) bb (f 2) cc (x 0) (x 1) (x 2) hX0 hX1 hX2 hNorm hUnit hcross hcrossbar r0 r1 r2 hR0 hR1 hR2
  obtain ⟨s,hfib⟩:=fiberConst w q ψ (modProj_add w q hd) (modProj_onto w q (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne w)) hd))
  have h1 (i:Fin 3):projectN w q ψ (actualLayer w F i)=f i:=projectN_layerN (3*w) w q (Quotient3.proj w) ψ (rawColor w) i (fun t=>Int.ofNat (coeff F t)) s hfib
  change projectN w q ψ (actualLayer w F 1)=projectN w q ψ (actualLayer w F 2)
  rw [h1,h1]
  exact he
theorem actualProjectedTDiv (hd:q∣w) (F:List (Fin (3*w))) (T:Int)
 (hT:T=Int.ofNat (coeff (F.map (rawColor w)) 1)-Int.ofNat (coeff (F.map (rawColor w)) 2))
 (hEq:projectN w q (modProj w q) (actualLayer w F 1)=projectN w q (modProj w q) (actualLayer w F 2)) : ∃ v:Int,T=(q:Int)*v := by
  let ψ:=modProj w q
  have honto:=modProj_onto w q (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne w)) hd)
  obtain ⟨c,hFib⟩:=fiberConst w q ψ (modProj_add w q hd) honto
  have h1:=projectN_layerN (3*w) w q (Quotient3.proj w) ψ (rawColor w) 1 (fun s=>Int.ofNat (coeff F s)) c hFib
  have h2:=projectN_layerN (3*w) w q (Quotient3.proj w) ψ (rawColor w) 2 (fun s=>Int.ofNat (coeff F s)) c hFib
  change projectN w q ψ (actualLayer w F 1)=projectN w q ψ (actualLayer w F 2) at hEq
  change projectN w q ψ (actualLayer w F 1)=_ at h1
  change projectN w q ψ (actualLayer w F 2)=_ at h2
  rw [h1,h2] at hEq
  have he:=actualLayerCardDiv (3*w) q (fun a=>ψ (Quotient3.proj w a)) (rawColor w) F hEq
  have hcnt (i:Fin 3):coeff (F.map (rawColor w)) i=FourfoldColorCounts.colorCount (rawColor w) F i:=by rw [coeffTally,Quotient3.tally_mapQ]; rfl
  rw [hT,hcnt,hcnt]
  exact he
#print axioms actualHalfLayerEq
#print axioms actualProjectedTDiv
end HallNormalizedConv

namespace FourfoldKOneCases
open HallNormalizedConv HallFrob HallLiftCRT FourfoldSums
variable (w:Nat) [NeZero w] [NeZero (3*w)]
theorem actualOddPeriod (k:Nat) (hk:6≤k) (hkm:k%3=1) (hv:k*k+k+1=3*w) (hw:w%3=1)
 (B:List (Fin w)) (hn:B.Nodup) (h0:(0:Fin w)∉B) (hd:∀t∈B,-t∉B)
 (hC:∀t:Fin w,diffCoeff B t=if t=0 then k-1 else if t∈B∨-t∈B then 1 else 3)
 (geom:ActualLiftGeometry w k B)
 (j:Fin w) (hji:∀t:Fin w,doubleIdx (j*t)=t) (hij:∀t:Fin w,j*doubleIdx t=t)
 (hI:∀t:Fin w,conv (List.finRange w) (fun t=>coeff B t+coeff B (-t)) (fun t=>coeff B t+coeff B (-t)) t+6*(coeff B t+coeff B (-t))+push (fun a=>j*a) (fun t=>coeff B t+coeff B (-t)) t=(2*k-14)*delta t+12) : OddDoublePeriod w := by
  have hk7:7≤k:=by omega
  obtain ⟨F,d,hFN,hFL,hF0,hFU,hFCov,hFC,hdi,hid,⟨hX,hFull,hprof⟩,⟨z,T,hTcount,hK,hT⟩⟩:=geom
  have hunit:=normalUnitFromGeometry w B k hk7 (by omega) z T hK hT hn h0 hd hC j hji hij hI
  have hwb:1<w:=by
    have hkk:6*k≤k*k:=Nat.mul_le_mul_right k hk
    omega
  have hwodd:w%2=1:=by have hh:=HallFrob.hallOdd k; omega
  obtain ⟨n,hnp,hper,hmin⟩:=leastDoublePeriod w hwodd
  refine ⟨n,?_,hper⟩
  by_cases h:n%2=1
  · exact h
  have hm:0<n/2:=by omega
  let M:=(3*z+1)*(3*z+1)+3
  have hP:4*(w:Int)=T*T*M:=FourfoldColorCounts.pellWFactor k w z T hv hK hT
  apply oddLeastDoubleIfSplitDiv w hwb hwodd T M hP n hnp hper hmin
  intro Q W A hQ hW hww hplus hminus
  letI : NeZero Q:=⟨by omega⟩
  have hd':Q∣w:=⟨W,hww⟩
  have he:=actualHalfLayerEq w Q F B k hk7 hw hwodd hkm hFN hFL hF0 hFU hFCov d hdi hid hFull hprof hunit hd' (n/2) A hm hplus
  exact actualProjectedTDiv w Q hd' F T hTcount he
#print axioms actualOddPeriod
end FourfoldKOneCases

namespace FourfoldKOneCases
open FourfoldStructural FourfoldSums FourfoldBridge HallFrob FourfoldKOne HallNormalizedConv
local instance modulusNeZeroFinal (k:Nat) : NeZero (V k) := ⟨by unfold V; omega⟩
theorem fourfoldKOneFin (k:Nat) (D:List (Fin (V k))) (p:Fin (V k))
 (hk:6≤k) (hkm:k%3=1) (hp:p∈D) (dn:D.Nodup) (ds:D.length=k+1)
 (hu:DifferenceUnique (fun x=>x∈D))
 (cover:∀x:Fin (V k),x≠0→∃a b,a∈D∧b∈D∧x=a-b) :
 ∀t,FourSum (Deleted (fun x=>x∈D) p) t := by
  classical
  intro t
  by_cases hh:FourSum (Deleted (fun x=>x∈D) p) t
  · exact hh
  · exfalso
    obtain ⟨w,hv,hw,hpos,hGeom⟩:=actualQuotientFromHole k D p t hk hkm hp dn ds hu cover hh
    letI : NeZero w := ⟨by omega⟩
    letI : NeZero (3*w) := ⟨by omega⟩
    obtain ⟨B,hn,h0,hLen,hd,hC,geom,j,hji,hij,hI⟩:=hGeom
    have hOdd:=actualOddPeriod w k hk hkm hv hw B hn h0 hd hC geom j hji hij hI
    have hBridge:RawOddBridge w k B j:=by
      intro X d hX hdi hid hFull hprof hunit hod
      obtain ⟨n,hnp,hper⟩:=hod
      exact rawOddMoments w k (by omega) hkm hw B hLen X hX d j hdi hid hji hij hFull hprof hI hunit n hnp hper
    exact closeActualKOneConditional w k hk hkm hv hw B hn h0 hLen hd hC geom j hji hij hI hOdd hBridge
#print axioms fourfoldKOneFin
end FourfoldKOneCases

namespace FourfoldFinal
open FourfoldStructural FourfoldBridge
local instance modulusNeZero (k:Nat) : NeZero (k*k+k+1) := ⟨by omega⟩
theorem fourfoldPuncturedPerfectDifferenceSet (k:Nat) (D:List (Fin (k*k+k+1))) (p:Fin (k*k+k+1))
 (hk:5≤k) (hp:p∈D) (dn:D.Nodup) (ds:D.length=k+1)
 (hu:DifferenceUnique (fun x=>x∈D))
 (cover:∀ x:Fin (k*k+k+1),x≠0→∃a b,a∈D∧b∈D∧x=a-b) :
 ∀t,FourSum (Deleted (fun x=>x∈D) p) t := by
  by_cases h5:k=5
  · subst k
    intro t
    exact HallK5.uncenteredK5 (fun x=>x∈D) D dn ds (fun _=>Iff.rfl) hu cover p t hp
  · have hk6:6≤k:=by omega
    by_cases h0:k%3=0
    · exact FourfoldKZero.fourfoldKZeroFin k D p hk6 h0 hp dn ds hu cover
    · by_cases h2:k%3=2
      · exact FourfoldIntegrated.fourfoldKTwoFin k D p hk6 h2 hp dn ds hu cover
      · have h1:k%3=1:=by omega
        exact FourfoldKOneCases.fourfoldKOneFin k D p hk6 h1 hp dn ds hu cover
#print axioms fourfoldPuncturedPerfectDifferenceSet
end FourfoldFinal
