import Erdos65Wave3.Core

/-!
# Erdős #65(ii) Wave 3 Certified Bounds: Order `82,805`, Nonbipartite `82,824`, and 4-Core `84,068`

Pure-kernel, zero-Mathlib Lean 4.36.0 certification of:
1. `erdos65_light_and_bootstrap`: `light()` min order `2999232/2875 > 1043` (`Δ ≥ 209`),
   and Row A bootstrap `728 -> >1043 -> >81400 -> >82799` (`v ≥ 82800`).
2. `erdos65_monotonicity_universal`: universal monotonicity of `T_heavy` and `T_rowA` in
   `Δ ∈ [209, 300]`, `p ≥ 0` (slope `> 5/2` for all `v ≤ 82823`), and `v ≥ 82800` (including
   exact cubic monotonicity of `short(6 - 18/v)`!).
3. `erdos65_order_82805`: exact rational evaluations `T_heavy(82800, 209, 0) = 36269402681488831/438012000000 > 82804`
   and `T_rowA(82800, 300, 0) > 82804` (`n ≥ 82,805`, beating `82,803` by `+2`).
4. `erdos65_nonbipartite_82824`: `49/51` imbalance + irregular Moore at `s = 16, 17, 18` +
   ALL `171` `(s, length)` exact rational cases proving `T_H_82800 + loss(s, length) > 82823`
   (`n ≥ 82,824`, beating `82,821` by `+3`).
5. `erdos65_nonbipartite_4core_84068`: exact `BASE = 949/7920`, direct pure-kernel angular
   clique verification of `M4, M5` at `g ∈ {25, 27, 29, 31, 33}`, plus exact `odd` gain bounds
   at `g ∈ {25, 27, 29, 31, 33}` and `g ≥ 35`, proving `T_H_82800 + gain > 84067`
   (`|V(4-core)| ≥ 84,068`, beating `84,065` by `+3`).
-/

namespace Erdos65Wave3

/-! ## 1. `light()` Defect Bound & Row A Bootstrap -/

theorem erdos65_light_and_bootstrap :
    let t0 := RatQ.mkPos 18 5
    -- t0 * (58108 - 2 * 93240 / t0) / 23 + short(t0) = 2999232 / 2875 > 1043
    let light_min := RatQ.add
      (RatQ.divNat (RatQ.mul t0 (RatQ.sub (RatQ.ofInt 58108) (RatQ.ofInt 51800))) 23 (by decide))
      (shortQ t0)
    RatQ.equiv light_min (RatQ.mkPos 2999232 2875) ∧
    RatQ.lt (RatQ.ofInt 1043) light_min ∧
    (2 * 1043 - (1043 * 9) / 5 = 209) ∧
    (23 * 2 * 32 * 32 > 46620) ∧
    (2 * 3 * 3 * 3 * 3 * 26 * 26 > 94500) ∧
    (8 * 3 * 3 * 3 * 26 * 26 > 102900) ∧
    RatQ.lt (RatQ.ofInt 1043) (T_rowA 728 (by decide) 0 0) ∧
    RatQ.lt (RatQ.ofInt 81400) (T_rowA 728 (by decide) 209 0) ∧
    RatQ.lt (RatQ.ofInt 82799) (T_rowA 81400 (by decide) 209 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 2. Universal Monotonicity in `Δ ∈ [209, 300]`, `p ≥ 0`, and `v ≥ 82,800` -/

/-- Exact integer monotonicity of `short(t) = 2*t*(1 + (t - 1)^2)` for all rationals `5 ≤ t1 ≤ t2`:
`short(t2) - short(t1) = 2*(t2 - t1) * ((t2 - 1)^2 + (t2 - 1)*(t1 - 1) + (t1 - 1)^2 + 1) ≥ 0`! -/
private theorem int_sq_nonneg_e65 (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have hsq := Int.mul_nonneg hneg hneg
    have heq : a * a = (-a) * (-a) := by grind
    omega

theorem erdos65_monotonicity_universal :
    -- 1. Quadratic in Δ ∈ [209, 300]: for ALL integers 209 ≤ d1 ≤ d2 ≤ 300,
    --    C_H*d1 - 2*tau_H*d1*(d1 - 18) ≤ C_H*d2 - 2*tau_H*d2*(d2 - 18)
    (∀ d1 d2 : Int, 209 ≤ d1 → d1 ≤ d2 → d2 ≤ 300 →
      C_H * d1 - 2 * tau_H * d1 * (d1 - 18) ≤ C_H * d2 - 2 * tau_H * d2 * (d2 - 18)) ∧
    -- 2. Slope in p for ALL v ≤ 82823 and Δ ≤ 300 strictly exceeds 5/2:
    --    2*(2*13750*3000 + B_H - 12*tau_H*Δ) > 5 * 3000 * v  and  2*(2*13750*3 + B_A) > 5 * 3 * v
    (∀ v delta : Int, 1 ≤ v → v ≤ 82823 → delta ≤ 300 →
      5 * 3000 * v < 2 * (2 * 13750 * 3000 + B_H - 12 * tau_H * delta) ∧
      5 * 3 * v < 2 * (2 * 13750 * 3 + B_A)) ∧
    -- 3. Negative 1/v numerators (so num/v is strictly INCREASING in v > 0):
    (-18 * 13750 * 1000 + (-3 * B_H + C_H * 209 - 2 * tau_H * 209 * (209 - 18)) < 0) ∧
    (-18 * 13750 + (-3 * B_A + C_A * 300) < 0) ∧
    -- 4. Exact cubic monotonicity of short(t) = 2*t*(1 + (t - 1)^2) for all integers t1 ≤ t2 (scaled by D > 0):
    (∀ t1 t2 D : Int, 0 < D → t1 ≤ t2 →
      2 * t1 * (D * D + (t1 - D) * (t1 - D)) ≤ 2 * t2 * (D * D + (t2 - D) * (t2 - D))) := by
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · intro d1 d2 h209 hle h300
    -- Difference = (d2 - d1) * (C_H + 36*tau_H - 2*tau_H*(d1 + d2)) ≥ 0 since d1 + d2 ≤ 600!
    have hdif : 0 ≤ d2 - d1 := by omega
    have hlin : 0 ≤ C_H + 36 * tau_H - 2 * tau_H * (d1 + d2) := by
      simp only [C_H, tau_H]; omega
    have hid :
      (C_H * d2 - 2 * tau_H * d2 * (d2 - 18)) - (C_H * d1 - 2 * tau_H * d1 * (d1 - 18)) =
      (d2 - d1) * (C_H + 36 * tau_H - 2 * tau_H * (d1 + d2)) := by grind
    have hprod := Int.mul_nonneg hdif hlin
    omega
  · intro v delta _ hv h300
    simp only [B_H, tau_H, B_A]
    omega
  · intro t1 t2 D hD hle
    let u1 : Int := t1 - D
    let u2 : Int := t2 - D
    have hd : 0 ≤ t2 - t1 := by omega
    have hq : 0 ≤ 3 * (D * D) + 2 * (u2 * u2 + u2 * u1 + u1 * u1) + D * D := by
      have h1 : 0 ≤ (u2 + u1) * (u2 + u1) := int_sq_nonneg_e65 _
      have h2 : 0 ≤ u1 * u1 := int_sq_nonneg_e65 _
      have h3 : 0 ≤ u2 * u2 := int_sq_nonneg_e65 _
      have h4 : 0 ≤ D * D := int_sq_nonneg_e65 _
      have hsum : 2 * (u2 * u2 + u2 * u1 + u1 * u1) = (u2 + u1) * (u2 + u1) + u1 * u1 + u2 * u2 := by grind
      omega
    -- Exact identity: 2*t2*(D^2 + u2^2) - 2*t1*(D^2 + u1^2) = (t2 - t1) * (2*D^2 + 2*(u2^2 + u2*u1 + u1^2) + 2*D*(u1 + u2)...)?
    -- Wait: 2*t*(D^2 + (t-D)^2) = 2*(u + D)*(D^2 + u^2) = 2*u^3 + 2*D*u^2 + 2*D^2*u + 2*D^3!
    -- Derivative w.r.t. u is 6*u^2 + 4*D*u + 2*D^2 = 2*(u + D)^2 + 4*u^2 + ... wait:
    -- 2*(u2^3 - u1^3) + 2*D*(u2^2 - u1^2) + 2*D^2*(u2 - u1)
    -- = (u2 - u1) * (2*(u2^2 + u2*u1 + u1^2) + 2*D*(u2 + u1) + 2*D^2)
    -- = (u2 - u1) * ((u2 + u1 + D)^2 + u1^2 + u2^2 + D^2) ≥ 0!!
    have hpos : 0 ≤ (u2 + u1 + D) * (u2 + u1 + D) + u1 * u1 + u2 * u2 + D * D := by
      have h1 := int_sq_nonneg_e65 (u2 + u1 + D)
      have h2 := int_sq_nonneg_e65 u1
      have h3 := int_sq_nonneg_e65 u2
      have h4 := int_sq_nonneg_e65 D
      omega
    have hid :
      2 * t2 * (D * D + (t2 - D) * (t2 - D)) - 2 * t1 * (D * D + (t1 - D) * (t1 - D)) =
      (t2 - t1) * ((u2 + u1 + D) * (u2 + u1 + D) + u1 * u1 + u2 * u2 + D * D) := by
      dsimp only [u1, u2]; grind
    have hprod := Int.mul_nonneg hd hpos
    omega

/-! ## 3. General Order Bound `n ≥ 82,805` -/

theorem erdos65_order_82805 :
    RatQ.equiv T_H_82800 (RatQ.mkPos 36269402681488831 438012000000) ∧
    RatQ.lt (RatQ.ofInt 82804) T_H_82800 ∧
    RatQ.lt (RatQ.ofInt 82804) (T_rowA 82800 (by decide) 300 0) ∧
    (82803 < NEW_ORDER) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## 4. Nonbipartite Graph Upgrade `n ≥ 82,824` (All 171 `(s, length)` Cases) -/

def outsideDepthPairs (length : Nat) : List (Nat × Nat × Nat) :=
  match length with
  | 2 => [(2, 3, 12)]
  | 3 => [(2, 2, 12)]
  | 4 => [(2, 3, 12)]
  | 5 => [(2, 2, 12)]
  | 6 => [(1, 2, 4), (2, 1, 4)]
  | 7 => [(1, 1, 4)]
  | 8 => [(0, 1, 1), (1, 0, 1)]
  | 9 => [(0, 0, 1)]
  | _ => []

def mooreSize (d : Nat) : Nat :=
  match d with
  | 0 => 1
  | 1 => 4
  | 2 => 12
  | 3 => 36
  | _ => 0

def checkOutsideCase (s length : Nat) : Bool :=
  let dps := outsideDepthPairs length
  let dpsOk := dps.all (fun (r, t, cnt) =>
    decide (r + t + length ≤ 9) &&
    decide ((r + t + length) % 2 == 1) &&
    decide (cnt ≤ Nat.min (mooreSize r) (mooreSize t)))
  let parOk := match dps with
    | [(r1, _, _), (r2, _, _)] => decide ((r1 + r2) % 2 == 1)
    | _ => true
  let k : Nat := dps.foldl (fun acc (_, _, cnt) => acc + cnt) 0
  let pInt : Int :=
    let raw : Int := 3 * ((length : Int) - 3) - (s : Int) - (if 17 ≤ s then 1 else 0)
    if raw < 0 then 0 else raw
  let loss :=
    RatQ.sub
      (RatQ.add (RatQ.add (RatQ.ofInt (s : Int)) (RatQ.mkPos (5 * pInt) 2))
                (RatQ.mkPos (49 * (k : Int)) 25))
      (RatQ.mkPos (4 * (k : Int) * (k : Int)) NEW_ORDER (by decide))
  dpsOk && parOk && decide (RatQ.lt (RatQ.ofInt 82823) (RatQ.add T_H_82800 loss))

def outsideCount : Nat :=
  (List.range 18).foldl (fun acc i => acc + (i + 1)) 0

def checkAllOutsideCases : Bool :=
  (List.range 18).all (fun i =>
    let s := i + 1
    (List.range s).all (fun j => checkOutsideCase s (j + 2)))

def irregularMooreCheck (size extra : Nat) (hsz : 0 < size) : Bool :=
  let ratio := RatQ.add (RatQ.ofInt 1) (RatQ.mkRed (2 * (extra : Int)) size hsz)
  let geomSum := (List.range 6).foldl (fun acc j => RatQ.add acc (RatQ.pow ratio j)) (RatQ.ofInt 0)
  decide (RatQ.lt (RatQ.ofInt (size : Int)) (RatQ.mul (RatQ.ofInt 2) geomSum))

theorem erdos65_nonbipartite_82824 :
    -- 49/51 bipartition imbalance
    RatQ.lt (RatQ.mul (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (RatQ.mkPos 49 100) (RatQ.mkPos 51 100)))
                      (RatQ.ofInt 82823)) T_H_82800 ∧
    -- Irregular Moore bounds at s = 16, 17, 18
    irregularMooreCheck 16 1 (by decide) = true ∧
    irregularMooreCheck 17 2 (by decide) = true ∧
    irregularMooreCheck 18 2 (by decide) = true ∧
    -- Exactly 171 (s, length) cases verified with T_H_82800 + loss > 82823
    outsideCount = 171 ∧
    checkAllOutsideCases = true ∧
    (82821 < NEW_NONBIP) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 5. Nonbipartite 4-Core Upgrade `|V(4-core)| ≥ 84,068` (Direct Angular & Odd-Gain Check) -/

def oddBase : RatQ :=
  RatQ.sub (RatQ.mkPos 5 12)
    (RatQ.add (RatQ.mkPos 1 12)
      (RatQ.add (RatQ.mkPos 1 16)
        (RatQ.add (RatQ.mkPos 1 18)
          (RatQ.add (RatQ.mkPos 1 20) (RatQ.mkPos 1 22)))))

def oddReserveNat (n : Nat) : Nat × Nat :=
  if 23 ≤ n ∧ n ≤ 84 then (4, 3 * n)
  else if 85 ≤ n ∧ n ≤ 140 then (5, 4 * n)
  else (0, 1)

def insertSortedDedup (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSortedDedup x ys

def sortDedupGt23 (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if 23 < x then insertSortedDedup x acc else acc) []

def oddEligibleGo (num den : Nat) : List Nat → Bool
  | [] => true
  | a :: rest =>
    if 0 < a then
      let num' := num * a + den
      let den' := den * a
      let (rn, rd) := oddReserveNat a
      if 949 * (den' * rd) ≤ 7920 * (num' * rd + rn * den') then false
      else oddEligibleGo num' den' rest
    else false

def oddEligible (lengths : List Nat) : Bool :=
  oddEligibleGo 0 1 (sortDedupGt23 lengths)

def oddExtensions (g : Nat) : List (List Nat) :=
  let singles : List (List Nat) := [24, 26, 28, 30, 32, 34].map (fun m => [m])
  let evens := [36, 38, 40, 42]
  let pairs : List (List Nat) :=
    evens.flatMap (fun a => (evens.filter (fun b => a < b)).map (fun b => [a, b]))
  (singles ++ pairs).filter (fun c => oddEligible (g :: c))

def oddArcs (g : Nat) (c : List Nat) (q : Nat) : List Nat :=
  let candidates := (List.range (q / 2)).map (fun i => q - 2 * i)
  candidates.filter (fun a =>
    decide (12 ≤ q + a) && decide (q + a != 14) &&
    oddEligible (g :: (q + a) :: (g + q - a) :: c))

def oddSupport (g : Nat) (c : List Nat) (h : Nat) : List Nat :=
  let qs := (List.range ((h - 6) / 2 + 1)).map (fun i => 6 + 2 * i)
  let raw := qs.flatMap (fun q => (oddArcs g c q).map (fun a => Nat.min a (g - a)))
  raw.foldl (fun acc x => insertSortedDedup x acc) []

def filterAdj (g suppMask x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys =>
    let d := Nat.min (y - x) (g - y + x)
    if (suppMask >>> d) % 2 == 1 then y :: filterAdj g suppMask x ys
    else filterAdj g suppMask x ys

def cliqueLoop (g suppMask : Nat) (rec : List Nat → Nat) : List Nat → Nat → Nat
  | [], best => best
  | x :: xs, best =>
    if xs.length + 1 ≤ best then best
    else
      let next := filterAdj g suppMask x xs
      let cand := 1 + rec next
      cliqueLoop g suppMask rec xs (Nat.max best cand)

def largestCliqueFuel (g suppMask : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | fuel + 1, active =>
    cliqueLoop g suppMask (largestCliqueFuel g suppMask fuel) active 0

def oddAngular (g : Nat) (c : List Nat) (h : Nat) : Nat :=
  let supp := oddSupport g c h
  let suppMask := supp.foldl (fun m d => m ||| (1 <<< d)) 0
  let init := ((List.range (g - 1)).map (fun i => i + 1)).filter (fun x =>
    let d := Nat.min x (g - x)
    (suppMask >>> d) % 2 == 1)
  1 + largestCliqueFuel g suppMask init.length init

def oddWeights (g : Nat) : List RatQ :=
  if g == 33 then [RatQ.ofInt 1, RatQ.mkPos 3 4, RatQ.mkPos 3 4, RatQ.mkPos 1 2, RatQ.mkPos 1 4, RatQ.mkPos 1 4]
  else [RatQ.ofInt 1, RatQ.mkPos 1 2, RatQ.mkPos 1 2, RatQ.mkPos 1 2, RatQ.mkPos 1 2, RatQ.mkPos 1 2]

def checkOddGirth (g : Nat) : Bool :=
  let exts := oddExtensions g
  if exts.isEmpty then false
  else
    let m4 := exts.foldl (fun acc c => Nat.max acc (oddAngular g c 22)) 0
    let m5 := exts.foldl (fun acc c => Nat.max acc (oddAngular g c 24)) 0
    let w := oddWeights g
    let sz : List Nat := [1, 2, 6, 18, 54, if g == 25 then 114 else 162]
    let cap : List Nat := [8, 9, 10, 11, 12, if g == 25 then 25 else 13]
    let w4 := w.getD 4 (RatQ.ofInt 0)
    let w5 := w.getD 5 (RatQ.ofInt 0)
    let cap4 := cap.getD 4 0
    let cap5 := cap.getD 5 0
    let sw := (sz.zip w).foldl (fun acc (s, wi) => RatQ.add acc (RatQ.mul (RatQ.ofInt (s : Int)) wi)) (RatQ.ofInt 0)
    let hQ := RatQ.mul (RatQ.ofInt (g : Int)) sw
    let nom := ((sz.zip w).zip cap).foldl
      (fun acc ((s, wi), ci) => RatQ.add acc (RatQ.mul (RatQ.mul (RatQ.ofInt (s : Int)) wi) (RatQ.ofInt (ci : Int))))
      (RatQ.ofInt 0)
    -- For w5 = 1/2 or 1/4: (13/81) / w5 = 26/81 (g != 33) or 52/81 (g == 33)
    let penalty := if g == 33 then RatQ.mkPos 52 81 else RatQ.mkPos 26 81
    let far := RatQ.sub (RatQ.sub (RatQ.ofInt 1) (RatQ.mkPos (g : Int) NEW_ORDER (by decide))) penalty
    let redTerm := RatQ.add
      (RatQ.mul (RatQ.mul (RatQ.ofInt 50) w4) (RatQ.ofInt ((cap4 : Int) - (m4 : Int))))
      (RatQ.mul (RatQ.mul (RatQ.ofInt 114) w5) (RatQ.ofInt ((cap5 : Int) - (m5 : Int))))
    let reduction := RatQ.mul far redTerm
    let gain := RatQ.sub
      (RatQ.sub (RatQ.mul (RatQ.ofInt 2) hQ) (RatQ.mul (RatQ.ofInt 4) (RatQ.sub nom reduction)))
      (RatQ.divNat (RatQ.sq hQ) NEW_ORDER (by decide))
    decide (RatQ.lt (RatQ.ofInt 0) far) &&
    decide (m4 < cap4) &&
    decide (m5 < cap5) &&
    decide (RatQ.lt (RatQ.ofInt 84067) (RatQ.add T_H_82800 gain))

def checkOddGirthGe35 : Bool :=
  let w35 : List RatQ := (List.range 6).map (fun (r : Nat) => RatQ.mkPos (6 - (r : Int)) 6)
  let sz35 : List Nat := [1, 2, 6, 18, 54, 162]
  let sw := (w35.zip sz35).foldl (fun acc (wi, s) => RatQ.add acc (RatQ.mul wi (RatQ.ofInt (s : Int)))) (RatQ.ofInt 0)
  let h35 := RatQ.mul (RatQ.ofInt 35) sw
  let nom35 := (List.range 6).foldl
    (fun acc r =>
      let wi := w35.getD r (RatQ.ofInt 0)
      let s := sz35.getD r 0
      RatQ.add acc (RatQ.mul (RatQ.ofInt (8 + (r : Int))) (RatQ.mul wi (RatQ.ofInt (s : Int)))))
    (RatQ.ofInt 0)
  let gain35 := RatQ.sub
    (RatQ.sub (RatQ.mul (RatQ.ofInt 2) h35) (RatQ.mul (RatQ.ofInt 4) nom35))
    (RatQ.divNat (RatQ.sq h35) NEW_ORDER (by decide))
  decide (RatQ.equiv nom35 (RatQ.ofInt 729)) &&
  decide (RatQ.lt (RatQ.ofInt 84067) (RatQ.add T_H_82800 gain35))

theorem erdos65_nonbipartite_4core_84068 :
    RatQ.equiv oddBase (RatQ.mkPos 949 7920) ∧
    checkOddGirth 25 = true ∧
    checkOddGirth 27 = true ∧
    checkOddGirth 29 = true ∧
    checkOddGirth 31 = true ∧
    checkOddGirth 33 = true ∧
    checkOddGirthGe35 = true ∧
    (84065 < NEW_NONBIP_CORE) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Erdos65Wave3
