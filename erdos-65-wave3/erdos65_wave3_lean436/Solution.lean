import Erdos65Wave3

open Erdos65Wave3

theorem erdos65_light_and_bootstrap :
    let t0 := RatQ.mkPos 18 5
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
    RatQ.lt (RatQ.ofInt 82799) (T_rowA 81400 (by decide) 209 0) :=
  Erdos65Wave3.erdos65_light_and_bootstrap

theorem erdos65_monotonicity_universal :
    (∀ d1 d2 : Int, 209 ≤ d1 → d1 ≤ d2 → d2 ≤ 300 →
      C_H * d1 - 2 * tau_H * d1 * (d1 - 18) ≤ C_H * d2 - 2 * tau_H * d2 * (d2 - 18)) ∧
    (∀ v delta : Int, 1 ≤ v → v ≤ 82823 → delta ≤ 300 →
      5 * 3000 * v < 2 * (2 * 13750 * 3000 + B_H - 12 * tau_H * delta) ∧
      5 * 3 * v < 2 * (2 * 13750 * 3 + B_A)) ∧
    (-18 * 13750 * 1000 + (-3 * B_H + C_H * 209 - 2 * tau_H * 209 * (209 - 18)) < 0) ∧
    (-18 * 13750 + (-3 * B_A + C_A * 300) < 0) ∧
    (∀ t1 t2 D : Int, 0 < D → t1 ≤ t2 →
      2 * t1 * (D * D + (t1 - D) * (t1 - D)) ≤ 2 * t2 * (D * D + (t2 - D) * (t2 - D))) :=
  Erdos65Wave3.erdos65_monotonicity_universal

theorem erdos65_order_82805 :
    RatQ.equiv T_H_82800 (RatQ.mkPos 36269402681488831 438012000000) ∧
    RatQ.lt (RatQ.ofInt 82804) T_H_82800 ∧
    RatQ.lt (RatQ.ofInt 82804) (T_rowA 82800 (by decide) 300 0) ∧
    (82803 < NEW_ORDER) :=
  Erdos65Wave3.erdos65_order_82805

theorem erdos65_nonbipartite_82824 :
    RatQ.lt (RatQ.mul (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (RatQ.mkPos 49 100) (RatQ.mkPos 51 100)))
                      (RatQ.ofInt 82823)) T_H_82800 ∧
    irregularMooreCheck 16 1 (by decide) = true ∧
    irregularMooreCheck 17 2 (by decide) = true ∧
    irregularMooreCheck 18 2 (by decide) = true ∧
    outsideCount = 171 ∧
    checkAllOutsideCases = true ∧
    (82821 < NEW_NONBIP) :=
  Erdos65Wave3.erdos65_nonbipartite_82824

theorem erdos65_nonbipartite_4core_84068 :
    RatQ.equiv oddBase (RatQ.mkPos 949 7920) ∧
    checkOddGirth 25 = true ∧
    checkOddGirth 27 = true ∧
    checkOddGirth 29 = true ∧
    checkOddGirth 31 = true ∧
    checkOddGirth 33 = true ∧
    checkOddGirthGe35 = true ∧
    (84065 < NEW_NONBIP_CORE) :=
  Erdos65Wave3.erdos65_nonbipartite_4core_84068

theorem erdos65_gap_d9_universal_family (M : Nat) (hM : 13 ≤ M) :
    let B := M + 9
    canonCycleLen M .cycLeft = M - 1 ∧
    canonCycleLen M .cycRight = M - 1 ∧
    canonCycleLen M .cycShort = 12 ∧
    canonCycleLen M .cycMidL = B ∧
    canonCycleLen M .cycMidR = B ∧
    canonCycleLen M .cycOuter = M + B - 3 ∧
    (∀ c : CanonCycle, 12 ≤ canonCycleLen M c) ∧
    (12 ≤ M - 1 ∧ M - 1 < M ∧ M < B ∧ B < M + B - 3) ∧
    (∀ e : EdgeClass, ∃ c : CanonCycle, (canonCycleEdges c).contains e = true ∧ canonCycleLen M c ≤ M - 1) :=
  Erdos65Wave3.erdos65_gap_d9_universal_family M hM

theorem erdos65_gap_d9_concrete_c52 :
    g52Edges.length = 54 ∧
    ((List.range 52).filter (fun v => g52Deg v == 3)) = [0, 21, 30, 51] ∧
    ((List.range 52).filter (fun v => g52Deg v == 2)).length = 48 ∧
    g52AllSixCycles.all isValidSimpleCycleG52 = true ∧
    g52AllSixCycles.map List.length = [12, 22, 22, 32, 32, 52] ∧
    g52Edges.all (fun e => g52ShortCycles.any (fun c => (cycleEdgeList c).contains e)) = true ∧
    ((List.range 64).filter (fun bits => isSimpleCycleSubset (subsetFromBits bits))).map subsetFromBits =
      allCanonCycles.map canonCycleEdges :=
  Erdos65Wave3.erdos65_gap_d9_concrete_c52
