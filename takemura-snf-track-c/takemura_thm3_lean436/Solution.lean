import TakemuraThm3

open TakemuraThm3

theorem thm3_congruence_obstruction (d k1 k2 : Nat) (hd : 1 < d) : 1 + k1 * d ≠ k2 * d :=
  TakemuraThm3.thm3_congruence_obstruction_abstract d k1 k2 hd

theorem thm3_cyclic_torsion_bound (ell a x : Nat) (hell : 2 ≤ ell) (ha : 1 ≤ a)
    (hx : x < ell ^ a) (htor : ell ^ a ∣ ell * x) :
    (∃ q : Nat, q < ell ∧ x = q * ell ^ (a - 1)) ∧ ell < ell * ell :=
  TakemuraThm3.cyclic_ell_torsion_bound ell a x hell ha hx htor

theorem thm3_rank2_torsion_bound (ell a b x y : Nat) (hell : 2 ≤ ell) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : x < ell ^ a) (hy : y < ell ^ b) (htx : ell ^ a ∣ ell * x) (hty : ell ^ b ∣ ell * y) :
    (∃ q1 q2 : Nat, q1 < ell ∧ q2 < ell ∧ x = q1 * ell ^ (a - 1) ∧ y = q2 * ell ^ (b - 1)) ∧
    ell * ell < ell * ell * ell :=
  TakemuraThm3.rank2_ell_torsion_bound ell a b x y hell ha hb hx hy htx hty

theorem thm3_sl2_preserves_disc (a b c al be ga de : Int) (hdet : al * de - be * ga = 1) :
    let a' := a * al * al + b * al * ga + c * ga * ga
    let b' := 2 * a * al * be + b * (al * de + be * ga) + 2 * c * ga * de
    let c' := a * be * be + b * be * de + c * de * de
    b' * b' - 4 * a' * c' = b * b - 4 * a * c :=
  TakemuraThm3.sl2_preserves_disc a b c al be ga de hdet

theorem thm3_prime_disc_primitive (p : Nat) (hp : 2 ≤ p ∧ ∀ k : Nat, 2 ≤ k → k * k ≤ p → p % k ≠ 0)
    (a b c : Int) (ha_pos : 0 < a) (ha_lt : a < (p : Int)) (hdisc : b * b - 4 * a * c = -(p : Int))
    (g : Nat) (hg_pos : 0 < g)
    (hda : (g : Int) ∣ a) (hdb : (g : Int) ∣ b) (hdc : (g : Int) ∣ c) : g = 1 :=
  TakemuraThm3.prime_disc_primitive p hp a b c ha_pos ha_lt hdisc g hg_pos hda hdb hdc

theorem thm3_primality_soundness (n : Nat) (h : isPrimeBool n = true) :
    2 ≤ n ∧ ∀ k : Nat, 2 ≤ k → k * k ≤ n → n % k ≠ 0 :=
  TakemuraThm3.isPrimeSound n h

theorem thm3_powmod_soundness (b e m : Nat) (hm : 0 < m) (he : e < 2 ^ 32) : powMod b e m = (b ^ e) % m :=
  TakemuraThm3.powMod_correct b e m hm he

theorem thm3_witness_p3299_l3 : Thm3WitnessValid spec_p3299_l3 := TakemuraThm3.thm3_witness_p3299_l3_ok
theorem thm3_witness_p28031_l3 : Thm3WitnessValid spec_p28031_l3 := TakemuraThm3.thm3_witness_p28031_l3_ok
theorem thm3_witness_p29399_l3 : Thm3WitnessValid spec_p29399_l3 := TakemuraThm3.thm3_witness_p29399_l3_ok
theorem thm3_witness_p38047_l5 : Thm3WitnessValid spec_p38047_l5 := TakemuraThm3.thm3_witness_p38047_l5_ok
theorem thm3_witness_p45131_l3 : Thm3WitnessValid spec_p45131_l3 := TakemuraThm3.thm3_witness_p45131_l3_ok
theorem thm3_witness_p45887_l3 : Thm3WitnessValid spec_p45887_l3 := TakemuraThm3.thm3_witness_p45887_l3_ok
theorem thm3_witness_p54251_l3 : Thm3WitnessValid spec_p54251_l3 := TakemuraThm3.thm3_witness_p54251_l3_ok
theorem thm3_witness_p61379_l3 : Thm3WitnessValid spec_p61379_l3 := TakemuraThm3.thm3_witness_p61379_l3_ok
theorem thm3_witness_p71411_l3 : Thm3WitnessValid spec_p71411_l3 := TakemuraThm3.thm3_witness_p71411_l3_ok
theorem thm3_witness_p76667_l3 : Thm3WitnessValid spec_p76667_l3 := TakemuraThm3.thm3_witness_p76667_l3_ok
theorem thm3_witness_p85199_l3 : Thm3WitnessValid spec_p85199_l3 := TakemuraThm3.thm3_witness_p85199_l3_ok
theorem thm3_witness_p88223_l3 : Thm3WitnessValid spec_p88223_l3 := TakemuraThm3.thm3_witness_p88223_l3_ok
theorem thm3_witness_p96827_l3 : Thm3WitnessValid spec_p96827_l3 := TakemuraThm3.thm3_witness_p96827_l3_ok
theorem thm3_witness_p99707_l3 : Thm3WitnessValid spec_p99707_l3 := TakemuraThm3.thm3_witness_p99707_l3_ok
theorem thm3_witness_p112643_l5 : Thm3WitnessValid spec_p112643_l5 := TakemuraThm3.thm3_witness_p112643_l5_ok
theorem thm3_witness_p127103_l5 : Thm3WitnessValid spec_p127103_l5 := TakemuraThm3.thm3_witness_p127103_l5_ok
theorem thm3_witness_p149519_l7 : Thm3WitnessValid spec_p149519_l7 := TakemuraThm3.thm3_witness_p149519_l7_ok
theorem thm3_witness_p185723_l7 : Thm3WitnessValid spec_p185723_l7 := TakemuraThm3.thm3_witness_p185723_l7_ok
theorem thm3_witness_p226691_l7 : Thm3WitnessValid spec_p226691_l7 := TakemuraThm3.thm3_witness_p226691_l7_ok
theorem thm3_witness_p240347_l7 : Thm3WitnessValid spec_p240347_l7 := TakemuraThm3.thm3_witness_p240347_l7_ok
theorem thm3_witness_p258563_l5 : Thm3WitnessValid spec_p258563_l5 := TakemuraThm3.thm3_witness_p258563_l5_ok
theorem thm3_witness_p260879_l5 : Thm3WitnessValid spec_p260879_l5 := TakemuraThm3.thm3_witness_p260879_l5_ok
theorem thm3_witness_p480059_l7 : Thm3WitnessValid spec_p480059_l7 := TakemuraThm3.thm3_witness_p480059_l7_ok
theorem thm3_witness_p593183_l11 : Thm3WitnessValid spec_p593183_l11 := TakemuraThm3.thm3_witness_p593183_l11_ok
theorem thm3_witness_p767147_l11 : Thm3WitnessValid spec_p767147_l11 := TakemuraThm3.thm3_witness_p767147_l11_ok
theorem thm3_witness_p1022639_l13 : Thm3WitnessValid spec_p1022639_l13 := TakemuraThm3.thm3_witness_p1022639_l13_ok
theorem thm3_witness_p1078919_l19 : Thm3WitnessValid spec_p1078919_l19 := TakemuraThm3.thm3_witness_p1078919_l19_ok
theorem thm3_witness_p3112639_l17 : Thm3WitnessValid spec_p3112639_l17 := TakemuraThm3.thm3_witness_p3112639_l17_ok
theorem thm3_witness_p4603007_l7 : Thm3WitnessValid spec_p4603007_l7 := TakemuraThm3.thm3_witness_p4603007_l7_ok
theorem thm3_witness_p5633347_l17 : Thm3WitnessValid spec_p5633347_l17 := TakemuraThm3.thm3_witness_p5633347_l17_ok
theorem thm3_rank3_witness_p4019207_l3 : Thm3Rank3WitnessValid spec_rank3_p4019207_l3 := TakemuraThm3.thm3_rank3_witness_p4019207_l3_ok
theorem thm3_rank3_witness_p8124503_l3 : Thm3Rank3WitnessValid spec_rank3_p8124503_l3 := TakemuraThm3.thm3_rank3_witness_p8124503_l3_ok
theorem thm3_rank3_witness_p9487991_l3 : Thm3Rank3WitnessValid spec_rank3_p9487991_l3 := TakemuraThm3.thm3_rank3_witness_p9487991_l3_ok
