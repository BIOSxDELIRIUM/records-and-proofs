/-! Heilbronn, square, n = 44. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Square44

abbrev P := Int × Int
def det (a b c : P) : Int := (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)
def big (m : Int) (a b c : P) : Bool := decide (m ≤ det a b c) || decide (m ≤ -det a b c)
def all1 (m : Int) (a b : P) : List P → Bool | [] => true | c :: l => big m a b c && all1 m a b l
def all2 (m : Int) (a : P) : List P → Bool | [] => true | b :: l => all1 m a b l && all2 m a l
def all3 (m : Int) : List P → Bool | [] => true | a :: l => all2 m a l && all3 m l
theorem all1_sound {m a b} : ∀ {l : List P}, all1 m a b l = true → ∀ {c}, [c].Sublist l → big m a b c = true
  | [], _, _, h => by cases h
  | x :: l, h, c, s => by
    simp only [all1, Bool.and_eq_true] at h
    cases s with
    | cons _ s => exact all1_sound h.2 s
    | cons_cons _ _ => exact h.1
theorem all2_sound {m a} : ∀ {l : List P}, all2 m a l = true → ∀ {b c}, [b, c].Sublist l → big m a b c = true
  | [], _, _, _, h => by cases h
  | x :: l, h, b, c, s => by
    simp only [all2, Bool.and_eq_true] at h
    cases s with
    | cons _ s => exact all2_sound h.2 s
    | cons_cons _ s => exact all1_sound h.1 s
/-- The check is sound: every way to choose three points from the list, in order, gives |det| ≥ m. -/
theorem all3_sound {m} : ∀ {l : List P}, all3 m l = true → ∀ {a b c}, [a, b, c].Sublist l → m ≤ det a b c ∨ m ≤ -det a b c
  | [], _, _, _, _, h => by cases h
  | x :: l, h, a, b, c, s => by
    simp only [all3, Bool.and_eq_true] at h
    cases s with
    | cons _ s => exact all3_sound h.2 s
    | cons_cons _ s =>
      have := all2_sound h.1 s
      simpa only [big, Bool.or_eq_true, decide_eq_true_eq] using this

def pts : List P := [(71803361229557530, 2709211377725657), (37371048089411407, 8892981531495857), (99999999999999999, 76704671434215424), (49372135401765192, 0), (28216304271353516, 1109449915513401), (14607820753847332, 17311141708952024), (2213220904343032, 76550906525614508), (28758821649076275, 49556517042343695), (69392941669962695, 53521504287006991), (1485257810355926, 100000000000000000), (97785726376398961, 85543465571303975), (15578084405034384, 4629465036052821), (31589461141990518, 21936374084102221), (48170759249406718, 33150429629583496), (83235684609859869, 85387291869255257), (60834696843841207, 93459913639877109), (82157786886256568, 98609589202654082), (96595559373441684, 296782260709939), (37254909080027642, 92147858779429474), (92593567584472627, 66732271996458220), (50676522390841619, 49716523679972799), (14518731390073255, 79020315751766652), (27489001539921106, 98531793342486103), (1485257810355926, 17854264201282075), (66288842334852317, 80891576580265635), (79738018977515302, 38505383980214964), (6712267724860504, 36500368934201830), (83839329943036196, 21217362430596743), (18030584546813346, 33043273235197903), (61407392166556860, 10903201480090937), (31537503002879895, 77621771427454983), (83061737645618918, 6684563473567818), (96225669745566626, 23099326013762556), (6743449873339206, 59632328910408971), (15750967029949855, 93524839851560865), (0, 67247309521523052), (49829115507278782, 70010721338994941), (17812383837845786, 64569535561762606), (80037429324249173, 70188802780246325), (66345858477203822, 23469426851514334), (68543109061348300, 100000000000000000), (93029456682144325, 44425746751901724), (99999999999999999, 37114173996870665), (0, 27745279155729831)]
def M : Int := 58670699125711248808797302277656
theorem count : pts.length = 44 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (0 ≤ p.1) && decide (p.1 ≤ S) && decide (0 ≤ p.2) && decide (p.2 ≤ S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 58630364720885752943651129876796
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 44 ∧
    (pts.all fun p => decide (0 ≤ p.1) && decide (p.1 ≤ S) && decide (0 ≤ p.2) && decide (p.2 ≤ S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Square44
#print axioms Square44.record
