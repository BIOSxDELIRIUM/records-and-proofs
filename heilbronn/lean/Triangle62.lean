/-! Heilbronn, triangle, n = 62. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Triangle62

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

def pts : List P := [(26634300373120566, 0), (192914083052012, 72846368666854638), (52112382400596511, 47208794415157793), (956938420304463, 48970056757763328), (50628078389200985, 708805101248325), (4142876285077065, 85438009660148538), (10369045374667341, 3291905662109071), (87226527396701857, 9275521790029836), (87078046670591409, 3477176532993698), (11049690730893930, 85188000941839879), (67207651399790768, 19503287554395952), (14782350658230811, 63140159715102980), (21874279513983143, 12399729115473938), (23055044458044401, 62874306288572459), (14207899796085117, 19450734153537519), (66955550603068636, 12448826681730073), (1494416444225599, 82353157206453717), (15707597302818042, 739851692878764), (84927323852699683, 14029927936852146), (84259874432364360, 1080889350933711), (1298695077274769, 14082682291270464), (11796752143504504, 25891062950185112), (30495599195448861, 58342008445410214), (28946602142214628, 10080693408960795), (63257413962577576, 25823533770757583), (12086421614524072, 59163958001819550), (64657338417766946, 30920989591795912), (4939108603930787, 60301431780701271), (33890491940711628, 4024188240511005), (36257135597701199, 59290523201907436), (63110311304592462, 4121765312323242), (61968934811732880, 35729538172601448), (2547075142229600, 58134992568562704), (41295302548326997, 56479477484034509), (2630430771281520, 36353284125845864), (60226900621601973, 2164738668969012), (52875585302181532, 29329380765324284), (18827283308776405, 29032331752895813), (52434594547329821, 16243059869756972), (33797145243918391, 48113790003877779), (38765988636147212, 2088803443806843), (81442827059044345, 6845155914341554), (12697628167393592, 6466356628096924), (8338388352418313, 78958240576690873), (81672841825469188, 11357556853859945), (7703123652874265, 11076872153449977), (13578191756615229, 78936465822038329), (35311046039749324, 31265849585075769), (32344970502515697, 16423063613263551), (41170609099553959, 17645083761440401), (19510516357367463, 47333237872179535), (4937267876326199, 31144443696317682), (14805453687428651, 40460838601054596), (4052025293433322, 9028269674015876), (0, 24482572609941001), (62390868284295994, 10208340088237010), (74559918064414438, 0), (75948889880981469, 24051110119018530), (0, 97248196659508945), (28764253257895422, 35838318208330093), (16725018696551527, 82560833772222281), (29475770975199391, 70524229024800608)]
def M : Int := 14037513641229776995995211346308
theorem count : pts.length = 62 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 13704801253386335467832665498128
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 62 ∧
    (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Triangle62
#print axioms Triangle62.record
