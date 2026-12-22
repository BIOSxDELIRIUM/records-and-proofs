/-! Heilbronn, triangle, n = 51. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Triangle51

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

def pts : List P := [(0, 65513305498296444), (45272372215699279, 25294284613284195), (4352317640839370, 687173926514394), (21464742634056360, 1116915150894782), (33009372443519710, 33839036177031232), (37786828071318086, 3615141978659108), (1057382094473900, 20823589515578525), (26151430356122639, 11640007940200527), (60954574877947929, 10893591775350616), (24297047685845307, 28606101458377958), (3460479797302531, 56947096870534975), (27569367611044318, 46826033807131411), (5933642158565746, 11223034737610402), (24545798474754747, 46683700953463717), (38044920608255432, 58358098171462060), (670089679433161, 4874009541067514), (55008394977330663, 7548204772164634), (26393573069382040, 61965063666259302), (3382370670120495, 38134267688550982), (10791876101928543, 82987184769459851), (11393931740102089, 26998099747222597), (94020387808957464, 5058329087294718), (27651854134629344, 25059157063119479), (33826691065558197, 66173308934441802), (21050464852132533, 77834914071991672), (75611577240525667, 1239441357201838), (45124149106799260, 28909924491568263), (64715968864370537, 35284031135629462), (55797455188765411, 3700861225526259), (0, 33711335323710030), (75885785130294363, 22854730589470149), (63101938203344428, 19189114286480281), (93921491212177356, 889855599774072), (665757698933157, 94745046412044427), (11982585300754189, 12552231875932677), (10655142555991692, 6269111772631824), (34872392484751988, 7444865939234900), (61284063277642442, 27659640960949994), (4742120627317041, 94572450382634262), (81568338072998995, 6577842614213573), (11457174611338018, 61413602646510207), (56100210547026381, 40167408148206938), (1110140474884001, 77664053303991537), (55348484602041632, 37100685992500083), (6227618585481109, 82664542586522905), (35135740992612994, 57441543587749387), (81696597596886356, 11633049446287944), (12098101797794340, 75413994175907300), (7064346377116569, 56312370185519893), (64092765809189789, 0), (33281924960835735, 0)]
def M : Int := 21172406484973487530887005565884
theorem count : pts.length = 51 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 21146747051092474009944458918669
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 51 ∧
    (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Triangle51
#print axioms Triangle51.record
