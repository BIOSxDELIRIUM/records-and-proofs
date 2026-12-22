/-! Heilbronn, triangle, n = 49. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Triangle49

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

def pts : List P := [(95122880722239744, 550111401135161), (4207432462042008, 95296315568567328), (592583705246613, 4323741403613609), (4699405900614854, 493479160286423), (94984224475102062, 4519523555507274), (492375126594324, 95298086901318200), (75553886351748455, 20566741640803998), (3875318421267739, 76399050735996829), (20405349275364103, 3910286596173953), (4118877020963248, 20346620256550067), (75953167330151810, 3959280456448946), (19986937984531050, 76198597779703087), (48110806244157654, 23240723131814018), (27916778969721682, 49344353067469463), (23160069816945457, 28315906912908301), (28090637051332557, 23314826055294230), (48668620300823906, 28569497230573466), (23027729822086119, 49295553911720821), (72984672355675882, 27015327644324117), (0, 74238353734936043), (26615380199086517, 0), (0, 27082457166720733), (73665777482261630, 0), (26197169283490084, 73802830716509915), (60447778524542017, 38025103163496175), (1635282157483697, 61438037688428249), (37554809636091007, 1608869487945093), (1710750548757046, 38886987350658570), (60007572162078374, 1664422103367337), (37917770197845096, 60554907741972865), (10313551376675247, 58581112891853202), (31590242949024409, 10597801089212329), (57480962713051827, 32291524043829988), (31375466666487246, 58356259342996641), (10441548208535059, 32853004606943731), (57229630692939601, 10303590490996983), (38385867364806754, 55547649163256791), (6271792389126689, 39343743067707023), (54816273426103379, 6269974826673459), (6167869012196472, 56069971108267824), (38349438712891025, 6335681032471997), (54781951911778276, 39111099324747115), (9085710765987315, 19985803706888678), (71348276542057918, 9045545789546410), (19544391194070186, 71756574491319702), (71068117409999686, 20157766869194610), (8743681101926309, 71940084304694932), (19892483222315579, 8989381714425363), (30000166458977590, 36616659613074603)]
def M : Int := 23218390542443842259203666563750
theorem count : pts.length = 49 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 22982538050963544898916883640689
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 49 ∧
    (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Triangle49
#print axioms Triangle49.record
