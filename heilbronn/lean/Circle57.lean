/-! Heilbronn, circle, n = 57. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Circle57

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

def pts : List P := [(17384840151504578, 89029917141632110), (-86863547461087747, 17484467301266717), (-7180036939949523, -88314379032378804), (90369018069398797, -7873968917383313), (-9437967377954838, 54607096727309915), (-46496880888123520, -11615778628790354), (20578055999454742, -46717998770113268), (55603251220997583, 18154556776201370), (32801935320427342, 48428736482796963), (-39219737887279274, 32677820579930217), (-24002913105536922, -41481880477208996), (49878134065404623, -24149161131737969), (99387274350187137, 8267305667871468), (351581025381612, 99849789406961925), (-99212034434490440, -1379412412215465), (-28720213071854115, -94974101292619721), (96065024294687476, -27232612087222910), (35388714093256464, 93240643287094159), (-71520404909684303, -68591167122377944), (71986618708946852, -69411286739641291), (-85672774569215221, -49800524327235804), (84219064117429107, 53917986230796536), (-2177020459578408, 72831998365074683), (-67244209047235549, -4055943687746372), (12851811497022348, -68236782435405472), (72913501122247506, 11283590873564855), (30977797176797153, 66963229842796582), (-62035310078338871, 31193714741534138), (-22465733050313194, -63510039899991799), (69399401959968255, -22202756845275289), (84115408695661370, 35438672209033488), (-26671103086072300, 86488309732235586), (-83832741928267098, -31331246919784488), (39182284769292657, -82212984264725783), (-68197790913476158, 60359651556116370), (75761492863025364, -49515367910707974), (57286876250293307, 71059941440033903), (97316604170008691, 22413965103910421), (-13855446098307536, 99035481588251462), (-98442675443830308, -17579523641461083), (-44078079857756042, -89761477684211956), (-288680874517985, 9569330771288573), (-2604910165195389, -50397452528795896), (-49157426961073965, 11412105543134999), (-53978059338629413, -40654141403926352), (9117594923586179, -2919741575386145), (75076394388008782, 66057058712117688), (-46835849870923415, 88353852020544769), (48413642732604384, 87344298475751751), (10584507295410277, -99411655136787346), (56067605187510996, -82580265177176543), (91359529727627251, -40662468296290038), (-63888418280104570, 76689937787572934), (-92624447498784878, 37622612773001289), (-84225917115852285, 53587452228769293), (28247680757499281, -95748047928923621), (-53261084701005423, -71922406169651077)]
def M : Int := 120052001470568050496272254176331
theorem count : pts.length = 57 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (p.1 * p.1 + p.2 * p.2 ≤ S * S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 116335861363146799267054135774939
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 57 ∧
    (pts.all fun p => decide (p.1 * p.1 + p.2 * p.2 ≤ S * S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Circle57
#print axioms Circle57.record
