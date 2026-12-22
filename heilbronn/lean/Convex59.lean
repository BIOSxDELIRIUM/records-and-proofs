/-! Heilbronn, convex, n = 59. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Convex59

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

def pts : List P := [(26076772111924952, -20036645512842856), (6202542098980552, -29357585992955669), (-14765186176527644, -24528663967630428), (-27730142825666044, -7764775796726984), (-25977306812103952, 13480266067491421), (-10666608735792472, 28587074368761880), (29274088335363748, 19174582185430871), (35079472689879873, -759051688756380), (-11592165951437212, -20023654792509089), (-22000930805523945, -6133584290152173), (-20753232359942960, 11302949964138550), (-8214103031047459, 23708906596868118), (9781360084262549, 25474039094962640), (24704862855517207, 15961757061177288), (29436870184359266, -400051830217297), (21920894715307680, -16145606028239588), (5629740998879510, -23950202346906277), (25070408603811986, 49260338500157758), (51728476211919877, 24642663870612905), (56525888206568941, -10567063063795501), (35916603538595298, -40559505477207061), (-266223560704369, -50347247735802637), (-38925570238359492, 49925653778244308), (-51487679768335631, -5858735488763575), (-42208163305633296, 29579709535085865), (-12239753693891184, 51089085947733488), (-27765180300231272, 43334192814982213), (8363470822615271, 53359042360868857), (42147401369116994, 38418784190585015), (57131025631453178, 6077216626186340), (47666652264159567, -28293895133723978), (16902426532292512, -48966797267794468), (-19667273414200581, -46043369185782697), (14618909447182914, -37653697721735029), (-14041375282601738, -36189178764876837), (-35178325100634642, -17349655825699733), (-38557091364657133, 10413222492237797), (-22134537414290317, 33910397140672249), (6234992545373581, 41952332653549382), (32902156872629399, 30745352453388038), (45385888252241349, 5906591116725137), (38415577712318227, -21225478989412761), (27743515155235488, -31796354360458050), (-526567743023669, -39519472136093316), (-26999631506672226, -28405211832123303), (-39523042342346553, -3315874930894359), (-31845006540158380, 23951466365800154), (-8000803982906954, 40130283258143368), (20920970966280613, 38302224984557471), (41696014071367138, 18802637633942052), (44414200174615708, -8769344082542748), (-20085304200822909, -57676091907529281), (-6012379349608542, -61255065745951034), (-49272385479292716, 39641286888609672), (-52118087896398497, 17368334200497559), (-46204938448849175, -21724927451564489), (11224155262520071, 31019978043400746), (-34411468942733593, -40885791949740538), (-53944906757533947, -30017749812668111)]
def M : Int := 36605186207157923289830570580297
theorem count : pts.length = 59 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def hull : List P := [(-53944906757533947, -30017749812668111), (-20085304200822909, -57676091907529281), (-6012379349608542, -61255065745951034), (35916603538595298, -40559505477207061), (47666652264159567, -28293895133723978), (56525888206568941, -10567063063795501), (57131025631453178, 6077216626186340), (51728476211919877, 24642663870612905), (42147401369116994, 38418784190585015), (25070408603811986, 49260338500157758), (8363470822615271, 53359042360868857), (-38925570238359492, 49925653778244308), (-49272385479292716, 39641286888609672), (-52118087896398497, 17368334200497559)]
def edges : List (P × P) := hull.zip (hull.tail ++ hull.take 1)
/-- twice the area of the hull polygon (shoelace) -/
def A2 : Int := (edges.map fun e => e.1.1 * e.2.2 - e.2.1 * e.1.2).foldl (· + ·) 0
theorem hull_in : (hull.all fun v => pts.any fun p => decide (p.1 = v.1) && decide (p.2 = v.2)) = true := by decide +kernel
/-- all points lie on the left of every hull edge, so the polygon is convex and contains them -/
theorem hull_holds : (edges.all fun e => pts.all fun p => decide (0 ≤ det e.1 e.2 p)) = true := by decide +kernel
/-- the public record of 2026-12-21, same scaling: smallest |det| over doubled hull area -/
def recM : Int := 36299225970436331462483692661548
def recA : Int := 19999999999999999708998444062984083
theorem beats : recM * A2 < M * recA := by decide +kernel
/-- everything this file claims, in one statement: the number of points, the hull (its corners are points of the list, and no point lies outside), every triple, and the comparison -/
theorem record : pts.length = 59 ∧
    (hull.all fun v => pts.any fun p => decide (p.1 = v.1) && decide (p.2 = v.2)) = true ∧
    (edges.all fun e => pts.all fun p => decide (0 ≤ det e.1 e.2 p)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM * A2 < M * recA :=
  ⟨count, hull_in, hull_holds, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Convex59
#print axioms Convex59.record
