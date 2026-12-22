/-! Heilbronn, convex, n = 46. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Convex46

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

def pts : List P := [(-37289565543063847, 32307457843807641), (-1547339604548544, 18565348837890299), (53046070802546067, 1028277688268093), (8892635394710931, 43746124941116621), (31245203742562552, 34170742649845479), (17531153798608420, 52049849478973760), (-52853944142919234, 16371357487240245), (-20794932962181668, -3274162921020131), (49768071105862592, 22473843799944250), (29121085411203106, 47213109829632301), (-32516167398902298, -50240856394130041), (-25711347103833144, 49023113133299813), (-3839364419465604, 53006735030928085), (28919024826292378, 17746753719634482), (-20780594654562055, 27688392080629558), (-16920559021431627, -31981090978320501), (1452545098941939, -54993131477268256), (51236630886787154, -20997739188729106), (-16249603765497103, 42476442550317356), (-53231521144062762, -3966734304606107), (41425977121494838, 14007818590734966), (-32568360568142391, 14026126250325317), (-49565066405163784, 30687485994734600), (23088287913261102, -52938947654928374), (-50571392339787025, -23518011609456069), (-10698480506983660, -46345822068763123), (-36875872522813716, 43880265256752673), (14934678066596718, 29985343676303637), (-18355376490723708, -54031993024681619), (31037581464314079, -17094233181814651), (-1136826195628645, -21132647339385764), (-45618502618433376, 8347455608906400), (18910030138088709, 2418200313261), (13275288727229333, -45629370148873210), (-34414883791204160, -35897507635052496), (34995981903091829, -48524140176061984), (43471173183723511, -11952641665089021), (18207339307580109, -31451761119434065), (1385766440937269, 1315892659399388), (-44285506861938554, -14777274431924396), (-29810046911419456, -19801227399906887), (35290916601969629, -34316322223162433), (47478851300946183, -32760970418242633), (41509440037974702, 56780427545661332), (-45782751034542695, -34927893085609289), (45192360805073969, 33652808016362603)]
def M : Int := 61484056452785076900208925861934
theorem count : pts.length = 46 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def hull : List P := [(-53231521144062762, -3966734304606107), (-50571392339787025, -23518011609456069), (-45782751034542695, -34927893085609289), (-32516167398902298, -50240856394130041), (-18355376490723708, -54031993024681619), (1452545098941939, -54993131477268256), (23088287913261102, -52938947654928374), (34995981903091829, -48524140176061984), (47478851300946183, -32760970418242633), (51236630886787154, -20997739188729106), (53046070802546067, 1028277688268093), (49768071105862592, 22473843799944250), (41509440037974702, 56780427545661332), (-3839364419465604, 53006735030928085), (-25711347103833144, 49023113133299813), (-36875872522813716, 43880265256752673), (-49565066405163784, 30687485994734600), (-52853944142919234, 16371357487240245)]
def edges : List (P × P) := hull.zip (hull.tail ++ hull.take 1)
/-- twice the area of the hull polygon (shoelace) -/
def A2 : Int := (edges.map fun e => e.1.1 * e.2.2 - e.2.1 * e.1.2).foldl (· + ·) 0
theorem hull_in : (hull.all fun v => pts.any fun p => decide (p.1 = v.1) && decide (p.2 = v.2)) = true := by decide +kernel
/-- all points lie on the left of every hull edge, so the polygon is convex and contains them -/
theorem hull_holds : (edges.all fun e => pts.all fun p => decide (0 ≤ det e.1 e.2 p)) = true := by decide +kernel
/-- the public record of 2026-12-21, same scaling: smallest |det| over doubled hull area -/
def recM : Int := 61183192762205328583648976860584
def recA : Int := 19999999999999997331411381700696953
theorem beats : recM * A2 < M * recA := by decide +kernel
/-- everything this file claims, in one statement: the number of points, the hull (its corners are points of the list, and no point lies outside), every triple, and the comparison -/
theorem record : pts.length = 46 ∧
    (hull.all fun v => pts.any fun p => decide (p.1 = v.1) && decide (p.2 = v.2)) = true ∧
    (edges.all fun e => pts.all fun p => decide (0 ≤ det e.1 e.2 p)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM * A2 < M * recA :=
  ⟨count, hull_in, hull_holds, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Convex46
#print axioms Convex46.record
