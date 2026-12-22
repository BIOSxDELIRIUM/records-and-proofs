/-! Heilbronn, triangle, n = 68. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Triangle68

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

def pts : List P := [(70117702954166588, 29882297045833411), (27108431908824495, 72891568091175504), (51170596815407218, 31106608706381600), (16388632002789763, 53449111568706367), (28734023852181794, 17481020469411893), (16357429480811051, 30195693581878362), (51151900800237495, 17833754216783346), (28770725240591189, 53838977053650988), (82436141712718046, 17287981148683312), (630221812937368, 83401385208841585), (15369873882707033, 361017836460825), (600475872066918, 15985962927467900), (82473279113229228, 382957082430064), (15461654337121226, 84148659995690198), (16928271658501858, 14283254405667092), (66617345418574626, 18633774958786587), (13540306149140978, 68660915694035195), (66609204026013071, 14897314885806108), (16962412936999594, 68853460316807231), (13529683622612938, 17862112799726582), (12367540963467396, 8378865566430640), (77967800527316707, 13531850512746692), (12435718288320816, 79306937026944204), (7969752153138440, 12936172055173870), (77979419941829781, 8643360507983101), (56906610771897768, 2314611597261286), (37653490705490486, 59852225459472742), (37514897788650148, 2318950245815621), (2039961320974791, 58751760409725015), (5211411071086009, 31770855228189383), (61194951854360887, 5554166868393886), (30587472159276358, 63959361339370921), (61187309529015085, 33350234194947336), (5228006158140429, 63013724156738098), (30544624943590217, 5481502067537692), (72987549131781901, 6581102399426560), (18597705131130870, 75023672022669714), (72987279757279101, 20585026231340073), (6076667533326218, 74441162531821911), (18574873124900927, 6411216153476475), (94275417325513867, 1694377337496623), (4016223022660457, 94192382119198199), (3968757417644650, 1714582301328054), (93999303826421588, 4344846388616600), (2199372228163308, 93814999013819985), (32252096262224092, 25684539986971667), (39404142620674941, 34788046244448650), (32297335623552101, 42068576216645941), (24076665633526727, 34221268011293295), (7733719827457792, 46146776024573000), (56723549949503419, 40830270554391054), (2289669071070510, 39244235729327908), (59944012859474190, 10813887550316655), (44998860003029877, 48022232694949091), (45061614515290649, 7057695072029555), (39388568146983743, 25876389669279137), (907259320172325, 49991783895870947), (48198976245883171, 50712185997526767), (8023097108726681, 79066973948184698), (2130381280980816, 4106591488891580), (59912546654231624, 29379863560639987), (69979201046253146, 0), (24092074442901821, 41691699970285761), (6066827558102975, 19540214219762824), (27176685780819834, 0), (0, 71657347784646005), (47734352762592193, 757545246528580), (0, 28404083971222926)]
def M : Int := 11865274629202313787678487963772
theorem count : pts.length = 68 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 11827394233817447995696406677759
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 68 ∧
    (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Triangle68
#print axioms Triangle68.record
