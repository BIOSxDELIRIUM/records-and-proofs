/-! Heilbronn, triangle, n = 60. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Triangle60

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

def pts : List P := [(27865569056976066, 0), (0, 75808299945035450), (49351726439650052, 49948731574755586), (790907569300293, 53496063936372314), (53038862201965157, 770602819623323), (3399251899405439, 87848850669910753), (11160497887728158, 4755978397954644), (87065943090947643, 9872641202108483), (87540452879338744, 3646838675120235), (9748947956944339, 87087019371688243), (66555899249924029, 21198553960651882), (13800415736001425, 66733649698310664), (22361605932418108, 14439165482428519), (21892635334160343, 65769084414363183), (14599621244249143, 22481113109373297), (67057027686450354, 13738517557955353), (854104798229315, 85185881870674353), (16781150411189429, 1340857462403405), (83766025345582489, 15176830958544673), (85251075902324196, 957184397620820), (15150240156392741, 84072923981548950), (1217429618376684, 17184919499660256), (11984992568942961, 29753265696714219), (63086500264604880, 11127695438897006), (28865943663518256, 61209183931642128), (29606189472510068, 11897756373097944), (61867541364157413, 28167828141941470), (11331608830600185, 62937843026992189), (62764859827983281, 33242206420927639), (4404297633779744, 64470007452953489), (35483494351367259, 4913428007769198), (34133401028005644, 61942459648444065), (64643308363949854, 4489988271055931), (59690585659362932, 38325060150666264), (2331864013821672, 62296911055947769), (38749469842925379, 59282945642558431), (2323943157198663, 40776788821166106), (62421558051537849, 2441484429172684), (51918102921381180, 31992367392530759), (18916669751224318, 33101107814465965), (53059473197682013, 18204294926505586), (32315511006789497, 51540098360625586), (40553758114444024, 2367492856475195), (81541870378597626, 7458334349804735), (13254310431887478, 8212731561771234), (7399576862531405, 81576911847562106), (80971390663522163, 12472696215330468), (7966006361394330, 13391663173388069), (12242380866094591, 81215287700633509), (34516411115076189, 34734548687171873), (32835534200158577, 18875041464702094), (41017989282516916, 19930504429200993), (18773109135365461, 51154962755986066), (4866881756918418, 35773781728837182), (14549321683556160, 43897892061121404), (75922972918284325, 0), (4702523285070029, 11329110017418599), (26900179905944166, 73099820094055833), (73995838836914809, 26004161163085190), (0, 28287663044147413)]
def M : Int := 14890524557187115695294425810857
theorem count : pts.length = 60 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 14748455427283901105275997701010
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 60 ∧
    (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Triangle60
#print axioms Triangle60.record
