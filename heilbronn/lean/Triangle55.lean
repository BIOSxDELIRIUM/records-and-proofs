/-! Heilbronn, triangle, n = 55. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Triangle55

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

def pts : List P := [(24390027619954765, 12956874070623654), (41397425179256370, 31316902679697117), (23406685286788659, 64223424600823258), (50955020557491770, 40584656364606572), (78517251041135018, 7735485908842433), (10342818361511782, 6777849030499389), (1219664495727054, 21584150817526821), (41329876279789447, 27993372092734303), (51510350503790930, 44367649479080370), (577549161139797, 94666731867068080), (10946888242043889, 76035521194244189), (25200899553370317, 26613004257581575), (61294791086132893, 0), (17902735132801272, 81063922509899670), (93620238293093900, 5781910435469337), (19550247374767067, 1357288694427949), (10782590022825512, 27636707872558971), (22111956024617221, 30153143284171263), (31357659957491885, 60689508326167390), (6496669547878730, 57537882163520954), (71792915730667250, 1282538488046430), (34060974405811553, 62033540785419329), (10531338628485512, 63001752908101572), (5476989279483212, 83113755027196745), (11388805912491192, 13617255938695655), (93039358395122289, 589679732784978), (6613223410058845, 37101750775893777), (4530584089239743, 1036963742167951), (966341790877987, 78226358731175825), (3157920528453839, 57832917248464588), (24826756867304514, 49330033459671861), (9807796255773345, 83847356312965242), (978055506290464, 5114697096730225), (35266718816144821, 4061076628736470), (28559849318673803, 36172719923081562), (21630452827886484, 48875034398063707), (3271600516864759, 40119970530570364), (58572588445632783, 21845210589822565), (3977763048329621, 95424385680233616), (0, 65465912652432987), (5882455593495323, 12020762384847003), (32059456669746332, 8382624660003074), (52580161321898591, 4049864636755085), (71069218898801575, 27517102141628628), (56575634690592963, 30962373961159026), (51467891191878114, 8496650802880828), (56938676019823163, 12677116972563926), (72463936752493247, 20957006788442926), (97095605679013687, 1640406766533141), (72869790359787913, 6244503118696115), (78108106276412064, 13798757722770431), (59881442398027165, 40118557601972834), (0, 34546721042542850), (31011652316762562, 0), (30012219013258321, 69987780986741678)]
def M : Int := 17857353177412660494882962620176
theorem count : pts.length = 55 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 17758725032174511173316365235041
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 55 ∧
    (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Triangle55
#print axioms Triangle55.record
