/-! Heilbronn, triangle, n = 69. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Triangle69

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

def pts : List P := [(70473238676285826, 29526761323714173), (0, 71880027959118106), (28165821731621700, 0), (0, 29015411001354523), (70888206620661452, 0), (48759027937678748, 690697486516096), (48698657173279329, 50248769111585364), (967852232392156, 50594127765559673), (51798996252222369, 30870245292387017), (16595675009641400, 53290640483210081), (29307838188812818, 17728386351745629), (16725843682626152, 30891110173666955), (51911829135015447, 17817216301214488), (29133346063342818, 53680795510670881), (82639224057792258, 17088338114040504), (272135850023448, 83723909177578908), (15791166117144059, 317156485989708), (272135850023448, 16722933332255794), (82967041507498310, 354227164813125), (15403481168390454, 84197610635066904), (17349191938856623, 14584299518878204), (67177168461192686, 18469995373536336), (13615314025747658, 68671721709852134), (67246948679749234, 14753470901687171), (17218028179807877, 68679535605054182), (13849100879745758, 18225117234950081), (7885732092431911, 79220376748072118), (12569862142545867, 8474238428210472), (78384630464375901, 13360269219240166), (12424807424803317, 79381495325462814), (7973223822336831, 13160431736575701), (78450584148734538, 8519067061077465), (58092898504943416, 2236601790374002), (38094944367549711, 59472830593214006), (38721130755512906, 2213115579878811), (2248758695788371, 58992932484200236), (5145944844151632, 32512182191530495), (62147413290385821, 5490228543253476), (30873569164446641, 63748238736350613), (61799504028313747, 32874259946373267), (5130916275897098, 63220296240692788), (31292275499809078, 5507796960782461), (6062225551779681, 20036774562479393), (73640763539017326, 6461734481950702), (18934233937300040, 74787480446313464), (73398907017204520, 20359984575210232), (6013601977088078, 74571887790024995), (19152279898237626, 6452220836569176), (94447974848042796, 1656658863379034), (3638630514263251, 94616764168046701), (1593447782861827, 4036588469386522), (3745020092038991, 1568545841557274), (94219191136390802, 4184907055983090), (1525917838356952, 94530634641868813), (24432376475460647, 41874282245253366), (33020295426933825, 25940716541227932), (40009609147890869, 34791929958393446), (32933548045892271, 41812919320824657), (24540162178151622, 34423244260494938), (6586476680303942, 47342595101904422), (57376688317889534, 40220183439572878), (2271713625450408, 39780308109397315), (60815952486230831, 10788803427737062), (45491898153329159, 47665262003795829), (45984158597817243, 7041959109720638), (40119544968453118, 25815313369638343), (27547131236925487, 10691401370669140), (60568824561522693, 28942451927792907), (27656134127317139, 72343865872682860)]
def M : Int := 11664998971730474441195481286566
theorem count : pts.length = 69 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 11646328020728925368487050603574
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 69 ∧
    (pts.all fun p => decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Triangle69
#print axioms Triangle69.record
