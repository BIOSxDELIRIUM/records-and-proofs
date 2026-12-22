/-! Heilbronn, circle, n = 55. Coordinates scaled by 10^17. Core Lean only, checked by the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Circle55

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

def pts : List P := [(37831875465117912, 81399574638822590), (-81736826676745593, 35634258695382325), (-31354126721545816, -83393797170348483), (83585653198902822, -34562221198584648), (2027888126267873, 53448729232092148), (-50006600358457838, -2786540453220303), (6093565298447593, -53686425007910439), (55866201069842585, 295952454744942), (42240106335972714, 35683346922736514), (-31930247655111054, 39180499634594457), (-36346834743048984, -37665102475817433), (39051159765996151, -39293932172215009), (97656544001552431, -20893203388896090), (23561850190309655, 96893901235595856), (-97920722461503257, 20286254277644540), (57904191314126016, 81516301354443354), (-81689083812524132, 57384158977506024), (90103975484996430, 42587242957940835), (-44431174537603002, 88226516352780442), (-87809673073445292, -47735980988075679), (-94775254730647319, -28488641509645600), (-68029822820807890, 9691539121225299), (-6652298093936862, -70242283104671550), (71650990680163692, -11187016567898314), (45448702479044245, 54894897223008026), (-54305112218259258, 43062500790190946), (-39643324520020540, -57665359747477701), (58560831100837799, -42391191665845810), (90333607764351060, 9720602098670706), (-7060333583373863, 89833041457150583), (-89490069467531198, -12321206539964293), (14777051396107719, -88827303230430870), (-53607773961767306, 71819414117600537), (-69864966259216608, -56800911195517933), (57300848722752702, -69971386091788322), (73031344614256332, 52813064042106133), (-65056040978101581, -75945451030694181), (69201114809246222, 71836884770006788), (-267607907135866, 5980197191708076), (-47043780850832336, 20128604744202170), (-26038381539426030, 96550518832408548), (99792786264959523, -6434268371470520), (95923904206501242, 27422357326111608), (83853542860344526, -54350657277402510), (5808257167472707, -8418741076477106), (-52951726543427252, -84829916044224055), (-72486346749764089, 68440538223165003), (75300718316349218, -65801229631685678), (-1183880711321306, -99552965447866456), (-17087540702938024, -97764601100092952), (-99896754434407205, 4542956468176242), (9252574767780067, 99571029221187824), (32914438041595356, -93740532829679568), (48104467562811151, -87233817959918964), (13723844732933809, 69602929127830073)]
def M : Int := 128103469523554557439568076149382
theorem count : pts.length = 55 := by decide
theorem triples_ok : all3 M pts = true := by decide +kernel
def S : Int := 100000000000000000
theorem inside : (pts.all fun p => decide (p.1 * p.1 + p.2 * p.2 ≤ S * S)) = true := by decide +kernel
/-- the public record of 2026-12-21, same container and scaling -/
def recM : Int := 126598367795597965822089627288073
theorem beats : recM < M := by decide
/-- everything this file claims, in one statement: the number of points, the container, every triple, and the comparison -/
theorem record : pts.length = 55 ∧
    (pts.all fun p => decide (p.1 * p.1 + p.2 * p.2 ≤ S * S)) = true ∧
    (∀ a b c, [a, b, c].Sublist pts → M ≤ det a b c ∨ M ≤ -det a b c) ∧ recM < M :=
  ⟨count, inside, fun _ _ _ h => all3_sound triples_ok h, beats⟩
end Circle55
#print axioms Circle55.record
