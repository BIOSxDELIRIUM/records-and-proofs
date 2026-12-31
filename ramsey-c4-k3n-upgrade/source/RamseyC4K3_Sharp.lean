import RamseyC4K3_UpperHarborthMengersen
import RamseyC4K3_MooreLower
import Mathlib.Tactic.Ring

/-!
# Theorem A: when is the bound of Harborth and Mengersen attained?

Let `n = (p-1)² + s` with `p ≥ 2` and `s ≤ 2p - 1`.

* `arrows_HM`: `R(C₄, K_{3,n}) ≤ n + 3p + 2` (Harborth and Mengersen 1996).
* `ramsey_eq_HM_iff_all`: equality holds if and only if there is a
  `(p+1)`-regular graph on `n + 3p + 1` vertices without triangles and without 4-cycles.
* `arrows_of_parity`: if `p` is even and `s` is odd, then `R(C₄, K_{3,n}) ≤ n + 3p + 1`.
-/

open Finset

/-- `G` is `d`-regular and has no triangles and no 4-cycles. -/
def IsRegularGirth5 {N : ℕ} (d : ℕ) (G : SimpleGraph (Fin N)) : Prop :=
  (∀ v, (G.neighborSet v).ncard = d) ∧
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)

/-- There is a `d`-regular graph on `N` vertices without triangles and without 4-cycles. -/
def RegularGirth5 (d N : ℕ) : Prop := ∃ G : SimpleGraph (Fin N), IsRegularGirth5 d G

/-- A Moore graph of degree `d` is the case `N = d² + 1`. -/
theorem mooreExists_iff_regularGirth5 (d : ℕ) : MooreExists d ↔ RegularGirth5 d (d ^ 2 + 1) :=
  Iff.rfl

namespace LocalCount

/-- If the complement has no `K_{3,n}`, every triple covers at least `|V| - n - 2` vertices. -/
theorem bigU_of_noK3 {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop}
    [DecidableRel adj] {n : ℕ}
    (hK : ¬ ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset V, S.card = n ∧
        ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ adj a x ∧ ¬ adj b x ∧ ¬ adj c x)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fintype.card V ≤ (U3 adj a b c).card + n + 2 := by
  have hbm : b ∈ (univ : Finset V).erase a := mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩
  have hcm : c ∈ ((univ : Finset V).erase a).erase b :=
    mem_erase.mpr ⟨Ne.symm hbc, mem_erase.mpr ⟨Ne.symm hac, mem_univ c⟩⟩
  have e1 := card_erase_add_one (mem_univ a)
  have e2 := card_erase_add_one hbm
  have e3 := card_erase_add_one hcm
  rw [card_univ] at e1
  have hsplit := card_filter_add_card_filter_not
    (s := (((univ : Finset V).erase a).erase b).erase c) (fun x => adj a x ∨ adj b x ∨ adj c x)
  have hU' : ((((univ : Finset V).erase a).erase b).erase c).filter
      (fun x => adj a x ∨ adj b x ∨ adj c x) = U3 adj a b c := by
    ext x
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_U3]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h3, h2, h1, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h3, h2, h1⟩, h4⟩
  rw [hU'] at hsplit
  have hWlt : (((((univ : Finset V).erase a).erase b).erase c).filter
      (fun x => ¬ (adj a x ∨ adj b x ∨ adj c x))).card < n := by
    by_contra hge
    obtain ⟨S, hSW, hS⟩ := exists_subset_card_eq (Nat.not_lt.mp hge)
    apply hK
    refine ⟨a, b, c, hab, hac, hbc, S, hS, fun x hx => ?_⟩
    have hxW := hSW hx
    rw [mem_filter, mem_erase, mem_erase, mem_erase] at hxW
    obtain ⟨⟨hxc, hxb, hxa, -⟩, hP⟩ := hxW
    exact ⟨hxa, hxb, hxc, fun h => hP (Or.inl h), fun h => hP (Or.inr (Or.inl h)),
      fun h => hP (Or.inr (Or.inr h))⟩
  omega

/-- If there is no 4-cycle on four distinct vertices, the relation is `C4Free`. -/
theorem c4Free_of_noC4 {V : Type*} {adj : V → V → Prop} (hsymm : ∀ x y, adj x y → adj y x)
    (hirr : ∀ x, ¬ adj x x)
    (hC : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b ∧ adj b c ∧ adj c d ∧ adj d a) : C4Free adj := by
  have hne : ∀ x y, adj x y → x ≠ y := by
    intro x y h hxy
    subst hxy
    exact hirr x h
  refine ⟨hsymm, hirr, fun a b c d hac hbd hab hbc hcd hda => hC ⟨a, b, c, d, hne _ _ hab, hac,
    (hne _ _ hda).symm, hne _ _ hbc, hbd, hne _ _ hcd, hab, hbc, hcd, hda⟩⟩

end LocalCount

open LocalCount

/-- neighbourhoods as finsets -/
theorem card_nb_eq_ncard {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N) :
    (nb G.Adj x).card = (G.neighborSet x).ncard := by
  have h1 : G.neighborSet x = ((nb G.Adj x : Finset _) : Set _) := by
    ext y
    rw [SimpleGraph.mem_neighborSet, mem_coe, mem_nb]
  rw [h1, Set.ncard_coe_finset]

/-- A `(p+1)`-regular graph without triangles and 4-cycles on `N < n + 3p + 2` vertices has no
`K_{3,n}` in its complement: three closed neighbourhoods cover at least `3p + 2` vertices. -/
theorem noK3_of_regular {p N n : ℕ} {G : SimpleGraph (Fin N)} (h : IsRegularGirth5 (p + 1) G)
    (hn : N < n + 3 * p + 2) :
    ¬ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin N), S.card = n ∧
      ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ G.Adj a x ∧ ¬ G.Adj b x ∧ ¬ G.Adj c x := by
  classical
  obtain ⟨hreg, htri, hC4⟩ := h
  have hsymm : ∀ x y, G.Adj x y → G.Adj y x := fun x y h => h.symm
  have hirr : ∀ x, ¬ G.Adj x x := fun x => G.irrefl
  have hreg' : ∀ x, (nb G.Adj x).card = p + 1 := fun x => by rw [card_nb_eq_ncard, hreg]
  rintro ⟨a, b, c, hab, hac, hbc, S, hS, hS'⟩
  have h1 := MooreC.cover hsymm hirr hreg' htri hC4 hab hac hbc
  have h2 : Disjoint S ((MooreC.cl G.Adj a ∪ MooreC.cl G.Adj b) ∪ MooreC.cl G.Adj c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hS' x hx
    rw [mem_union, mem_union, MooreC.mem_cl, MooreC.mem_cl, MooreC.mem_cl] at hx'
    tauto
  have h3 := card_le_univ (S ∪ ((MooreC.cl G.Adj a ∪ MooreC.cl G.Adj b) ∪ MooreC.cl G.Adj c))
  rw [card_union_of_disjoint h2, hS, Fintype.card_fin] at h3
  omega

theorem not_arrows_of_regular {p N n : ℕ} (h : RegularGirth5 (p + 1) N) (hn : N < n + 3 * p + 2) :
    ¬ Arrows N n := by
  obtain ⟨G, hG⟩ := h
  intro ha
  rcases ha G.Adj (fun x y h => h.symm) (fun x => G.irrefl) with
    ⟨a, b, c, d, -, hac, -, -, hbd, -, h1, h2, h3, h4⟩ | hK
  · exact hG.2.2 a b c d hac hbd h1 h2 h3 h4
  · exact noK3_of_regular hG hn hK

/-- **The bound of Harborth and Mengersen** (1996, Theorem 3(i), second case):
`R(C₄, K_{3,n}) ≤ n + 3p + 2` for `n = (p-1)² + s`, `s ≤ 2p - 1`. -/
theorem arrows_HM (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p) :
    Arrows (p ^ 2 + p + 3 + s) ((p - 1) ^ 2 + s) := by
  classical
  intro adj hsymm hirr
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hC, hK⟩ := hcon
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have e1 : (r + 1) ^ 2 = (r + 1) * (r + 1) := by ring
  have e2 : (r + 1) * (r + 1) = r ^ 2 + 2 * r + 1 := by ring
  refine HypH.no_graph (adj := adj) (p := r + 1) (s := s)
    ⟨c4Free_of_noC4 hsymm hirr hC, fun a b c hab hac hbc => ?_, hp, hs, ?_⟩
  · have h3 := bigU_of_noK3 hK hab hac hbc
    rw [Fintype.card_fin, Nat.add_sub_cancel] at h3
    omega
  · rw [Fintype.card_fin]
    omega

/-- **Theorem A.**  Let `n = (p-1)² + s` and `N = n + 3p + 1`, where `p ≥ 2`, `s ≤ 2p - 1`.  A graph on `N` vertices has no `C₄` and no `K_{3,n}` in its complement if and only
if it is `(p+1)`-regular without triangles and 4-cycles. -/
theorem good_iff_regular_all (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p)
    (G : SimpleGraph (Fin (p ^ 2 + p + 2 + s))) :
    ((¬ ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∧
      (¬ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin (p ^ 2 + p + 2 + s)),
        S.card = (p - 1) ^ 2 + s ∧
        ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ G.Adj a x ∧ ¬ G.Adj b x ∧ ¬ G.Adj c x)) ↔
    IsRegularGirth5 (p + 1) G := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have e1 : (r + 1) ^ 2 = (r + 1) * (r + 1) := by ring
  have e2 : (r + 1) * (r + 1) = r ^ 2 + 2 * r + 1 := by ring
  constructor
  · rintro ⟨hC, hK⟩
    have H : HypS G.Adj (r + 1) s := by
      refine ⟨c4Free_of_noC4 (fun x y h => h.symm) (fun x => G.irrefl) hC,
        fun a b c hab hac hbc => ?_, hp, hs, ?_⟩
      · have h3 := bigU_of_noK3 hK hab hac hbc
        rw [Fintype.card_fin, Nat.add_sub_cancel] at h3
        omega
      · rw [Fintype.card_fin]
        omega
    refine ⟨fun v => ?_, fun a b c h1 h2 h3 => H.noTri h1 h2 h3,
      fun a b c d hac hbd h1 h2 h3 h4 => H.noC4 a b c d hac hbd h1 h2 h3 h4⟩
    rw [← card_nb_eq_ncard]
    exact (H.regular v).1
  · intro hG
    constructor
    · rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, h1, h2, h3, h4⟩
      exact hG.2.2 a b c d hac hbd h1 h2 h3 h4
    · refine noK3_of_regular hG ?_
      rw [Nat.add_sub_cancel]
      omega

/-- Theorem A as a statement on existence. -/
theorem not_arrows_iff_regular_all (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p) :
    ¬ Arrows (p ^ 2 + p + 2 + s) ((p - 1) ^ 2 + s) ↔ RegularGirth5 (p + 1) (p ^ 2 + p + 2 + s) := by
  constructor
  · intro h
    simp only [Arrows, not_forall, not_or] at h
    obtain ⟨adj, hsymm, hirr, hC, hK⟩ := h
    exact ⟨{ Adj := adj, symm := ⟨fun x y => hsymm x y⟩, loopless := ⟨hirr⟩ },
      (good_iff_regular_all p s hp hs _).mp ⟨hC, hK⟩⟩
  · rintro ⟨G, hG⟩ ha
    obtain ⟨hC, hK⟩ := (good_iff_regular_all p s hp hs G).mpr hG
    rcases ha G.Adj (fun x y h => h.symm) (fun x => G.irrefl) with h | h
    · exact hC h
    · exact hK h

/-- The bound `n + 3p + 2` is attained if and only if there is a `(p+1)`-regular graph on
`n + 3p + 1` vertices without triangles and without 4-cycles. -/
theorem ramsey_eq_HM_iff_all (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p) :
    ramseyC4K3 ((p - 1) ^ 2 + s) = p ^ 2 + p + 3 + s ↔
      RegularGirth5 (p + 1) (p ^ 2 + p + 2 + s) := by
  rw [← not_arrows_iff_regular_all p s hp hs]
  constructor
  · intro h ha
    have : ramseyC4K3 ((p - 1) ^ 2 + s) ≤ p ^ 2 + p + 2 + s := Nat.sInf_le ha
    omega
  · intro h
    have h1 := arrows_HM p s hp hs
    rw [show p ^ 2 + p + 3 + s = (p ^ 2 + p + 2 + s) + 1 by omega] at h1 ⊢
    exact ramseyC4K3_eq h1 h

/-- Compatibility with the statement with a parity hypothesis. -/
theorem good_iff_regular (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p)
    (hpar : s + 1 = 2 * p → p % 2 = 0) (G : SimpleGraph (Fin (p ^ 2 + p + 2 + s))) :
    ((¬ ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∧
      (¬ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin (p ^ 2 + p + 2 + s)),
        S.card = (p - 1) ^ 2 + s ∧
        ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ G.Adj a x ∧ ¬ G.Adj b x ∧ ¬ G.Adj c x)) ↔
    IsRegularGirth5 (p + 1) G := by
  clear hpar
  exact good_iff_regular_all p s hp hs G

/-- Compatibility with the statement with a parity hypothesis. -/
theorem not_arrows_iff_regular (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p)
    (hpar : s + 1 = 2 * p → p % 2 = 0) :
    ¬ Arrows (p ^ 2 + p + 2 + s) ((p - 1) ^ 2 + s) ↔ RegularGirth5 (p + 1) (p ^ 2 + p + 2 + s) := by
  clear hpar
  exact not_arrows_iff_regular_all p s hp hs

/-- Compatibility with the statement with a parity hypothesis. -/
theorem ramsey_eq_HM_iff (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p)
    (hpar : s + 1 = 2 * p → p % 2 = 0) :
    ramseyC4K3 ((p - 1) ^ 2 + s) = p ^ 2 + p + 3 + s ↔
      RegularGirth5 (p + 1) (p ^ 2 + p + 2 + s) := by
  clear hpar
  exact ramsey_eq_HM_iff_all p s hp hs

/-- **Parity.**  If `p` is even and `s` is odd, then `R(C₄, K_{3,n}) ≤ n + 3p + 1` for
`n = (p-1)² + s`: a `(p+1)`-regular graph has an even number of vertices. -/
theorem arrows_of_parity (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p) (h1 : p % 2 = 0)
    (h2 : s % 2 = 1) : Arrows (p ^ 2 + p + 2 + s) ((p - 1) ^ 2 + s) := by
  classical
  by_contra h
  obtain ⟨G, hreg, -, -⟩ := (not_arrows_iff_regular p s hp hs fun _ => h1).mp h
  have hpar := even_card_of_regular G.Adj (fun x y h => h.symm) (fun x => G.irrefl) univ (p + 1)
    (by omega) (fun x _ => by
      have := card_nb_eq_ncard G x
      rw [hreg] at this
      exact this)
  rw [card_univ, Fintype.card_fin] at hpar
  have h3 : p ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h1]
  omega
