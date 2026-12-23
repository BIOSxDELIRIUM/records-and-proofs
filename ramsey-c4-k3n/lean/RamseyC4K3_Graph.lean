import RamseyC4K3_Main
import RamseyC4K3_Values
import RamseyC4K3_MooreValues
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.NormNum.Prime

/-!
# The main theorem in the language of Mathlib's `SimpleGraph`

`H ⊑ G` is Mathlib's "`G` contains a (not necessarily induced) copy of `H`", `Gᶜ` is the complement,
`cycleGraph 4` is `C₄` and `completeBipartiteGraph (Fin 3) (Fin n)` is `K_{3,n}`.
This file shows that `Arrows` and `ramseyC4K3` say exactly what they should.
-/

open SimpleGraph

/-- The two-colour Ramsey number of a pair of graphs: the least `N` such that every graph `G` on `N`
vertices contains `H₁`, or its complement contains `H₂`. -/
noncomputable def graphRamsey {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : ℕ :=
  sInf {N | ∀ G : SimpleGraph (Fin N), H₁ ⊑ G ∨ H₂ ⊑ Gᶜ}

/-- containing a `C₄`, with quantifiers -/
theorem contains_C4_iff {N : ℕ} (G : SimpleGraph (Fin N)) : cycleGraph 4 ⊑ G ↔
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro ⟨f⟩
    have hadj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) :=
      fun i j hij => f.toHom.map_adj hij
    have hinj : Function.Injective f := f.injective
    exact ⟨f 0, f 1, f 2, f 3, hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
      hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hadj 0 1 (by decide),
      hadj 1 2 (by decide), hadj 2 3 (by decide), hadj 3 0 (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    refine ⟨⟨⟨![a, b, c, d], ?_⟩, ?_⟩⟩
    · intro i j hij
      have key : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by decide
      rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h1.symm
      · exact h2
      · exact h2.symm
      · exact h3
      · exact h3.symm
      · exact h4
      · exact h4.symm
    · have hinj : Function.Injective ![a, b, c, d] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      exact hinj

/-- containing a `K_{3,n}` in the complement, with quantifiers -/
theorem contains_K3_compl_iff {N n : ℕ} (G : SimpleGraph (Fin N)) :
    completeBipartiteGraph (Fin 3) (Fin n) ⊑ Gᶜ ↔
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ S : Finset (Fin N), S.card = n ∧
      ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ G.Adj a x ∧ ¬ G.Adj b x ∧ ¬ G.Adj c x := by
  rw [completeBipartiteGraph_isContained_iff]
  constructor
  · rintro ⟨left, right, hl, hr, hlr⟩
    rw [Fintype.card_fin] at hl hr
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hl
    refine ⟨a, b, c, hab, hac, hbc, right, hr, fun x hx => ?_⟩
    have ha : Gᶜ.Adj a x := hlr (by simp) (Finset.mem_coe.mpr hx)
    have hb : Gᶜ.Adj b x := hlr (by simp) (Finset.mem_coe.mpr hx)
    have hc : Gᶜ.Adj c x := hlr (by simp) (Finset.mem_coe.mpr hx)
    rw [compl_adj] at ha hb hc
    exact ⟨ha.1.symm, hb.1.symm, hc.1.symm, ha.2, hb.2, hc.2⟩
  · rintro ⟨a, b, c, hab, hac, hbc, S, hS, hS'⟩
    refine ⟨{a, b, c}, S, ?_, by rw [Fintype.card_fin]; exact hS, ?_⟩
    · rw [Fintype.card_fin]
      exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    · intro x hx y hy
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS' y (Finset.mem_coe.mp hy)
      rw [compl_adj]
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · exact ⟨h1.symm, h4⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨h2.symm, h5⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨h3.symm, h6⟩

/-- `Arrows N n` in Mathlib's terms. -/
theorem arrows_iff_simpleGraph (N n : ℕ) :
    Arrows N n ↔ ∀ G : SimpleGraph (Fin N),
      cycleGraph 4 ⊑ G ∨ completeBipartiteGraph (Fin 3) (Fin n) ⊑ Gᶜ := by
  constructor
  · intro h G
    rw [contains_C4_iff, contains_K3_compl_iff]
    exact h G.Adj (fun x y hxy => hxy.symm) (fun x => G.irrefl)
  · intro h adj hs hi
    have h1 := h { Adj := adj, symm := ⟨fun x y => hs x y⟩, loopless := ⟨hi⟩ }
    rw [contains_C4_iff, contains_K3_compl_iff] at h1
    exact h1

/-- `ramseyC4K3 n` is the Ramsey number of the pair `C₄`, `K_{3,n}`. -/
theorem ramseyC4K3_eq_graphRamsey (n : ℕ) :
    ramseyC4K3 n = graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin n)) := by
  unfold ramseyC4K3 graphRamsey
  simp only [arrows_iff_simpleGraph]

/-- **Main theorem, Mathlib form.**  `R(C₄, K_{3,(q-1)²}) = q² + q - 1` for every odd prime power
`q`. -/
theorem graphRamsey_C4_K3 (q : ℕ) (hq : IsPrimePow q) (hodd : Odd q) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin ((q - 1) ^ 2))) =
      q ^ 2 + q - 1 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_C4_K3_all q hq (Nat.odd_iff.mp hodd)

/-- **Theorem A, Mathlib form.**  Let `n = (p-1)² + s`, `p ≥ 2`, `s ≤ 2p - 1`, `p` even if `s = 2p - 1`.
A graph on `n + 3p + 1 = p² + p + 2 + s` vertices contains no `C₄` and has no `K_{3,n}` in its complement
if and only if it is `(p+1)`-regular without triangles and 4-cycles. -/
theorem simpleGraph_good_iff_regular (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p)
    (hpar : s + 1 = 2 * p → p % 2 = 0) (G : SimpleGraph (Fin (p ^ 2 + p + 2 + s))) :
    (¬ cycleGraph 4 ⊑ G ∧ ¬ completeBipartiteGraph (Fin 3) (Fin ((p - 1) ^ 2 + s)) ⊑ Gᶜ) ↔
      IsRegularGirth5 (p + 1) G := by
  rw [contains_C4_iff, contains_K3_compl_iff]
  exact good_iff_regular p s hp hs hpar G

/-- **Corollary 1, Mathlib form.**  Let `n = (p-1)² + s`, `p ≥ 2`, `s ≤ 2p - 1`, `p` even if `s = 2p - 1`.
The bound `R(C₄, K_{3,n}) ≤ n + 3p + 2 = p² + p + 3 + s` of Harborth and Mengersen is attained if and
only if there is a `(p+1)`-regular graph on `n + 3p + 1` vertices without triangles and 4-cycles. -/
theorem graphRamsey_eq_HM_iff (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p)
    (hpar : s + 1 = 2 * p → p % 2 = 0) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin ((p - 1) ^ 2 + s))) =
      p ^ 2 + p + 3 + s ↔ RegularGirth5 (p + 1) (p ^ 2 + p + 2 + s) := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_eq_HM_iff p s hp hs hpar

/-- `R(C₄, K_{3,7}) = 16`. -/
theorem graphRamsey_C4_K3_7 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 7)) = 16 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_7

/-- `R(C₄, K_{3,13}) = 25`. -/
theorem graphRamsey_C4_K3_13 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 13)) = 25 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_13

/-- `R(C₄, K_{3,24}) = 41`. -/
theorem graphRamsey_C4_K3_24 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 24)) = 41 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_24

/-- `R(C₄, K_{3,32}) = 51`. -/
theorem graphRamsey_C4_K3_32 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 32)) = 51 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_32

/-- **Theorem C, Mathlib form.**  For `q ≥ 2` there is a graph on `(q+1)²` vertices without `C₄` and
without `K_{3,q²-q+1}` in its complement if and only if there is a Moore graph of degree `q + 1`. -/
theorem simpleGraph_iff_moore (q : ℕ) (hq : 2 ≤ q) :
    (∃ G : SimpleGraph (Fin ((q + 1) ^ 2)), ¬ cycleGraph 4 ⊑ G ∧
      ¬ completeBipartiteGraph (Fin 3) (Fin (q ^ 2 - q + 1)) ⊑ Gᶜ) ↔ MooreExists (q + 1) := by
  rw [← not_arrows_iff_moore q hq, arrows_iff_simpleGraph]
  push Not
  rfl

/-- For a power `q ≥ 4` of 2 there are two possible values. -/
theorem graphRamsey_C4_K3_even (q : ℕ) (hq : IsPrimePow q) (h4 : 4 ≤ q) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin ((q - 1) ^ 2))) =
      q ^ 2 + q - 1 ∨
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin ((q - 1) ^ 2))) =
      q ^ 2 + q := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_C4_K3_even q hq h4

/-- **Corollary 2, Mathlib form.**  `R(C₄, K_{3,q²-q+1}) ≤ (q+1)²` for every `q ≥ 3` other than 6
and 56. -/
theorem graphRamsey_C4_K3_le_sq (q : ℕ) (hq : 3 ≤ q) (h6 : q ≠ 6) (h56 : q ≠ 56) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin (q ^ 2 - q + 1))) ≤
      (q + 1) ^ 2 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_le_sq q hq h6 h56

/-- `R(C₄, K_{3,3081}) = 3251` if and only if there is a Moore graph of degree 57. -/
theorem graphRamsey_C4_K3_3081 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) = 3251 ↔
      MooreExists 57 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_3081_iff

/-- `R(C₄, K_{3,31}) = 51`, from the Hoffman–Singleton graph and Theorem C's upper bound. -/
theorem graphRamsey_C4_K3_31 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 31)) = 51 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_31

/-- `R(C₄, K_{3,4}) = 11` (known: Lortz 2006). -/
theorem graphRamsey_C4_K3_4 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 4)) = 11 :=
  graphRamsey_C4_K3 3 Nat.prime_three.isPrimePow (by decide)

/-- `R(C₄, K_{3,16}) = 29`. -/
theorem graphRamsey_C4_K3_16 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 16)) = 29 :=
  graphRamsey_C4_K3 5 (Nat.Prime.isPrimePow (by norm_num)) (by decide)

/-- `R(C₄, K_{3,36}) = 55`. -/
theorem graphRamsey_C4_K3_36 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 36)) = 55 :=
  graphRamsey_C4_K3 7 (Nat.Prime.isPrimePow (by norm_num)) (by decide)

/-- `R(C₄, K_{3,64}) = 89` (`q = 9` is a prime power, not a prime). -/
theorem graphRamsey_C4_K3_64 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 64)) = 89 :=
  graphRamsey_C4_K3 9 (Nat.prime_three.isPrimePow.pow (k := 2) two_ne_zero) (by decide)
