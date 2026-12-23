import RamseyC4K3_MooreDefs

/-!
# The known Moore graphs of diameter 2

One vertex, one edge, the pentagon, the Petersen graph and the Hoffman–Singleton graph.  The last
one is given by Robertson's construction with pentagons and pentagrams: for `h, i, j < 5` the vertex
`5h+j` lies on the pentagon `P_h` (`j ~ j±1`), the vertex `25+5i+j` on the pentagram `Q_i`
(`j ~ j±2`), and vertex `j` of `P_h` is joined to vertex `hi+j` of `Q_i`.  All checks are done by
the kernel.
-/

/-- a Moore graph given by a Boolean function -/
theorem MooreExists.of_bool {d : ℕ} (f : Fin (d ^ 2 + 1) → Fin (d ^ 2 + 1) → Bool)
    (h1 : ∀ x y, f x y = true → f y x = true) (h2 : ∀ x, ¬ f x x = true)
    (h3 : ∀ x, (Finset.univ.filter (fun y => f x y = true)).card = d)
    (h4 : ∀ a b, f a b = true → ∀ c, f b c = true → ¬ f c a = true)
    (h5 : ∀ a b, f a b = true → ∀ c, f b c = true → a ≠ c → ∀ e, f c e = true → b ≠ e →
      ¬ f e a = true) : MooreExists d := by
  obtain ⟨G, hG, -⟩ := exists_isMoore_of_rel (Equiv.refl _) (fun x y => f x y = true) h1 h2 h3
    (fun a b c hab hbc => h4 a b hab c hbc)
    (fun a b c e hac hbe hab hbc hce => h5 a b hab c hbc hac e hce hbe)
  exact ⟨G, hG⟩

/-- one vertex -/
theorem mooreExists_zero : MooreExists 0 :=
  .of_bool (fun _ _ => false) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- one edge -/
theorem mooreExists_one : MooreExists 1 :=
  .of_bool (fun x y => x != y) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- the pentagon -/
theorem mooreExists_two : MooreExists 2 :=
  .of_bool (fun x y => x + 1 == y || y + 1 == x) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- adjacency of the Petersen graph on `0, …, 9` -/
def petersenAdj (a b : ℕ) : Bool :=
  if a < 5 then
    if b < 5 then (a + 1) % 5 == b || (b + 1) % 5 == a else b == a + 5
  else
    if b < 5 then a == b + 5 else (a + 2) % 5 == b % 5 || (b + 2) % 5 == a % 5

/-- the Petersen graph -/
theorem mooreExists_three : MooreExists 3 :=
  .of_bool (fun x y => petersenAdj x y) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- adjacency of the Hoffman–Singleton graph on `0, …, 49` -/
def hsAdj (a b : ℕ) : Bool :=
  if a < 25 then
    if b < 25 then a / 5 == b / 5 && ((a + 1) % 5 == b % 5 || (b + 1) % 5 == a % 5)
    else (a / 5 * (b / 5) + a % 5) % 5 == b % 5
  else
    if b < 25 then (b / 5 * (a / 5) + b % 5) % 5 == a % 5
    else a / 5 == b / 5 && ((a + 2) % 5 == b % 5 || (b + 2) % 5 == a % 5)

theorem hs_symm : ∀ x y : Fin 50, hsAdj x y = true → hsAdj y x = true := by decide +kernel

theorem hs_irr : ∀ x : Fin 50, ¬ hsAdj x x = true := by decide +kernel

theorem hs_reg : ∀ x : Fin 50,
    (Finset.univ.filter (fun y : Fin 50 => hsAdj x y = true)).card = 7 := by decide +kernel

theorem hs_tri : ∀ a b : Fin 50, hsAdj a b = true → ∀ c : Fin 50, hsAdj b c = true →
    ¬ hsAdj c a = true := by decide +kernel

theorem hs_C4 : ∀ a b : Fin 50, hsAdj a b = true → ∀ c : Fin 50, hsAdj b c = true → a ≠ c →
    ∀ d : Fin 50, hsAdj c d = true → b ≠ d → ¬ hsAdj d a = true := by decide +kernel

/-- the Hoffman–Singleton graph -/
theorem mooreExists_seven : MooreExists 7 :=
  .of_bool (fun x y => hsAdj x y) hs_symm hs_irr hs_reg hs_tri hs_C4
