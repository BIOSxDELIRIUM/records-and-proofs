module

public import Folkman.Normal
public meta import Folkman.Normal
public meta import Lean

/-!
# Reading refutations from files

Two commands which read the refutations in `Folkman/data` and state the theorems. The files contain
names of clauses and the hints of every step; the derived clauses are computed here. Nothing of this
is trusted: the results are ordinary theorems, checked by the kernel.
-/

public meta section

namespace Folkman

open Lean Meta Elab Command

/-- The path of a file next to the source file. -/
def dataPath (s : String) : CommandElabM System.FilePath := do
  let some d := (System.FilePath.mk (← getFileName)).parent | throwError "no directory"
  return d / s

private def natE (n : Nat) : Expr := mkRawNatLit n

private def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

private def listE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a b => mkApp3 (mkConst ``List.cons [Level.zero]) ty a b)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

private def natListE (l : List Nat) : Expr := listE (mkConst ``Nat) (l.map natE)

/-- A balanced tree with the leaves `a`; the first leaf has index `base`. -/
private partial def treeE (a : Array Nat) (base lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then mkApp (mkConst ``T.leaf) (natE (a.getD lo 0))
  else
    let p := (lo + hi) / 2
    mkApp3 (mkConst ``T.node) (natE (base + p)) (treeE a base lo p) (treeE a base p hi)

/-- The hints `a` from `lo` to `hi`; clause number `i0` is the last one before the first step of `a`. -/
private partial def hintsE (a : Array Nat) (i0 lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then mkApp (mkConst ``S.one) (natE (a.getD lo 0))
  else
    let p := (lo + hi) / 2
    mkApp3 (mkConst ``S.two) (natE (i0 + p)) (hintsE a i0 lo p) (hintsE a i0 p hi)

/-- 64 clauses in every number. -/
private def blocks (W : Nat) (cl : Array Nat) : Array Nat := Id.run do
  let mut r := #[]
  for b in [0:(cl.size + 63) / 64] do
    let mut x := 0
    for j in [0:64] do
      x := x ||| (cl.getD (64 * b + j) 0 <<< (W * j))
    r := r.push x
  return r

private def parE (P : Par) : Expr :=
  mkApp4 (mkConst ``Par.mk) (natE P.a) (natE P.b) (natE P.m) (natE P.k)

private def decE (p : Expr) : MetaM Expr := do
  let d := mkApp2 (mkConst ``Decidable.decide) p (← synthInstance (mkApp (mkConst ``Decidable) p))
  return mkApp3 (mkConst ``of_decide_eq_true) p d.appArg!
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- A proof of `b = true` that the kernel finds by evaluation. -/
private def evalE (b : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) b

private def addThm (n : Name) (ty val : Expr) : MetaM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := val })

private def addDefn (n : Name) (ty val : Expr) (exposed : Bool) : MetaM Unit :=
  addDecl (forceExpose := exposed) <| .defnDecl
    { name := n, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

/-- Constants of one problem. -/
private structure Ctx where
  P : Par
  V : Nat
  W : Nat
  F : Nat
  hV : Expr
  hW : Expr
  hF : Expr

private def mkCtx (P : Par) : MetaM Ctx := do
  let V := P.n * (P.n - 1) / 2
  let W := 2 * V
  let F := 2 ^ W - 1
  let t2V ← mkAppM ``HMul.hMul #[mkNatLit 2, natE V]
  let p ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, t2V], mkNatLit 1]
  return { P, V, W, F
           hV := ← decE (← mkAppM ``LT.lt #[mkNatLit 0, natE V])
           hW := ← decE (← mkEq (natE W) t2V)
           hF := ← decE (← mkEq (natE F) p) }

private def words (s : String) : List String := s.splitOn " " |>.filter (· ≠ "")

private def nat! (s : String) : MetaM Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throwError "not a number: {s}"

private def readGlob (f : System.FilePath) : MetaM (Nat × List (Bool × List Nat)) := do
  let ls := (← IO.FS.lines f).toList
  let G ← nat! ls.head!
  let ds ← ls.tail!.mapM fun l => do
    match words l with
    | "r" :: vs => return (true, ← vs.mapM nat!)
    | "b" :: vs => return (false, ← vs.mapM nat!)
    | _ => return (true, [])
  return (G, ds)

/-- `folkman_clauses a b m k "dir"` defines `glob`, the tree of the clauses "no red `K_a`, no blue
`K_b`" listed in `dir/glob.txt`, and proves that every good colouring satisfies them. -/
elab "folkman_clauses" a:num b:num m:num k:num s:str : command => do
  let P : Par := ⟨a.getNat, b.getNat, m.getNat, k.getNat⟩
  let f ← dataPath (s.getString ++ "/glob.txt")
  let ns ← getCurrNamespace
  liftTermElabM do
    let c ← mkCtx P
    let (G, ds) ← readGlob f
    let cl := (ds.map fun d => mk c.V (cliqueLits P d.1 d.2)).toArray
    let bl := blocks c.W cl
    unless bl.size = G do throwError "wrong number of clauses"
    let g := ns ++ `glob
    addDefn g (mkConst ``T) (treeE bl 0 0 G) true
    let bn := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Bool) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    let dsE := listE bn (ds.map fun d => mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Bool)
      (mkApp (mkConst ``List [0]) (mkConst ``Nat)) (boolE d.1) (natListE d.2))
    let E := 64 * (G + 1)
    let bnl := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Bool))
    let fn := .lam `d bn (mkApp3 (mkConst ``cliqueLits) (parE P)
      (.proj ``Prod 0 (.bvar 0)) (.proj ``Prod 1 (.bvar 0))) .default
    let ls := mkApp4 (mkConst ``List.map [0, 0]) bn bnl fn dsE
    let chk := mkAppN (mkConst ``initB) #[natE c.V, natE c.W, natE c.F, mkConst g, natE E, ls, natE 64]
    addThm (ns ++ `glob_ok) (← mkEq chk (boolE true)) (evalE chk)
    let pr := mkAppN (mkConst ``glob_sat) #[parE P, natE c.V, natE c.W, natE c.F, natE E,
      c.hV, c.hW, c.hF, mkConst g, dsE, mkConst (ns ++ `glob_ok)]
    addThm (ns ++ `glob_sat) (← inferType pr) pr

private def readD (l : String) : MetaM D := do
  match words l with
  | ["u", v, j] => return .unit (← nat! v) (← nat! j)
  | ["l", x, i, p] => return .lex (← nat! x) (← nat! i) (← nat! p)
  | ["c", p, q] => return .can (← nat! p) (← nat! q)
  | _ => throwError "bad line {l}"

private def dE : D → Expr
  | .pad => mkConst ``D.pad
  | .unit v j => mkApp2 (mkConst ``D.unit) (natE v) (natE j)
  | .lex x i p => mkApp3 (mkConst ``D.lex) (natE x) (natE i) (natE p)
  | .can p q => mkApp2 (mkConst ``D.can) (natE p) (natE q)

private def code (c : UInt8) : Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then n - 65
  else if 97 ≤ n && n ≤ 122 then n - 71
  else if 48 ≤ n && n ≤ 57 then n + 4
  else if n = 43 then 62 else 63

/-- One step: from the hints to the derived clause and the number that holds the hints. -/
private def step (V F : Nat) (cl : Array Nat) (hs : Array Nat) : Nat × Nat := Id.run do
  let j := cl.size + 64
  let mut R := cl.getD (j - hs.back! - 64) 0
  let mut H := hs.back! - 1
  for x in [1:hs.size] do
    let d := hs[hs.size - 1 - x]!
    H := (H <<< 20) ||| (d - 1)
    let C := cl.getD (j - d - 64) 0
    let p := R &&& ((C <<< V) % F)
    if p ≠ 0 then
      R := (R ^^^ p) ||| (C ^^^ ((p <<< V) % F))
  return (R, H)

/-- Number of hints in one theorem. -/
private def chunkSize : Nat := 15000

private def oneCase (c : Ctx) (ns : Name) (G : Nat) (gcl : Array Nat) (t : List Nat)
    (ds : List D) (hints : Array (Array Nat)) (num : Nat) : MetaM Unit := do
  let nm (s : String) : Name := ns ++ Name.mkSimple s!"case{num}_{s}"
  let mut cl := gcl
  for d in ds do cl := cl.push (mk c.V (lits c.P t d))
  let i0 := cl.size + 63
  let mut Hs := #[]
  for hs in hints do
    let (R, H) := step c.V c.F cl hs
    cl := cl.push R
    Hs := Hs.push H
  let bl := blocks c.W (cl.extract gcl.size cl.size)
  let loc := nm "tree"
  addDefn loc (mkConst ``T) (treeE bl G 0 bl.size) false
  let tr := mkApp3 (mkConst ``T.node) (natE G) (mkConst (ns ++ `glob)) (mkConst loc)
  let V := natE c.V
  let W := natE c.W
  let F := natE c.F
  let tE := natListE t
  -- the given clauses
  let ld := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Bool))
  let dsE := listE (mkConst ``D) (ds.map dE)
  let ls := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``D) ld (mkApp2 (mkConst ``lits) (parE c.P) tE) dsE
  let chk := mkAppN (mkConst ``initB) #[V, W, F, tr, natE (i0 + 1), ls, natE (64 * (G + 1))]
  addThm (nm "given") (← mkEq chk (boolE true)) (evalE chk)
  -- the steps
  let mut i := i0
  let mut lo := 0
  let mut cnt := 0
  let mut part := 0
  let mut acc := mkApp3 (mkConst ``Gives.refl) V tr (natE i0)
  for x in [0:Hs.size] do
    cnt := cnt + hints[x]!.size
    if cnt ≥ chunkSize || x + 1 = Hs.size then
      let e := i0 + x + 1
      let l := hintsE Hs i0 lo (x + 1)
      let chk := mkAppN (mkConst ``steps) #[V, W, F, tr, l, natE i, natE e]
      let th := nm s!"steps{part}"
      addThm th (mkApp4 (mkConst ``Gives) V tr (natE i) (natE e))
        (mkAppN (mkConst ``gives_of_steps)
          #[V, W, F, tr, natE e, c.hV, c.hW, c.hF, l, natE i, evalE chk])
      acc := mkAppN (mkConst ``Gives.trans) #[V, tr, natE i0, natE i, natE e, acc, mkConst th]
      i := e; lo := x + 1; cnt := 0; part := part + 1
  let fin := mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``Nat.land) F
    (mkApp4 (mkConst ``fetch) W F tr (natE i))) (natE 0)
  let sumT ← mkEq (← mkAppM ``List.sum #[tE]) (← mkAppM ``Par.m #[parE c.P])
  let posM ← mkAppM ``LT.lt #[mkNatLit 0, ← mkAppM ``Par.m #[parE c.P]]
  let pr := mkAppN (mkConst ``refute) #[parE c.P, tE, V, W, F, natE G, natE i0, natE i,
    c.hW, c.hF, ← decE sumT, ← decE posM, mkConst (ns ++ `glob), mkConst loc, dsE,
    mkConst (ns ++ `glob_sat), mkConst (nm "given"), acc, evalE fin]
  let e ← mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Nat) (mkConst ``Bool))
  let ty := .forallE `e e (mkApp (mkConst ``Not)
    (mkApp3 (mkConst ``NF) (parE c.P) tE (.bvar 0))) .default
  addThm (ns ++ Name.mkSimple ("_".intercalate ("case" :: t.map toString))) ty pr

/-- `folkman_refute a b m k "dir" i` proves for every choice `t` of the class sizes in
`dir/part<i>.txt` a theorem `case_t`: there is no good colouring in normal form. -/
elab "folkman_refute" a:num b:num m:num k:num s:str i:num : command => do
  let P : Par := ⟨a.getNat, b.getNat, m.getNat, k.getNat⟩
  let f ← dataPath (s.getString ++ "/glob.txt")
  let f' ← dataPath (s.getString ++ s!"/part{i.getNat}.txt")
  let ns ← getCurrNamespace
  liftTermElabM do
    let c ← mkCtx P
    let (G, gds) ← readGlob f
    let gcl := (gds.map fun d => mk c.V (cliqueLits P d.1 d.2)).toArray
    let mut t : List Nat := []
    let mut ds : List D := []
    let mut hints : Array (Array Nat) := #[]
    let mut inSteps := false
    let mut num := 0
    for l in ← IO.FS.lines f' do
      if l = "e" then
        oneCase c ns G gcl t ds.reverse hints (1000 * i.getNat + num)
        inSteps := false; ds := []; hints := #[]; num := num + 1
      else if inSteps then
        let mut cur : Array Nat := #[]
        let mut x := 0
        let mut sh := 0
        for ch in l.toUTF8 do
          let v := code ch
          if v ≥ 32 then
            x := x ||| ((v - 32) <<< sh); sh := sh + 5
          else
            x := x ||| (v <<< sh)
            if x = 0 then
              hints := hints.push cur; cur := #[]
            else cur := cur.push x
            x := 0; sh := 0
      else if l = "s" then inSteps := true
      else if l.startsWith "t" then t ← liftM ((words l).tail!.mapM nat!)
      else ds := (← readD l) :: ds

end Folkman
