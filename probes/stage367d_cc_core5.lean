import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 367 probe (d): THE ATOM-CORED SEARCH — atom-shedding recurrence for towers whose CORE is a bare atom (A over C, B over S), in both layer shapes, with drivers in the alphabet; an engine that grows such a tower and sheds atoms has fully launderable junk — recurrence modulo TRAILING BARE ATOMS: strip bare S/C arguments from the end of the root spine before comparing contexts, so an engine that grows a mill tower and sheds only atoms registers as a loop with Δ ≥ 0 (its junk is eatable: sc_eat_S / sc_eat_C) — context recurrence with counter delta.
Abstract each leftmost state into (context with tower holes, heights). A counter LOOP is the
same context recurring with different heights. Contexts are built from MACRO leaves so that
10-leaf machinery (e.g. `D D`) is reachable: Σ = {S, C, CC, D, INC} plus holes A (and B). -/

open SCTerm

def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def scLeftTrace (cap : Nat) : SCTerm → Nat → List SCTerm
  | t, 0 => [t]
  | t, n + 1 =>
    if t.leafCount > cap then [t] else
    match scLeft t with
    | none => [t]
    | some u => t :: scLeftTrace cap u n

def scRender : SCTerm → String
  | .S => "S"
  | .C => "C"
  | .app t u =>
    match u with
    | .app _ _ => scRender t ++ " (" ++ scRender u ++ ")"
    | _ => scRender t ++ " " ++ scRender u

def ccT : SCTerm := .app .C .C
def baseA : SCTerm := .app .C .C               -- inert core with a pinned eater (sc_eat_CC), not a subterm of any alphabet atom
def baseB : SCTerm := .app .S .S               -- inert core
def LAYER_MILL : Bool := false
def MIN_PRINT : Int := 0
def layerOf (u : SCTerm) : SCTerm := if LAYER_MILL then scMillL u else .app ccT u
def numA : Nat → SCTerm | 0 => baseA | k+1 => layerOf (numA k)
def numB : Nat → SCTerm | 0 => baseB | k+1 => layerOf (numB k)

def LAYER_MILL0 : Bool := false
/-- layers: mill `(C C)(C u)` or plain `(C C) u`, per LAYER_MILL0. -/
partial def towerOver (b : SCTerm) : SCTerm → Option Nat
  | t@(.app (.app .C .C) (.app .C u)) => if LAYER_MILL0 then (towerOver b u).map (· + 1) else (if t == b then some 0 else (towerOver b (.app .C u)).map (· + 1))
  | t@(.app (.app .C .C) u) => if LAYER_MILL0 then (if t == b then some 0 else none) else (towerOver b u).map (· + 1)
  | t => if t == b then some 0 else none

-- ## Contexts over an ENGINE alphabet: D-shaped drivers `S p q` and the two increment prefabs
inductive H : Type
  | S | C | CC | D | INC | INC2 | E2 | E4 | CCC | A | B
  | app : H → H → H
deriving Repr, BEq, Inhabited

def cC : SCTerm := .app .C ccT                      -- C (C C)
def inc2T : SCTerm := .app .C cC                    -- C (C (C C)) : `inc2T B C ⟶³ C C B` (no copy)
def mkS (p q : SCTerm) : SCTerm := .app (.app .S p) q

def H.fill (a b : SCTerm) : H → SCTerm
  | .S => .S | .C => .C | .CC => ccT | .D => scDup | .INC => scIncG | .INC2 => .app .C cC
  | .E2 => .app (.app .S .C) ccT | .E4 => .app (.app .S cC) ccT | .CCC => .app ccT .C
  | .A => a | .B => b
  | .app f x => .app (f.fill a b) (x.fill a b)

def H.render : H → String
  | .S => "S" | .C => "C" | .CC => "(C C)" | .D => "D" | .INC => "INC" | .INC2 => "INC2" | .E2 => "E2" | .E4 => "E4" | .CCC => "(C C C)"
  | .A => "A" | .B => "B"
  | .app t u =>
    match u with
    | .app _ _ => H.render t ++ " (" ++ H.render u ++ ")"
    | _ => H.render t ++ " " ++ H.render u

def atoms : List H := [.S, .C, .CC, .D, .INC, .INC2, .E2, .E4, .CCC]

-- sanity: the mill state `A (C A) B` with A = T 0 is scMillG 0 b; its junk-shedding growth must NOT
-- register as an exact loop (context changes), and its heights must be read correctly
#eval (H.app (.app .A (.app .C .A)) .B).fill (numA 0) (numB 1) == .app (.app (scMillT 0) (.app .C (scMillT 0))) (numB 1)
#eval let tr := scLeftTrace 3000 (scMillG 0 1) 60
  (tr.map fun t => (abstract t).2).eraseDups.take 12

/-- Abstract a term: towers → holes (machinery stays at the S/C level). -/
partial def abstract (t : SCTerm) : H × List Nat × List Nat :=
  match towerOver baseA t with
  | some k => (.A, [k], [])
  | none =>
    match towerOver baseB t with
    | some k => (.B, [], [k])
    | none =>
      match t with
      | .app f x =>
        let (hf, af, bf) := abstract f
        let (hx, ax, bx) := abstract x
        (.app hf hx, af ++ ax, bf ++ bx)
      | .S => (.S, [], [])
      | .C => (.C, [], [])

def genTable (maxN : Nat) : Array (Array (Array (List H))) := Id.run do
  let mut tbl : Array (Array (Array (List H))) :=
    Array.replicate (maxN + 1) (Array.replicate 2 (Array.replicate 2 []))
  tbl := tbl.set! 1 #[#[atoms, [H.B]], #[[H.A], []]]
  for n in [2:maxN+1] do
    let mut cell : Array (Array (List H)) := Array.replicate 2 (Array.replicate 2 [])
    for a in [0:2] do
      for b in [0:2] do
        let mut acc : List H := []
        for i in [1:n] do
          let j := n - i
          for a1 in [0:a+1] do
            for b1 in [0:b+1] do
              for l in tbl[i]![a1]![b1]! do
                for r in tbl[j]![a-a1]![b-b1]! do
                  acc := H.app l r :: acc
        cell := cell.set! a (cell[a]!.set! b acc)
    tbl := tbl.set! n cell
  return tbl

structure LoopJ where
  ctx : H
  dA : List Int
  dB : List Int
  i : Nat
  period : Nat
deriving Repr, BEq, Inhabited

/-- Strip bare-atom arguments from the end of the root spine. -/
partial def stripAtoms : SCTerm → SCTerm × Nat
  | .app f .S => let (g, n) := stripAtoms f; (g, n + 1)
  | .app f .C => let (g, n) := stripAtoms f; (g, n + 1)
  | t => (t, 0)

def findLoopJ (ctx : H) (a b : Nat) (fuel cap : Nat) : Option LoopJ := Id.run do
  let tr := scLeftTrace cap (ctx.fill (numA a) (numB b)) fuel
  let mut seen : Array (H × List Nat × List Nat × Nat) := #[]
  let mut idx := 0
  for t0 in tr do
    let (t, _) := stripAtoms t0
    let (h, as, bs) := abstract t
    if !as.isEmpty || !bs.isEmpty then
      for (h0, a0, b0, i0) in seen do
        if h0 == h && (a0 != as || b0 != bs) then
          return some { ctx := h, dA := (as.zip a0).map fun (x, y) => (x : Int) - y,
                        dB := (bs.zip b0).map fun (x, y) => (x : Int) - y, i := i0, period := idx - i0 }
      seen := seen.push (h, as, bs, idx)
    idx := idx + 1
  return none

/-- Engine search: histogram of total Δheight per period; every loop with total Δ ≥ 0 printed;
strict transfer/increment shapes flagged. -/
def engineSearch (maxN fuel cap : Nat) (two : Bool) : IO Unit := do
  let tbl := genTable maxN
  let mut total := 0
  let mut nloops := 0
  let mut hist : List (Int × Nat) := []
  let mut bad : List (H × LoopJ) := []
  let pts : List (Nat × Nat) := if two then [(2,2),(3,2),(2,3)] else [(2,0),(3,0),(4,0)]
  for n in [2:maxN+1] do
    for ctx in tbl[n]![1]![if two then 1 else 0]! do
      total := total + 1
      let rs := pts.map fun (a, b) => findLoopJ ctx a b fuel cap
      match rs.head! with
      | none => pure ()
      | some l0 =>
        if rs.all (fun r => match r with | some l => l.ctx == l0.ctx && l.dA == l0.dA && l.dB == l0.dB | none => false) then
          nloops := nloops + 1
          let sm := l0.dA.foldl (· + ·) 0 + l0.dB.foldl (· + ·) 0
          hist := match hist.lookup sm with
            | some c => (sm, c+1) :: hist.filter (·.1 != sm)
            | none => (sm, 1) :: hist
          if sm ≥ 0 then bad := (ctx, l0) :: bad
  IO.println s!"ATOM-CORED SEARCH ((C C)^k over the cores C C / S S) {if two then "TWO" else "ONE"}-COUNTER (≤{maxN} macro leaves, {atoms.length} atoms): {total} contexts, {nloops} uniform loops"
  for (d, c) in hist do IO.println s!"  total Δheight per period = {d}: {c} loops"
  IO.println s!"  loops with total Δ ≥ 0: {bad.length}"
  for (c, l) in bad.reverse do
    let sm := l.dA.foldl (· + ·) 0 + l.dB.foldl (· + ·) 0
    if sm ≥ MIN_PRINT then
      IO.println s!"      {c.render}   loop ctx {l.ctx.render}  Δ=({l.dA},{l.dB}) from fire {l.i}, period {l.period}  total={sm}"
      let tr := scLeftTrace cap (c.fill (numA 2) (numB 2)) fuel
      IO.println s!"          state@{l.i}:  {scRender (tr.getD l.i .S)}"
      IO.println s!"          state@{l.i + l.period}:  {scRender (tr.getD (l.i + l.period) .S)}"

#eval engineSearch 5 200 1500 false
