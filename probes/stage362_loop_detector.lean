import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 362 probe: THE LOOP DETECTOR — context recurrence with counter delta.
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
def baseA : SCTerm := scTowerBase
def baseB : SCTerm := .app (.app .C (.app (.app .C .C) .S)) (.app (.app .C .C) .S)
def numA : Nat → SCTerm | 0 => baseA | k+1 => .app ccT (numA k)
def numB : Nat → SCTerm | 0 => baseB | k+1 => .app ccT (numB k)

def towerOver (b : SCTerm) : SCTerm → Option Nat
  | .app (.app .C .C) u => (towerOver b u).map (· + 1)
  | t => if t == b then some 0 else none

-- ## Contexts over a macro alphabet
inductive H : Type
  | S | C | CC | D | INC | A | B
  | app : H → H → H
deriving Repr, BEq, Inhabited

def H.fill (a b : SCTerm) : H → SCTerm
  | .S => .S | .C => .C | .CC => ccT | .D => scDup | .INC => scIncG | .A => a | .B => b
  | .app f x => .app (f.fill a b) (x.fill a b)

def H.render : H → String
  | .S => "S" | .C => "C" | .CC => "(C C)" | .D => "D" | .INC => "INC" | .A => "A" | .B => "B"
  | .app t u =>
    match u with
    | .app _ _ => H.render t ++ " (" ++ H.render u ++ ")"
    | _ => H.render t ++ " " ++ H.render u

/-- Abstract a term: towers → holes. Returns context and (A heights, B heights). Machinery
is abstracted only at the S/C level (macro leaves are not re-folded — recurrence is exact). -/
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

/-- gen[n][a][b]: contexts with n MACRO leaves, a A-holes, b B-holes (≤1 each). -/
def genTable (maxN : Nat) : Array (Array (Array (List H))) := Id.run do
  let mut tbl : Array (Array (Array (List H))) :=
    Array.replicate (maxN + 1) (Array.replicate 2 (Array.replicate 2 []))
  tbl := tbl.set! 1 #[#[[H.S, H.C, H.CC, H.D, H.INC], [H.B]], #[[H.A], []]]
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

-- ## The detector
structure Loop where
  ctx : H                -- the recurring context
  delta : Int × Int      -- (ΔA, ΔB) over one recurrence
  i : Nat                -- fire index of first occurrence (at the reference grid point)
  period : Nat           -- fires between the two occurrences
deriving Repr, BEq, Inhabited

/-- First context recurrence with a height change along the leftmost trace. Only states with
exactly one tower per hole count. -/
def findLoop (ctx : H) (a b : Nat) (fuel cap : Nat) (twoHoles : Bool) : Option Loop := Id.run do
  let tr := scLeftTrace cap (ctx.fill (numA a) (numB b)) fuel
  let mut seen : Array (H × Nat × Nat × Nat) := #[]   -- (ctx, hA, hB, index)
  let mut idx := 0
  for t in tr do
    let (h, as, bs) := abstract t
    let ok := if twoHoles then as.length == 1 && bs.length == 1 else as.length == 1 && bs.isEmpty
    if ok then
      let hA := as.head!
      let hB := if twoHoles then bs.head! else 0
      for (h0, a0, b0, i0) in seen do
        if h0 == h && (a0 != hA || b0 != hB) then
          return some { ctx := h, delta := ((hA : Int) - a0, (hB : Int) - b0), i := i0, period := idx - i0 }
      seen := seen.push (h, hA, hB, idx)
    idx := idx + 1
  return none

/-- Junk-tolerant variant: ALL towers are holes; recurrence = same context (same hole
pattern), height VECTORS differ. Δ reported as the two vectors' differences. -/
structure LoopJ where
  ctx : H
  dA : List Int
  dB : List Int
  i : Nat
  period : Nat
deriving Repr, BEq, Inhabited

def findLoopJ (ctx : H) (a b : Nat) (fuel cap : Nat) : Option LoopJ := Id.run do
  let tr := scLeftTrace cap (ctx.fill (numA a) (numB b)) fuel
  let mut seen : Array (H × List Nat × List Nat × Nat) := #[]
  let mut idx := 0
  for t in tr do
    let (h, as, bs) := abstract t
    if !as.isEmpty then
      for (h0, a0, b0, i0) in seen do
        if h0 == h && (a0 != as || b0 != bs) then
          return some { ctx := h, dA := (as.zip a0).map fun (x, y) => (x : Int) - y,
                        dB := (bs.zip b0).map fun (x, y) => (x : Int) - y, i := i0, period := idx - i0 }
      seen := seen.push (h, as, bs, idx)
    idx := idx + 1
  return none

def censusJ (maxN fuel cap : Nat) (two : Bool) : IO Unit := do
  let tbl := genTable maxN
  let mut total := 0
  let mut loops : List (H × LoopJ) := []
  let pts : List (Nat × Nat) := if two then [(2,2),(3,2),(2,3),(3,3),(4,2)] else [(2,0),(3,0),(4,0),(5,0)]
  for n in [2:maxN+1] do
    for ctx in tbl[n]![1]![if two then 1 else 0]! do
      total := total + 1
      let rs := pts.map fun (a, b) => findLoopJ ctx a b fuel cap
      match rs.head! with
      | none => pure ()
      | some l0 =>
        if rs.all (fun r => match r with | some l => l.ctx == l0.ctx && l.dA == l0.dA && l.dB == l0.dB | none => false) then
          loops := (ctx, l0) :: loops
  IO.println s!"JUNK-TOLERANT {if two then "TWO" else "ONE"}-COUNTER (≤{maxN} macro leaves): {total}; uniform loops: {loops.length}"
  let deltas := (loops.map fun (_, l) => (l.dA, l.dB)).eraseDups
  for d in deltas do
    let ls := loops.filter fun (_, l) => (l.dA, l.dB) == d
    IO.println s!"  Δ={d}: {ls.length}  e.g."
    for (c, l) in ls.reverse.take 6 do
      IO.println s!"      {c.render}   loop ctx {l.ctx.render}  from fire {l.i}, period {l.period}"

def grid2 : List (Nat × Nat) := [(2,2),(3,2),(2,3),(3,3),(4,2)]
def grid1 : List Nat := [2,3,4,5]

def censusOne (maxN fuel cap : Nat) : IO Unit := do
  let tbl := genTable maxN
  let mut total := 0
  let mut loops : List (H × Loop) := []
  for n in [2:maxN+1] do
    for ctx in tbl[n]![1]![0]! do
      total := total + 1
      let rs := grid1.map fun a => findLoop ctx a 0 fuel cap false
      match rs.head! with
      | none => pure ()
      | some l0 =>
        if rs.all (fun r => match r with | some l => l.ctx == l0.ctx && l.delta == l0.delta | none => false) then
          loops := (ctx, l0) :: loops
  IO.println s!"ONE-COUNTER contexts (≤{maxN} macro leaves): {total}; uniform loops: {loops.length}"
  let deltas := (loops.map fun (_, l) => l.delta).eraseDups
  for d in deltas do
    let ls := loops.filter fun (_, l) => l.delta == d
    IO.println s!"  Δ={d}: {ls.length}  e.g."
    for (c, l) in ls.reverse.take 6 do
      IO.println s!"      {c.render}   loop ctx {l.ctx.render}  from fire {l.i}, period {l.period}"

def censusTwo (maxN fuel cap : Nat) : IO Unit := do
  let tbl := genTable maxN
  let mut total := 0
  let mut loops : List (H × Loop) := []
  for n in [2:maxN+1] do
    for ctx in tbl[n]![1]![1]! do
      total := total + 1
      let rs := grid2.map fun (a, b) => findLoop ctx a b fuel cap true
      match rs.head! with
      | none => pure ()
      | some l0 =>
        if rs.all (fun r => match r with | some l => l.ctx == l0.ctx && l.delta == l0.delta | none => false) then
          loops := (ctx, l0) :: loops
  IO.println s!"TWO-COUNTER contexts (≤{maxN} macro leaves): {total}; uniform loops: {loops.length}"
  let deltas := (loops.map fun (_, l) => l.delta).eraseDups
  for d in deltas do
    let ls := loops.filter fun (_, l) => l.delta == d
    IO.println s!"  Δ={d}: {ls.length}  e.g."
    for (c, l) in ls.reverse.take 8 do
      IO.println s!"      {c.render}   loop ctx {l.ctx.render}  from fire {l.i}, period {l.period}"

-- sanity: the peel loop must be found
#eval (findLoop (.app (.app .A .D) .D) 3 0 100 600 false).map fun l => (l.ctx.render, l.delta, l.i, l.period)
-- D on a tower: the minting S-fire delivers N_{b+1} as an inert MEMBER
#eval let tr := scLeftTrace 600 (.app scDup (numB 2)) 10
  (tr.length - 1, scRender (tr.getLastD .S), abstract (tr.getLastD .S) |>.1 |>.render)

/-- THE LAYER LAW crux test: only the histogram of total Δheight per period, plus every loop
whose total Δ is ≥ 0 (a would-be minting or transfer loop). -/
def censusSum (maxN fuel cap : Nat) (two : Bool) : IO Unit := do
  let tbl := genTable maxN
  let mut total := 0
  let mut hist : List (Int × Nat) := []
  let mut bad : List (H × LoopJ) := []
  let pts : List (Nat × Nat) := if two then [(2,2),(3,2),(2,3),(3,3),(4,2)] else [(2,0),(3,0),(4,0),(5,0)]
  for n in [2:maxN+1] do
    for ctx in tbl[n]![1]![if two then 1 else 0]! do
      total := total + 1
      let rs := pts.map fun (a, b) => findLoopJ ctx a b fuel cap
      match rs.head! with
      | none => pure ()
      | some l0 =>
        if rs.all (fun r => match r with | some l => l.ctx == l0.ctx && l.dA == l0.dA && l.dB == l0.dB | none => false) then
          let sm := l0.dA.foldl (· + ·) 0 + l0.dB.foldl (· + ·) 0
          hist := match hist.lookup sm with
            | some c => (sm, c+1) :: hist.filter (·.1 != sm)
            | none => (sm, 1) :: hist
          if sm ≥ 0 then bad := (ctx, l0) :: bad
  IO.println s!"LAYER LAW {if two then "TWO" else "ONE"}-COUNTER (≤{maxN} macro leaves): {total} contexts"
  for (d, c) in hist do IO.println s!"  total Δheight per period = {d}: {c} loops"
  IO.println s!"  loops with total Δ ≥ 0: {bad.length}"
  for (c, l) in bad.reverse.take 30 do
    IO.println s!"      {c.render}   loop ctx {l.ctx.render}  Δ=({l.dA},{l.dB}) from fire {l.i}, period {l.period}"

#eval censusSum 6 150 600 false
