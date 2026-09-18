import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 371 probe: THE SELF-FEEDING GROWER SEARCH — exact-context loops with Δheight ≥ 0 over an alphabet carrying the mill parts, its excreted core B2 as an atom (a spare core the context can hold), and two-S drivers (so two S-fires per cycle can balance, per sc_loop_S_budget). Numeral selected by NUMERAL_MILL: mill layers over K, or C^k chains over S C C (the Stage-158 counter is then the 4-leaf context `S SSS C A` and must register as a lockstep grower — the sanity check). — context recurrence with counter delta.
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
def NUMERAL_MILL : Bool := false
def sccT : SCTerm := .app (.app .S .C) .C
def baseA : SCTerm := if NUMERAL_MILL then scMillK else sccT
def baseB : SCTerm := if NUMERAL_MILL then .app (.app .C (.app .S .S)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) else .app (.app .S .S) .C
def layerOf (u : SCTerm) : SCTerm := if NUMERAL_MILL then scMillL u else .app .C u
def numA : Nat → SCTerm | 0 => baseA | k+1 => layerOf (numA k)
def numB : Nat → SCTerm | 0 => baseB | k+1 => layerOf (numB k)

/-- mill layers `(C C)(C u)` or `C`-chains `C u`, per NUMERAL_MILL. -/
partial def towerOver (b : SCTerm) : SCTerm → Option Nat
  | t@(.app (.app .C .C) (.app .C u)) => if NUMERAL_MILL then (towerOver b u).map (· + 1) else (if t == b then some 0 else none)
  | t@(.app .C u) => if NUMERAL_MILL then (if t == b then some 0 else none) else (if t == b then some 0 else (towerOver b u).map (· + 1))
  | t => if t == b then some 0 else none

-- ## Contexts over an ENGINE alphabet: D-shaped drivers `S p q` and the two increment prefabs
inductive H : Type
  | S | C | CC | D | K | P | CK | CP | B2 | E8 | E9 | E10 | E11 | SSS | A | B
  | app : H → H → H
deriving Repr, BEq, Inhabited

def cC : SCTerm := .app .C ccT                      -- C (C C)
def inc2T : SCTerm := .app .C cC                    -- C (C (C C)) : `inc2T B C ⟶³ C C B` (no copy)
def mkS (p q : SCTerm) : SCTerm := .app (.app .S p) q

def millP : SCTerm := .app (.app .S (.app (.app .C .S) (.app .C .C))) .C   -- S (C S (C C)) C, the mill's partner
def H.fill (a b : SCTerm) : H → SCTerm
  | .S => .S | .C => .C | .CC => ccT | .D => scDup
  | .K => scMillK | .P => millP | .CK => .app .C scMillK | .CP => .app .C millP | .B2 => scMillB2
  | .E8 => mkS sccT ccT            -- S (S C C) (C C)   two-S driver
  | .E9 => mkS ccT sccT            -- S (C C) (S C C)
  | .E10 => mkS .S ccT             -- S S (C C)
  | .E11 => mkS (.app .S .C) .C    -- S (S C) C
  | .SSS => .app (.app .S .S) .S   -- the Stage-158 counter's head part
  | .A => a | .B => b
  | .app f x => .app (f.fill a b) (x.fill a b)

def H.render : H → String
  | .S => "S" | .C => "C" | .CC => "(C C)" | .D => "D" | .K => "K" | .P => "P" | .CK => "(C K)" | .CP => "(C P)"
  | .B2 => "B2" | .E8 => "E8" | .E9 => "E9" | .E10 => "E10" | .E11 => "E11" | .SSS => "(S S S)"
  | .A => "A" | .B => "B"
  | .app t u =>
    match u with
    | .app _ _ => H.render t ++ " (" ++ H.render u ++ ")"
    | _ => H.render t ++ " " ++ H.render u

def atoms : List H := [.S, .C, .CC, .D, .K, .P, .CK, .CP, .B2, .E8, .E9, .E10, .E11, .SSS]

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

def findLoopJ (ctx : H) (a b : Nat) (fuel cap : Nat) : Option LoopJ := Id.run do
  let tr := scLeftTrace cap (ctx.fill (numA a) (numB b)) fuel
  let mut seen : Array (H × List Nat × List Nat × Nat) := #[]
  let mut idx := 0
  for t in tr do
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
  let pts : List (Nat × Nat) := if two then [(0,0)] else [(0,0)]   -- GROWER mode: one start, no uniformity demand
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
  IO.println s!"SELF-FEEDING GROWER SEARCH, grower mode a=0 (C-chains over S C C) {if two then "TWO" else "ONE"}-COUNTER (≤{maxN} macro leaves, {atoms.length} atoms): {total} contexts, {nloops} uniform loops"
  for (d, c) in hist do IO.println s!"  total Δheight per period = {d}: {c} loops"
  IO.println s!"  loops with total Δ ≥ 0: {bad.length}"
  for (c, l) in bad.reverse.take 80 do
    IO.println s!"      {c.render}   loop ctx {l.ctx.render}  Δ=({l.dA},{l.dB}) from fire {l.i}, period {l.period}"
    let tr := scLeftTrace cap (c.fill (numA 2) (numB 2)) fuel
    IO.println s!"          @{l.i}: {(scRender (tr.getD l.i .S)).take 160}"
    IO.println s!"          @{l.i + l.period}: {(scRender (tr.getD (l.i + l.period) .S)).take 160}"

-- sanity: the Stage-158 counter as a context (chains numeral only)
#eval if NUMERAL_MILL then "mill numeral" else s!"{(findLoopJ (.app (.app (.app .S .SSS) .C) .A) 0 0 400 5000).map fun l => (l.ctx.render, l.dA, l.i, l.period)}"
#eval engineSearch 4 250 3000 false
