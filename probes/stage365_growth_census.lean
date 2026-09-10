import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 365 probe: RECURRENCE MODULO JUNK — the loop detector with homeomorphic embedding: the earlier abstract state embeds in the later one (holes to holes), so machines that shed junk every period are seen as loops too — context recurrence with counter delta.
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

-- ## Contexts over an ENGINE alphabet: D-shaped drivers `S p q` and the two increment prefabs
inductive H : Type
  | S | C | CC | INC | INC2 | D | E2 | E3 | E4 | E5 | E6 | E7 | CCC | A | B
  | app : H → H → H
deriving Repr, BEq, Inhabited

def cC : SCTerm := .app .C ccT                      -- C (C C)
def inc2T : SCTerm := .app .C cC                    -- C (C (C C)) : `inc2T B C ⟶³ C C B` (no copy)
def mkS (p q : SCTerm) : SCTerm := .app (.app .S p) q

def H.fill (a b : SCTerm) : H → SCTerm
  | .S => .S | .C => .C | .CC => ccT | .INC => scIncG | .INC2 => inc2T
  | .D => scDup                       -- S (C C) (C C)
  | .E2 => mkS .C ccT                 -- S C (C C)
  | .E3 => mkS ccT .C                 -- S (C C) C
  | .E4 => mkS cC ccT                 -- S (C (C C)) (C C)
  | .E5 => mkS ccT cC                 -- S (C C) (C (C C))
  | .E6 => mkS .C .C                  -- S C C
  | .E7 => mkS cC .C                  -- S (C (C C)) C
  | .CCC => .app ccT .C               -- C C C
  | .A => a | .B => b
  | .app f x => .app (f.fill a b) (x.fill a b)

def H.render : H → String
  | .S => "S" | .C => "C" | .CC => "(C C)" | .INC => "INC" | .INC2 => "INC2" | .D => "D"
  | .E2 => "E2" | .E3 => "E3" | .E4 => "E4" | .E5 => "E5" | .E6 => "E6" | .E7 => "E7" | .CCC => "(C C C)"
  | .A => "A" | .B => "B"
  | .app t u =>
    match u with
    | .app _ _ => H.render t ++ " (" ++ H.render u ++ ")"
    | _ => H.render t ++ " " ++ H.render u

def atoms : List H := [.S, .C, .CC, .INC, .INC2, .D, .E2, .E3, .E4, .E5, .E6, .E7, .CCC]

-- sanity: the copy-free increment
#eval let tr := scLeftTrace 600 (.app (.app inc2T (numB 2)) .C) 5
  (tr.length - 1, tr.getLastD .S == numB 3)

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


-- ## Height-annotated abstract states and homeomorphic embedding
inductive HT : Type
  | S | C | A (k : Nat) | B (k : Nat)
  | app : HT → HT → HT
deriving Repr, BEq, Inhabited

partial def abstractT (t : SCTerm) : HT :=
  match towerOver baseA t with
  | some k => .A k
  | none =>
    match towerOver baseB t with
    | some k => .B k
    | none =>
      match t with
      | .app f x => .app (abstractT f) (abstractT x)
      | .S => .S
      | .C => .C

def HT.size : HT → Nat
  | .app f x => f.size + x.size + 1
  | _ => 1

def HT.render : HT → String
  | .S => "S" | .C => "C" | .A k => s!"A{k}" | .B k => s!"B{k}"
  | .app t u =>
    match u with
    | .app _ _ => HT.render t ++ " (" ++ HT.render u ++ ")"
    | _ => HT.render t ++ " " ++ HT.render u

/-- Homeomorphic embedding of `s` into `t`, holes to holes (A↦A, B↦B, any heights), returning the
matched (earlier, later) height pairs for A and for B. Couple before dive. -/
partial def emb : HT → HT → Option (List (Nat × Nat) × List (Nat × Nat))
  | s, t =>
    if s.size > t.size then none else
    let leafMatch : Option (List (Nat × Nat) × List (Nat × Nat)) :=
      match s, t with
      | .S, .S => some ([], [])
      | .C, .C => some ([], [])
      | .A k, .A k' => some ([(k, k')], [])
      | .B k, .B k' => some ([], [(k, k')])
      | _, _ => none
    match leafMatch with
    | some r => some r
    | none =>
      let couple : Option (List (Nat × Nat) × List (Nat × Nat)) :=
        match s, t with
        | .app s1 s2, .app t1 t2 =>
          match emb s1 t1, emb s2 t2 with
          | some (a1, b1), some (a2, b2) => some (a1 ++ a2, b1 ++ b2)
          | _, _ => none
        | _, _ => none
      match couple with
      | some r => some r
      | none =>
        match t with
        | .app t1 t2 =>
          match emb s t1 with
          | some r => some r
          | none => emb s t2
        | _ => none

structure LoopM where
  earlier : HT
  later : HT
  dA : List Int
  dB : List Int
  i : Nat
  period : Nat
  junk : Nat          -- size growth (0 = exact recurrence)
deriving Repr, Inhabited

/-- First recurrence-modulo-junk with a height change along the leftmost trace. -/
def findLoopM (ctx : H) (a b : Nat) (fuel cap maxPeriod : Nat) : Option LoopM := Id.run do
  let tr := scLeftTrace cap (ctx.fill (numA a) (numB b)) fuel
  let states : Array HT := (tr.map abstractT).toArray
  for j in [1:states.size] do
    let t := states[j]!
    let lo := if j > maxPeriod then j - maxPeriod else 0
    for i in [lo:j] do
      let s := states[i]!
      match emb s t with
      | none => pure ()
      | some (pa, pb) =>
        if pa.any (fun (k, k') => k != k') || pb.any (fun (k, k') => k != k') then
          return some { earlier := s, later := t,
                        dA := pa.map fun (k, k') => (k' : Int) - k,
                        dB := pb.map fun (k, k') => (k' : Int) - k,
                        i := i, period := j - i, junk := t.size - s.size }
  return none


-- ## THE GROWTH CENSUS — no recurrence assumption at all.
-- For each context, run the leftmost trace long and record, per counter, the maximum height
-- any tower over that base ever reaches (copies included). A transient prefab landing gives
-- +1 for a few fires (Stage 361: 615 such); a machine that INCREMENTS a counter in a loop,
-- with or without junk, must reach +2 and beyond. Report every context reaching +2.
structure Growth where
  ctx : H
  maxA : Int      -- max height of any A-tower minus a, over the trace
  maxB : Int
  atFire : Nat    -- first fire where the +2 was reached
  maxFire : Nat   -- LAST fire at which the running maximum (A or B) was raised — late = still climbing
  final : Int × Int  -- (max A height, max B height) at the END of the trace, minus (a, b)
  len : Nat       -- trace length (fuel reached = still running)
deriving Inhabited

def growth (ctx : H) (a b : Nat) (fuel cap : Nat) : Growth := Id.run do
  let tr := scLeftTrace cap (ctx.fill (numA a) (numB b)) fuel
  let mut mA : Int := 0
  let mut mB : Int := 0
  let mut at2 : Nat := 0
  let mut found := false
  let mut idx := 0
  let mut lastA : Int := 0
  let mut lastB : Int := 0
  let mut mf : Nat := 0
  for t in tr do
    let (_, as, bs) := abstract t
    let hA : Int := (as.foldl max 0 : Nat) - a
    let hB : Int := (bs.foldl max 0 : Nat) - b
    if hA > mA then mA := hA; mf := idx
    if hB > mB then mB := hB; mf := idx
    if !found && (hA ≥ 2 || hB ≥ 2) then
      found := true
      at2 := idx
    lastA := hA; lastB := hB
    idx := idx + 1
  return { ctx := ctx, maxA := mA, maxB := mB, atFire := at2, maxFire := mf, final := (lastA, lastB), len := tr.length }

def censusG (maxN fuel cap : Nat) (two : Bool) : IO Unit := do
  let tbl := genTable maxN
  let mut total := 0
  let mut hist : List ((Int × Int) × Nat) := []
  let mut hits : List Growth := []
  let pts : List (Nat × Nat) := if two then [(2,2),(3,2),(2,3),(6,3),(3,6)] else [(2,0),(3,0),(4,0),(7,0)]
  for n in [2:maxN+1] do
    for ctx in tbl[n]![1]![if two then 1 else 0]! do
      total := total + 1
      let gs := pts.map fun (a, b) => growth ctx a b fuel cap
      let g0 := gs.head!
      let key := (gs.foldl (fun m g => max m g.maxA) 0, gs.foldl (fun m g => max m g.maxB) 0)
      hist := match hist.lookup key with
        | some c => (key, c+1) :: hist.filter (·.1 != key)
        | none => (key, 1) :: hist
      if key.1 ≥ 2 || key.2 ≥ 2 then
        hits := (gs.foldl (fun best g => if g.maxA + g.maxB > best.maxA + best.maxB then g else best) g0) :: hits
  IO.println s!"GROWTH CENSUS {if two then "TWO" else "ONE"}-COUNTER (≤{maxN} macro leaves, {atoms.length} atoms, {fuel} fires): {total} contexts"
  IO.println "  histogram of (max A rise, max B rise) over the grid:"
  for (k, c) in hist do IO.println s!"    {k}: {c}"
  IO.println s!"  contexts reaching a +2 rise on some counter: {hits.length}"
  let late := hits.filter (fun g => g.maxFire ≥ 200 || g.maxA + g.maxB ≥ 5)
  IO.println s!"  of these, maximum reached at fire ≥ 40: {(hits.filter (·.maxFire ≥ 40)).length}; ≥ 100: {(hits.filter (·.maxFire ≥ 100)).length}; ≥ 200 or total rise ≥ 5 (listed): {late.length}"
  IO.println s!"  still running at fuel: {(hits.filter (·.len ≥ fuel)).length}"
  IO.println "  late climbers (all):"
  for g in late.reverse.take 80 do
    IO.println s!"      {g.ctx.render}   maxA=+{g.maxA} maxB=+{g.maxB} first+2@{g.atFire} max@{g.maxFire} end=({g.final.1},{g.final.2}) len={g.len}"
  IO.println "  sample early one-shots:"
  for g in hits.reverse.take 12 do
    IO.println s!"      {g.ctx.render}   maxA=+{g.maxA} maxB=+{g.maxB} first+2@{g.atFire} max@{g.maxFire} end=({g.final.1},{g.final.2})"

-- ## Sanity: the Stage-176 persistent reader with a TOWER as its register
def rdr (r : SCTerm) : SCTerm :=
  let f := .app (.app .C (.app .C r)) (.app .C r)
  .app (.app (.app .S f) (.app .C f)) (.app .C r)
#eval let tr := scLeftTrace 2000 (rdr (numA 3)) 60
  (tr.length - 1, (tr.map fun t => (abstractT t).render).take 8)
#eval (findLoopM (.app (.app (.app .S (.app (.app .C (.app .C .A)) (.app .C .A))) (.app .C (.app (.app .C (.app .C .A)) (.app .C .A)))) (.app .C .A)) 3 0 200 2000 60).map fun l => (l.dA, l.i, l.period, l.junk, l.earlier.render, l.later.render)
-- the exact peel loop is still found (junk = 0)
#eval (findLoopM (.app (.app .A .D) .D) 3 0 100 600 60).map fun l => (l.dA, l.i, l.period, l.junk)

-- #eval censusG 4 400 1500 false   (done: probes/stage365_growth_census.out)
-- #eval censusG 5 300 1500 true   (done: probes/stage365_growth_census_5leaves.out)
#eval censusG 5 900 3000 true
