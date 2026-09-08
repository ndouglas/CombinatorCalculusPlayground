import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 361 probe: forced two-counter step.
Reuses the repo's `scSucc` (root, then left, then right ⟹ head = leftmost-outermost). -/

open SCTerm

def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?

/-- Leftmost trace: t, then up to n successors (stops at normal form or leaf cap). -/
partial def scLeftTrace (cap : Nat) : SCTerm → Nat → List SCTerm
  | t, 0 => [t]
  | t, n + 1 =>
    if t.leafCount > cap then [t] else
    match scLeft t with
    | none => [t]
    | some u => t :: scLeftTrace cap u n

def scLast (l : List SCTerm) (d : SCTerm) : SCTerm := l.getLastD d

def scRender : SCTerm → String
  | .S => "S"
  | .C => "C"
  | .app t u =>
    match u with
    | .app _ _ => scRender t ++ " (" ++ scRender u ++ ")"
    | _ => scRender t ++ " " ++ scRender u

-- ## Stage 360 gadgets
def D : SCTerm := scDup                                   -- S (C C) (C C)
def CC : SCTerm := .app .C .C
def base : SCTerm := .app (.app .C (.app (.app .C .C) .C)) (.app (.app .C .C) .C)  -- C (C C C) (C C C)
def num : Nat → SCTerm
  | 0 => base
  | k + 1 => .app CC (num k)
def inc : SCTerm := .app (.app .C CC) .C                  -- C (C C) C

-- Verify Stage 360 claims under leftmost reduction.
#eval (List.range 6).map fun k =>
  let tr := scLeftTrace 1000 (.app inc (num k)) 10
  (k, tr.length - 1, scLast tr .S == num (k+1))
#eval (List.range 8).map fun k =>            -- peel: N_k D D ⟶⁷ N_{k-1} D D ?
  let t := app (app (num (k+1)) D) D
  let tr := scLeftTrace 1000 t 7
  (k+1, scLast tr .S == app (app (num k) D) D)
#eval (List.range 8).map fun k =>            -- collect: N_k D D ⟶* fixed residue?
  let t := app (app (num k) D) D
  let tr := scLeftTrace 1000 t 400
  let nf := scLast tr .S
  (k, tr.length - 1, nf.leafCount, scRender nf)

-- ## Tower detection, by identity (two distinct bases)
def baseA : SCTerm := base
def baseB : SCTerm := .app (.app .C (.app (.app .C .C) .S)) (.app (.app .C .C) .S)  -- C (C C S) (C C S)
def numA : Nat → SCTerm | 0 => baseA | k+1 => .app CC (numA k)
def numB : Nat → SCTerm | 0 => baseB | k+1 => .app CC (numB k)
#guard scSucc baseB = []

/-- `(C C)^k b` for a given base b. -/
def towerOver (b : SCTerm) : SCTerm → Option Nat
  | .app (.app .C .C) u => (towerOver b u).map (· + 1)
  | t => if t == b then some 0 else none

inductive H : Type
  | S | C | A | B
  | app : H → H → H
deriving Repr, BEq, Inhabited

def H.fill (a b : SCTerm) : H → SCTerm
  | .S => .S | .C => .C | .A => a | .B => b
  | .app f x => .app (f.fill a b) (x.fill a b)

def H.render : H → String
  | .S => "S" | .C => "C" | .A => "A" | .B => "B"
  | .app t u =>
    match u with
    | .app _ _ => H.render t ++ " (" ++ H.render u ++ ")"
    | _ => H.render t ++ " " ++ H.render u

/-- Abstract a term: maximal A-towers become hole A, B-towers hole B; return the
context and the lists of tower heights met (A list, B list). -/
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

/-- gen[n][a][b]: contexts with n leaves, a copies of A, b copies of B (a,b ≤ 1). -/
def genTable (maxN : Nat) : Array (Array (Array (List H))) := Id.run do
  let mut tbl : Array (Array (Array (List H))) := Array.replicate (maxN + 1) (Array.replicate 2 (Array.replicate 2 []))
  tbl := tbl.set! 1 #[#[[H.S, H.C], [H.B]], #[[H.A], []]]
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

-- ## Events
/-- A change of counter state along the trace. `ctx` is the residual context at that state. -/
structure Ev where
  fire : Nat
  aH : List Nat      -- heights of A-towers present (normally one)
  bH : List Nat
  ctx : H
deriving Repr, BEq, Inhabited

def Ev.kind (a b : Nat) (e : Ev) : String :=
  match e.aH, e.bH with
  | [a'], [b'] =>
    if b' == b && a' == a+1 then "A+" else if b' == b && a'+1 == a then "A-"
    else if a' == a && b' == b+1 then "B+" else if a' == a && b'+1 == b then "B-"
    else if a' == a || b' == b then "jump" else "lock"
  | as, bs => if as.length + bs.length > 2 then "dup" else "lost"

/-- Every counter-state change along the leftmost trace (first `maxEv` of them). -/
def events (ctx : H) (a b : Nat) (fuel cap maxEv : Nat) : List Ev :=
  let tr := scLeftTrace cap (ctx.fill (numA a) (numB b)) fuel
  let rec go : List SCTerm → List Nat × List Nat → Nat → Nat → List Ev
    | [], _, _, _ => []
    | _, _, _, 0 => []
    | t :: rest, prev, i, k =>
      let (h, as, bs) := abstract t
      if (as, bs) == prev then go rest prev (i+1) k
      else { fire := i, aH := as, bH := bs, ctx := h } :: go rest (as, bs) (i+1) (k-1)
  go tr ([a], [b]) 0 maxEv

def grid : List (Nat × Nat) := [(1,2),(2,1),(2,3),(3,2),(1,3),(3,1),(2,2),(3,3)]

/-- The first event is *uniform* if its kind and residual context agree over the grid. -/
def firstUniform (ctx : H) (fuel cap : Nat) : Option (String × H × List Nat) :=
  let firsts := grid.map fun (a,b) => (events ctx a b fuel cap 1).head?
  match firsts.head! with
  | none => none
  | some e0 =>
    let k0 := e0.kind 1 2
    let ok := (grid.zip firsts).all fun ((a,b), e) =>
      match e with
      | some e => e.kind a b == k0 && e.ctx == e0.ctx
      | none => false
    if ok then some (k0, e0.ctx, (firsts.filterMap id).map (·.fire)) else none

/-- Full uniform event chain for one context: keep going while events stay uniform. -/
def uniformChain (ctx : H) (fuel cap maxEv : Nat) : List (String × H) :=
  let evss := grid.map fun (a,b) => (events ctx a b fuel cap maxEv, a, b)
  let n := (evss.map fun (es,_,_) => es.length).foldl min 1000
  (List.range n).filterMap fun i =>
    let col := evss.map fun (es, a, b) => let e := es[i]!; (e.kind a b, e.ctx)
    let c0 := col.head!
    if col.all (· == c0) then some c0 else none

def census (maxN fuel cap : Nat) : IO Unit := do
  let tbl := genTable maxN
  let mut hist : List (String × Nat) := []
  let mut total := 0
  let mut nonUniform := 0
  let mut singles : List (H × String × H) := []
  for n in [2:maxN+1] do
    for ctx in tbl[n]![1]![1]! do
      total := total + 1
      match firstUniform ctx fuel cap with
      | none => nonUniform := nonUniform + 1
      | some (k, h, _) =>
        hist := match hist.lookup k with
          | some c => (k, c+1) :: hist.filter (·.1 != k)
          | none => (k, 1) :: hist
        if k == "A+" || k == "A-" || k == "B+" || k == "B-" then singles := (ctx, k, h) :: singles
  IO.println s!"contexts (≤{maxN} leaves): {total}; non-uniform or eventless first event: {nonUniform}"
  for (k,c) in hist do IO.println s!"  uniform {k}: {c}"
  IO.println s!"uniform single-counter first events: {singles.length}"
  -- Of these, which chains ever touch BOTH counters with single-counter uniform events?
  let mut both : List (H × List (String × H)) := []
  let mut aOnly := 0
  let mut bOnly := 0
  for (ctx, _, _) in singles do
    let ch := uniformChain ctx fuel cap 12
    let ks := ch.map (·.1)
    let hasA := ks.any fun k => k == "A+" || k == "A-"
    let hasB := ks.any fun k => k == "B+" || k == "B-"
    if hasA && hasB then both := (ctx, ch) :: both
    else if hasA then aOnly := aOnly + 1 else bOnly := bOnly + 1
  IO.println s!"  chains with single-counter events on A only: {aOnly}, on B only: {bOnly}, on BOTH: {both.length}"
  for (ctx, ch) in both.reverse.take 60 do
    IO.println s!"  {ctx.render}"
    for (k,h) in ch do IO.println s!"      {k}  →  {h.render}"
  IO.println "sample uniform single movers (first 25):"
  for (ctx, k, h) in singles.reverse.take 25 do
    IO.println s!"  {ctx.render}  {k}  →  {h.render}"

#eval census 6 80 600
