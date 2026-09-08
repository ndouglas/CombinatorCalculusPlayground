import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 361 probe, part 2: THE TRANSFER SEARCH.
Layout: counter A at the head (the only position a counter is operated on under leftmost),
machinery M on the spine, counter B further right. Does B ever gain a layer? -/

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

def D : SCTerm := scDup
def CC : SCTerm := .app .C .C
def baseA : SCTerm := .app (.app .C (.app (.app .C .C) .C)) (.app (.app .C .C) .C)
def baseB : SCTerm := .app (.app .C (.app (.app .C .C) .S)) (.app (.app .C .C) .S)
def numA : Nat → SCTerm | 0 => baseA | k+1 => .app CC (numA k)
def numB : Nat → SCTerm | 0 => baseB | k+1 => .app CC (numB k)

def towerOver (b : SCTerm) : SCTerm → Option Nat
  | .app (.app .C .C) u => (towerOver b u).map (· + 1)
  | t => if t == b then some 0 else none

/-- (A heights, B heights) of maximal towers. -/
partial def heights (t : SCTerm) : List Nat × List Nat :=
  match towerOver baseA t with
  | some k => ([k], [])
  | none =>
    match towerOver baseB t with
    | some k => ([], [k])
    | none =>
      match t with
      | .app f x => let (af, bf) := heights f; let (ax, bx) := heights x; (af ++ ax, bf ++ bx)
      | _ => ([], [])

-- ## Sequential composition facts: the D D driver rides past a second counter.
def spine (h : SCTerm) (args : List SCTerm) : SCTerm := args.foldl .app h

#eval (List.range 4).map fun a =>                   -- N_{a+1} D D N_b ⟶⁷ N_a D D N_b ?
  let t := spine (numA (a+1)) [D, D, numB 2]
  let tr := scLeftTrace 1000 t 7
  (a+1, tr.getLastD .S == spine (numA a) [D, D, numB 2])
#eval let tr := scLeftTrace 1000 (spine baseA [D, D, numB 2]) 16   -- base D D N_b ⟶¹⁶ base N_b ?
  (tr.length - 1, tr.getLastD .S == spine baseA [numB 2], scRender (tr.getLastD .S))
#eval (List.range 4).map fun b =>                   -- what does base N_b do? (the dispatch)
  let tr := scLeftTrace 1000 (spine baseA [numB b]) 40
  (b, tr.length - 1, heights (tr.getLastD .S), scRender (tr.getLastD .S))
-- Member-held pair under leftmost: the order of counter events (starvation, not lockstep).
#eval let t := .app (.app .S (spine (numA 2) [D, D])) (spine (numB 2) [D, D])
  let tr := scLeftTrace 1000 t 200
  let hs := tr.map heights
  (tr.length - 1, (hs.foldl (fun (acc : List (List Nat × List Nat)) h => if acc.head? == some h then acc else h :: acc) []).reverse)

-- ## Term enumeration
def genTerms (maxN : Nat) : Array (List SCTerm) := Id.run do
  let mut tbl : Array (List SCTerm) := Array.replicate (maxN + 1) []
  tbl := tbl.set! 1 [.S, .C]
  for n in [2:maxN+1] do
    let mut acc : List SCTerm := []
    for i in [1:n] do
      for l in tbl[i]! do
        for r in tbl[n-i]! do
          acc := .app l r :: acc
    tbl := tbl.set! n acc
  return tbl

/-- A layout: spine members, with `none` marking where B goes. A is always the head. -/
abbrev Layout := List (Option SCTerm)

def Layout.build (l : Layout) (a b : Nat) : SCTerm :=
  spine (numA a) (l.map fun m => m.getD (numB b))

def Layout.render (l : Layout) : String :=
  "A " ++ " ".intercalate (l.map fun m => match m with
    | none => "B"
    | some t => match t with | .app _ _ => "(" ++ scRender t ++ ")" | _ => scRender t)

def grid : List (Nat × Nat) := [(1,1),(2,1),(1,2),(2,2),(3,2),(2,3)]

/-- Classify a layout: over the whole leftmost trace (all grid points), does B ever gain a
layer while A is still present as a unique tower? Returns (kind, fire index at (2,2), residual). -/
structure Hit where
  layout : Layout
  kind : String          -- "transfer" (A-1,B+1) | "B+" (B+1, A unchanged) | "B+any" (B+1, A present)
  fires : List Nat
  stable : Bool          -- the trace END (normal form or fuel) still reads (a-1, b+1) at every grid point
  bKept : Bool           -- weaker: the END reads B = b+1 at every grid point, whatever became of A
  finals : List String   -- rendered final term at (2,2), and its heights
deriving Inhabited

def scanLayout (l : Layout) (fuel cap : Nat) : Option Hit := Id.run do
  let mut best : Option String := none
  let mut fires : List Nat := []
  let mut allGrid := true
  let mut stable := true
  let mut bKept := true
  let mut finals : List String := []
  for (a, b) in grid do
    let tr := scLeftTrace cap (l.build a b) fuel
    let fin := tr.getLastD .S
    let (fa, fb) := heights fin
    if !(fa == [a-1] && fb == [b+1]) then stable := false
    if !(fb == [b+1]) then bKept := false
    if (a, b) == (2, 2) then finals := [scRender fin, s!"{(fa, fb)}", s!"nf={scSucc fin == []}"]
    let mut found : Option (String × Nat) := none
    let mut i := 0
    for t in tr do
      match heights t with
      | ([a'], [b']) =>
        if b' == b + 1 then
          let k := if a' + 1 == a then "transfer" else if a' == a then "B+" else "B+any"
          match found with
          | none => found := some (k, i)
          | some (k0, _) =>
            if k0 == "B+any" && k != "B+any" then found := some (k, i)
            else if k0 == "B+" && k == "transfer" then found := some (k, i)
      | _ => pure ()
      i := i + 1
    match found with
    | none => allGrid := false
    | some (k, fi) =>
      fires := fires ++ [fi]
      best := match best with
        | none => some k
        | some k0 => if k0 == "transfer" && k == "transfer" then some "transfer"
                     else if (k0 == "transfer" || k0 == "B+") && (k == "transfer" || k == "B+") then some "B+"
                     else some "B+any"
  if allGrid then
    match best with
    | some k => return some { layout := l, kind := k, fires := fires, stable := stable, bKept := bKept, finals := finals }
    | none => return none
  else return none

def search (maxSingle maxPair fuel cap : Nat) : IO Unit := do
  let tbl := genTerms (max maxSingle maxPair)
  let mut layouts : List Layout := []
  -- A M B ; A B M ; A M B M' ; A M M' B ; A B M M'
  for n in [1:maxSingle+1] do
    for m in tbl[n]! do
      layouts := [some m, none] :: [none, some m] :: layouts
  for n in [2:maxPair+1] do
    for i in [1:n] do
      for m1 in tbl[i]! do
        for m2 in tbl[n-i]! do
          layouts := [some m1, none, some m2] :: [some m1, some m2, none] :: [none, some m1, some m2] :: layouts
  IO.println s!"layouts: {layouts.length}"
  let mut hits : Array Hit := #[]
  for l in layouts do
    match scanLayout l fuel cap with
    | some h => hits := hits.push h
    | none => pure ()
  let count (k : String) := hits.filter (·.kind == k) |>.size
  IO.println s!"hits: transfer={count "transfer"}  B+={count "B+"}  B+any={count "B+any"}"
  let stableHits := hits.filter (·.stable)
  IO.println s!"STABLE hits (end state still (a-1,b+1) on the whole grid): {stableHits.size}"
  for h in stableHits.toList.take 60 do
    IO.println s!"  {h.layout.render}   fires={h.fires}   final(2,2)={h.finals}"
  let kept := hits.filter (·.bKept)
  IO.println s!"B-KEPT hits (end state reads B = b+1 on the whole grid, any A): {kept.size}"
  for h in kept.toList.take 60 do
    IO.println s!"  {h.layout.render}   fires={h.fires}   final(2,2)={h.finals}"
  IO.println "-- unstable transfer hits: final states at (2,2) (first 40):"
  for h in (hits.filter (fun h => h.kind == "transfer" && !h.stable)).toList.take 40 do
    IO.println s!"  {h.layout.render}   fires={h.fires}   final(2,2)={h.finals}"

#eval search 7 6 120 800
