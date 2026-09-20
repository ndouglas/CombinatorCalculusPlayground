import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 383 probe: POP-AND-PARK. The Stage-381 transcriber preserves the input by copying its
unread tail (S-fires whose argument is the word). The ideal one-step version: arms (β₁, β₂) with
    word(c :: w) β₁ β₂  ⟶*  normal form containing the intact word(w) as an argument,
    with the rest of the normal form depending on the symbol c but NOT on w.
Then a dispatcher can unpark the tail and relaunch; the symbol's effect is in the residue. -/

open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def nfOf (fuel cap : Nat) (t : SCTerm) : Option SCTerm :=
  if fuel = 0 || t.leafCount > cap then none else match scLeft t with | none => some t | some u => nfOf (fuel-1) cap u
def scRender : SCTerm → String
  | .S => "S" | .C => "C"
  | .app t u => match u with | .app _ _ => scRender t ++ " (" ++ scRender u ++ ")" | _ => scRender t ++ " " ++ scRender u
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

/-- Marker: an inert term that never appears in small machinery. -/
def M : SCTerm := .app (.app .S (.app .S .S)) (.app .S .S)      -- S (S S) (S S), 5 leaves, inert

/-- Replace every occurrence of `sub` by `HOLE` (rendered), returning the abstracted term and count. -/
partial def abstractOut (sub : SCTerm) : SCTerm → SCTerm × Nat
  | t => if t == sub then (.S, 1) else   -- stand-in: S (the marker never contains a bare S in this role)
    match t with
    | .app f x => let (f', n) := abstractOut sub f; let (x', m) := abstractOut sub x; (.app f' x', n + m)
    | a => (a, 0)

/-- Does the normal form of `word(c::w) b1 b2` contain word(w) exactly once, and is the abstracted
shape independent of w? Returns the shapes for c = σ₁ and c = σ₂. -/
def popPark (b1 b2 : SCTerm) (fuel cap : Nat) : Option (SCTerm × SCTerm) := Id.run do
  let tailsW : List (List Bool) := [[], [false], [true], [false, true], [true, false], [true, true]]
  let mut shapeF : Option SCTerm := none
  let mut shapeT : Option SCTerm := none
  for c in [false, true] do
    for w in tailsW do
      match nfOf fuel cap (.app (.app (scWord M (c :: w)) b1) b2) with
      | none => return none
      | some r =>
        let (sh, n) := abstractOut (scWord M w) r
        if n != 1 then return none
        -- the abstracted shape must not still contain the marker (i.e. no other word pieces)
        if (abstractOut M sh).2 != 0 then return none
        if c == false then
          match shapeF with
          | none => shapeF := some sh
          | some s => if s != sh then return none
        else
          match shapeT with
          | none => shapeT := some sh
          | some s => if s != sh then return none
  match shapeF, shapeT with
  | some f, some t => return some (f, t)
  | _, _ => return none

def search (maxN fuel cap : Nat) : IO Unit := do
  let tbl := genTerms maxN
  let terms := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let mut total := 0
  let mut hits : List (SCTerm × SCTerm × SCTerm × SCTerm) := []
  for b1 in terms do
    for b2 in terms do
      total := total + 1
      match popPark b1 b2 fuel cap with
      | some (f, t) => hits := (b1, b2, f, t) :: hits
      | none => pure ()
  IO.println s!"POP-AND-PARK (arms ≤ {maxN} leaves): {total} pairs; park the tail intact with a w-independent residue: {hits.length}"
  let informative := hits.filter fun (_, _, f, t) => f != t
  IO.println s!"  of which the residue DIFFERS by symbol (a read): {informative.length}"
  for (b1, b2, f, t) in informative.reverse.take 25 do
    IO.println s!"      ({scRender b1}, {scRender b2})   σ₁ ⇒ {scRender f}   σ₂ ⇒ {scRender t}      (S = the parked tail)"
  IO.println "  symbol-blind parkers (first 10):"
  for (b1, b2, f, _) in (hits.filter fun (_, _, f, t) => f == t).reverse.take 10 do
    IO.println s!"      ({scRender b1}, {scRender b2})   ⇒ {scRender f}"

#eval search 4 200 3000
#eval search 5 200 3000
