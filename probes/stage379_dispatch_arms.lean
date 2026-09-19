import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 379 probe: PERSISTENT DISPATCHING ARMS (fork B, the normalization fork).
A word `scWord E w` at the head with two arms pops its first symbol and fires the arm the symbol
selects (`scWord_step_false/true`). `scRun_step` shows the pair `D D` persists across any symbol
with zero junk — but discards the symbol. A queue machine needs arms that DIFFER by symbol, act,
and then re-mint both arms and relaunch on the rest; on the normalization fork trailing junk
is free. Search: pairs (β₁, β₂) with, for both symbols c and two test words,
    scWord E (c :: w) β₁ β₂  ⟶*_leftmost  scWord E w β₁ β₂ · j₁ … j_k        (k ≥ 0 junk)
and record the junk left by each symbol — a symbol-dependent residue is a WRITE. -/

open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def scLeftTrace (cap : Nat) : SCTerm → Nat → List SCTerm
  | t, 0 => [t]
  | t, n + 1 => if t.leafCount > cap then [t] else
    match scLeft t with | none => [t] | some u => t :: scLeftTrace cap u n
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

def spineArgs : SCTerm → SCTerm × List SCTerm
  | .app f x => let (h, as) := spineArgs f; (h, as ++ [x])
  | t => (t, [])

def E : SCTerm := .app .S .S          -- inert end marker

/-- Does the trace from `word(c::w) β₁ β₂` reach a state whose spine is `word(w) β₁ β₂ j…`?
Returns the fire index and the junk list. -/
def relaunch (b1 b2 : SCTerm) (c : Bool) (w : List Bool) (fuel cap : Nat) : Option (Nat × List SCTerm) := Id.run do
  let start := SCTerm.app (.app (scWord E (c :: w)) b1) b2
  let target := SCTerm.app (.app (scWord E w) b1) b2
  let (tgtH, tgtArgs) := spineArgs target
  let tr := scLeftTrace cap start fuel
  let mut i := 0
  for t in tr do
    if i > 0 then
      let (h, as) := spineArgs t
      if h == tgtH && as.length ≥ tgtArgs.length && as.take tgtArgs.length == tgtArgs then
        return some (i, as.drop tgtArgs.length)
    i := i + 1
  return none

structure Hit where
  b1 : SCTerm
  b2 : SCTerm
  junkF : List SCTerm     -- junk left by a false-symbol step (at word [false, true])
  junkT : List SCTerm     -- junk left by a true-symbol step (at word [true, false])
  firesF : Nat
  firesT : Nat

def search (maxN fuel cap : Nat) : IO Unit := do
  let tbl := genTerms maxN
  let terms := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let mut total := 0
  let mut hits : List Hit := []
  for b1 in terms do
    for b2 in terms do
      total := total + 1
      -- both symbols, two words each (so the relaunch is not an accident of one tail)
      match relaunch b1 b2 false [true] fuel cap, relaunch b1 b2 false [false, true] fuel cap,
            relaunch b1 b2 true [false] fuel cap, relaunch b1 b2 true [true, false] fuel cap with
      | some (nF, jF), some (_, jF'), some (nT, jT), some (_, jT') =>
        if jF == jF' && jT == jT' then
          hits := { b1 := b1, b2 := b2, junkF := jF, junkT := jT, firesF := nF, firesT := nT } :: hits
      | _, _, _, _ => pure ()
  IO.println s!"PERSISTENT DISPATCHING ARMS (arms ≤ {maxN} leaves): {total} pairs, persistent for both symbols: {hits.length}"
  let clean := hits.filter fun h => h.junkF.isEmpty && h.junkT.isEmpty
  let writing := hits.filter fun h => h.junkF != h.junkT
  IO.println s!"  zero-junk (like D D): {clean.length};  symbol-dependent junk (a WRITE): {writing.length}"
  IO.println "  zero-junk pairs:"
  for h in clean.reverse.take 20 do
    IO.println s!"      ({scRender h.b1}, {scRender h.b2})   fires F/T = {h.firesF}/{h.firesT}"
  IO.println "  writing pairs (junk differs by symbol):"
  for h in writing.reverse.take 30 do
    IO.println s!"      ({scRender h.b1}, {scRender h.b2})   F-junk {h.junkF.map scRender}   T-junk {h.junkT.map scRender}   fires {h.firesF}/{h.firesT}"
  IO.println "  other persistent pairs (same junk both symbols, non-empty):"
  for h in (hits.filter fun h => !h.junkF.isEmpty && h.junkF == h.junkT).reverse.take 15 do
    IO.println s!"      ({scRender h.b1}, {scRender h.b2})   junk {h.junkF.map scRender}   fires {h.firesF}/{h.firesT}"

-- sanity: D D persists with zero junk on both symbols
#eval (relaunch scDup scDup false [true] 40 500, relaunch scDup scDup true [false] 40 500).1.map (·.1)
#eval (relaunch scDup scDup false [true] 40 500, relaunch scDup scDup true [false] 40 500).2.map (·.1)

-- (done: ≤4: 0 of 10,404; ≤5: 1 of 302,500 — D D itself)
-- #eval search 4 80 800
-- #eval search 5 80 800

/-- One arm fixed to `D`, the other ranging: `(β, D)` and `(D, β)`. -/
def searchWithD (maxN fuel cap : Nat) : IO Unit := do
  let tbl := genTerms maxN
  let terms := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let mut total := 0
  let mut hits : List Hit := []
  for b in terms do
    for (b1, b2) in [(b, scDup), (scDup, b)] do
      total := total + 1
      match relaunch b1 b2 false [true] fuel cap, relaunch b1 b2 false [false, true] fuel cap,
            relaunch b1 b2 true [false] fuel cap, relaunch b1 b2 true [true, false] fuel cap with
      | some (nF, jF), some (_, jF'), some (nT, jT), some (_, jT') =>
        if jF == jF' && jT == jT' then
          hits := { b1 := b1, b2 := b2, junkF := jF, junkT := jT, firesF := nF, firesT := nT } :: hits
      | _, _, _, _ => pure ()
  IO.println s!"ONE ARM IS D (other arm ≤ {maxN} leaves): {total} pairs, persistent for both symbols: {hits.length}"
  for h in hits.reverse.take 30 do
    IO.println s!"      ({scRender h.b1}, {scRender h.b2})   F-junk {h.junkF.map scRender}   T-junk {h.junkT.map scRender}   fires {h.firesF}/{h.firesT}"

#eval searchWithD 7 100 1000
