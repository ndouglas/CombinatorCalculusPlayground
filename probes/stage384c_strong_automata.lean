import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 384c probe: STRONGLY CONNECTED ARM AUTOMATA with the countdown arms as partners. Reuses the Stage 380 detector (two tails, no marker in arms, trailing junk allowed) with a direct leftmost step. Seeds: (X, A i), (A i, X), (X, D), (D, X) for X ≤ 7 leaves, and X ≤ 3 macro leaves over the Stage 384 alphabet {P, K, D, C, C C, C P, C K, A0, A1, A2}. Report any orbit that closes (≤ 12 states) and is strongly connected — the persistent multi-state reader for BOTH symbols. Originally: A word at the head with arms (β₁, β₂) pops a
symbol and leaves the rest at the head with a NEW arm pair (plus trailing junk): with (D, X) a
σ₁-cell gives `rest X X`, a σ₂-cell gives `X D rest ⟶ …`. So the arm pair is a CONTROL STATE
and the word is the input tape. Search: seed pairs whose orbit under both symbols closes into a
finite set of ≥ 2 distinct pairs — a finite automaton reading the word, junk allowed. -/

open SCTerm
partial def scLm : SCTerm → Option SCTerm
  | .app (.app (.app .S f) g) x => some (.app (.app f x) (.app g x))
  | .app (.app (.app .C x) y) z => some (.app (.app x z) y)
  | .app f x => match scLm f with
      | some f' => some (.app f' x)
      | none => (scLm x).map (.app f ·)
  | _ => none
def scLeft (t : SCTerm) : Option SCTerm := scLm t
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

/-- Marker end and two probe tails: a transition counts only if it is the SAME under both tails
and the new arms do not contain the marker (arms that swallow the word are not control states). -/
def E : SCTerm := .app .S .S
def tail1 : List Bool := [false, true]
def tail2 : List Bool := [true, false, false]
partial def hasSub (t sub : SCTerm) : Bool :=
  t == sub || match t with | .app f x => hasSub f sub || hasSub x sub | _ => false

/-- One transition: pop symbol `c` with arms (b1, b2); return the new arm pair (and junk) if the
trace reaches a state `word(tail) b1' b2' junk…`. -/
def stepTail (tail : List Bool) (b1 b2 : SCTerm) (c : Bool) (fuel cap : Nat) : Option (SCTerm × SCTerm × Nat) := Id.run do
  let start := SCTerm.app (.app (scWord E (c :: tail)) b1) b2
  let (rh, rargs) := spineArgs (scWord E tail)
  let k := rargs.length
  let tr := scLeftTrace cap start fuel
  let mut i := 0
  for t in tr do
    if i > 0 then
      let (h, as) := spineArgs t
      if h == rh && as.length ≥ k + 2 && as.take k == rargs then
        return some (as.getD k .S, as.getD (k+1) .S, as.length - k - 2)
    i := i + 1
  return none

def step (b1 b2 : SCTerm) (c : Bool) (fuel cap : Nat) : Option (SCTerm × SCTerm × Nat) :=
  match stepTail tail1 b1 b2 c fuel cap, stepTail tail2 b1 b2 c fuel cap with
  | some (a, b, j), some (a', b', j') =>
    if a == a' && b == b' && j == j' then some (a, b, j) else none  -- (rerun: marker check dropped; two tails suffice)
  | _, _ => none

/-- Explore the orbit of a seed pair under both symbols; return the state set if it closes
within `maxStates`, else none. -/
partial def orbit (b1 b2 : SCTerm) (fuel cap maxStates : Nat) : Option (List (SCTerm × SCTerm) × Nat) := Id.run do
  let mut seen : List (SCTerm × SCTerm) := [(b1, b2)]
  let mut frontier : List (SCTerm × SCTerm) := [(b1, b2)]
  let mut junkTotal := 0
  while !frontier.isEmpty do
    let (p1, p2) := frontier.headD (.S, .S)
    frontier := frontier.tail
    for c in [false, true] do
      match step p1 p2 c fuel cap with
      | none => return none
      | some (q1, q2, j) =>
        junkTotal := junkTotal + j
        if !(seen.contains (q1, q2)) then
          if seen.length ≥ maxStates then return none
          seen := (q1, q2) :: seen
          frontier := (q1, q2) :: frontier
  return some (seen, junkTotal)

/-- Transition table of a closed orbit, and whether it is STRONGLY CONNECTED (every state can
return to the seed): an orbit with an absorbing state forgets. -/
def table (b1 b2 : SCTerm) (fuel cap maxStates : Nat) : Option (List ((SCTerm × SCTerm) × Option (SCTerm × SCTerm) × Option (SCTerm × SCTerm)) × Bool) := Id.run do
  match orbit b1 b2 fuel cap maxStates with
  | none => return none
  | some (st, _) =>
    let tr := st.map fun (p, q) =>
      ((p, q), (step p q false fuel cap).map (fun (a, b, _) => (a, b)), (step p q true fuel cap).map (fun (a, b, _) => (a, b)))
    -- strong connectivity: from every state, can we reach the seed?
    let reachSeed (start : SCTerm × SCTerm) : Bool := Id.run do
      let mut seen : List (SCTerm × SCTerm) := [start]
      let mut fr : List (SCTerm × SCTerm) := [start]
      let mut ok := false
      while !fr.isEmpty do
        let x := fr.headD (.S, .S)
        fr := fr.tail
        if x == (b1, b2) then ok := true
        for (src, t0, t1) in tr do
          if src == x then
            for nx in [t0, t1] do
              match nx with
              | some y => if !(seen.contains y) then seen := y :: seen; fr := y :: fr
              | none => pure ()
      return ok
    let sc := st.all reachSeed
    return some (tr, sc)


def millP : SCTerm := .app (.app .S (.app (.app .C .S) (.app .C .C))) .C
def atoms384 : List SCTerm := [millP, scMillK, scDup, .C, .app .C .C, .app .C millP, .app .C scMillK, scCountArm 0, scCountArm 1, scCountArm 2]
def genOver (atomsL : List SCTerm) (maxN : Nat) : Array (List SCTerm) := Id.run do
  let mut tbl : Array (List SCTerm) := Array.replicate (maxN + 1) []
  tbl := tbl.set! 1 atomsL
  for n in [2:maxN+1] do
    let mut acc : List SCTerm := []
    for i in [1:n] do
      for l in tbl[i]! do
        for r in tbl[n-i]! do
          acc := .app l r :: acc
    tbl := tbl.set! n acc
  return tbl

def partners : List SCTerm := [scDup, scCountArm 1, scCountArm 2]

def classifySeeds (label : String) (xs : List SCTerm) (fuel cap maxStates : Nat) : IO Unit := do
  let mut total := 0
  let mut closedN := 0
  let mut weak := 0
  let mut strong : List ((SCTerm × SCTerm) × List ((SCTerm × SCTerm) × Option (SCTerm × SCTerm) × Option (SCTerm × SCTerm))) := []
  let mut sizes : List (Nat × Nat) := []
  for x in xs do
    for p in partners do
      for (b1, b2) in [(x, p), (p, x)] do
        total := total + 1
        match table b1 b2 fuel cap maxStates with
        | some (tr, sc) =>
          closedN := closedN + 1
          if tr.length ≥ 2 then
            sizes := match sizes.lookup tr.length with
              | some c => (tr.length, c+1) :: sizes.filter (·.1 != tr.length)
              | none => (tr.length, 1) :: sizes
            if sc then strong := ((b1, b2), tr) :: strong else weak := weak + 1
        | none => pure ()
  IO.println s!"{label}: {total} seeds; closed orbits {closedN}; multi-state with a sink {weak}; STRONGLY CONNECTED multi-state {strong.length}"
  for (k, c) in sizes do IO.println s!"    {k} states: {c} seeds"
  for ((b1, b2), tr) in strong.reverse.take 12 do
    IO.println s!"   seed ({scRender b1}, {scRender b2})"
    for (src, t0, t1) in tr.reverse do
      let r (o : Option (SCTerm × SCTerm)) : String := match o with | some (a, b) => s!"({scRender a}, {scRender b})" | none => "-"
      IO.println s!"        ({scRender src.1}, {scRender src.2})  --σ₁-->  {r t0}   --σ₂-->  {r t1}"

-- sanity: the countdown table
#eval (table (scCountArm 2) (scCountArm 2) 120 1500 12).map fun (tr, sc) => (tr.length, sc)

def run : IO Unit := do
  let mac := genOver atoms384 3
  classifySeeds "MACRO X ≤ 3 over the Stage 384 alphabet" ((List.range 4).flatMap fun n => mac[n]!) 200 2500 12
  let tbl := genTerms 7
  classifySeeds "X ≤ 6 leaves" ((List.range 7).flatMap fun n => tbl[n]!) 150 2000 12
  classifySeeds "X = 7 leaves" tbl[7]! 150 2000 12

#eval run
