import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 380 probe: ARM-PAIR AUTOMATA (fork B). A word at the head with arms (β₁, β₂) pops a
symbol and leaves the rest at the head with a NEW arm pair (plus trailing junk): with (D, X) a
σ₁-cell gives `rest X X`, a σ₂-cell gives `X D rest ⟶ …`. So the arm pair is a CONTROL STATE
and the word is the input tape. Search: seed pairs whose orbit under both symbols closes into a
finite set of ≥ 2 distinct pairs — a finite automaton reading the word, junk allowed. -/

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
    if a == a' && b == b' && j == j' && !hasSub a E && !hasSub b E then some (a, b, j) else none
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

def search (maxN fuel cap maxStates : Nat) : IO Unit := do
  let tbl := genTerms maxN
  let terms := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let mut total := 0
  let mut closed : List ((SCTerm × SCTerm) × List (SCTerm × SCTerm) × Nat) := []
  for b1 in terms do
    for b2 in terms do
      total := total + 1
      match orbit b1 b2 fuel cap maxStates with
      | some (st, j) => if st.length ≥ 2 then closed := ((b1, b2), st, j) :: closed
      | none => pure ()
  IO.println s!"ARM-PAIR AUTOMATA (arms ≤ {maxN} leaves, ≤ {maxStates} states): {total} seeds; closed orbits with ≥ 2 states: {closed.length}"
  let hist := (closed.map fun (_, st, _) => st.length).foldl (fun (m : List (Nat × Nat)) k => match m.lookup k with | some c => (k, c+1) :: m.filter (·.1 != k) | none => (k, 1) :: m) []
  for (k, c) in hist do IO.println s!"  {k} states: {c} seeds"
  for ((b1, b2), st, j) in closed.reverse.take 25 do
    IO.println s!"      seed ({scRender b1}, {scRender b2})  states {st.length}  junk-in-orbit {j}"
    for (p, q) in st.reverse.take 6 do IO.println s!"           ({scRender p}, {scRender q})"

-- sanity: (D, D) is a 1-state automaton; (D, C C) should transition
#eval (orbit scDup scDup 60 800 8).map fun (st, j) => (st.length, j)
#eval (step scDup (.app .C .C) false 60 800).map fun (a, b, j) => (scRender a, scRender b, j)
#eval (step scDup (.app .C .C) true 60 800).map fun (a, b, j) => (scRender a, scRender b, j)

-- (done: ≤4: 0/10,404; ≤5: 0/302,500)
-- #eval search 4 80 800 8
-- #eval search 5 80 800 8

-- ## Macro arms: built from the driver alphabet, paired with D and with themselves
def cc : SCTerm := .app .C .C
def cC : SCTerm := .app .C cc
def mkS (p q : SCTerm) : SCTerm := .app (.app .S p) q
def atoms : List SCTerm := [.S, .C, cc, .app cc .C, scDup, mkS .C cc, mkS cc .C, mkS cC cc, mkS cc cC, mkS .C .C, mkS cC .C, scIncG, .app .C cC, scTowerBase, mkS .S cc, mkS (.app .S .C) .C]

def genMacro (maxN : Nat) : Array (List SCTerm) := Id.run do
  let mut tbl : Array (List SCTerm) := Array.replicate (maxN + 1) []
  tbl := tbl.set! 1 atoms
  for n in [2:maxN+1] do
    let mut acc : List SCTerm := []
    for i in [1:n] do
      for l in tbl[i]! do
        for r in tbl[n-i]! do
          acc := .app l r :: acc
    tbl := tbl.set! n acc
  return tbl

def searchMacro (maxN fuel cap maxStates : Nat) : IO Unit := do
  let tbl := genMacro maxN
  let terms := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let mut total := 0
  let mut closed : List ((SCTerm × SCTerm) × List (SCTerm × SCTerm) × Nat) := []
  for b in terms do
    for (b1, b2) in [(b, scDup), (scDup, b), (b, b), (b, cc), (cc, b)] do
      total := total + 1
      match orbit b1 b2 fuel cap maxStates with
      | some (st, j) => if st.length ≥ 2 then closed := ((b1, b2), st, j) :: closed
      | none => pure ()
  IO.println s!"MACRO ARM-PAIR AUTOMATA (arms ≤ {maxN} macro leaves over {atoms.length} atoms, paired with D / self / C C): {total} seeds; closed orbits with ≥ 2 states: {closed.length}"
  for ((b1, b2), st, j) in closed.reverse.take 25 do
    IO.println s!"      seed ({scRender b1}, {scRender b2})  states {st.length}  junk-in-orbit {j}"
    for (p, q) in st.reverse.take 6 do IO.println s!"           ({scRender p}, {scRender q})"

-- (done: 99 closed orbits — now classify them)
-- #eval searchMacro 3 120 1500 8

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

def classifyOrbits (maxN fuel cap maxStates : Nat) : IO Unit := do
  let tbl := genMacro maxN
  let terms := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let mut strong : List ((SCTerm × SCTerm) × List ((SCTerm × SCTerm) × Option (SCTerm × SCTerm) × Option (SCTerm × SCTerm))) := []
  let mut weak := 0
  for b in terms do
    for (b1, b2) in [(b, scDup), (scDup, b), (b, b), (b, cc), (cc, b)] do
      match table b1 b2 fuel cap maxStates with
      | some (tr, sc) =>
        if tr.length ≥ 2 then
          if sc then strong := ((b1, b2), tr) :: strong else weak := weak + 1
      | none => pure ()
  IO.println s!"CLASSIFIED: strongly connected multi-state orbits {strong.length}; orbits with a sink (forget) {weak}"
  for ((b1, b2), tr) in strong.reverse.take 12 do
    IO.println s!"   seed ({scRender b1}, {scRender b2})"
    for (src, t0, t1) in tr.reverse do
      let r (o : Option (SCTerm × SCTerm)) : String := match o with | some (a, b) => s!"({scRender a}, {scRender b})" | none => "-"
      IO.println s!"        ({scRender src.1}, {scRender src.2})  --σ₁-->  {r t0}   --σ₂-->  {r t1}"
  -- and show two sink examples for the record
  IO.println "   sink examples:"
  let mut shown := 0
  for b in terms do
    if shown < 2 then
      match table b scDup fuel cap maxStates with
      | some (tr, false) =>
        if tr.length ≥ 2 then
          shown := shown + 1
          IO.println s!"   seed ({scRender b}, D)"
          for (src, t0, t1) in tr.reverse do
            let r (o : Option (SCTerm × SCTerm)) : String := match o with | some (a, b) => s!"({scRender a}, {scRender b})" | none => "-"
            IO.println s!"        ({scRender src.1}, {scRender src.2})  --σ₁-->  {r t0}   --σ₂-->  {r t1}"
      | _ => pure ()

#eval classifyOrbits 3 120 1500 8
