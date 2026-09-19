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

#eval search 4 80 800 8
#eval search 5 80 800 8
