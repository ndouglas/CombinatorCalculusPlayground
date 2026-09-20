import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 385 probe: THE REVERSAL STEP — control in the word. The relaunch law (Stage 384) closed
arms-as-control; fork B's state must live in the words. The gadget: with a back stack `V` as
the third argument, a pop from the front word pushes a cell onto `V`:
    word(c::w) β₁ β₂ V ⟶* word(w) β₁' β₂' V' J⃗     with V' ⊇ V (V' a cell over V, ideally cell_c),
and the arm pair persists (closed orbit under both symbols, junk allowed, marker-free arms).
Search all arm pairs ≤ 5 leaves and macro pairs; report those whose orbit closes with the back
stack growing at every transition. -/

open SCTerm
partial def scLm : SCTerm → Option SCTerm
  | .app (.app (.app .S f) g) x => some (.app (.app f x) (.app g x))
  | .app (.app (.app .C x) y) z => some (.app (.app x z) y)
  | .app f x => match scLm f with
      | some f' => some (.app f' x)
      | none => (scLm x).map (.app f ·)
  | _ => none
partial def scTrace (cap : Nat) : SCTerm → Nat → List SCTerm
  | t, 0 => [t]
  | t, n + 1 => if t.leafCount > cap then [t] else
    match scLm t with | none => [t] | some u => t :: scTrace cap u n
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
partial def hasSub (t sub : SCTerm) : Bool :=
  t == sub || match t with | .app f x => hasSub f sub || hasSub x sub | _ => false

/-- Front marker S; back stack: a fixed inert word over marker S (distinct shape). -/
def E : SCTerm := .S
def V0 : SCTerm := scWord .S [true, false, true]
def tail1 : List Bool := [false, true]
def tail2 : List Bool := [true, false, false]

/-- Shape of the back stack relative to `V`: `V' = ctx[V]` — return the context with `V` replaced by
the atom `S` (so equal shapes compare equal), or none if `V` does not occur exactly once. -/
partial def countSub (t sub : SCTerm) : Nat :=
  if t == sub then 1 else match t with | .app f x => countSub f sub + countSub x sub | _ => 0
partial def ctxOf (t sub : SCTerm) : SCTerm :=
  if t == sub then .S else match t with | .app f x => .app (ctxOf f sub) (ctxOf x sub) | a => a

/-- One transition: from `word(c::tail) b1 b2 V`, the first state `word(tail) b1' b2' V' junk…`
with `V` occurring exactly once in `V'`. Returns arms, back-stack context, junk count. -/
def stepTail (tail : List Bool) (b1 b2 V : SCTerm) (c : Bool) (fuel cap : Nat) :
    Option (SCTerm × SCTerm × SCTerm × Nat) := Id.run do
  let start := SCTerm.app (.app (.app (scWord E (c :: tail)) b1) b2) V
  let (rh, rargs) := spineArgs (scWord E tail)
  let k := rargs.length
  let tr := scTrace cap start fuel
  let mut i := 0
  for t in tr do
    if i > 0 then
      let (h, as) := spineArgs t
      if h == rh && as.length ≥ k + 3 && as.take k == rargs then
        let V' := as.getD (k+2) .S
        if countSub V' V == 1 then
          return some (as.getD k .S, as.getD (k+1) .S, ctxOf V' V, as.length - k - 3)
        else return none
    i := i + 1
  return none

def step (b1 b2 V : SCTerm) (c : Bool) (fuel cap : Nat) : Option (SCTerm × SCTerm × SCTerm × Nat) :=
  match stepTail tail1 b1 b2 V c fuel cap, stepTail tail2 b1 b2 V c fuel cap with
  | some (a, b, cx, j), some (a', b', cx', j') =>
    -- two different tails already reject arms that copy the word (they would differ); the marker
    -- itself is the atom S, which honest arms contain, so it is NOT checked (bug in the first run)
    if a == a' && b == b' && cx == cx' && j == j' && !hasSub a V && !hasSub b V then some (a, b, cx, j) else none
  | _, _ => none

/-- Orbit of (arms) with the back stack actually growing: explore arms under both symbols, the
back stack replaced by a fresh copy of V0 each time (uniformity in V is checked by the two
contexts agreeing); record the contexts seen. -/
partial def orbit (b1 b2 : SCTerm) (fuel cap maxStates : Nat) :
    Option (List (SCTerm × SCTerm) × List (Bool × SCTerm)) := Id.run do
  let mut seen : List (SCTerm × SCTerm) := [(b1, b2)]
  let mut frontier : List (SCTerm × SCTerm) := [(b1, b2)]
  let mut ctxs : List (Bool × SCTerm) := []
  while !frontier.isEmpty do
    let (p1, p2) := frontier.headD (.S, .S)
    frontier := frontier.tail
    for c in [false, true] do
      match step p1 p2 V0 c fuel cap with
      | none => return none
      | some (q1, q2, cx, _) =>
        if cx == .S then return none   -- back stack unchanged: not a push
        if !(ctxs.contains (c, cx)) then ctxs := (c, cx) :: ctxs
        if !(seen.contains (q1, q2)) then
          if seen.length ≥ maxStates then return none
          seen := (q1, q2) :: seen
          frontier := (q1, q2) :: frontier
  return some (seen, ctxs)

def search (label : String) (pairs : List (SCTerm × SCTerm)) (fuel cap maxStates : Nat) : IO Unit := do
  let mut total := 0
  let mut hits : List ((SCTerm × SCTerm) × List (SCTerm × SCTerm) × List (Bool × SCTerm)) := []
  for (b1, b2) in pairs do
    total := total + 1
    match orbit b1 b2 fuel cap maxStates with
    | some (st, cx) => hits := ((b1, b2), st, cx) :: hits
    | none => pure ()
  IO.println s!"REVERSAL STEP ({label}): {total} seeds; persistent pushers (orbit closed ≤ {maxStates} states, back stack grows on every transition): {hits.length}"
  for ((b1, b2), st, cx) in hits.reverse.take 40 do
    IO.println s!"      seed ({scRender b1}, {scRender b2})  states {st.length}"
    for (c, k) in cx.reverse do IO.println s!"           {if c then "σ₂" else "σ₁"} pushes ctx {scRender k}   (S = old back stack)"

-- sanity: (D, D) traverses but does not push (ctx S = unchanged)
#eval (step scDup scDup V0 false 80 800).map fun (a, b, cx, j) => (scRender a, scRender b, scRender cx, j)
-- the transcriber-style pusher from the relaunch law: arms (C S, C C)?  `C S β₂ rest V → S rest β₂ V → rest V (β₂ V)`
#eval (stepTail tail1 (.app .C .S) (.app .C .C) V0 false 80 800).map fun (a, b, cx, j) => (scRender a, scRender b, scRender cx, j)

def run : IO Unit := do
  let tbl := genTerms 5
  let terms := (List.range 6).flatMap fun n => tbl[n]!
  search "arms ≤ 4 leaves" ((terms.filter (·.leafCount ≤ 4)).flatMap fun a => (terms.filter (·.leafCount ≤ 4)).map fun b => (a, b)) 100 1500 8
  search "arms ≤ 5 leaves" (terms.flatMap fun a => terms.map fun b => (a, b)) 100 1500 8

#eval run
