import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 366 probe: THE EATER SEARCH. The mill (Stage 240) increments forever under the forced
schedule and sheds one junk block `scMillB2` per revolution, as a trailing spine argument.
If some term E eats a block and returns to itself — `E B2 ⟶*_leftmost E` — then junk is
launderable by congruence (`E B2^k ⟶* E`) and the history wall (Stage 319) has a hole. -/

open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def scLeftTrace (cap : Nat) : SCTerm → Nat → List SCTerm
  | t, 0 => [t]
  | t, n + 1 => if t.leafCount > cap then [t] else
    match scLeft t with | none => [t] | some u => t :: scLeftTrace cap u n
def scRender : SCTerm → String
  | .S => "S" | .C => "C"
  | .app t u => match u with | .app _ _ => scRender t ++ " (" ++ scRender u ++ ")" | _ => scRender t ++ " " ++ scRender u

#eval (scSucc scMillB2 == [], scMillB2.leafCount, scRender scMillB2)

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

/-- Does `E j` return to `E` along the leftmost trace (exact eater)? Returns the fire count. -/
def eats (E j : SCTerm) (fuel cap : Nat) : Option Nat := Id.run do
  let tr := scLeftTrace cap (.app E j) fuel
  let mut i := 0
  for t in tr do
    if i > 0 && t == E then return some i
    i := i + 1
  return none

/-- Eventual eater: `E j` normalizes (or stabilizes) to some R with `R j ⟶* R`. -/
def eventualEater (E j : SCTerm) (fuel cap : Nat) : Option (SCTerm × Nat) := Id.run do
  let tr := scLeftTrace cap (.app E j) fuel
  let R := tr.getLastD E
  if tr.length ≥ fuel then return none
  match eats R j fuel cap with
  | some n => return some (R, n)
  | none => return none

def eaterSearch (maxN fuel cap : Nat) (j : SCTerm) (name : String) : IO Unit := do
  let tbl := genTerms maxN
  let mut total := 0
  let mut exact : List (SCTerm × Nat) := []
  let mut eventual : List (SCTerm × SCTerm × Nat) := []
  for n in [1:maxN+1] do
    for E in tbl[n]! do
      total := total + 1
      match eats E j fuel cap with
      | some k => exact := (E, k) :: exact
      | none =>
        match eventualEater E j fuel cap with
        | some (R, k) => eventual := (E, R, k) :: eventual
        | none => pure ()
  IO.println s!"EATER SEARCH for {name} (E ≤ {maxN} leaves, {fuel} fires): {total} candidates"
  IO.println s!"  exact eaters (E j ⟶* E): {exact.length}"
  for (E, k) in exact.reverse.take 30 do IO.println s!"      {scRender E}   in {k} fires"
  IO.println s!"  eventual eaters (E j ⟶* R, R j ⟶* R): {eventual.length}"
  for (E, R, k) in eventual.reverse.take 30 do IO.println s!"      {scRender E}  ⟶*  {scRender R}   (R eats in {k} fires)"

-- sanity: `C C x` eats a bare `C` in one fire
#eval eats (.app (.app .C .C) .S) .C 10 100

-- #eval eaterSearch 8 120 3000 scMillB2 "the mill's junk block B2"   (done: 0 exact, 0 eventual)
#eval (scSucc scRdrJ == [], scRdrJ.leafCount, scRender scRdrJ)
#eval eaterSearch 8 120 3000 scRdrJ "the persistent reader's junk block scRdrJ"
#eval eaterSearch 9 120 3000 scMillB2 "the mill's junk block B2"
