import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 368 probe (a): THE MACRO EATER SEARCH — heads built from the driver alphabet (≤ 4 macro leaves, 20–30 real leaves) against the mill's seed block B2 and the reader's block J; exact (E J ⟶* E) and eventual (E J ⟶* R, R J ⟶* R). Motivation: `P C ⟶⁴ C (C C) (C C (C C))` — a seed fed a C dies into C-only junk, which C-only eaters handle; the eater may need a C-supply and a self-reproducing head, hence bigger than the flat 9-leaf search. The mill (Stage 240) increments forever under the forced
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


-- the kill: the mill's incrementer fed a bare C dies into C-only junk
def millP : SCTerm := .app (.app .S (.app (.app .C .S) (.app .C .C))) .C
#eval let tr := scLeftTrace 500 (.app millP .C) 20
  (tr.length - 1, scRender (tr.getLastD .S), (tr.getLastD .S).countS)

inductive H : Type
  | S | C | CC | CCC | D | E2 | E3 | E4 | E5 | E6 | E7 | INC | INC2 | BASE | KILL
  | app : H → H → H
deriving Repr, BEq, Inhabited

def cc : SCTerm := .app .C .C
def cC : SCTerm := .app .C cc
def mkS (p q : SCTerm) : SCTerm := .app (.app .S p) q
def H.fill : H → SCTerm
  | .S => .S | .C => .C | .CC => cc | .CCC => .app cc .C | .D => scDup
  | .E2 => mkS .C cc | .E3 => mkS cc .C | .E4 => mkS cC cc | .E5 => mkS cc cC | .E6 => mkS .C .C | .E7 => mkS cC .C
  | .INC => scIncG | .INC2 => .app .C cC | .BASE => scTowerBase
  | .KILL => .app (.app .C .C) .C            -- C C C: a C-supply that eats C's (sc_eat_C) and feeds one
  | .app f x => .app f.fill x.fill

def H.render : H → String
  | .S => "S" | .C => "C" | .CC => "(C C)" | .CCC => "(C C C)" | .D => "D" | .E2 => "E2" | .E3 => "E3"
  | .E4 => "E4" | .E5 => "E5" | .E6 => "E6" | .E7 => "E7" | .INC => "INC" | .INC2 => "INC2" | .BASE => "BASE" | .KILL => "KILL"
  | .app t u => match u with | .app _ _ => H.render t ++ " (" ++ H.render u ++ ")" | _ => H.render t ++ " " ++ H.render u

def atoms : List H := [.S, .C, .CC, .CCC, .D, .E2, .E3, .E4, .E5, .E6, .E7, .INC, .INC2, .BASE, .KILL]

def genH (maxN : Nat) : Array (List H) := Id.run do
  let mut tbl : Array (List H) := Array.replicate (maxN + 1) []
  tbl := tbl.set! 1 atoms
  for n in [2:maxN+1] do
    let mut acc : List H := []
    for i in [1:n] do
      for l in tbl[i]! do
        for r in tbl[n-i]! do
          acc := H.app l r :: acc
    tbl := tbl.set! n acc
  return tbl

def eats (E j : SCTerm) (fuel cap : Nat) : Option Nat := Id.run do
  let tr := scLeftTrace cap (.app E j) fuel
  let mut i := 0
  for t in tr do
    if i > 0 && t == E then return some i
    i := i + 1
  return none

def eventualEater (E j : SCTerm) (fuel cap : Nat) : Option (SCTerm × Nat) := Id.run do
  let tr := scLeftTrace cap (.app E j) fuel
  let R := tr.getLastD E
  if tr.length ≥ fuel then return none
  match eats R j fuel cap with
  | some n => return some (R, n)
  | none => return none

/-- Weaker: does `E j` at least KILL the seed — end in a term with no more S than E? -/
def kills (E j : SCTerm) (fuel cap : Nat) : Option SCTerm := Id.run do
  let tr := scLeftTrace cap (.app E j) fuel
  let R := tr.getLastD E
  if tr.length ≥ fuel then return none
  if R.countS ≤ E.countS then return some R else return none

def macroEaterSearch (maxN fuel cap : Nat) (j : SCTerm) (name : String) : IO Unit := do
  let tbl := genH maxN
  let mut total := 0
  let mut exact : List (H × Nat) := []
  let mut eventual : List (H × SCTerm × Nat) := []
  let mut killed : List (H × SCTerm) := []
  for n in [1:maxN+1] do
    for E in tbl[n]! do
      total := total + 1
      let e := E.fill
      match eats e j fuel cap with
      | some k => exact := (E, k) :: exact
      | none =>
        match eventualEater e j fuel cap with
        | some (R, k) => eventual := (E, R, k) :: eventual
        | none =>
          match kills e j fuel cap with
          | some R => killed := (E, R) :: killed
          | none => pure ()
  IO.println s!"MACRO EATER SEARCH for {name} (E ≤ {maxN} macro leaves, {atoms.length} atoms, {fuel} fires): {total} candidates"
  IO.println s!"  exact eaters: {exact.length}"
  for (E, k) in exact.reverse.take 30 do IO.println s!"      {E.render}   in {k} fires"
  IO.println s!"  eventual eaters: {eventual.length}"
  for (E, R, k) in eventual.reverse.take 30 do IO.println s!"      {E.render}  ⟶*  {scRender R}   (R eats in {k} fires)"
  IO.println s!"  seed KILLERS (E j normalizes with no more S than E): {killed.length}"
  for (E, R) in killed.reverse.take 20 do IO.println s!"      {E.render}  ⟶*  {scRender R}"

-- (done, probes/stage368a_macro_eater.out) #eval macroEaterSearch 3 200 4000 scMillB2 "the mill's seed block B2"
-- (done, probes/stage368a_macro_eater.out) #eval macroEaterSearch 4 200 4000 scMillB2 "the mill's seed block B2"
-- (done, probes/stage368a_macro_eater.out) #eval macroEaterSearch 3 200 4000 scRdrJ "the reader's block J"

-- ## Eater MODULO DEAD JUNK: `E J ⟶* E d₁ … d_k` with each `d_i` eaten by E (`E d ⟶* E`).
def spineArgs : SCTerm → SCTerm × List SCTerm
  | .app f x => let (h, as) := spineArgs f; (h, as ++ [x])
  | t => (t, [])

/-- Does E J normalize to `E d₁…d_k` with E eating every d_i? Returns the d's. -/
def eaterModDead (E j : SCTerm) (fuel cap : Nat) : Option (List SCTerm) := Id.run do
  let tr := scLeftTrace cap (.app E j) fuel
  let R := tr.getLastD E
  if tr.length ≥ fuel then return none
  let (h, as) := spineArgs R
  let (hE, asE) := spineArgs E
  if h != hE then return none
  if as.length < asE.length then return none
  if as.take asE.length != asE then return none
  let ds := as.drop asE.length
  if ds.isEmpty then return none
  for d in ds do
    match eats E d fuel cap with
    | some _ => pure ()
    | none => return none
  return some ds

def modDeadSearch (maxN fuel cap : Nat) (j : SCTerm) (name : String) : IO Unit := do
  let tbl := genH maxN
  let mut total := 0
  let mut hits : List (H × List SCTerm) := []
  for n in [1:maxN+1] do
    for E in tbl[n]! do
      total := total + 1
      match eaterModDead E.fill j fuel cap with
      | some ds => hits := (E, ds) :: hits
      | none => pure ()
  IO.println s!"EATER-MODULO-DEAD-JUNK for {name} (E ≤ {maxN} macro leaves): {total} candidates, hits {hits.length}"
  for (E, ds) in hits.reverse.take 30 do
    IO.println s!"      {E.render}   leaves dead junk {ds.map scRender}"

#eval modDeadSearch 3 200 4000 scRdrJ "the reader's block J"
#eval modDeadSearch 3 200 4000 scMillB2 "the mill's seed block B2"
#eval modDeadSearch 4 200 4000 scRdrJ "the reader's block J"
