import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 372 probe: SINGLE-COPY DESCENT and LAYER EATERS.
The mill excretes a core because its descent needs two tower copies (`sc_mill_descent`: the
second copy's layers are consumed as permuters). Two ways to need only one:
 (1) a fixed Z with `L x Z y ⟶* x Z y` (Z replaces the second copy; peels the head tower);
 (2) a head Z with `Z (L x) ⟶* Z x` (Z eats a layer off an argument tower and survives).
Tested for the mill layer `L x = C C (C x)` over the core K, and for the `(C C)` layer over
the tower base. Markers are inert terms unlikely to appear in machinery. -/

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

/-- Does `t` reach `target` along the leftmost trace? -/
def reaches (t target : SCTerm) (fuel cap : Nat) : Option Nat := Id.run do
  let tr := scLeftTrace cap t fuel
  let mut i := 0
  for u in tr do
    if i > 0 && u == target then return some i
    i := i + 1
  return none

def millL (x : SCTerm) : SCTerm := scMillL x
def ccL (x : SCTerm) : SCTerm := .app (.app .C .C) x
def markerY : SCTerm := .app (.app .S .S) (.app .S .S)      -- S S (S S), inert

/-- (1) single-copy descent: `L x Z y ⟶* x Z y`, for two different x (so the result is not
an accident of one x). -/
def descentSearch (maxN fuel cap : Nat) (L : SCTerm → SCTerm) (x1 x2 : SCTerm) (name : String) : IO Unit := do
  let tbl := genTerms maxN
  let mut total := 0
  let mut hits : List (SCTerm × Nat) := []
  for n in [1:maxN+1] do
    for Z in tbl[n]! do
      total := total + 1
      match reaches (.app (.app (L x1) Z) markerY) (.app (.app x1 Z) markerY) fuel cap with
      | none => pure ()
      | some k =>
        match reaches (.app (.app (L x2) Z) markerY) (.app (.app x2 Z) markerY) fuel cap with
        | some _ => hits := (Z, k) :: hits
        | none => pure ()
  IO.println s!"SINGLE-COPY DESCENT for {name} (Z ≤ {maxN} leaves): {total} candidates, hits {hits.length}"
  for (Z, k) in hits.reverse.take 20 do IO.println s!"      {scRender Z}   in {k} fires"

/-- (2) layer eater: `Z (L x) ⟶* Z x`, for two different x. -/
def layerEaterSearch (maxN fuel cap : Nat) (L : SCTerm → SCTerm) (x1 x2 : SCTerm) (name : String) : IO Unit := do
  let tbl := genTerms maxN
  let mut total := 0
  let mut hits : List (SCTerm × Nat) := []
  for n in [1:maxN+1] do
    for Z in tbl[n]! do
      total := total + 1
      match reaches (.app Z (L x1)) (.app Z x1) fuel cap with
      | none => pure ()
      | some k =>
        match reaches (.app Z (L x2)) (.app Z x2) fuel cap with
        | some _ => hits := (Z, k) :: hits
        | none => pure ()
  IO.println s!"LAYER EATER for {name} (Z ≤ {maxN} leaves): {total} candidates, hits {hits.length}"
  for (Z, k) in hits.reverse.take 20 do IO.println s!"      {scRender Z}   in {k} fires"

-- sanity: the two-copy descent is real (mill), and D D peels (C C)^k as a head-side driver
#eval (reaches (.app (.app (millL scMillK) (.app .C (millL scMillK))) markerY) (.app (.app scMillK (.app .C scMillK)) markerY) 20 3000)
#eval (reaches (.app (.app (ccL scTowerBase) scDup) scDup) (.app (.app scTowerBase scDup) scDup) 20 3000)

def x1m : SCTerm := scMillK
def x2m : SCTerm := millL scMillK
def x1c : SCTerm := scTowerBase
def x2c : SCTerm := ccL scTowerBase

#eval descentSearch 8 120 3000 millL x1m x2m "mill layers"
#eval descentSearch 8 120 3000 ccL x1c x2c "(C C) layers"
#eval layerEaterSearch 9 120 3000 millL x1m x2m "mill layers"
#eval layerEaterSearch 9 120 3000 ccL x1c x2c "(C C) layers"
