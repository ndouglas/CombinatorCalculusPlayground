import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 377 probe: THE GAP CENSUS. Every fire is one of: S-copy (adds the `C C`s of its copied
argument), C-landing (+1 layer), C-peel (−1 layer), C-neutral. Along any path
   Δlayers = copied layers + landings − peels     and     ΔCCs ≤ copied CCs (+2 per copied C).
C23 says that on an exact loop the copied `C C`s that never land — the twins — cancel any
gain. Here the terms are MEASURED on live machines, per period, to see how the bound is met. -/

open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def scLeftTrace (cap : Nat) : SCTerm → Nat → List SCTerm
  | t, 0 => [t]
  | t, n + 1 => if t.leafCount > cap then [t] else
    match scLeft t with | none => [t] | some u => t :: scLeftTrace cap u n

/-- The leftmost-outermost redex: `some (true, x)` for an S-fire copying x, `some (false, C)` for a C-fire. -/
partial def leftRedex : SCTerm → Option (Bool × SCTerm)
  | .app (.app (.app .S _) _) x => some (true, x)
  | .app (.app (.app .C _) _) _ => some (false, .C)
  | .app f x => match leftRedex f with
    | some r => some r
    | none => leftRedex x
  | _ => none

structure Tally where
  fires : Nat := 0
  sFires : Nat := 0
  copiedCCs : Nat := 0        -- Σ scCCs x over S-fires (the copied `C C`s, incl. tower layers)
  copiedLayers : Nat := 0     -- Σ scLayers x over S-fires (copied tower layers only)
  copiedTowers : Nat := 0
  landings : Nat := 0         -- C-fires with Δlayers = +1
  peels : Nat := 0            -- C-fires with Δlayers = −1
  sLandings : Nat := 0        -- S-fires whose Δlayers exceeds the copied layers (a prefab landed as g x / f x)
  dispatches : Nat := 0       -- fires with Δtowers = −1
  assemblies : Nat := 0       -- C-fires with Δtowers = +1
deriving Repr

def tally (b : SCTerm) (tr : List SCTerm) : Tally := Id.run do
  let mut T : Tally := {}
  let mut prev : Option SCTerm := none
  for u in tr do
    match prev with
    | none => pure ()
    | some t =>
      let dL : Int := (scLayers b u : Int) - scLayers b t
      let dT : Int := (scTowers u : Int) - scTowers t
      T := { T with fires := T.fires + 1 }
      match leftRedex t with
      | some (true, x) =>
        T := { T with sFires := T.sFires + 1, copiedCCs := T.copiedCCs + scCCs x,
                      copiedLayers := T.copiedLayers + scLayers b x, copiedTowers := T.copiedTowers + scTowers x }
        if dL > scLayers b x then T := { T with sLandings := T.sLandings + (dL - scLayers b x).toNat }
      | _ =>
        if dL == 1 then T := { T with landings := T.landings + 1 }
        if dL == -1 then T := { T with peels := T.peels + 1 }
        if dT == 1 then T := { T with assemblies := T.assemblies + 1 }
      if dT == -1 then T := { T with dispatches := T.dispatches + 1 }
    prev := some u
  return T

def report (name : String) (b : SCTerm) (t : SCTerm) (n : Nat) : IO Unit := do
  let tr := scLeftTrace 20000 t n
  let T := tally b tr
  let first := tr.headD .S
  let last := tr.getLastD .S
  let dL : Int := (scLayers b last : Int) - scLayers b first
  let dP : Int := (scCCs last : Int) - scCCs first
  IO.println s!"{name}: {T.fires} fires, {T.sFires} S-fires"
  IO.println s!"   Δlayers = {dL}   =  copied layers {T.copiedLayers} + landings {T.landings + T.sLandings} − peels {T.peels}   (check: {(T.copiedLayers : Int) + T.landings + T.sLandings - T.peels})"
  IO.println s!"   ΔCCs = {dP}   ≤  copied CCs {T.copiedCCs}   → twins never landed (copied CCs − ΔCCs) = {(T.copiedCCs : Int) - dP}"
  IO.println s!"   Δtowers: copied {T.copiedTowers} + assemblies {T.assemblies} − dispatches {T.dispatches}"

-- the mill numeral's layer is (C C)(C ·); scLayers counts (C C) directly on a tower over b, so for the
-- mill we measure with b := scMillK and the `C ·` wrapper makes mill layers invisible to scLayers.
-- We therefore measure the mill via CC counts (ΔCCs, copied CCs), which are numeral-independent.
#eval report "MILL G 0 1, 6 revolutions (6·(1+2+3+4+5+6)=126 fires)" scMillK (scMillG 0 1) 126
#eval report "MILL G 0 1, 12 revolutions" scMillK (scMillG 0 1) 468
#eval report "COUNTER S (S S S) C (S C C), 2000 fires" (.app (.app .S .C) .C) (.app (.app (.app .S (.app (.app .S .S) .S)) .C) (.app (.app .S .C) .C)) 2000
#eval report "D D peel: N_5 D D, 5 peels (35 fires)" scTowerBase (.app (.app (scTower 5) scDup) scDup) 35
#eval report "D D collect: N_5 D D to N_0 (51 fires)" scTowerBase (.app (.app (scTower 5) scDup) scDup) 51
#eval report "one-shot riser E4 A = S (C (C C)) (C C) N_2, to normal form" scTowerBase (.app (.app (.app .S (.app .C (.app .C .C))) (.app .C .C)) (scTower 2)) 60
#eval report "minting fire D N_2" scTowerBase (.app scDup (scTower 2)) 10
#eval report "sequential program N_2 D D N_3 (to normal form)" scTowerBase (.app (.app (.app (scTower 2) scDup) scDup) (scTower 3)) 60
