import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 384 probe (fast version): THE RE-WRAPPER. Same search as `stage384_rewrapper.lean` but
with a direct leftmost-outermost step (no successor lists) and early exit on the first
non-normalizing word. Arm pairs `(A i, X)`, `(X, A i)` for i ∈ {1,2}, X ≤ 3 macro leaves over
{P, K, D, C, C C, C P, C K, A0, A1, A2}; all 30 words of length 1–4 over marker S; report pairs
whose max countdown-arm depth after every word is ≥ the start depth. -/

open SCTerm
/-- Leftmost-outermost step, directly. -/
partial def scLm : SCTerm → Option SCTerm
  | .app (.app (.app .S f) g) x => some (.app (.app f x) (.app g x))
  | .app (.app (.app .C x) y) z => some (.app (.app x z) y)
  | .app f x => match scLm f with
      | some f' => some (.app f' x)
      | none => (scLm x).map (.app f ·)
  | _ => none
partial def nfOf (fuel cap : Nat) (t : SCTerm) : Option SCTerm :=
  if fuel = 0 || t.leafCount > cap then none else
  match scLm t with | none => some t | some u => nfOf (fuel - 1) cap u
def wordsOf : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOf n).flatMap fun w => [false :: w, true :: w]
partial def armDepth : SCTerm → Option Nat
  | t => if t == scDup then some 0 else
    match t with
    | .app .C (.app (.app .C .C) u) => (armDepth u).map (· + 1)
    | _ => none
partial def maxDepth (t : SCTerm) : Nat :=
  let here := (armDepth t).getD 0
  match t with
  | .app f x => max here (max (maxDepth f) (maxDepth x))
  | _ => here
def scRender : SCTerm → String
  | .S => "S" | .C => "C"
  | .app t u => match u with | .app _ _ => scRender t ++ " (" ++ scRender u ++ ")" | _ => scRender t ++ " " ++ scRender u

def millP : SCTerm := .app (.app .S (.app (.app .C .S) (.app .C .C))) .C
inductive H | P | K | D | C | CC | CP | CK | A0 | A1 | A2 | app : H → H → H
deriving BEq, Inhabited
def H.fill : H → SCTerm
  | .P => millP | .K => scMillK | .D => scDup | .C => .C | .CC => .app .C .C | .CP => .app .C millP | .CK => .app .C scMillK
  | .A0 => scCountArm 0 | .A1 => scCountArm 1 | .A2 => scCountArm 2
  | .app f x => .app f.fill x.fill
def H.render : H → String
  | .P => "P" | .K => "K" | .D => "D" | .C => "C" | .CC => "(C C)" | .CP => "(C P)" | .CK => "(C K)"
  | .A0 => "A0" | .A1 => "A1" | .A2 => "A2"
  | .app t u => match u with | .app _ _ => H.render t ++ " (" ++ H.render u ++ ")" | _ => H.render t ++ " " ++ H.render u
def atoms : List H := [.P, .K, .D, .C, .CC, .CP, .CK, .A0, .A1, .A2]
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

/-- Min over words of the max arm depth after reading, or none at the first non-normalizing word. -/
def minDepth (b1 b2 : SCTerm) (words : List (List Bool)) (fuel cap : Nat) : Option Nat := Id.run do
  let mut m := 99
  for w in words do
    match nfOf fuel cap (.app (.app (scWord .S w) b1) b2) with
    | none => return none
    | some t => m := min m (maxDepth t)
  return some m

def search (maxN fuel cap : Nat) : IO Unit := do
  let tbl := genH maxN
  let xs := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let words := wordsOf 1 ++ wordsOf 2 ++ wordsOf 3 ++ wordsOf 4
  let mut total := 0
  let mut normal := 0
  let mut hits : List (H × H × Nat × Nat) := []
  for x in xs do
    for (b1, b2) in [(H.A2, x), (x, H.A2), (H.A1, x), (x, H.A1)] do
      total := total + 1
      let d0 := maxDepth (.app b1.fill b2.fill)
      match minDepth b1.fill b2.fill words fuel cap with
      | none => pure ()
      | some m =>
        normal := normal + 1
        if m ≥ d0 && d0 ≥ 1 then hits := (b1, b2, d0, m) :: hits
  IO.println s!"RE-WRAPPER SEARCH (X ≤ {maxN} macro leaves over {atoms.length} atoms): {total} pairs; {normal} normalize on all 30 words; depth never below start: {hits.length}"
  for (b1, b2, d0, m) in hits.reverse.take 60 do
    IO.println s!"      ({b1.render}, {b2.render})   start depth {d0}, min after any word {m}"

#eval search 2 300 2000
#eval search 3 300 2000
