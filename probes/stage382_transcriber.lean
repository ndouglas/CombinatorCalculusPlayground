import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 382 probe: CLEAN TRANSCRIBERS. Stage 381 found that `word(w) H H` with H = C (S S S) C
normalizes to a parked pair `C A B` recording w[1..] in a mixed encoding (94 distinct residues for
the 128 words of length 8). A queue machine needs the same with a CLEAN output: a residue whose
component is again a word `scWord base v` for a simple v (the tail, or its reverse). Search arm
pairs (β, β) and (β, D), β ≤ 6 leaves, inert marker C; decode the residue over bases C C C,
S C C, C, S S; require a decodable word for all 14 test words of length 1–3, and report the map. -/

open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def nfOf (fuel cap : Nat) (t : SCTerm) : Option SCTerm :=
  if fuel = 0 || t.leafCount > cap then none else match scLeft t with | none => some t | some u => nfOf (fuel-1) cap u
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
def wordsOf : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOf n).flatMap fun w => [false :: w, true :: w]
def wname (w : List Bool) : String := String.join (w.map fun b => if b = true then "t" else "f")
partial def decode (base : SCTerm) : SCTerm → Option (List Bool)
  | t => if t == base then some [] else
    match t with
    | .app (.app .C .C) rest => (decode base rest).map (false :: ·)
    | .app .C (.app (.app .C .C) rest) => (decode base rest).map (true :: ·)
    | _ => none

def bases : List (String × SCTerm) := [("CCC", .app (.app .C .C) .C), ("SCC", .app (.app .S .C) .C), ("C", .C), ("SS", .app .S .S), ("D", scDup)]
def testWords : List (List Bool) := wordsOf 1 ++ wordsOf 2 ++ wordsOf 3

/-- For a residue, find a decoding: a base and a position (whole term / A of `C A B` / B of `C A B`). -/
def decodeAny (r : SCTerm) : Option (String × String × List Bool) := Id.run do
  for (bn, b) in bases do
    match decode b r with
    | some v => return some (bn, "whole", v)
    | none => pure ()
    match r with
    | .app (.app .C a) c =>
      match decode b c with
      | some v => return some (bn, "B", v)
      | none => match decode b a with
        | some v => return some (bn, "A", v)
        | none => pure ()
    | _ => pure ()
  return none

def isReverseTail (w v : List Bool) : Bool := v == w.tail.reverse
def isTail (w v : List Bool) : Bool := v == w.tail
def isReverse (w v : List Bool) : Bool := v == w.reverse
def isId (w v : List Bool) : Bool := v == w

def search (maxN fuel cap : Nat) : IO Unit := do
  let tbl := genTerms maxN
  let terms := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let mut total := 0
  let mut hits : List (SCTerm × SCTerm × String × String × Nat × String) := []
  for b in terms do
    for (b1, b2) in [(b, b), (b, scDup), (scDup, b)] do
      total := total + 1
      let results := testWords.map fun w => (nfOf fuel cap (.app (.app (scWord .C w) b1) b2)).bind decodeAny
      if results.all (·.isSome) then
        let decs := results.filterMap id
        let basesUsed := (decs.map (·.1)).eraseDups
        let posUsed := (decs.map (·.2.1)).eraseDups
        if basesUsed.length == 1 && posUsed.length == 1 then
          let vs := decs.map (·.2.2)
          let distinct := vs.eraseDups.length
          let law := if (testWords.zip vs).all (fun (w, v) => isReverseTail w v) then "v = reverse(tail w)"
            else if (testWords.zip vs).all (fun (w, v) => isTail w v) then "v = tail w"
            else if (testWords.zip vs).all (fun (w, v) => isReverse w v) then "v = reverse w"
            else if (testWords.zip vs).all (fun (w, v) => isId w v) then "v = w"
            else "other"
          if distinct ≥ 4 then
            hits := (b1, b2, basesUsed.headD "", posUsed.headD "", distinct, law) :: hits
  IO.println s!"CLEAN TRANSCRIBERS (β ≤ {maxN} leaves; pairs (β,β), (β,D), (D,β)): {total} pairs; residue decodes as a word for all 14 test words, ≥ 4 distinct outputs: {hits.length}"
  let laws := hits.filter fun h => h.2.2.2.2.2 != "other"
  IO.println s!"  with a recognized law: {laws.length}"
  for (b1, b2, bn, pos, d, law) in laws.reverse.take 20 do
    IO.println s!"      ({scRender b1}, {scRender b2})  base {bn}  at {pos}  distinct {d}  {law}"
  IO.println "  others (first 20):"
  for (b1, b2, bn, pos, d, law) in (hits.filter fun h => h.2.2.2.2.2 == "other").reverse.take 20 do
    IO.println s!"      ({scRender b1}, {scRender b2})  base {bn}  at {pos}  distinct {d}"

-- sanity: the Stage-381 transcriber's residues do NOT all decode (mixed encoding) — expect it absent
#eval (testWords.map fun w => (nfOf 3000 5000 (.app (.app (scWord .C w) (.app (.app .C (.app (.app .S .S) .S)) .C)) (.app (.app .C (.app (.app .S .S) .S)) .C))).bind decodeAny |>.isSome).count true

#eval search 6 400 5000
