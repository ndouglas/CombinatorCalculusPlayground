import CombinatorCalculusPlayground.Universality.SCDecidability

/-! Stage 381 probe: WORD MEMORY. Does any small head, reading a word, make its FUTURE (normal
form vs eternal) depend on more than the first symbol? For each head H and each word w of length
≤ 3 over {σ₁, σ₂} with end marker E, run three placements —
    H (word w)        word w H H        word w H D
— to a fuel limit and record normalized / not. A head whose pattern over the 14 words is not a
function of the first symbol alone, nor of the length alone, has read at least two symbols
into its future: a re-consultable read in miniature. -/

open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def normalizes (cap fuel : Nat) (t : SCTerm) : Bool :=
  if fuel = 0 then false else
  if t.leafCount > cap then false else
  match scLeft t with
  | none => true
  | some u => normalizes cap (fuel - 1) u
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

/-- All words of length 1..3 (14 words). -/
def words : List (List Bool) :=
  [[false],[true],[false,false],[false,true],[true,false],[true,true],
   [false,false,false],[false,false,true],[false,true,false],[false,true,true],
   [true,false,false],[true,false,true],[true,true,false],[true,true,true]]

/-- Is the pattern explained by the first symbol alone, or by the length alone? -/
def firstOnly (pat : List Bool) : Bool :=
  -- words grouped by first symbol: indices with first=false: 0,2,3,6,7,8,9 ; first=true: 1,4,5,10,11,12,13
  let f := [0,2,3,6,7,8,9].map (pat.getD · false)
  let t := [1,4,5,10,11,12,13].map (pat.getD · false)
  f.all (· == f.headD false) && t.all (· == t.headD false)
def lengthOnly (pat : List Bool) : Bool :=
  let l1 := [0,1].map (pat.getD · false)
  let l2 := [2,3,4,5].map (pat.getD · false)
  let l3 := (List.range 8).map fun i => pat.getD (6+i) false
  l1.all (· == l1.headD false) && l2.all (· == l2.headD false) && l3.all (· == l3.headD false)
def lastOnly (pat : List Bool) : Bool :=
  let f := [0,2,4,6,8,10,12].map (pat.getD · false)
  let t := [1,3,5,7,9,11,13].map (pat.getD · false)
  f.all (· == f.headD false) && t.all (· == t.headD false)

def E1 : SCTerm := .app .S .S
def E2 : SCTerm := scMillK

def census (maxN fuel cap : Nat) (E : SCTerm) (ename : String) : IO Unit := do
  let tbl := genTerms maxN
  let terms := (List.range (maxN + 1)).flatMap fun n => tbl[n]!
  let placements : List (String × (SCTerm → SCTerm → SCTerm)) :=
    [("H (word)", fun h w => .app h w), ("word H H", fun h w => .app (.app w h) h), ("word H D", fun h w => .app (.app w h) scDup)]
  for (pname, place) in placements do
    let mut total := 0
    let mut varying := 0
    let mut memory : List (SCTerm × List Bool) := []
    for h in terms do
      total := total + 1
      let pat := words.map fun w => normalizes cap fuel (place h (scWord E w))
      if pat.any id && pat.any (! ·) then
        varying := varying + 1
        if !firstOnly pat && !lengthOnly pat && !lastOnly pat then memory := (h, pat) :: memory
    IO.println s!"WORD MEMORY  E={ename}  placement {pname}: {total} heads; future varies with the word: {varying}; not explained by first symbol, last symbol, or length alone: {memory.length}"
    for (h, pat) in memory.reverse.take 12 do
      IO.println s!"      {scRender h}   pattern {pat.map fun b => if b then 1 else 0}"

-- (done at fuel 300: many candidates; now VALIDATE — slow normalizers vs eternal)
-- #eval census 6 300 2000 E1 "S S"
-- #eval census 6 300 2000 E2 "mill core K"

/-- Fate of a term under the forced march: normal form (with fire count), a repeated state
(cycle), size blow-up (growth), or still running at fuel. -/
inductive Fate | nf (n : Nat) | cycle (n : Nat) | growth (n : Nat) | running
deriving Repr, BEq

partial def fate (cap fuel : Nat) (t : SCTerm) : Fate := Id.run do
  let mut seen : List SCTerm := []
  let mut cur := t
  let mut i := 0
  while i < fuel do
    if cur.leafCount > cap then return .growth i
    match scLeft cur with
    | none => return .nf i
    | some u =>
      if seen.contains u then return .cycle i
      if i % 7 == 0 then seen := u :: seen      -- sparse memory of states
      cur := u
      i := i + 1
  return .running

def fateChar : Fate → String
  | .nf _ => "1" | .cycle _ => "c" | .growth _ => "g" | .running => "?"

/-- Words of length exactly n. -/
def wordsOf : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOf n).flatMap fun w => [false :: w, true :: w]

def validate (E : SCTerm) (ename : String) (heads : List (String × SCTerm)) (place : SCTerm → SCTerm → SCTerm) (pname : String) : IO Unit := do
  IO.println s!"VALIDATE  E={ename}  {pname}  (fuel 5000, cap 6000): fate per word, lengths 1..4; 1 = normal form, c = cycle, g = growth, ? = running"
  for (hn, h) in heads do
    let mut line := s!"   {hn}: "
    for n in [1, 2, 3, 4] do
      let fs := (wordsOf n).map fun w => fateChar (fate 6000 5000 (place h (scWord E w)))
      line := line ++ s!" |{n}| " ++ String.join fs
    IO.println line

def ccT : SCTerm := .app .C .C
def hd1 : List (String × SCTerm) := [
  ("S (S S C) C", .app (.app .S (.app (.app .S .S) .C)) .C),
  ("S (S C C) S", .app (.app .S (.app (.app .S .C) .C)) .S),
  ("C (S S S) S", .app (.app .C (.app (.app .S .S) .S)) .S),
  ("S (S (C C) S) C", .app (.app .S (.app (.app .S ccT) .S)) .C) ]
def hd2 : List (String × SCTerm) := [
  ("S C S", .app (.app .S .C) .S),
  ("C (C S S)", .app .C (.app (.app .C .S) .S)),
  ("C (S C S)", .app .C (.app (.app .S .C) .S)),
  ("C (S S S) C", .app (.app .C (.app (.app .S .S) .S)) .C),
  ("C (S (S S)) C", .app (.app .C (.app .S (.app .S .S))) .C) ]
def hd3 : List (String × SCTerm) := [
  ("S S C", .app (.app .S .S) .C),
  ("S C S", .app (.app .S .C) .S),
  ("C S S", .app (.app .C .S) .S),
  ("S (C C) C", .app (.app .S ccT) .C) ]
def hd4 : List (String × SCTerm) := [
  ("S (C C S)", .app .S (.app (.app .C .C) .S)),
  ("C (C C (C S))", .app .C (.app ccT (.app .C .S))),
  ("S (C C (S C))", .app .S (.app ccT (.app .S .C))),
  ("S (C (S S) S)", .app .S (.app (.app .C (.app .S .S)) .S)) ]

-- (done; see probes/stage381_word_memory.out)
-- #eval validate ...

/-- NERODE: classify prefixes (length ≤ 3) by the fates of all continuations (suffix length ≤ 2,
including the empty suffix). Two prefixes are equivalent if every continuation agrees. The number
of classes among prefixes of length 2–3 is the memory the reader carries after two symbols. -/
def suffixes : List (List Bool) := [[]] ++ wordsOf 1 ++ wordsOf 2
def prefixes : List (List Bool) := wordsOf 1 ++ wordsOf 2 ++ wordsOf 3

def sig (E : SCTerm) (place : SCTerm → SCTerm → SCTerm) (h : SCTerm) (pre : List Bool) : List String :=
  suffixes.map fun suf => fateChar (fate 6000 3000 (place h (scWord E (pre ++ suf))))

def nerode (E : SCTerm) (ename : String) (heads : List (String × SCTerm)) (place : SCTerm → SCTerm → SCTerm) (pname : String) : IO Unit := do
  IO.println s!"NERODE  E={ename}  {pname}: prefix classes by continuation fates (suffixes ≤ 2)"
  for (hn, h) in heads do
    let sigs := prefixes.map fun pre => (pre, sig E place h pre)
    let classes := (sigs.map (·.2)).eraseDups
    let recurrent := classes.filter fun c => c.any (· == "1") && c.any (· != "1")   -- classes whose future still depends on the suffix
    IO.println s!"   {hn}: {classes.length} classes among {prefixes.length} prefixes; {recurrent.length} classes still undecided after the prefix"
    for c in classes do
      let members := (sigs.filter (·.2 == c)).map fun (pre, _) => String.join (pre.map fun b => if b = true then "t" else "f")
      IO.println s!"        class {String.join c}   prefixes {members}"

-- (done; see probes/stage381_word_memory.out)

/-- DEPTH: prefixes of length exactly n, classified; how many classes are undecided at each depth? -/
def depthProfile (E : SCTerm) (place : SCTerm → SCTerm → SCTerm) (hn : String) (h : SCTerm) (maxLen : Nat) : IO Unit := do
  IO.println s!"DEPTH PROFILE {hn}:"
  for n in List.range (maxLen + 1) do
    if n ≥ 1 then
      let pres := wordsOf n
      let sigs := pres.map fun pre => sig E place h pre
      let classes := sigs.eraseDups
      let undecided := classes.filter fun c => c.any (· == "1") && c.any (· != "1")
      let undecidedPrefixes := (pres.zip sigs).filter (fun (_, c) => c.any (· == "1") && c.any (· != "1")) |>.map fun (pre, _) => String.join (pre.map fun b => if b = true then "t" else "f")
      IO.println s!"   length {n}: {classes.length} classes, {undecided.length} undecided; undecided prefixes {undecidedPrefixes}"

-- (done; see probes/stage381_word_memory.out)

def H1 : SCTerm := .app (.app .C (.app (.app .S .S) .C)) .C   -- placeholder, replaced below
def HSSS : SCTerm := .app (.app .C (.app (.app .S .S) .S)) .C  -- C (S S S) C

/-- Longer suffixes (≤ 3) for the deep profile. -/
def suffixes3 : List (List Bool) := [[]] ++ wordsOf 1 ++ wordsOf 2 ++ wordsOf 3
def sig3 (E : SCTerm) (place : SCTerm → SCTerm → SCTerm) (h : SCTerm) (pre : List Bool) : List String :=
  suffixes3.map fun suf => fateChar (fate 6000 3000 (place h (scWord E (pre ++ suf))))

def depthProfile3 (E : SCTerm) (ename : String) (place : SCTerm → SCTerm → SCTerm) (hn : String) (h : SCTerm) (lens : List Nat) : IO Unit := do
  IO.println s!"DEEP PROFILE {hn}, E = {ename} (suffixes ≤ 3):"
  for n in lens do
    let pres := wordsOf n
    let sigs := pres.map fun pre => sig3 E place h pre
    let classes := sigs.eraseDups
    let undecided := classes.filter fun c => c.any (· == "1") && c.any (· != "1")
    let nUnd := (sigs.filter fun c => c.any (· == "1") && c.any (· != "1")).length
    IO.println s!"   length {n}: {classes.length} classes, {undecided.length} undecided classes, {nUnd} undecided prefixes of {pres.length}"

-- (1) does the class count keep growing?  E = S S, lengths 7 and 8
#eval depthProfile3 E1 "S S" (fun h w => .app (.app w h) h) "word H H, H = C (S S S) C" HSSS [4, 5, 6, 7]
-- (2) marker independence: inert atom C, and the tower base
#eval depthProfile3 .C "C (inert atom)" (fun h w => .app (.app w h) h) "word H H, H = C (S S S) C" HSSS [2, 3, 4, 5, 6]
#eval depthProfile3 scTowerBase "tower base" (fun h w => .app (.app w h) h) "word H H, H = C (S S S) C" HSSS [2, 3, 4, 5, 6]

-- (3) mechanism glimpse: sizes along the trace for three words, E = C
partial def sizes (cap fuel : Nat) (t : SCTerm) (acc : List Nat) (i : Nat) : List Nat :=
  if fuel = 0 || t.leafCount > cap then (acc ++ [t.leafCount]) else
  match scLeft t with
  | none => acc ++ [t.leafCount]
  | some u => sizes cap (fuel - 1) u (if i % 25 == 0 then acc ++ [t.leafCount] else acc) (i + 1)
#eval [[false,true,true], [false,true,true,false,false], [false,true,true,true,true], [true,false]].map fun w =>
  (w.map fun b => if b = true then "t" else "f", sizes 4000 800 (.app (.app (scWord .C w) HSSS) HSSS) [] 0)
