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

#eval census 6 300 2000 E1 "S S"
#eval census 6 300 2000 E2 "mill core K"
