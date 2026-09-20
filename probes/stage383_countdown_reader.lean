import CombinatorCalculusPlayground.Universality.SCDecidability
open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def nfOf (fuel cap : Nat) (t : SCTerm) : Option SCTerm :=
  if fuel = 0 || t.leafCount > cap then none else match scLeft t with | none => some t | some u => nfOf (fuel-1) cap u
def scRender : SCTerm → String
  | .S => "S" | .C => "C"
  | .app t u => match u with | .app _ _ => scRender t ++ " (" ++ scRender u ++ ")" | _ => scRender t ++ " " ++ scRender u
/-- The countdown family: A 0 = D, A (k+1) = C (C C (A k)). -/
def A : Nat → SCTerm | 0 => scDup | k + 1 => .app .C (.app (.app .C .C) (A k))
def M : SCTerm := .S   -- the only inert-under-two-arguments markers are the atoms
def wname (w : List Bool) : String := String.join (w.map fun b => if b = true then "t" else "f")
/-- Name an arm if it is in the family. -/
def nameA : SCTerm → String
  | t => Id.run do
    for k in List.range 6 do
      if t == A k then return s!"A{k}"
    return scRender t
/-- Read a whole word with arms (A i, A j) and report the final arms (the word exhausted, marker M at head). -/
def run (i j : Nat) (w : List Bool) : String :=
  match nfOf 2000 3000 (.app (.app (scWord M w) (A i)) (A j)) with
  | some (.app (.app m a) b) => if m == M then s!"{wname w}: ({nameA a}, {nameA b})" else s!"{wname w}: other"
  | some r => s!"{wname w}: {scRender r}"
  | none => s!"{wname w}: no NF"
#eval [[false],[true],[false,false],[true,true],[false,true],[true,false],[false,false,false],[true,true,true],[false,true,false,true],[true,false,true,false]].map (run 2 2)
#eval [[false],[true],[false,false],[true,true],[false,true],[true,false],[false,false,false,false,false,false]].map (run 3 1)

/-- Full transition table for depths ≤ 2. -/
def stepArm (i j : Nat) (c : Bool) : String :=
  match nfOf 200 500 (.app (.app (scWord M [c]) (A i)) (A j)) with
  | some (.app (.app m a) b) => if m == M then s!"({nameA a},{nameA b})" else "?"
  | _ => "?"
#eval (List.range 3).flatMap fun i => (List.range 3).map fun j => s!"(A{i},A{j}) --f--> {stepArm i j false}   --t--> {stepArm i j true}"
