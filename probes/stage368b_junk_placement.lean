import CombinatorCalculusPlayground.Universality.SCDecidability
open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def scLeftTrace (cap : Nat) : SCTerm → Nat → List SCTerm
  | t, 0 => [t]
  | t, n + 1 => if t.leafCount > cap then [t] else
    match scLeft t with | none => [t] | some u => t :: scLeftTrace cap u n
def millHeight : SCTerm → Option Nat
  | .app (.app .C .C) (.app .C u) => (millHeight u).map (· + 1)
  | t => if t == scMillK then some 0 else none
/-- (mill tower heights, #B2 blocks, #occurrences of the probe block J) -/
partial def state (J : SCTerm) (t : SCTerm) : List Nat × Nat × Nat :=
  match millHeight t with
  | some k => ([k], 0, 0)
  | none =>
    if t == scMillB2 then ([], 1, 0) else
    if t == J then ([], 0, 1) else
    match t with
    | .app f x => let (a, j, p) := state J f; let (b, j', p') := state J x; (a ++ b, j + j', p + p')
    | _ => ([], 0, 0)
def T := scMillT
def probe (name : String) (J t : SCTerm) : IO Unit := do
  let tr := scLeftTrace 20000 t 700
  IO.println s!"{name}: len {tr.length - 1}"
  for i in [0, 50, 100, 200, 400, 700] do
    if i < tr.length then
      let s := tr.getD i .S
      IO.println s!"   fire {i}: leaves {s.leafCount}, (heights, #B2, #J) = {state J s}"
def J1 : SCTerm := scMillB2
def J2 : SCTerm := .app .C .C
#eval probe "(i) trailing, J=B2:        T1 (C T1) T2 J" J1 (.app (.app (.app (T 1) (.app .C (T 1))) (T 2)) J1)
#eval probe "(ii) inside copy, J=B2:    T1 (C T1 J) T2" J1 (.app (.app (T 1) (.app (.app .C (T 1)) J1)) (T 2))
#eval probe "(iv) before copy, J=B2:    T1 (C J T1) T2" J1 (.app (.app (T 1) (.app (.app .C J1) (T 1))) (T 2))
#eval probe "(vi) between, J=B2:        T1 J (C T1) T2" J1 (.app (.app (.app (T 1) J1) (.app .C (T 1))) (T 2))
#eval probe "(ii') inside copy, J=CC:   T1 (C T1 J) T2" J2 (.app (.app (T 1) (.app (.app .C (T 1)) J2)) (T 2))
#eval probe "(iv') before copy, J=CC:   T1 (C J T1) T2" J2 (.app (.app (T 1) (.app (.app .C J2) (T 1))) (T 2))
#eval probe "(vi') between, J=CC:       T1 J (C T1) T2" J2 (.app (.app (.app (T 1) J2) (.app .C (T 1))) (T 2))
