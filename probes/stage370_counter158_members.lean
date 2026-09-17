import CombinatorCalculusPlayground.Universality.SCDecidability
open SCTerm
def scLeft (t : SCTerm) : Option SCTerm := (scSucc t).head?
partial def scLeftTrace (cap : Nat) : SCTerm → Nat → List SCTerm
  | t, 0 => [t]
  | t, n + 1 => if t.leafCount > cap then [t] else
    match scLeft t with | none => [t] | some u => t :: scLeftTrace cap u n
def cDepth : SCTerm → Nat × SCTerm
  | .app .C u => let (k, b) := cDepth u; (k + 1, b)
  | t => (0, t)
def spineArgs : SCTerm → SCTerm × List SCTerm
  | .app f x => let (h, as) := spineArgs f; (h, as ++ [x])
  | t => (t, [])
def counter : SCTerm := .app (.app (.app .S (.app (.app .S .S) .S)) .C) (.app (.app .S .C) .C)
#eval let tr := scLeftTrace 100000 counter 6000
  [300, 1000, 2000, 4000, 6000].map fun p =>
    let s := tr.getD p .S
    let (h, as) := spineArgs s
    -- per spine member: C-chain depth and the base under it; leaves not in chains = |base|
    (p, s.leafCount, as.length, as.map fun a => let (k, b) := cDepth a; (k, b.leafCount))
