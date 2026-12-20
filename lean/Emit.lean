import ExampleData

/- This executable bridge is separate from the proof. Emit exactly the
   relative points and the three translated lists used to define rawD. -/
open TMC

def main : IO Unit := do
  for r in R do
    IO.println s!"R {r.1.val} {r.2.val}"
  for j in [0:3] do
    for e in block (j : S) do
      let x := e.1
      IO.println s!"B {j} {e.2.val} {x.1.val} {x.2.1.val} {x.2.2.1.val} {x.2.2.2.val}"
