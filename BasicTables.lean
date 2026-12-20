module

public import ExampleData

@[expose] public section

set_option autoImplicit false
namespace TMC
set_option maxHeartbeats 5000000
set_option maxRecDepth 3000

def baseTable (s : S) (g : E) : ℕ :=
  if g.2 = 0 then
    1053 + 27 * ((List.range 40).filter fun i => dot (normal i) g.1 == s).length
  else 1404

theorem bLength : ∀ s : S, (block s).length = 2133 := by decide +kernel

theorem bZero : ∀ g : E, baseTable 0 g = if g = 0 then 2133 else 1404 := by
  decide +kernel

theorem bTotal : ∀ x : V, (∑ t : T, ∑ s : S, baseTable s (x,t)) = 168507 := by
  decide +kernel

end TMC
