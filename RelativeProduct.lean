module

public import Input

@[expose] public section

set_option autoImplicit false
namespace TMC
open Pack Input

theorem treeSize : relative.size = 6241 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem relProduct :
    (relative.forward*relative.backward + placeVal relative.span * (52*((placeVal 749040 - 1) / (placeVal 6242 - 1))))
      % modulus 749040 =
    (placeVal relative.span * (6241+52*((placeVal 749040 - 1) / (base - 1)))) % modulus 749040 := by
  decide +kernel

end TMC
