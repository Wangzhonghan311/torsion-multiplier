module

public import Phase
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

set_option autoImplicit false
namespace TMC

def cutAt (f : J → ℚ) (j : J) : ℚ :=
  (f j - f (-24+j)) - (f (-16+j) - f (-24+(-16+j)))

def polyAt (f : J → ℚ) (j : J) : ℚ :=
  -7*f j + 4*(f (-6+j) + f (-18+j))

def xAt := cutAt fun j => (num j : ℚ)
def yAt := cutAt fun j => (num (31*j) : ℚ)

set_option maxHeartbeats 4000000 in
theorem twoRows : ∀ j : J,
    polyAt xAt j = 9*yAt j ∧ polyAt yAt j = -14*yAt j - 9*xAt j := by
  decide +kernel

theorem nonzero_row : xAt 1 = 144 := by decide +kernel

end TMC
