module

public import Inversion
public import LineTests

@[expose] public section

set_option autoImplicit false
namespace TMC

theorem baseSpec (s u : S) (g : E) :
    corr (block s) (block u) g = baseTable (s-u) g :=
  invert_lines s u (fun i => lineTests i s u) g.1 g.2

end TMC
