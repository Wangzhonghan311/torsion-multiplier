module

public import Counterexample

@[expose] public section
namespace TMC

theorem exists_counterexample :
    ∃ d : Finset G, Fintype.card G = 20224080 ∧ d.card = 13312053 ∧
    1 < d.card ∧ d.card + 1 < Fintype.card G ∧
    4549689 + 8762364 = d.card ∧ 0 < (4549689 : ℕ) ∧
    differenceEquation d 4549689 8762364 ∧
    Nat.Prime 79 ∧ (79 : ℕ) ∣ 4549689 ∧ ¬(79 : ℕ) ∣ Fintype.card G ∧
    ¬ ∃ U : (AddMonoidAlgebra ℚ G)ˣ, IsOfFinOrder U ∧
      dilation 79 d = (U : AddMonoidAlgebra ℚ G) * pointSum d := 
  ⟨D, counterexample⟩

end TMC
