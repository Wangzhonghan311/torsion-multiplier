module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Prod

@[expose] public section

/- Conjecture 7.1, Feng et al., arXiv:2612.09665v2.
   The integer group ring encodes difference multiplicities.
   The proposed finite-order unit is in the rational group ring. -/
set_option autoImplicit false
namespace TMC
open AddMonoidAlgebra
noncomputable section

/-- The cyclic group of order three, written additively. -/
abbrev S := ZMod 3
/-- The product of four cyclic groups of order three. -/
abbrev V := S × S × S × S
/-- The cyclic group of order 249680. -/
abbrev C := ZMod 249680
/-- The ambient finite abelian group of the counterexample. -/
abbrev G := V × C

/-- The indicator sum of the set in the rational group algebra. -/
def pointSum {H : Type} [AddCommGroup H] (d : Finset H) : AddMonoidAlgebra ℚ H :=
  ∑ x ∈ d, single x 1

/-- Replace each basis element indexed by x with the one indexed by p times x. -/
def dilation {H : Type} [AddCommGroup H] (p : ℕ) (d : Finset H) :
    AddMonoidAlgebra ℚ H := ∑ x ∈ d, single (p • x) 1

/-- The indicator sum in the integral group ring. -/
def zSet {H : Type} [AddCommGroup H] (d : Finset H) : AddMonoidAlgebra ℤ H :=
  ∑ x ∈ d, single x 1
/-- The integral indicator sum after negating each group element. -/
def zInv {H : Type} [AddCommGroup H] (d : Finset H) : AddMonoidAlgebra ℤ H :=
  ∑ x ∈ d, single (-x) 1

/-- Every nonzero difference has multiplicity lam, while zero has multiplicity n + lam. -/
def differenceEquation {H : Type} [AddCommGroup H] [Fintype H] (d : Finset H)
    (n lam : ℕ) : Prop :=
  zSet d * zInv d = single 0 (n : ℤ) + ∑ x : H, single x (lam : ℤ)

/-- Conjecture 7.1 of Feng et al. (v2), with k = n + lam and v the cardinality of H. -/
def torsionMultiplierConjecture : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (d : Finset H) (n lam p : ℕ),
    0 < n → n + lam = d.card → differenceEquation d n lam →
    Nat.Prime p → p ∣ n → ¬ p ∣ Fintype.card H →
    ∃ U : (AddMonoidAlgebra ℚ H)ˣ, IsOfFinOrder U ∧
      dilation p d = (U : AddMonoidAlgebra ℚ H) * pointSum d

/-- Existence of a nontrivial binary difference set with the stated parameters and no torsion unit for p = 79. -/
theorem exists_counterexample :
    ∃ d : Finset G, Fintype.card G = 20224080 ∧ d.card = 13312053 ∧
    1 < d.card ∧ d.card + 1 < Fintype.card G ∧
    4549689 + 8762364 = d.card ∧ 0 < (4549689 : ℕ) ∧
    differenceEquation d 4549689 8762364 ∧
    Nat.Prime 79 ∧ (79 : ℕ) ∣ 4549689 ∧ ¬(79 : ℕ) ∣ Fintype.card G ∧
    ¬ ∃ U : (AddMonoidAlgebra ℚ G)ˣ, IsOfFinOrder U ∧
      dilation 79 d = (U : AddMonoidAlgebra ℚ G) * pointSum d := by sorry

/-- The universal assertion fails even for finite abelian groups. -/
theorem refutation : ¬ torsionMultiplierConjecture := by sorry

end
end TMC
