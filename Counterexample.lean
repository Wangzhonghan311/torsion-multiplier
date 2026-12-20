module

public import Obstruction
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- Explicit statement of Conjecture 7.1 and its negation.
   v = Fintype.card H, k = d.card, n = k - lam, with n positive. -/
set_option autoImplicit false
namespace TMC
open AddMonoidAlgebra
noncomputable section

def zSet {H : Type} [AddCommGroup H] (d : Finset H) : AddMonoidAlgebra ℤ H :=
  ∑ x ∈ d, single x 1
def zInv {H : Type} [AddCommGroup H] (d : Finset H) : AddMonoidAlgebra ℤ H :=
  ∑ x ∈ d, single (-x) 1

def differenceEquation {H : Type} [AddCommGroup H] [Fintype H] (d : Finset H)
    (n lam : ℕ) : Prop :=
  zSet d * zInv d = single 0 (n : ℤ) + ∑ x : H, single x (lam : ℤ)

def torsionMultiplierConjecture : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (d : Finset H) (n lam p : ℕ),
    0 < n → n + lam = d.card → differenceEquation d n lam →
    Nat.Prime p → p ∣ n → ¬ p ∣ Fintype.card H →
    ∃ U : (AddMonoidAlgebra ℚ H)ˣ, IsOfFinOrder U ∧
      dilation p d = (U : AddMonoidAlgebra ℚ H) * pointSum d

theorem group_order : Fintype.card G = 20224080 := by
  simp only [G,V,S,C,Fintype.card_prod,ZMod.card]

theorem dot_count {H : Type} [AddCommGroup H] [DecidableEq H] (d : Finset H) (g : H) :
    (zSet d * zInv d).coeff g = ((∑ x ∈ d, ∑ y ∈ d,
          if x-y=g then (1:ℕ) else 0) : ℕ) := by
  simp only [zSet, zInv, Finset.sum_mul, Finset.mul_sum, single_mul_single,
    mul_one, coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sub_eq_add_neg]
  exact Finset.sum_comm

theorem build_identity {H : Type} [AddCommGroup H] [DecidableEq H] [Fintype H]
    (d : Finset H) (n lam : ℕ)
    (h : ∀ g : H, (∑ x ∈ d, ∑ y ∈ d, if x-y=g then (1:ℕ) else 0) =
      if g = 0 then n + lam else lam) : differenceEquation d n lam := by
  unfold differenceEquation
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  rw [dot_count, h, coeff_add, Finsupp.add_apply,
      coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply, Fintype.sum_ite_eq']
  by_cases hg : g = 0
  · subst g; simp
  · simp [hg, Ne.symm hg]

theorem integral_identity : differenceEquation D 4549689 8762364 :=
  build_identity D 4549689 8762364 allDifferences

theorem p_prime : Nat.Prime 79 := by norm_num

theorem counterexample :
    Fintype.card G = 20224080 ∧ D.card = 13312053 ∧
    1 < D.card ∧ D.card + 1 < Fintype.card G ∧
    4549689 + 8762364 = D.card ∧ 0 < (4549689 : ℕ) ∧
    differenceEquation D 4549689 8762364 ∧
    Nat.Prime 79 ∧ (79 : ℕ) ∣ 4549689 ∧ ¬(79 : ℕ) ∣ Fintype.card G ∧
    ¬ ∃ U : (AddMonoidAlgebra ℚ G)ˣ, IsOfFinOrder U ∧
      dilation 79 D = (U : AddMonoidAlgebra ℚ G) * pointSum D := by
  refine ⟨group_order, dCard, ?_, ?_, ?_, by decide, integral_identity,
          p_prime, by decide, ?_, no_torsion⟩
  · rw [dCard]; decide
  · rw [dCard, group_order]; decide
  · rw [dCard]
  · rw [group_order]; decide

theorem refutation : ¬ torsionMultiplierConjecture := by
  intro hc
  apply no_torsion
  apply hc G D 4549689 8762364 79 (by decide) _ integral_identity p_prime (by decide)
  · rw [group_order]; decide
  · rw [dCard]

end
end TMC
