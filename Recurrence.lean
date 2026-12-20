module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- A finite-order obstruction valid in a ring with zero divisors.
   No division by a group-ring element or bound on the order is used. -/
set_option autoImplicit false
namespace TMC

def a : ℕ → ℤ
  | 0 => 2
  | 1 => -14
  | n+2 => -14 * a (n+1) - 81 * a n

lemma a_mod (n : ℕ) : a (n+1) % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [a]
    omega

lemma not_trace (m : ℕ) (hm : 0 < m) : a m ≠ 2 * 9^m := by
  cases m with
  | zero => omega
  | succ n =>
    have := a_mod n
    rw [pow_succ]
    omega

theorem recurrence {A : Type} [CommRing A] (u b : A)
    (h : (9*u^2 + 14*u + 9)*b = 0) (n : ℕ) :
    (a n : A)*u^n*b = 9^n*((u^n)^2+1)*b := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [a]
  | one =>
    norm_num [a]
    linear_combination -h
  | more n ih₀ ih₁ =>
    rw [a]
    push_cast
    simp only [pow_succ] at ih₁ ⊢
    linear_combination
      (-14*u) * ih₁ - (81*u^2) * ih₀ - (9*9^n*((u^n)^2*u^2+1)) * h

open AddMonoidAlgebra

theorem no_period {H : Type} [AddCommGroup H] (u b : AddMonoidAlgebra ℚ H)
    (h : (9*u^2 + 14*u + 9)*b = 0) (j : H) (hj : b.coeff j ≠ 0) :
    ¬ IsOfFinOrder u := by
  intro hu
  obtain ⟨n,hn,hun⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hh : (a n) • b = (2 * 9^n : ℤ) • b := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    have he := recurrence u b h n
    rw [hun, mul_one] at he
    rw [he]; ring
  have he := congrArg (fun x : AddMonoidAlgebra ℚ H => x.coeff j) hh
  simp only [coeff_smul, Finsupp.smul_apply] at he
  simp only [zsmul_eq_mul] at he
  exact not_trace n hn (Int.cast_injective (α:=ℚ) (mul_right_cancel₀ hj he))

end TMC
