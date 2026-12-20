module

public import SmallTables
public import Recurrence
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public section

/- Push the original Q[G] identity along the onto map G → C₄₈.
   All coefficient comparisons below take place in Q[C₄₈]. -/
set_option autoImplicit false
namespace TMC
open AddMonoidAlgebra
noncomputable section

def pointSum {H : Type} [AddCommGroup H] (d : Finset H) : AddMonoidAlgebra ℚ H :=
  ∑ x ∈ d, single x 1

def dilation {H : Type} [AddCommGroup H] (p : ℕ) (d : Finset H) :
    AddMonoidAlgebra ℚ H := ∑ x ∈ d, single (p • x) 1

abbrev π₄₈ : AddMonoidAlgebra ℚ G →+* AddMonoidAlgebra ℚ J := mapDomainRingHom ℚ phase

abbrev A := AddMonoidAlgebra ℚ J

lemma projected_coeff {H : Type} [AddCommGroup H] (d : Finset H) (f : H →+ J)
    (j : J) :
    (mapDomainRingHom ℚ f (pointSum d)).coeff j =
    ((∑ x ∈ d, hit (f x) j : ℕ) : ℚ) := by
  rw [pointSum, map_sum, coeff_sum, Finsupp.finsetSum_apply, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mapDomainRingHom_apply, mapDomain_single, coeff_single, Finsupp.single_apply]
  simp [hit]

lemma readX {H : Type} [AddCommGroup H] (d : Finset H) (f : H →+ J) (n : J → ℕ)
    (h : ∀ j, (∑ x ∈ d, hit (f x) j) = n j) (j : J) :
    (mapDomainRingHom ℚ f (pointSum d)).coeff j = ↑(n j) := by
  rw [projected_coeff, h]

lemma inv79 (a b : J) : (79:ℕ) • a = b ↔ a = 31*b := by
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  have h : (31: J) * 79 = 1 := by decide
  have h' : (79:J) * 31 = 1 := by decide
  constructor
  · rintro rfl; rw [← mul_assoc, h, one_mul]
  · rintro rfl; rw [← mul_assoc, h', one_mul]

lemma projected_dilated_coeff {H : Type} [AddCommGroup H] (d : Finset H) (f : H →+ J)
    (j : J) :
    (mapDomainRingHom ℚ f (dilation 79 d)).coeff j =
    ((∑ x ∈ d, hit (f x) (31*j) : ℕ) : ℚ) := by
  rw [dilation, map_sum, coeff_sum, Finsupp.finsetSum_apply, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mapDomainRingHom_apply, mapDomain_single, coeff_single, Finsupp.single_apply, map_nsmul]
  simp only [inv79]
  simp [hit]

lemma readY {H : Type} [AddCommGroup H] (d : Finset H) (f : H →+ J) (n : J → ℕ)
    (h : ∀ j, (∑ x ∈ d, hit (f x) j) = n j) (j : J) :
    (mapDomainRingHom ℚ f (dilation 79 d)).coeff j = ↑(n (31*j)) := by
  rw [projected_dilated_coeff, h]

def cut : A := (1-single 16 1)*(1-single 24 1)
def op : A := -7 + 4*(single 6 1 + single 18 1)
lemma cut_coeff (b : A) (j : J) : (cut*b).coeff j = cutAt b.coeff j := by
  rw [cut, mul_assoc, sub_mul, one_mul, sub_mul, one_mul]
  simp only [coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, one_mul, cutAt]

lemma int_coeff (b : A) (j : J) (n : ℤ) :
    ((n : A)*b).coeff j = (n:ℚ)*b.coeff j := by
  rw [← zsmul_eq_mul, coeff_smul, Finsupp.smul_apply, zsmul_eq_mul]

lemma op_coeff (b : A) (j : J) : (op*b).coeff j = polyAt b.coeff j := by
  have h := int_coeff b j (-7)
  have e := int_coeff ((single 6 1 + single 18 1) * b) j 4
  push_cast at h e
  rw [op, add_mul, mul_assoc, coeff_add, Finsupp.add_apply, h, e]
  simp only [polyAt, add_mul, coeff_add, Finsupp.add_apply, coeff_single_mul_apply, one_mul]

section
variable (d : Finset G)
variable (hproj : ∀ j, (∑ x ∈ d, hit (phase x) j) = num j)

def X : A := cut * π₄₈ (pointSum d)
def Y : A := cut * π₄₈ (dilation 79 d)

include hproj

lemma x_coeff (j : J) : (X d).coeff j = xAt j := by
  rw [X, cut_coeff]
  simp only [xAt, cutAt, π₄₈, readX d phase num hproj]

lemma y_coeff (j : J) : (Y d).coeff j = yAt j := by
  rw [Y, cut_coeff]
  simp only [yAt, cutAt, π₄₈, readY d phase num hproj]

theorem opX : op*(X d) = 9*(Y d) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  have h := int_coeff (Y d) j 9
  push_cast at h
  rw [op_coeff, h]
  simp only [polyAt, x_coeff d hproj, y_coeff d hproj]
  exact (twoRows j).1

theorem opY : op*(Y d) = -14*(Y d) - 9*(X d) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  have h := int_coeff (Y d) j (-14)
  have e := int_coeff (X d) j 9
  push_cast at h e
  rw [op_coeff, coeff_sub, Finsupp.sub_apply, h, e]
  simp only [polyAt, x_coeff d hproj, y_coeff d hproj]
  exact (twoRows j).2

theorem no_projected_torsion (u : A) (hu : (Y d) = u*(X d)) : ¬ IsOfFinOrder u := by
  apply no_period u (X d) _ 1
  · rw [x_coeff d hproj, nonzero_row]; norm_num
  · have hx := opX d hproj
    have hy := opY d hproj
    rw [hu] at hx hy
    linear_combination hy - u*hx

theorem no_torsion_of_counts :
    ¬ ∃ U : (AddMonoidAlgebra ℚ G)ˣ, IsOfFinOrder U ∧
      dilation 79 d = (U : AddMonoidAlgebra ℚ G) * pointSum d := by
  rintro ⟨U,hU,hD⟩
  apply no_projected_torsion d hproj (π₄₈ ↑U)
  · rw [Y, hD, map_mul, X]; ring
  · obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hU
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
    rw [← map_pow, ← Units.val_pow_eq_pow_val, he, Units.val_one, map_one]

end

theorem no_torsion :
    ¬ ∃ U : (AddMonoidAlgebra ℚ G)ˣ, IsOfFinOrder U ∧
      dilation 79 D = (U : AddMonoidAlgebra ℚ G) * pointSum D :=
  no_torsion_of_counts D projection

end
end TMC
