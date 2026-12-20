module

public import Histogram
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

/- Exact base-2^26 encoding of a nonnegative cyclic histogram.
   The strict digit bound rules out both carries and all-ones wraparound. -/
set_option autoImplicit false
namespace TMC
namespace Pack

def base : ℕ := 67108864
def placeVal (i : ℕ) : ℕ := 1 <<< (26*i)
def modulus (m : ℕ) : ℕ := placeVal m - 1
abbrev W (m : ℕ) := ZMod (modulus m)

lemma pv (i : ℕ) : placeVal i = base ^ i := by
  rw [placeVal, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

lemma digits (n : ℕ) (u v : ℕ → ℕ)
    (hu : ∀ i, u i < base) (hv : ∀ i, v i < base)
    (e : ∑ i ∈ Finset.range n, u i * base^i = ∑ i ∈ Finset.range n, v i * base^i) :
    ∀ i < n, u i = v i := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    have front (f : ℕ → ℕ) :
        ∑ i ∈ Finset.range (n+1), f i * base^i =
        f 0 + base * ∑ i ∈ Finset.range n, f (i+1) * base^i := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]; ring
    rw [front, front] at e
    have h₀ := congrArg (· % base) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at h₀
    rw [h₀] at e
    have he := Nat.eq_of_mul_eq_mul_left (by decide : 0 < base) (Nat.add_left_cancel e)
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      exact ih (fun a => u (a+1)) (fun a => v (a+1))
        (fun a => hu (a+1)) (fun a => hv (a+1)) he i (by omega)

variable {m : ℕ} [NeZero m]

lemma by_val {H : Type} [AddCommMonoid H] (f : ZMod m → H) :
    ∑ i, f i = ∑ k ∈ Finset.range m, f k := by
  refine Finset.sum_bij' (fun i _ => i.val) (fun k _ => ↑k)
      (fun i _ => Finset.mem_range.mpr i.val_lt) (fun k _ => Finset.mem_univ _)
      (fun i _ => ZMod.natCast_zmod_val i) (fun k hk =>
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)) ?_
  intro i _; rw [ZMod.natCast_zmod_val]

def word (i : ZMod m) : W m := (base : W m)^i.val

omit [NeZero m] in
lemma word_cast (k : ℕ) : word (k : ZMod m) = (base : W m)^k := by
  have h : (base : W m)^m = 1 := by
    have e : ((↑(placeVal m - 1) : W m)) = 0 := ZMod.natCast_self (modulus m)
    have h₁ : 1 ≤ base^m := Nat.one_le_pow _ _ (by decide)
    rw [pv, Nat.cast_sub h₁, Nat.cast_pow, Nat.cast_one] at e
    exact sub_eq_zero.mp e
  rw [word, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, h, one_pow, mul_one]

omit [NeZero m] in
@[simp] lemma word_zero : word (0 : ZMod m) = 1 := by simp [word]
lemma word_add (i j : ZMod m) : word (i+j) = word i * word j := by
  calc
    _ = word ((↑(i.val+j.val) : ZMod m)) := by simp
    _ = _ := by rw [word_cast, pow_add]; rfl

def code (f : ZMod m → ℕ) : W m := ∑ i, (f i : W m) * word i

def natural (f : ZMod m → ℕ) : ℕ := ∑ i ∈ Finset.range m, f i * base^i

lemma as_nat (f : ZMod m → ℕ) : code f = ↑(natural f) := by
  rw [code, by_val, natural]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, word_cast]

lemma small (f : ZMod m → ℕ) (h : ∀ i, f i < base-1) : natural f < modulus m := by
  have hbase : (∑ i ∈ Finset.range m, base^i) * (base-1) = modulus m := by
    have hh := geom_sum_mul_add (base-1) m
    rw [Nat.sub_add_cancel (by decide : 1 ≤ base)] at hh
    rw [modulus, pv, ← hh, Nat.add_sub_cancel]
  rw [← hbase, Finset.sum_mul, natural]
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (NeZero.ne m))
  intro i _
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (h _) (Nat.pow_pos (by decide : 0 < base))

theorem unique (f g : ZMod m → ℕ) (hf : ∀ i, f i < base-1) (hg : ∀ i, g i < base-1)
    (e : code f = code g) : f = g := by
  rw [as_nat, as_nat, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.mod_eq_of_lt (small f hf), Nat.mod_eq_of_lt (small g hg)] at e
  funext i
  have ht := digits m (fun k => f k) (fun k => g k)
      (fun k => lt_trans (hf _) (by decide)) (fun k => lt_trans (hg _) (by decide)) e i.val i.val_lt
  rwa [ZMod.natCast_zmod_val] at ht

end Pack
end TMC
