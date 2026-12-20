module

public import Pack

@[expose] public section

set_option autoImplicit false
namespace TMC
variable {X Y H : Type}

lemma agg_const [AddCommMonoid H] (l : List X) (c : H) : agg l (fun _ => c) = l.length • c := by
  simp [agg]

lemma agg_distL [Semiring H] (l : List X) (c : H) (f : X → H) :
    agg l (fun a => c * f a) = c * agg l f := List.sum_map_mul_left _ _ _

lemma agg_distR [Semiring H] (l : List X) (c : H) (f : X → H) :
    agg l (fun a => f a * c) = agg l f * c := List.sum_map_mul_right _ _ _

lemma agg_cast [Semiring H] (l : List X) (f : X → ℕ) :
    (↑(agg l f) : H) = agg l (fun x => ↑(f x)) := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

lemma agg_mono (l : List X) {f g : X → ℕ} (h : ∀ x, f x ≤ g x) : agg l f ≤ agg l g := by
  induction l with
  | nil => simp
  | cons x l ih => rw [agg_cons, agg_cons]; exact Nat.add_le_add (h x) ih

lemma agg_each (l : List X) (f : X → ℕ) (c : ℕ) (h : ∀ x, f x ≤ c) :
    agg l f ≤ l.length * c := by
  simpa only [agg_const, smul_eq_mul] using agg_mono (g:=fun _ => c) l h

def proj {m : ℕ} (l : List X) (f : X → ZMod m) (j : ZMod m) : ℕ :=
  agg l (fun x => if f x = j then 1 else 0)

def pdiff {m : ℕ} (l : List X) (r : List Y) (f : X → ZMod m) (g : Y → ZMod m)
    (j : ZMod m) : ℕ :=
  agg l (fun x => agg r (fun y => if f x-g y = j then 1 else 0))

namespace Pack
variable {m : ℕ} [NeZero m]

theorem pack_proj (l : List X) (f : X → ZMod m) :
    code (proj l f) = agg l (fun x => word (f x)) := by
  simp only [code, proj, agg_cast, ← agg_distR, ← agg_fintype,
    Nat.cast_ite, Nat.cast_zero, Nat.cast_one, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq]

theorem pack_diff (l : List X) (r : List Y) (f : X → ZMod m) (g : Y → ZMod m) :
    code (pdiff l r f g) = agg l (fun x => word (f x)) * agg r (fun y => word (-g y)) := by
  simp only [code, pdiff, agg_cast, ← agg_distR, ← agg_fintype,
    Nat.cast_ite, Nat.cast_zero, Nat.cast_one, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq, sub_eq_add_neg, word_add]
  simp only [agg_distL, agg_distR]

theorem check_projection (l : List X) (f : X → ZMod m) (t : ZMod m → ℕ)
    (hl : l.length < base-1) (ht : ∀ i, t i < base-1)
    (he : agg l (fun x => word (f x)) = code t) : proj l f = t := by
  apply unique _ _ _ ht ((pack_proj l f).trans he)
  intro j
  apply lt_of_le_of_lt _ hl
  unfold proj
  simpa only [mul_one] using agg_each l (fun x => if f x = j then 1 else 0) 1
    (fun x => by split <;> decide)

theorem check_diff (l : List X) (r : List Y) (f : X → ZMod m) (g : Y → ZMod m)
    (t : ZMod m → ℕ) (hl : l.length*r.length < base-1) (ht : ∀ i, t i < base-1)
    (he : agg l (fun x => word (f x)) * agg r (fun y => word (-g y)) = code t) :
    pdiff l r f g = t := by
  apply unique _ _ _ ht ((pack_diff l r f g).trans he)
  intro j
  apply lt_of_le_of_lt _ hl
  apply agg_each
  intro x
  simpa only [mul_one] using agg_each r (fun y => if f x-g y = j then 1 else 0) 1
    (fun y => by split <;> decide)

lemma all_words : (∑ i : ZMod m, word i) =
    (↑((placeVal m-1)/(base-1)) : W m) := by
  rw [by_val, pv, ← Nat.geomSum_eq (by decide : 2 ≤ base), Nat.cast_sum]
  simp only [word_cast, Nat.cast_pow]

end Pack
end TMC
