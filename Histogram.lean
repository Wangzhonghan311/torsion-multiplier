module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

/- Exact histograms of pairs. No assumptions about distinctness of the inputs. -/
set_option autoImplicit false
namespace TMC
variable {A B : Type} {H : Type} [AddCommMonoid H]

def agg (l : List A) (f : A → H) : H := (l.map f).sum

@[simp] lemma agg_nil (f : A → H) : agg [] f = 0 := rfl
@[simp] lemma agg_cons (x : A) (l : List A) (f : A → H) :
    agg (x :: l) f = f x + agg l f := by simp [agg]

lemma agg_congr (l : List A) {f g : A → H} (h : ∀ x, f x = g x) :
    agg l f = agg l g := by rw [funext h]

lemma agg_add (l : List A) (f g : A → H) :
    agg l (fun i => f i + g i) = agg l f + agg l g := List.sum_map_add

lemma agg_comm (l : List A) (m : List B) (f : A → B → H) :
    agg l (fun i => agg m (f i)) = agg m (fun j => agg l (fun i => f i j)) := by
  induction l with
  | nil => simp [agg]
  | cons x l ih => simp only [agg_cons, ih, agg_add]

lemma agg_fintype [Fintype B] (l : List A) (f : A → B → H) :
    agg l (fun i => ∑ j, f i j) = ∑ j, agg l (fun i => f i j) := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [agg_cons, ih, Finset.sum_add_distrib]

lemma agg_flat (l : List A) (rows : A → List B) (f : B → H) :
    agg (l.flatMap rows) f = agg l (fun i => agg (rows i) f) := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons, agg_cons, ← ih]; simp [agg]

lemma agg_map (l : List A) (f : A → B) (g : B → H) :
    agg (l.map f) g = agg l (fun i => g (f i)) := by simp [agg, Function.comp_def]

lemma agg_times (l : List A) (a : ℕ) (f : A → ℕ) :
    agg l (fun i => a * f i) = a * agg l f := List.sum_map_mul_left l f a

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def corr (l m : List G) (g : G) : ℕ :=
  agg l (fun x => agg m (fun y => if x-y=g then 1 else 0))

omit [AddCommGroup G] in
lemma agg_eq_count (l : List G) (x : G) :
    agg l (fun y => if x = y then 1 else 0 : G → ℕ) = l.count x := by
  induction l with
  | nil => simp
  | cons a l ih => rw [agg_cons, ih, List.count_cons]; simp only [beq_iff_eq]; simp only [eq_comm, add_comm]

lemma diag_cons (x : G) (l : List G) :
    corr (x::l) (x::l) 0 = 1 + l.count x + (l.count x + corr l l 0) := by
  simp only [corr, agg_cons, sub_eq_zero, ite_true, agg_add]
  rw [agg_eq_count]
  have h : agg l (fun y => if y = x then 1 else 0 : G → ℕ) = l.count x := by
    simpa only [eq_comm] using agg_eq_count l x
  rw [h]

lemma diag_le (l : List G) : l.length ≤ corr l l 0 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [diag_cons, List.length_cons]; omega

theorem nodup_of_diag (l : List G) (h : corr l l 0 = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [diag_cons, List.length_cons] at h
    have := diag_le l
    exact List.nodup_cons.mpr ⟨List.count_eq_zero.mp (by omega), ih (by omega)⟩

end TMC
