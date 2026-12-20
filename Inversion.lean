module

public import Line
public import Expansion

@[expose] public section

/- Reconstruction from the 40 projective directions in F₃⁴. -/
set_option autoImplicit false
namespace TMC
open Pack

def expected (d : S) (a : L120) : ℕ :=
  37908 + if label d 0 = a then 729 else 0

lemma expected_code (d : S) :
    code (expected d) =
      (↑(37908*((placeVal 120 - 1)/(base-1)) + 729 * placeVal (label d 0).val : ℕ) : W 120) := by
  simp only [Pack.code, expected, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq, ← Finset.mul_sum,
    all_words, Nat.cast_mul]
  rw [pv (label d 0).val, Nat.cast_pow]; rfl

lemma pos_eq (f : V) (s : S) :
    agg (block s) (fun g => word (tag f g)) = (pos f s : W 120) := by
  rw [pos, agg_cast]
  simp only [pv, Nat.cast_pow, word]

lemma neg_eq (f : V) (s : S) :
    agg (block s) (fun g => word (-tag f g)) = (neg f s : W 120) := by
  rw [neg, agg_cast]
  simp only [pv, Nat.cast_pow, word]

def view (i : T) (a b : E) (y : S) (t : T) : ℕ :=
  hit (tag (normal i.val) (a-b)) (label y t)

theorem read_line (i : T) (s u : S) (ht : baseTest i s u) (y : S) (t : T) :
    agg (block s) (fun a => agg (block u) (fun b => view i a b y t)) =
    expected (s-u) (label y t) := by
  have he := check_diff (block s) (block u) (tag (normal i.val)) (tag (normal i.val))
    (expected (s-u)) (by rw [bLength, bLength]; decide)
    (by intro j; unfold expected; split <;> decide)
    (by
      rw [pos_eq, neg_eq, ← Nat.cast_mul, expected_code, ZMod.natCast_eq_natCast_iff]
      exact ht)
  have h := congrFun he (label y t)
  simp only [pdiff, tag_sub] at h
  exact h

set_option maxHeartbeats 4000000 in
lemma orthogonal : ∀ x : V,
    (∑ i : T, hit (dot (normal i.val) x) 0) =
    13 + 27 * hit x 0 := by decide +kernel

lemma view_count (a b : E) (x : V) (t : T) :
    (∑ i : T, view i a b (dot (normal i.val) x) t) =
    13 * hit (a-b).2 t + 27 * hit (a-b) (x,t) := by
  rw [hit_prod]
  by_cases ht : (a-b).2 = t
  · have he (i : T) :
        view i a b (dot (normal i.val) x) t =
          hit (dot (normal i.val) ((a-b).1-x)) 0 := by
      simp only [view, hit, tag, label_inj, ht, and_true, dot_sub, sub_eq_zero]
    simp only [he, orthogonal]
    simp only [hit, sub_eq_zero, ht, ite_true, mul_one]
  · simp only [view, tag, hit, label_inj, ht, and_false, ite_false, Finset.sum_const_zero,
      mul_zero, add_zero]

lemma all_y (a b : E) (t : T) : (∑ y : S, view 0 a b y t) = hit (a-b).2 t := by
  simp only [view, tag, hit, label_inj]
  by_cases ht : (a-b).2 = t
  · simp [ht]
  · simp only [ht, and_false, ite_false, Finset.sum_const_zero]

def marginal (s : S) (t : T) := ∑ y : S, expected s (label y t)

lemma marginal_count (s u : S) (ht : baseTest 0 s u) (t : T) :
    agg (block s) (fun a => agg (block u) (fun b => hit (a-b).2 t)) =
      marginal (s-u) t := by
  simp only [marginal, ← read_line 0 s u ht, ← agg_fintype, all_y]

set_option maxHeartbeats 6000000 in
lemma model_zero : ∀ (s : S) (x : V),
    (∑ i : T, expected s (label (dot (normal i.val) x) 0)) =
    13 * marginal s 0 + 27 * baseTable s (x,0) := by decide +kernel

lemma reconstruction (s : S) (x : V) (t : T) :
    (∑ i : T, expected s (label (dot (normal i.val) x) t)) =
    13 * marginal s t + 27 * baseTable s (x,t) := by
  by_cases ht : t=0
  · subst t; exact model_zero s x
  · have hn := Ne.symm ht
    simp only [marginal, expected, label_inj, hn, and_false, ite_false, add_zero,
      Finset.sum_const, Finset.card_univ, ZMod.card, baseTable, ht]
    rfl

theorem invert_lines (s u : S) (ht : ∀ i, baseTest i s u) (x : V) (t : T) :
    corr (block s) (block u) (x,t) = baseTable (s-u) (x,t) := by
  have e := reconstruction (s-u) x t
  have ev (i : T) := read_line i s u (ht i) (dot (normal i.val) x) t
  simp only [← ev, ← agg_fintype, view_count, agg_add, agg_times,
    marginal_count s u (ht 0)] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27) (Nat.add_left_cancel e)

end TMC
