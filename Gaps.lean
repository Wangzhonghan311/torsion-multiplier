module

public import PackAgg

@[expose] public section

/- A balanced gap tree. A leaf records one integer at local coordinate 0.
   In a node, the first point on the right is d past the last on the left.
   The polynomial and its reverse are evaluated using shifts and products. -/
set_option autoImplicit false
namespace TMC
open Pack

inductive Gaps where
  | leaf
  | node (l : Gaps) (d : ℕ) (r : Gaps)

namespace Gaps
def span : Gaps → ℕ
  | leaf => 0
  | node l d r => l.span + d + r.span

def pts : Gaps → List ℕ
  | leaf => [0]
  | node l d r => l.pts ++ r.pts.map (fun i => l.span + d + i)

def size : Gaps → ℕ
  | leaf => 1
  | node l _ r => l.size + r.size

def forward : Gaps → ℕ
  | leaf => 1
  | node l d r => l.forward + placeVal (l.span + d) * r.forward

def backward : Gaps → ℕ
  | leaf => 1
  | node l d r => placeVal (d + r.span) * l.backward + r.backward

theorem length (t : Gaps) : t.pts.length = t.size := by
  induction t with
  | leaf => rfl
  | node l d r hl hr => simp [pts, size, hl, hr]

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma pv_cast (k : ℕ) : (↑(placeVal k) : W m) = word (k : ZMod m) := by
  rw [pv, Nat.cast_pow, word_cast]

lemma append {A H : Type} [AddCommMonoid H] (l r : List A) (f : A → H) :
    agg (l ++ r) f = agg l f + agg r f := by simp [agg]

theorem forward_eq (t : Gaps) :
    (↑t.forward : W m) = agg t.pts (fun i => word (i : ZMod m)) := by
  induction t with
  | leaf => simp [forward, pts]
  | node l d r hl hr =>
    rw [forward, pts, append, agg_map, Nat.cast_add, Nat.cast_mul, hl, hr, pv_cast]
    simp only [Nat.cast_add, word_add, agg_distL]

theorem backward_eq (t : Gaps) :
    (↑t.backward : W m) = word (t.span : ZMod m) * agg t.pts (fun i => word (-(i : ZMod m))) := by
  induction t with
  | leaf => simp [backward, pts, span]
  | node l d r hl hr =>
    rw [backward, pts, append, agg_map, Nat.cast_add, Nat.cast_mul, hl, hr, pv_cast,
      mul_add, span]
    have hc (a : ZMod m) : word a * word (-a) = 1 := by rw [← word_add, add_neg_cancel, word_zero]
    have h (i : ℕ) : word (-((↑(l.span+d+i) : ZMod m))) =
        word (-(↑(l.span+d) : ZMod m)) * word (-(i:ZMod m)) := by
      rw [← word_add, ← neg_add, Nat.cast_add]
    rw [show (↑(l.span+d+r.span) : ZMod m) = ↑(l.span+d) + (r.span : ZMod m) by rw [Nat.cast_add]]
    simp only [h, agg_distL, word_add]
    congr 1
    · simp only [Nat.cast_add, word_add]; ac_rfl
    · rw [mul_mul_mul_comm, hc, one_mul]

theorem product (t : Gaps) (a : ℕ) :
    let l := t.pts.map (fun i => (↑(a+i) : ZMod m))
    word (t.span : ZMod m) *
      (agg l (fun x => word x) * agg l (fun x => word (-x))) =
      (↑(t.forward*t.backward) : W m) := by
  dsimp only
  rw [agg_map, agg_map, Nat.cast_mul, forward_eq, backward_eq]
  simp only [agg_distL, Nat.cast_add, word_add, neg_add]
  rw [mul_mul_mul_comm (word (a : ZMod m)), ← word_add, add_neg_cancel, word_zero, one_mul]
  ac_rfl

end Gaps
end TMC
