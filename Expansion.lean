module

public import Embed

@[expose] public section

set_option autoImplicit false
namespace TMC

def hit {A : Type} [DecidableEq A] (x y : A) : ℕ := if x = y then 1 else 0

lemma hit_prod {A B : Type} [DecidableEq A] [DecidableEq B]
    (x : A × B) (y : A) (z : B) :
    hit x (y,z) = hit x.1 y * hit x.2 z := by
  simp only [hit, Prod.ext_iff, ite_mul, one_mul, zero_mul, ← ite_and]

lemma hit_sum {A : Type} [DecidableEq A] [Fintype A] (i : A) (f : A → ℕ) :
    (∑ j, hit i j * f j) = f i := by
  simp [hit, ite_mul]

lemma split_hit (a b : K) (u v : E) (x : V) (c : C) :
    hit (place a.2 u - place b.2 v) (x,c) =
    ∑ t : T, ∑ s : S, hit (a-b) (s, c-shift t) * hit (u-v) (x,t) := by
  conv_rhs =>
    simp only [hit_prod (a-b), hit_prod (u-v), mul_assoc, hit_sum]
  have h : ∀ t, hit (a-b).2 (c-shift t) * (hit (u-v).1 x * hit (u-v).2 t) =
      hit (u-v).2 t * (hit (u-v).1 x * hit (a-b).2 (c-shift t)) := by
    intro t; ac_rfl
  simp only [h, hit_sum]
  simp only [hit, place_eq, Prod.snd_sub, ite_mul, one_mul, zero_mul, ← ite_and]

lemma group_fibers (x : V) (c : C) :
    corr rawD rawD (x,c) =
      agg R (fun a => agg R (fun b =>
        agg (block a.1) (fun u => agg (block b.1) (fun v =>
          hit (place a.2 u - place b.2 v) (x,c))))) := by
  simp only [corr, rawD, agg_flat, agg_map]
  apply agg_congr; intro a
  exact agg_comm (block a.1) R (fun u b => agg (block b.1) fun v => hit (place a.2 u - place b.2 v) (x,c))

lemma decompose (x : V) (c : C) :
    corr rawD rawD (x,c) = ∑ t : T, ∑ s : S,
      agg R (fun a => agg R (fun b =>
        hit (a-b) (s, c-shift t) * corr (block a.1) (block b.1) (x,t))) := by
  rw [group_fibers]
  simp only [split_hit, agg_fintype, agg_times]
  rfl

end TMC
