module

public import PackAgg

@[expose] public section

set_option autoImplicit false
namespace TMC.Pack
variable {m : ℕ} [NeZero m]

theorem stripe {h r : ℕ} (hp : 0 < h) (hm : h*r=m) :
    (∑ i : ZMod m, if i.val % h = 0 then word i else 0) =
      (↑((placeVal m-1)/(placeVal h-1)) : W m) := by
  have hb : 2 ≤ base^h := one_lt_pow₀ (by decide : 1 < base) hp.ne'
  have he : placeVal m = (base^h)^r := by rw [pv, ← pow_mul, hm]
  rw [he, pv, ← Nat.geomSum_eq hb r, Nat.cast_sum, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => (↑(h*j) : ZMod m)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : h*j < m := hm ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hp
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hj', Nat.mul_mod_right]⟩
  · intro i hi j hj e
    have hi' : h*i < m := hm ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hp
    have hj' : h*j < m := hm ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hp
    have heq := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at heq
    exact Nat.eq_of_mul_eq_mul_left hp heq
  · intro x hx
    have ht := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hx).2)
    refine ⟨x.val / h, Finset.mem_range.mpr ?_, ?_⟩
    · apply Nat.lt_of_mul_lt_mul_left (a:=h)
      rw [ht, hm]
      exact x.val_lt
    · rw [ht, ZMod.natCast_zmod_val]
  · intro j _
    rw [word_cast, Nat.cast_pow, Nat.cast_pow, pow_mul]

def pattern (h : ℕ) (i : ZMod m) : ℕ :=
  if i = 0 then 6241 else if i.val % h = 0 then 0 else 52

theorem pattern_spec {h r : ℕ} (hp : 0 < h) (hm : h*r=m) :
    code (m:=m) (pattern h) + 52 * (↑((placeVal m-1)/(placeVal h-1)) : W m) =
      6241 + 52 * (↑((placeVal m-1)/(base-1)) : W m) := by
  have term (i : ZMod m) :
      (↑(pattern h i) : W m) * word i +
        52 * (if i.val % h = 0 then word i else 0) =
        (if i = 0 then 6241 else 0) + 52 * word i := by
    by_cases hi : i=0
    · subst i; simp [pattern]
    · by_cases hi' : i.val % h = 0 <;> simp [pattern, hi, hi']
  rw [← stripe hp hm, ← all_words, code, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [term, Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.mul_sum]

lemma word_cancel (i : ZMod m) {x y : W m} (h : word i*x = word i*y) : x=y := by
  have e := congrArg (word (-i) * ·) h
  simpa only [← mul_assoc, ← word_add, neg_add_cancel, word_zero, one_mul] using e

end TMC.Pack
