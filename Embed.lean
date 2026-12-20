module

public import ExampleData

@[expose] public section

set_option autoImplicit false
namespace TMC

lemma shift_val (t : T) : (shift t).val = 6242 * t.val := by
  have := t.val_lt
  exact ZMod.val_natCast_of_lt (by omega)

lemma shift_inj : Function.Injective shift := by
  intro a b h
  have hh := congrArg ZMod.val h
  rw [shift_val, shift_val] at hh
  apply ZMod.val_injective
  omega

lemma shift_add (a b : T) : shift (a+b) = shift a + shift b := by
  apply ZMod.val_injective
  rw [shift_val, ZMod.val_add, ZMod.val_add, shift_val, shift_val]
  omega

lemma shift_sub (a b : T) : shift (a-b) = shift a - shift b := by
  rw [eq_sub_iff_add_eq, ← shift_add, sub_add_cancel]

@[simp] lemma shift_zero : shift 0 = 0 := by simp [shift]

lemma exists_shift (c : C) : (∃ t, shift t = c) ↔ c.val % 6242 = 0 := by
  constructor
  · rintro ⟨t,rfl⟩; rw [shift_val]; omega
  · intro h
    have hc := c.val_lt
    refine ⟨↑(c.val / 6242), ?_⟩
    apply ZMod.val_injective
    rw [shift_val, ZMod.val_natCast]
    omega

lemma outside (c : C) (h : ¬ ∃ t, shift t = c) (t : T) :
    (c - shift t).val % 6242 ≠ 0 := by
  intro he
  obtain ⟨u,hu⟩ := (exists_shift _).mpr he
  exact h ⟨u+t, by rw [shift_add, hu, sub_add_cancel]⟩

lemma place_eq (a b : C) (u v : E) (x : V) (c : C) :
    place a u - place b v = (x,c) ↔
    (u-v).1 = x ∧ a-b = c - shift (u-v).2 := by
  simp only [place, Prod.mk_sub_mk, Prod.mk.injEq, Prod.fst_sub, Prod.snd_sub, shift_sub]
  rw [add_sub_add_comm, eq_sub_iff_add_eq]

end TMC
