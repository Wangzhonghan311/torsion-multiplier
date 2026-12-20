module

public import Lift
public import PhaseData

@[expose] public section

/- Coefficient counts for the order-48 quotient. Rotation by 31 allows use of
   exactly the same relative-set polynomial as in the difference identity. -/
set_option autoImplicit false
namespace TMC
open Pack Input

lemma base_word (s : S) :
    agg (block s) (fun e => word (baseEta e)) = word (common s) * (baseWord 0 : W 48) := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ (modulus 48)).mpr (base_phase s)
  rw [Nat.cast_mul, pv, Nat.cast_pow] at e
  rw [word, ← e, baseWord, agg_cast]
  simp only [word, pv, Nat.cast_pow]

def rphase (r : K) := 31 * legₘ r.2 + common r.1

lemma rphase_nat (i : ℕ) : rphase (toK (↑i : L)) = (↑i : J) := by
  rw [map_natCast]
  change 31 * legₘ (↑i : C) + 31 * leg₃ (↑i : S) = (i : J)
  apply ZMod.val_injective
  simp only [legₘ, leg₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.val_add, ZMod.val_natCast,
    ZMod.val_mul, ZMod.val_ofNat]
  omega

lemma eta_place (a : C) (e : E) :
    eta (place a e) = (31 * legₘ a) + baseEta e := by
  simp only [eta, baseEta, phase, AddMonoidHom.coe_mk, ZeroHom.coe_mk, place,
    zero_add, map_add]
  ring

lemma fiber_word (r : K) :
    agg (block r.1) (fun e => word (eta (place r.2 e))) =
      word (rphase r) * (baseWord 0 : W 48) := by
  simp only [eta_place, word_add, agg_distL, base_word]
  rw [rphase, word_add, mul_assoc]

lemma rel_word :
    agg R (fun r => word (rphase r)) = (↑(placeVal 134 * relative.forward) : W 48) := by
  rw [R, indices, agg_map, agg_map, Nat.cast_mul, Gaps.forward_eq, Gaps.pv_cast]
  simp only [rphase_nat]
  simp only [Nat.cast_add, word_add, agg_distL]

lemma eta_projection : proj rawD eta = fibers := by
  apply check_projection rawD eta fibers (by rw [dLength]; decide) fibers_small
  rw [rawD, agg_flat]
  simp only [agg_map, fiber_word, agg_distR, rel_word]
  rw [as_nat, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact final_product

theorem projection (j : J) : (∑ x ∈ D, hit (phase x) j) = num j := by
  have h := congrFun eta_projection (31*j)
  have htop : (31 : J) * 31 = 1 := by decide
  have hj (x : J) : (31:J) * x = 31*j ↔ x = j := by
    constructor
    · intro he
      have ee := congrArg ((31:J) * ·) he
      simpa only [← mul_assoc, htop, one_mul] using ee
    · rintro rfl; rfl
  rw [D, List.sum_toFinset _ binary]
  simp only [proj, eta, fibers, hj, ← mul_assoc, htop, one_mul] at h
  exact h

end TMC
