module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Expansion
public import Relative
public import BaseChecks

@[expose] public section

set_option autoImplicit false
namespace TMC

lemma collect_term (s : S) (d : C) (g : E) (a b : K) :
    hit (a-b) (s,d) * corr (block a.1) (block b.1) g =
      baseTable s g * hit (a-b) (s,d) := by
  rw [baseSpec]
  by_cases h : a-b=(s,d)
  · have ha : a.1-b.1=s := congrArg Prod.fst h
    rw [ha, mul_comm]
  · simp [hit, h]

theorem formula (x : V) (c : C) :
    corr rawD rawD (x,c) = ∑ t : T, ∑ s : S,
      baseTable s (x,t) * relTable (s,c-shift t) := by
  rw [decompose]
  simp only [collect_term, agg_times, ← relSpec]
  rfl

lemma rel_outside (c : C) (h : ¬ ∃ t, shift t = c) (s : S) (t : T) :
    relTable (s,c-shift t) = 52 := by
  have ht : c - shift t ≠ 0 := fun he => h ⟨t,(sub_eq_zero.mp he).symm⟩
  simp [relTable, ht, outside c h t]

lemma rel_inside (s : S) (t u : T) :
    relTable (s,shift u - shift t) = 6241 * hit u t * hit (0 : S) s := by
  have h := (exists_shift (shift u-shift t)).mp ⟨u-t,shift_sub u t⟩
  have hz : (0:S) = s ↔ s = 0 := eq_comm
  by_cases hs : s = 0 <;> by_cases hu : u = t <;>
    simp [relTable, hit, h, hs, hz, hu, sub_eq_zero, shift_inj.eq_iff]

theorem inside_spec (x : V) (u : T) :
    corr rawD rawD (x,shift u) = 6241 * baseTable 0 (x,u) := by
  rw [formula]
  have h : ∀ (t : T) (s : S),
      baseTable s (x,t) * relTable (s,shift u-shift t) =
        hit (0 : S) s * (hit u t * (6241 * baseTable s (x,t))) := by
    intro t s; rw [rel_inside]; ac_rfl
  simp only [h, hit_sum]

theorem outside_spec (x : V) (c : C) (h : ¬ ∃ t, shift t = c) :
    corr rawD rawD (x,c) = 8762364 := by
  rw [formula]
  simp only [rel_outside c h, ← Finset.sum_mul, bTotal]
  rfl

theorem profile (g : G) :
    corr rawD rawD g = if g = 0 then 13312053 else 8762364 := by
  obtain ⟨x,c⟩ := g
  by_cases h : ∃ t, shift t = c
  · obtain ⟨u,rfl⟩ := h
    rw [inside_spec, bZero]
    have hu : shift u = 0 ↔ u = 0 := by
      exact (show shift u = shift 0 ↔ u = 0 from shift_inj.eq_iff)
    simp only [Prod.mk_eq_zero, hu]
    split <;> rfl
  · have hc : c ≠ 0 := fun hz => h ⟨0, shift_zero.trans hz.symm⟩
    rw [outside_spec x c h]
    simp [hc]

theorem dLength : rawD.length = 13312053 := by
  rw [rawD, List.length_flatMap]
  simp only [List.length_map, bLength, List.map_const', List.sum_replicate, rLength]
  rfl

theorem binary : rawD.Nodup := by
  apply nodup_of_diag
  simp only [profile, dLength, ite_true]

theorem dCard : D.card = 13312053 :=
  (List.toFinset_card_of_nodup binary).trans dLength

theorem allDifferences (g : G) :
    (∑ x ∈ D, ∑ y ∈ D, if x-y=g then (1:ℕ) else 0) =
      if g = 0 then 13312053 else 8762364 := by
  simp only [D, List.sum_toFinset _ binary]
  exact profile g

end TMC
