module

public import ExampleData
public import RelativeProduct
public import Stripe

@[expose] public section

set_option autoImplicit false
namespace TMC
open Pack Input

theorem indLength : indices.length = 6241 := by
  rw [indices, List.length_map, Gaps.length, treeSize]

theorem rLength : R.length = 6241 := by rw [R, List.length_map, indLength]

private theorem from_residue {m h r : ℕ} [NeZero m] (t : Gaps) (a : ℕ)
    (hp : 0 < h) (hm : h*r = m)
    (he : (t.forward*t.backward + placeVal t.span * (52*((placeVal m-1)/(placeVal h-1))))
          % modulus m =
        (placeVal t.span * (6241+52*((placeVal m-1)/(base-1)))) % modulus m) :
    let l := t.pts.map (fun i => (↑(a+i) : ZMod m))
    agg l (fun x => word x) * agg l (fun x => word (-x)) = code (m:=m) (pattern h) := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ (modulus m)).mpr he
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at e
  have hpv := Gaps.pv_cast (m:=m) t.span
  rw [hpv, ← pattern_spec hp hm, mul_add] at e
  dsimp only
  apply word_cancel (t.span : ZMod m)
  rw [Gaps.product, Nat.cast_mul]
  exact add_right_cancel e

private theorem count_from_residue {m h r : ℕ} [NeZero m] (t : Gaps) (a : ℕ)
    (hl : t.size = 6241) (hp : 0 < h) (hm : h*r = m)
    (he : (t.forward*t.backward + placeVal t.span * (52*((placeVal m-1)/(placeVal h-1))))
          % modulus m =
        (placeVal t.span * (6241+52*((placeVal m-1)/(base-1)))) % modulus m) (g : ZMod m) :
    let l := t.pts.map (fun i => (↑(a+i) : ZMod m))
    corr l l g = pattern h g := by
  let l := t.pts.map (fun i => (↑(a+i) : ZMod m))
  have hsize : l.length = 6241 := by unfold l; rw [List.length_map, Gaps.length, hl]
  have hcheck := check_diff l l id id (pattern h)
    (by rw [hsize]; decide)
    (by intro j; unfold pattern; split_ifs <;> decide)
    (from_residue t a hp hm he)
  exact congrFun hcheck g

theorem indSpec (g : L) : corr indices indices g = pattern 6242 g :=
  count_from_residue relative 134 treeSize (by decide : 0 < 6242)
      (by decide : 6242 * 120 = 749040) relProduct g

theorem toK_cast (i : L) : toK i = (↑i.val, ↑i.val) := by
  change toK i = (i.val : K)
  rw [← map_natCast toK, ZMod.natCast_zmod_val]

def relTable (g : K) : ℕ :=
  if g = 0 then 6241 else if g.2.val % 6242 = 0 then 0 else 52

lemma match_coset (i : L) : relTable (toK i) = pattern 6242 i := by
  have h : (toK i).2.val % 6242 = i.val % 6242 := by
    rw [toK_cast]
    change (↑i.val : C).val % 6242 = _
    rw [ZMod.val_natCast]; omega
  have h0 : toK i = 0 ↔ i = 0 := (map_eq_zero_iff toK toK.injective)
  simp only [relTable, pattern, h, h0]

theorem relSpec (g : K) : corr R R g = relTable g := by
  obtain ⟨i,rfl⟩ := toK.surjective g
  rw [match_coset, ← indSpec]
  simp only [R, corr, agg_map, ← map_sub, EmbeddingLike.apply_eq_iff_eq]

end TMC
