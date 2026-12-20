module

public import Line
public import Relative
public import Expansion
public import Mathlib.Algebra.Group.Hom.Defs

@[expose] public section

/- Projection of the binary set to C₄₈, with multiplicities. -/
set_option autoImplicit false
namespace TMC
open Pack Input

def leg₃ : S →+ J where
  toFun s := ↑(16*s.val)
  map_zero' := by simp
  map_add' x y := by
    apply ZMod.val_injective
    simp only [ZMod.val_natCast, ZMod.val_add]
    omega

def legₘ : C →+ J where
  toFun c := ↑(15*c.val)
  map_zero' := by simp
  map_add' x y := by
    apply ZMod.val_injective
    simp only [ZMod.val_natCast, ZMod.val_add]
    omega

def phase : G →+ J where
  toFun g := leg₃ (g.1.1 + g.1.2.1 + g.1.2.2.1) + legₘ g.2
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ac_rfl

theorem phase_order : phase ((1,0,0,0), -1) = 1 := by decide

def table : Vector ℕ 48 := #v[
  277161, 277290, 277413, 277236, 278262, 277362, 277287, 277290,
  277212, 277092, 277500, 276966, 277308, 277290, 278022, 277272,
  277548, 277632, 277413, 277290, 276804, 277218, 277296, 277812,
  277212, 277290, 277185, 277614, 277254, 276948, 278022, 277290,
  277161, 276948, 277044, 277344, 276804, 277290, 277287, 276768,
  277446, 277488, 277185, 277290, 277308, 277632, 277959, 277308]

def num (j : J) : ℕ := table[((enc 48) j).val]

/- The change of coordinates by 31 is involutive on C₄₈.
   The two contributions from a relative exponent i then sum to i. -/
def eta (g : G) : J := 31 * phase g
def fibers (i : J) : ℕ := num (31*i)
def baseEta (e : E) := eta (place 0 e)
def baseWord (s : S) := agg (block s) (fun e => placeVal (baseEta e).val)
def common (s : S) := 31 * leg₃ s

theorem fibers_small : ∀ j, fibers j < base-1 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem base_phase : ∀ s : S,
    baseWord s % modulus 48 =
      (placeVal (common s).val * baseWord 0) % modulus 48 := by decide +kernel


/- Reduce exponents before constructing the packed integer in the 48-fold quotient. -/
private def shortForward : Gaps → ℕ
  | .leaf => 1
  | .node l d r => shortForward l + placeVal ((l.span+d)%48) * shortForward r

private theorem shortForward_eq (t : Gaps) :
    (↑t.forward : W 48) = (↑(shortForward t) : W 48) := by
  induction t with
  | leaf => rfl
  | node l d r hl hr =>
    have eq : ((↑((l.span+d)%48)) : ZMod 48) = ↑(l.span+d) := by
      apply ZMod.val_injective
      simp only [ZMod.val_natCast, Nat.mod_mod]
    rw [Gaps.forward, shortForward, Nat.cast_add, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul, hl, hr, Gaps.pv_cast, Gaps.pv_cast, eq]

private theorem transfer (t : Gaps) (a b y : ℕ)
    (h : (a * shortForward t * b) % modulus 48 = y % modulus 48) :
    (a * t.forward * b) % modulus 48 = y % modulus 48 := by
  have g := (ZMod.natCast_eq_natCast_iff _ _ (modulus 48)).mpr h
  apply (ZMod.natCast_eq_natCast_iff _ _ (modulus 48)).mp
  simp only [Nat.cast_mul] at g ⊢
  rw [shortForward_eq]
  exact g

set_option maxHeartbeats 5000000 in
theorem final_product :
    (placeVal 134 * relative.forward * baseWord 0) % modulus 48 =
      natural fibers % modulus 48 :=
  transfer relative (placeVal 134) (baseWord 0) (natural fibers) (by decide +kernel)

end TMC
