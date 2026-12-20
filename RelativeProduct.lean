module

public import Input

@[expose] public section

set_option autoImplicit false
namespace TMC
open Pack Input

theorem treeSize : relative.size = 6241 := by decide +kernel


private theorem repCert (a k r : ℕ) (hk : 1 < k)
    (h : r*k + 1 = a + r) : (a-1)/(k-1) = r := by
  have h1 := Nat.mul_le_mul_left r (show 1 ≤ k by omega)
  rw [Nat.mul_one] at h1
  have e : a - 1 = r * (k - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  rw [e, Nat.mul_div_cancel _ (show 0 < k - 1 by omega)]

private theorem foldCert (x y b u v : ℕ) (hb : 0 < b)
    (h : x + v*b + u = y + u*b + v) : x % (b-1) = y % (b-1) := by
  have e : x + v*(b-1) = y + u*(b-1) := by
    have i := Nat.mul_le_mul_left u hb
    have j := Nat.mul_le_mul_left v hb
    simp only [Nat.mul_one, Nat.mul_sub] at i j ⊢
    omega
  exact (Nat.add_mul_mod_self_right x v (b-1)).symm.trans
    ((congrArg (fun z => z % (b-1)) e).trans (Nat.add_mul_mod_self_right y u (b-1)))

private def shortRep : ℕ :=
  let r1 : ℕ := 1
  let r2 := (r1 <<< 162292) + r1
  let r3 := (r2 <<< 162292) + 1
  let r6 := (r3 <<< 486876) + r3
  let r7 := (r6 <<< 162292) + 1
  let r14 := (r7 <<< 1136044) + r7
  let r15 := (r14 <<< 162292) + 1
  let r30 := (r15 <<< 2434380) + r15
  let r60 := (r30 <<< 4868760) + r30
  let r120 := (r60 <<< 9737520) + r60
  r120

private def longRep : ℕ :=
  let r1 : ℕ := 1
  let r2 := (r1 <<< 26) + r1
  let r4 := (r2 <<< 52) + r2
  let r5 := (r4 <<< 26) + 1
  let r10 := (r5 <<< 130) + r5
  let r11 := (r10 <<< 26) + 1
  let r22 := (r11 <<< 286) + r11
  let r44 := (r22 <<< 572) + r22
  let r45 := (r44 <<< 26) + 1
  let r90 := (r45 <<< 1170) + r45
  let r91 := (r90 <<< 26) + 1
  let r182 := (r91 <<< 2366) + r91
  let r364 := (r182 <<< 4732) + r182
  let r365 := (r364 <<< 26) + 1
  let r730 := (r365 <<< 9490) + r365
  let r731 := (r730 <<< 26) + 1
  let r1462 := (r731 <<< 19006) + r731
  let r2924 := (r1462 <<< 38012) + r1462
  let r2925 := (r2924 <<< 26) + 1
  let r5850 := (r2925 <<< 76050) + r2925
  let r5851 := (r5850 <<< 26) + 1
  let r11702 := (r5851 <<< 152126) + r5851
  let r11703 := (r11702 <<< 26) + 1
  let r23406 := (r11703 <<< 304278) + r11703
  let r23407 := (r23406 <<< 26) + 1
  let r46814 := (r23407 <<< 608582) + r23407
  let r46815 := (r46814 <<< 26) + 1
  let r93630 := (r46815 <<< 1217190) + r46815
  let r187260 := (r93630 <<< 2434380) + r93630
  let r374520 := (r187260 <<< 4868760) + r187260
  let r749040 := (r374520 <<< 9737520) + r374520
  r749040


/- The negative differences at a node consist of the two subtrees
   (shifted to the common span) and the pairs crossing its split.
   This supplies an explicit witness for a multiple of the modulus. -/
private def wrap : Gaps → ℕ
  | .leaf => 0
  | .node l d r =>
      (wrap l <<< (26*(d + r.span))) + (wrap r <<< (26*(l.span + d))) +
      l.forward * r.backward

/- Keep the arithmetic symbolic until the group ring argument.
   In particular no concrete division of packed integers is needed. -/
def PackedCert (t : Gaps) (m h : ℕ) : Prop :=
  ∃ r s w : ℕ, 1 < placeVal h ∧ 1 < base ∧ 0 < placeVal m ∧
    r*placeVal h + 1 = placeVal m + r ∧ s*base + 1 = placeVal m + s ∧
    (t.forward*t.backward + placeVal t.span*(52*r)) + w*placeVal m + 0 =
      placeVal t.span*(6241+52*s) + 0*placeVal m + w

theorem PackedCert.residue {t : Gaps} {m h : ℕ} (hh : PackedCert t m h) :
    (t.forward*t.backward + placeVal t.span * (52*((placeVal m-1)/(placeVal h-1))))
          % modulus m =
        (placeVal t.span * (6241+52*((placeVal m-1)/(base-1)))) % modulus m := by
  obtain ⟨r,s,w,hk,ha,hb,hr,hs,hw⟩ := hh
  rw [repCert _ _ r hk hr,repCert _ _ s ha hs]
  exact foldCert _ _ (placeVal m) 0 w hb hw

set_option maxRecDepth 8192 in
set_option shiftLeft.threshold 20000000 in
set_option maxHeartbeats 8000000 in
theorem relProduct : PackedCert relative 749040 6242 :=
  ⟨shortRep, longRep, wrap relative,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end TMC
