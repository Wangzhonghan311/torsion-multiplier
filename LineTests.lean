module

public import Line
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/- Each test covers all nine ordered pairs of translations. There are 40
   projective directions. Their separation property is proved in BaseChecks. -/
set_option autoImplicit false
namespace TMC

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private theorem line0 : ∀ s u : S, baseTest 0 s u := by decide +kernel
private theorem line1 : ∀ s u : S, baseTest 1 s u := by decide +kernel
private theorem line2 : ∀ s u : S, baseTest 2 s u := by decide +kernel
private theorem line3 : ∀ s u : S, baseTest 3 s u := by decide +kernel
private theorem line4 : ∀ s u : S, baseTest 4 s u := by decide +kernel
private theorem line5 : ∀ s u : S, baseTest 5 s u := by decide +kernel
private theorem line6 : ∀ s u : S, baseTest 6 s u := by decide +kernel
private theorem line7 : ∀ s u : S, baseTest 7 s u := by decide +kernel
private theorem line8 : ∀ s u : S, baseTest 8 s u := by decide +kernel
private theorem line9 : ∀ s u : S, baseTest 9 s u := by decide +kernel
private theorem line10 : ∀ s u : S, baseTest 10 s u := by decide +kernel
private theorem line11 : ∀ s u : S, baseTest 11 s u := by decide +kernel
private theorem line12 : ∀ s u : S, baseTest 12 s u := by decide +kernel
private theorem line13 : ∀ s u : S, baseTest 13 s u := by decide +kernel
private theorem line14 : ∀ s u : S, baseTest 14 s u := by decide +kernel
private theorem line15 : ∀ s u : S, baseTest 15 s u := by decide +kernel
private theorem line16 : ∀ s u : S, baseTest 16 s u := by decide +kernel
private theorem line17 : ∀ s u : S, baseTest 17 s u := by decide +kernel
private theorem line18 : ∀ s u : S, baseTest 18 s u := by decide +kernel
private theorem line19 : ∀ s u : S, baseTest 19 s u := by decide +kernel
private theorem line20 : ∀ s u : S, baseTest 20 s u := by decide +kernel
private theorem line21 : ∀ s u : S, baseTest 21 s u := by decide +kernel
private theorem line22 : ∀ s u : S, baseTest 22 s u := by decide +kernel
private theorem line23 : ∀ s u : S, baseTest 23 s u := by decide +kernel
private theorem line24 : ∀ s u : S, baseTest 24 s u := by decide +kernel
private theorem line25 : ∀ s u : S, baseTest 25 s u := by decide +kernel
private theorem line26 : ∀ s u : S, baseTest 26 s u := by decide +kernel
private theorem line27 : ∀ s u : S, baseTest 27 s u := by decide +kernel
private theorem line28 : ∀ s u : S, baseTest 28 s u := by decide +kernel
private theorem line29 : ∀ s u : S, baseTest 29 s u := by decide +kernel
private theorem line30 : ∀ s u : S, baseTest 30 s u := by decide +kernel
private theorem line31 : ∀ s u : S, baseTest 31 s u := by decide +kernel
private theorem line32 : ∀ s u : S, baseTest 32 s u := by decide +kernel
private theorem line33 : ∀ s u : S, baseTest 33 s u := by decide +kernel
private theorem line34 : ∀ s u : S, baseTest 34 s u := by decide +kernel
private theorem line35 : ∀ s u : S, baseTest 35 s u := by decide +kernel
private theorem line36 : ∀ s u : S, baseTest 36 s u := by decide +kernel
private theorem line37 : ∀ s u : S, baseTest 37 s u := by decide +kernel
private theorem line38 : ∀ s u : S, baseTest 38 s u := by decide +kernel
private theorem line39 : ∀ s u : S, baseTest 39 s u := by decide +kernel

theorem lineTests (i : T) : ∀ s u : S, baseTest i s u := by
  have hi : i.val < 40 := i.val_lt
  have he := ZMod.natCast_zmod_val i
  rw [← he]
  generalize i.val = j at hi ⊢
  interval_cases j
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30
  · exact line31
  · exact line32
  · exact line33
  · exact line34
  · exact line35
  · exact line36
  · exact line37
  · exact line38
  · exact line39

end TMC
