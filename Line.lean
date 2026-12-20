module

public import BasicTables
public import PackAgg

@[expose] public section

set_option autoImplicit false
namespace TMC
open Pack
abbrev L120 := ZMod 120
def label (u : S) (t : T) : L120 := ↑(40*u.val+3*t.val : ℕ)
def tag (f : V) (g : E) : L120 := label (dot f g.1) g.2
def pos (f : V) (s : S) := agg (block s) (fun g => placeVal (tag f g).val)
def neg (f : V) (s : S) := agg (block s) (fun g => placeVal (-tag f g).val)
def baseTest (i : T) (s u : S) : Prop :=
  pos (normal i.val) s * neg (normal i.val) u % modulus 120 =
    (37908*((placeVal 120 - 1)/(base-1)) + 729 * placeVal (label (s-u) 0).val) % modulus 120

instance (i : T) (s u : S) : Decidable (baseTest i s u) := by unfold baseTest; infer_instance

lemma dot_sub (f x y : V) : dot f (x-y) = dot f x - dot f y := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

lemma dot_add (f x y : V) : dot f (x+y) = dot f x + dot f y := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

lemma label_add (a b : S) (t u : T) :
    label (a+b) (t+u) = label a t + label b u := by
  apply ZMod.val_injective
  simp only [label, ZMod.val_natCast, ZMod.val_add]
  omega

lemma label_inj (a b : S) (t u : T) :
    label a t = label b u ↔ a=b ∧ t=u := by
  constructor
  · intro h
    have he := congrArg ZMod.val h
    simp only [label, ZMod.val_natCast] at he
    have ha := a.val_lt
    have hb := b.val_lt
    have ht := t.val_lt
    have hu := u.val_lt
    constructor <;> apply ZMod.val_injective <;> omega
  · rintro ⟨rfl,rfl⟩; rfl

lemma tag_sub (f : V) (x y : E) :
    tag f x - tag f y = tag f (x-y) := by
  simp only [tag, Prod.fst_sub, Prod.snd_sub, dot_sub]
  rw [sub_eq_iff_eq_add, ← label_add, sub_add_cancel, sub_add_cancel]

end TMC
