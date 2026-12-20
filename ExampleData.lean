module

public import Input
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Group.Prod

@[expose] public section

/- Explicit lists for one counterexample. The raw relative exponents are encoded
   by Input.relative. Their required properties are proved separately. -/
set_option autoImplicit false
namespace TMC

abbrev S := ZMod 3
abbrev T := ZMod 40
abbrev C := ZMod 249680
abbrev V := S × S × S × S
abbrev E := V × T
abbrev K := S × C
abbrev G := V × C
abbrev J := ZMod 48

def enc (n : ℕ) [NeZero n] : ZMod n ≃ Fin n := (ZMod.finEquiv n).toEquiv.symm

def joinCode {X Y : Type} {m n : ℕ} (a : X ≃ Fin m) (b : Y ≃ Fin n) :
    X × Y ≃ Fin (m*n) := (a.prodCongr b).trans finProdFinEquiv

def vCode : V ≃ Fin 81 := joinCode (enc 3) (joinCode (enc 3) (joinCode (enc 3) (enc 3)))

abbrev L := ZMod 749040
def toK : L ≃+* K := ZMod.chineseRemainder (by decide : Nat.Coprime 3 249680)
def indices : List L := Input.relative.pts.map (fun i => (↑(134+i : ℕ) : L))
def R : List K := indices.map toK

def chosen (j : ℕ) : V :=
  let s : S := if j < 4 then 1 else -1
  match j % 4 with
  | 0 => (1,s,s,0)
  | 1 => (1,-s,s,0)
  | 2 => (1,0,-s,0)
  | _ => (1,-s,0,0)

def vectors : List V := (List.finRange 81).map vCode.symm

def normalised (x : V) : Bool :=
  [x.1,x.2.1,x.2.2.1,x.2.2.2].find? (· != 0) == some 1

def ordinary : List V :=
  vectors.filter fun x => normalised x && !((List.range 8).map chosen).contains x

def normal (t : ℕ) : V :=
  if t % 5 = 0 then chosen (t / 5) else ordinary[t-1-t/5]?.getD 0

def dot (x y : V) : S :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2

/-- Translation by σ along the pivot. On a switched label use the
    pair-interchange description, which only depends on x₁ and x₂. -/
def accept (σ : S) (t : ℕ) (x : V) : Bool :=
  if t % 5 = 0 then
    let j := t / 5
    let evenZero := x.2.2.1 == 0 || x.2.1 + x.2.2.1 == 0
    let j' := if ((j % 2 == 1) == evenZero) then (j+4) % 8 else j
    dot (chosen j') x != σ
  else (dot (normal t) x == σ) == (t == 1)

def block (σ : S) : List E :=
  (List.range 40).flatMap fun t => (vectors.filter (accept σ t)).map fun x => (x,t)

def shift (t : T) : C := ↑(6242*t.val)

def place (c : C) (e : E) : G := (e.1,c + shift e.2)

def rawD : List G :=
  R.flatMap fun r => (block r.1).map (place r.2)

def D : Finset G := rawD.toFinset

end TMC
