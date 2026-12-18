import Std

/-! A small interface to the closure properties of polynomial time on finite data.
The only data used below are bits, unary naturals, products and explicit lists.
The interface lets the caller choose a machine model. -/
namespace Astra

abbrev TimeClass := {A B : Type} → (A → B) → Prop

structure ListOps (P : TimeClass) : Prop where
  ident {A : Type} : P (fun x : A => x)
  comp {A B C : Type} {f : A → B} {g : B → C} : P f → P g → P (fun x => g (f x))
  fst {A B : Type} : P (fun x : A × B => x.1)
  snd {A B : Type} : P (fun x : A × B => x.2)
  pair {A B C : Type} {f : A → B} {g : A → C} : P f → P g → P (fun x => (f x, g x))
  zero {A : Type} : P (fun _ : A => 0)
  succ : P Nat.succ
  eqNat : P (fun p : Nat × Nat => p.1 == p.2)
  branch {A B : Type} {b : A → Bool} {f g : A → B} :
    P b → P f → P g → P (fun x => if b x then f x else g x)
  nil {A B : Type} : P (fun _ : A => ([] : List B))
  cons {A B : Type} {f : A → B} {g : A → List B} :
    P f → P g → P (fun x => f x :: g x)
  zipIdx {A : Type} : P (fun xs : List A => xs.zipIdx)
  flatten {A : Type} : P (fun xs : List (List A) => xs.flatten)
  map {A B C : Type} {xs : A → List B} {body : A × B → C} :
    P xs → P body → P (fun x => (xs x).map fun y => body (x,y))

abbrev Bits := List Bool

/-- Polynomially bounded certificate definition relative to the chosen time class. -/
def InNP (P : TimeClass) (L : Bits → Prop) : Prop :=
  ∃ (v : Bits × Bits → Bool) (c k : Nat), P v ∧
    ∀ x, L x ↔ ∃ w : Bits, w.length ≤ c * (x.length + 1)^k ∧ v (x,w) = true

end Astra
