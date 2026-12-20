import Flip
import ProjectYes

/-! A successful row contains one old left label per neighbor of the
center. They must project to a common label and decode a common value.
The composed test reads only the neighbor selected by its read index. -/
namespace General.Compressed.Decoder
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

structure Star (U A X : Type) where
  center : ℕ → D.Rows T → U
  nbr : ℕ → U → Fin D.reads → ℕ
  proj : ℕ → U → Fin D.reads → X → A
  value : ℕ → D.Rows T → Fin D.reads → X → Option (Cube m)
  encode : X → Cube n
  parse : Cube n → X
  inverse : ∀ a, parse (encode a) = a
  get : ℕ → D.Rows T → Cube n → Fin D.reads → X
  claim : ℕ → D.Rows T → Cube n → A
  query : ∀ i < T.tapes, ∀ (e : D.Rows T) (s : Fin D.reads),
    D.query (i,e.1.val) e.2.val s.val = nbr i (center i e) s
  answer : ∀ i < T.tapes, ∀ (e : D.Rows T) a (s : Fin D.reads),
    D.answer (i,e.1.val) e.2.val s.val a = encode (get i e a s)
  check : ∀ i < T.tapes, ∀ (e : D.Rows T) a z,
    D.decode (i,e.1.val) e.2.val a = some z → ∀ s,
      proj i (center i e) s (get i e a s) = claim i e a ∧
      value i e s (get i e a s) = some z

namespace Star
variable {D T} {U A X : Type} (G : D.Star T U A X)

def flip : D.Flip T U A where
  center := G.center
  proj i q v s := G.proj i v s (G.parse (q (G.nbr i v s)))
  value i q e s := G.value i e s (G.parse (q (G.nbr i (G.center i e) s)))
  claim := G.claim
  agree := by
    intro i hi q e a s z h
    unfold project at h
    split at h
    next he =>
      rw [G.answer i hi e a s, G.query i hi e s] at he
      rw [← he,G.inverse]
      exact G.check i hi e a z h s
    · cases h

def Packs (b : ℕ) : Prop :=
  ∀ i < T.tapes, ∀ (e : D.Rows T) (l : Fin D.reads → X) (c : A) (z : Cube m),
    (∀ s, G.proj i (G.center i e) s (l s) = c ∧ G.value i e s (l s) = some z) →
    ∃ a : Cube n, Short b a ∧ G.get i e a = l ∧ D.decode (i,e.1.val) e.2.val a = some z

theorem perfect {ok : ℕ → Point → Bool} {b : ℕ} (pack : G.Packs b)
    (yes : ∀ i < T.tapes, ∀ y : ValidView m ok i, ∃ (l : ℕ → X) (f : U → A),
      ∀ (e : D.Rows T) s, let v := G.center i e
                          let a := l (G.nbr i v s)
                          G.proj i v s a = f v ∧ G.value i e s a = some (T.answer i e.1.val y.val)) :
    D.ProjectYes T ok b := by
  intro i hi y
  obtain ⟨l,f,h⟩ := yes i hi y
  choose x hs hg hd using fun e : D.Rows T => pack i hi e
    (fun s => l (G.nbr i (G.center i e) s)) (f (G.center i e))
    (T.answer i e.1.val y.val) (h e)
  let a := fun (r j : ℕ) => if hj : j < T.slots then
      if hr : r < D.coins then x (⟨j,hj⟩,⟨r,hr⟩) else fun _ => false
    else fun _ => false
  refine ⟨fun k => G.encode (l k),a, fun j hj r hr => ?_⟩
  let e : D.Rows T := (⟨j,hj⟩,⟨r,hr⟩)
  simp only [a, dite_eq_left hj, dite_eq_left hr]
  refine ⟨hs e, fun s hread => ?_⟩
  change D.project (i,e.1.val) e.2.val s (x e)
    (G.encode (l (D.query (i,e.1.val) e.2.val s))) = some (T.answer i e.1.val y.val)
  unfold project
  have ha := G.answer i hi e (x e) ⟨s,hread⟩
  have hq := G.query i hi e ⟨s,hread⟩
  simp only at ha hq
  rw [ha,hq,hg e,ite_eq_left rfl]
  exact hd e

end Star
end General.Compressed.Decoder
