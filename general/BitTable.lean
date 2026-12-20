import CoordinateSum
import LineMask

/-! Lossless transfer from finite field-valued tests to equal-width
bit views and proof symbols. The two decoders are total. Only honest
inputs need to round-trip, and distinct slots can ask the same point. -/
namespace General.Compressed

structure BitTable (V J X Y W : Type) (m t s x : ℕ) where
  tape : V ≃ Fin t
  slot : J ≃ Fin s
  point : X ≃ Fin x
  ask : V → J → X
  ok : V → W → Prop
  reply : J → W → Y
  pack : W → Cube m
  unpack : Point → W
  enc : Y → Cube m
  dec : Cube m → Y
  view_id : ∀ w, unpack (List.ofFn (pack w)) = w
  symbol_id : ∀ y, dec (enc y) = y

namespace BitTable
open Finset
variable {V J X Y W : Type} {m t s x : ℕ} (B : BitTable V J X Y W m t s x)

def test : ViewTest m where
  tapes := t
  slots := s
  query i j := if hi : i < t then if hj : j < s then
      (B.point (B.ask (B.tape.symm ⟨i,hi⟩) (B.slot.symm ⟨j,hj⟩))).val
    else 0 else 0
  answer _ j w := if hj : j < s then
    B.enc (B.reply (B.slot.symm ⟨j,hj⟩) (B.unpack (List.ofFn w))) else fun _ => false

open Classical in
noncomputable def check (i : ℕ) (w : Point) : Bool :=
  if hi : i < t then decide (B.ok (B.tape.symm ⟨i,hi⟩) (B.unpack w)) else false

theorem check_at (v : V) (w : Point) :
    B.check (B.tape v).val w = true ↔ B.ok v (B.unpack w) := by
  simp [check]

theorem query_at (v : V) (j : J) :
    B.test.query (B.tape v).val (B.slot j).val = (B.point (B.ask v j)).val := by
  simp [test]

theorem answer_at (v : V) (j : J) (w : Cube m) :
    B.test.answer (B.tape v).val (B.slot j).val w =
      B.enc (B.reply j (B.unpack (List.ofFn w))) := by
  simp [test]

theorem yes (h : ∃ f : X → Y, ∀ v, ∃ w, B.ok v w ∧ ∀ j, f (B.ask v j) = B.reply j w) :
    B.test.HasProof B.check := by
  obtain ⟨f,h⟩ := h
  choose w hw ha using h
  let view (i : ℕ) : Cube m := if hi : i < t then B.pack (w (B.tape.symm ⟨i,hi⟩)) else fun _ => false
  let proof (i : ℕ) : Cube m := if hi : i < x then B.enc (f (B.point.symm ⟨i,hi⟩)) else fun _ => false
  refine ⟨proof,view,?_,?_⟩
  · intro i hi
    change i < t at hi
    simp [check,view,hi,B.view_id,hw]
  · intro i hi j hj
    change i < t at hi
    change j < s at hj
    simp [test,hi,hj,proof,view,B.view_id,ha]

theorem range_equiv {α : Type} [Fintype α] {n : ℕ} (e : α ≃ Fin n) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f i = ∑ a, f (e a).val := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp e (fun i => f i.val)).symm

theorem no [Fintype V] [Fintype J] [DecidableEq Y] {δ : ℝ}
    (h : ∀ (f : X → Y) (w : V → W), (∀ v, B.ok v (w v)) →
      (∑ v, ∑ j, LineTest.hit (f (B.ask v j)) (B.reply j (w v))) ≤ δ * t * s) :
    B.test.SoundOnViews B.check δ := by
  intro p v hv
  let w (a : V) := B.unpack (List.ofFn (v (B.tape a).val))
  let f (z : X) := B.dec (p (B.point z).val)
  have valid (a : V) : B.ok a (w a) := (B.check_at a _).mp (hv _ (B.tape a).isLt)
  change B.test.score p v ≤ δ * ((t*s : ℕ) : ℝ)
  rw [ViewTest.score_eq,ViewTest.positions,sum_product,Nat.cast_mul,← mul_assoc]
  change (∑ i ∈ range t, ∑ j ∈ range s,
    if B.test.answer i j (v i) = p (B.test.query i j) then (1:ℝ) else 0) ≤ _
  rw [range_equiv B.tape]
  refine le_trans ?_ (h f w valid)
  refine sum_le_sum fun a _ => ?_
  rw [range_equiv B.slot]
  refine sum_le_sum fun j _ => ?_
  rw [B.query_at,B.answer_at]
  split
  next eq =>
    have he : f (B.ask a j) = B.reply j (w a) := by
      unfold f
      rw [← eq,B.symbol_id]
    simp [LineTest.hit,he]
  next => unfold LineTest.hit; split <;> norm_num

end BitTable
end General.Compressed
