import DecodeCNF
import DecodeNodes
import Visible

/-! Always ask for the first copy. The list theorem holds for each
requested block individually, so no additional random copy is needed. -/
namespace General.Compressed.NandCode
open ClauseField.Layout

def request (w R j : ℕ) (i : Fin w) := j*R*w+i.val

def extendBits (m : ℕ) {w : ℕ} (a : Cube w) := shortSlice m 0 w (List.ofFn a)

namespace Witness
variable {m w R k i : ℕ} {c : NandCode} {T : ViewTest m} {ok : ℕ → Point → Bool}
    (h : Witness c w R k T ok i) (hr : 0 < R)
include h hr

theorem request_lt {j : ℕ} (hj : j < T.slots) (u : Fin w) :
    request w R j u < c.1 := by
  have b := Nat.mul_le_mul_right w
    (show j*R+1 ≤ T.slots*R+k from
      (Nat.mul_lt_mul_of_pos_right hj hr).trans_le (Nat.le_add_right _ _))
  rw [h.inputs]
  rw [Nat.add_mul,one_mul] at b
  exact lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) b

theorem requested {j : ℕ} (hj : j < T.slots) (u : Fin w) :
    request w R j u ∈ (formula c).vars := mentions (h.request_lt hr hj u)

theorem symbol_eq (σ : ClauseField.Solution (formula c)) (x : Solution c)
    (same : ∀ a : Fin c.1, x.val a = σ.val a) {j : ℕ} (hj : j < T.slots) :
    extendBits m (outputBits (request w R j) σ) = symbol w x (j*R) := by
  funext u
  unfold extendBits symbol shortSlice
  by_cases hu : u.val < w
  · rw [ite_eq_left hu,ite_eq_left hu,zero_add,getD_ofFn_lt _ _ hu,
      getD_ofFn_lt _ _ (show j*R*w+u.val < c.1 from h.request_lt hr hj ⟨u.val,hu⟩)]
    exact (same ⟨_,h.request_lt hr hj ⟨u.val,hu⟩⟩).symm
  · simp [hu]

theorem accept_inputs (y : Decoder.ValidView m ok i) :
    ∃ σ : ClauseField.Solution (formula c), ∀ j < T.slots,
      extendBits m (outputBits (request w R j) σ) = T.answer i j y.val := by
  obtain ⟨x,hx⟩ := h.forward y
  obtain ⟨σ,hs⟩ := formula_forward h.valid x
  exact ⟨σ,fun j hj => (h.symbol_eq hr σ x (fun a => (hs a).symm) hj).trans (hx j hj 0 hr)⟩

theorem recover_view (σ : ClauseField.Solution (formula c)) :
    ∃ y : Decoder.ValidView m ok i, ∀ j < T.slots,
      extendBits m (outputBits (request w R j) σ) = T.answer i j y.val := by
  obtain ⟨x,hx⟩ := formula_backward h.valid σ
  obtain ⟨y,hy⟩ := h.backward x
  exact ⟨y,fun j hj => (h.symbol_eq hr σ x hx hj).trans (hy j hj 0 hr)⟩

end Witness
end General.Compressed.NandCode
