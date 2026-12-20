import StarPrimitives
import StarProof
import LocalCircuit

/-! A circuit may expose auxiliary input blocks. Give every visible symbol
R copies and use the extra coin to choose a copy. No read is added. -/
namespace General.Compressed

namespace StarGame
variable {m : ℕ} (G : StarGame m)

def visiblePos (R : ℕ) (p : Pos) (u : ℕ) : Pos :=
  (p.1,p.2*R + u / G.coins)

def visible (R : ℕ) : StarGame m where
  coins := R * G.coins
  reads := G.reads
  positive := G.positive
  bits := G.bits
  height := G.height
  center p u := G.center (G.visiblePos R p u) (u % G.coins)
  neighbor := G.neighbor
  project := G.project
  value p u := G.value (G.visiblePos R p u) (u % G.coins)

end StarGame

namespace StarPrimitives
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
variable {m : CNF ℕ → ℕ} (G : ∀ φ, StarGame (m φ)) (R : CNF ℕ → ℕ)

def visibleKey (k : InnerKey) : InnerKey :=
  (k.1,(G k.1).visiblePos (R k.1) k.2.1 k.2.2,k.2.2 % (G k.1).coins)

def visibleInput (z : EdgeLabel) : EdgeLabel := ((visibleKey G R z.1.1,z.1.2),z.2)

variable {G R} (M : StarPrimitives G) (hr : ComputableInPolyTime R encCNF encUnary)

include M hr in
theorem key_time : ComputableInPolyTime (visibleKey G R) encInner encInner := by
  have z : ComputableInPolyTime (fun k => k) encInner encInner := id'
  have k := M.coins.comp z.fst'
  have u := z.snd'.snd'
  have j := unary_add' (unary_mul' z.snd'.fst'.snd' (hr.comp z.fst')) (unary_div' u k)
  exact z.fst'.prod ((z.snd'.fst'.fst'.prod j).prod (unary_mod' u k))

include M hr in
theorem input_time : ComputableInPolyTime (visibleInput G R) encEdgeLabel encEdgeLabel := by
  have z : ComputableInPolyTime (fun k => k) encEdgeLabel encEdgeLabel := id'
  exact (((M.key_time hr).comp z.fst'.fst').prod z.fst'.snd').prod z.snd'

def visible (M : StarPrimitives G) (hr : ComputableInPolyTime R encCNF encUnary) :
    StarPrimitives (fun φ => (G φ).visible (R φ)) where
  coins := unary_mul' hr M.coins
  reads := M.reads
  bits := M.bits
  center := M.center.comp (M.key_time hr)
  neighbor := M.neighbor
  project := M.project ∘ visibleInput G R
  project_time := M.project_time.comp (M.input_time hr)
  project_spec _ _ _ _ _ := M.project_spec _ _ _ _ _
  value := M.value ∘ visibleInput G R
  value_time := M.value_time.comp (M.input_time hr)
  value_spec _ _ _ _ _ := M.value_spec _ _ _ _ _

end StarPrimitives

namespace NandCode
variable {m : ℕ}

/-- Only the prefix of R copies per slot represents the local word.
The suffix of k symbols may include a witness or a computation trace. -/
structure Witness (c : NandCode) (w R k : ℕ) (T : ViewTest m)
    (ok : ℕ → Point → Bool) (i : ℕ) : Prop where
  valid : WF c
  inputs : c.1 = (T.slots*R+k) * w
  forward : ∀ y : Decoder.ValidView m ok i, ∃ x : Solution c, ∀ j < T.slots, ∀ q < R,
    symbol w x (j*R+q) = T.answer i j y.val
  backward : ∀ x : Solution c, ∃ y : Decoder.ValidView m ok i, ∀ j < T.slots, ∀ q < R,
    symbol w x (j*R+q) = T.answer i j y.val

theorem Witness.pad {c : NandCode} {w R k i : ℕ} {T : ViewTest m} {ok : ℕ → Point → Bool}
    (h : Witness c w R k T ok i) (M : ℕ) : Witness (NandCode.pad M c) w R k T ok i where
  valid := wf_pad M h.valid
  inputs := h.inputs
  forward y := by
    obtain ⟨x,hx⟩ := h.forward y
    exact ⟨padEquiv M h.valid x,hx⟩
  backward x := h.backward ((padEquiv M h.valid).symm x)

end NandCode
end General.Compressed
