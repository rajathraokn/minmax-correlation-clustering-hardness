import WireLookup
import WireBound
import WireRoute

/-! Regularization for outer tests of any view length, including tests
whose views are too large to enumerate. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure Wiring {m : CNF ℕ → ℕ} (T : ∀ φ, ViewTest (m φ)) (loss : CNF ℕ → ℝ) where
  degree : CNF ℕ → ℕ
  turn : CNF ℕ → Turn
  positive : ∀ φ, 0 < degree φ
  cost : ComputableInPolyTime degree encCNF encUnary
  time : ComputableInPolyTime (fun z : CNF ℕ × Pos × ℕ => turn z.1 z.2.1 z.2.2)
    (encProd encCNF (encProd encPos encUnary)) (encProd encPos encUnary)
  graph : ∀ φ, (T φ).Realizes (degree φ) (turn φ) (loss φ)

namespace Wiring
variable {m : CNF ℕ → ℕ} {T : ∀ φ, ViewTest (m φ)}
    {loss : CNF ℕ → ℝ} (W : Wiring T loss)

def test (φ : CNF ℕ) := (T φ).spread (W.degree φ) (W.turn φ)
def route (φ : CNF ℕ) := (T φ).incoming (W.degree φ) (W.turn φ)
def back (φ : CNF ℕ) := ViewTest.reversePort (W.degree φ) (W.turn φ)

theorem query_poly (slots : ComputableInPolyTime (fun φ => (T φ).slots) encCNF encUnary) :
    ComputableInPolyTime (fun z : CNF ℕ × Pos => (W.test z.1).atPos z.2)
      (encProd encCNF encPos) encUnary :=
  ViewTest.spread_query_poly T slots W.cost W.time

theorem route_poly (slots : ComputableInPolyTime (fun φ => (T φ).slots) encCNF encUnary) :
    ComputableInPolyTime (fun z : CNF ℕ × Pos => W.route z.1 z.2.1 z.2.2)
      (encProd encCNF encPos) encPos :=
  ViewTest.incoming_poly T slots W.cost W.time

theorem back_poly :
    ComputableInPolyTime (fun z : CNF ℕ × Pos => W.back z.1 z.2)
      (encProd encCNF encPos) encUnary :=
  ViewTest.reversePort_poly W.cost W.time

theorem regular (φ : CNF ℕ) (pos : 0 < (T φ).tapes ∧ 0 < (T φ).slots)
    {n : ℕ} (D : Decoder (m φ) n) (hl : D.locs = (T φ).tapes*(T φ).slots)
    (hd : D.degree = W.degree φ) (hr : D.route = W.route φ) (hb : D.back = W.back φ)
    (hc : 0 < D.coins) (hq : 0 < D.reads) : D.Regular (W.test φ) :=
  (T φ).spread_regular (W.positive φ) ((T φ).realizes_turns (W.graph φ))
    pos.1 pos.2 D hl hd hr hb hc hq

theorem yes (φ : CNF ℕ) {ok : ℕ → Point → Bool} (h : (T φ).HasProof ok) :
    (W.test φ).HasProof ok :=
  (T φ).spread_yes (W.positive φ) ((T φ).realizes_turns (W.graph φ)) h

theorem no (φ : CNF ℕ) {ok : ℕ → Point → Bool} {δ : ℝ} (h : (T φ).SoundOnViews ok δ) :
    (W.test φ).SoundOnViews ok (δ + loss φ) :=
  (T φ).spread_no (W.positive φ) (W.graph φ) h

end Wiring

def LocalVerifier.wired {A C : ℕ} {δ loss : CNF ℕ → ℝ} (V : LocalVerifier A C δ)
    (W : Wiring V.test loss) : LocalVerifier A C (fun φ => δ φ + loss φ) where
  test := W.test
  accept := V.accept
  read z := V.read (z.1,z.2.1,z.2.2.1 / W.degree z.1,z.2.2.2)
  tapes := V.tapes
  slots := unary_mul' V.slots W.cost
  positive φ := ⟨(V.positive φ).1,Nat.mul_pos (V.positive φ).2 (W.positive φ)⟩
  query := W.query_poly V.slots
  check := V.check
  decode := ViewTest.spread_read_poly W.cost V.read V.decode
  spec φ i j x := V.spec φ i (j / W.degree φ) x
  yes φ h := W.yes φ (V.yes φ h)
  no φ h := W.no φ (V.no φ h)

end General.Compressed
