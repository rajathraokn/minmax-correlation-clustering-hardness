import DecoderBound
import DecoderRun
import ViewSource

/-! A single composition step including the machine for the resulting
verifier. The outer verifier can have a different view length at each
input. Only the resulting views need to fit the target bit budget. -/
namespace General.Compressed.PortMachine

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {A C : ℕ} {m : CNF ℕ → ℕ}
    {D : ∀ φ, Decoder (m φ) (bitBudget A C φ)} (M : PortMachine D)
    {T : ∀ φ, ViewTest (m φ)} {ok : CNF ℕ → ℕ → Point → Bool}
    {δ Δ : CNF ℕ → ℝ} {L : CNF ℕ → ℕ}

def compose (reg : ∀ φ, (D φ).Regular (T φ))
    (pack : ∀ φ, (D φ).Packs)
    (yes : ∀ φ, φ ∈ ThreeSAT → (T φ).HasProof (ok φ))
    (enc : ∀ φ, φ ∈ ThreeSAT → (D φ).Encodes (T φ) (ok φ))
    (no : ∀ φ, φ ∉ ThreeSAT → (T φ).SoundOnViews (ok φ) (Δ φ))
    (list : ∀ φ, φ ∉ ThreeSAT → (D φ).RowSound (T φ) (ok φ) (L φ) (δ φ)) :
    LocalVerifier A C (fun φ => δ φ + L φ * Δ φ) where
  test φ := (D φ).composed
  accept φ := (D φ).accept
  read := M.readAt
  tapes := unary_mul' M.coins M.locs
  slots := unary_mul' M.degree M.reads
  positive φ := ⟨Nat.mul_pos (reg φ).coins (reg φ).locs,Nat.mul_pos (reg φ).degree (reg φ).reads⟩
  query := M.query.comp M.split_poly
  check := M.accept_poly
  decode := M.readAt_poly
  spec := M.readAt_eq
  yes φ h := (D φ).composed_yes (T φ) (reg φ) (ok φ) (enc φ h) (pack φ) (yes φ h)
  no φ h := (D φ).composed_no_rows (T φ) (reg φ) (no φ h) (list φ h)

end General.Compressed.PortMachine
