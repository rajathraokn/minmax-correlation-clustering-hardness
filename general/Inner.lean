import Wiring
import ComposeVerifier
import PackTime
import PackSpec

/-! The decoder only needs to see a tape-slot pair of the regularized
test and a coin. Compile the incidence arithmetic and packing separately. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure Inner (m n : ℕ) where
  coins : ℕ
  reads : ℕ
  symbol : ℕ
  width : ℕ
  query : Pos → ℕ → ℕ → ℕ
  answer : Pos → ℕ → ℕ → Cube n → Cube n
  decode : Pos → ℕ → Cube n → Option (Cube m)

abbrev InnerKey := CNF ℕ × Pos × ℕ
abbrev encInner := encProd encCNF (encProd encPos encUnary)

variable {A C : ℕ} {m : CNF ℕ → ℕ} {T : ∀ φ, ViewTest (m φ)}
    {loss : CNF ℕ → ℝ} (W : Wiring T loss)
    (I : ∀ φ, Inner (m φ) (bitBudget A C φ))

def Wiring.install (φ : CNF ℕ) : Decoder (m φ) (bitBudget A C φ) where
  locs := (T φ).tapes * (T φ).slots
  degree := W.degree φ
  coins := (I φ).coins
  reads := (I φ).reads
  route := W.route φ
  back := W.back φ
  query := (I φ).query
  answer := (I φ).answer
  decode := (I φ).decode
  guess := shortSlice (m φ) 0 (I φ).symbol
  block w d := shortSlice (bitBudget A C φ) ((I φ).symbol+d*(I φ).width) (I φ).width w

structure InnerMachine where
  coins : ComputableInPolyTime (fun φ => (I φ).coins) encCNF encUnary
  reads : ComputableInPolyTime (fun φ => (I φ).reads) encCNF encUnary
  symbol : ComputableInPolyTime (fun φ => (I φ).symbol) encCNF encUnary
  width : ComputableInPolyTime (fun φ => (I φ).width) encCNF encUnary
  query : ComputableInPolyTime (fun z : InnerKey × ℕ =>
    (I z.1.1).query z.1.2.1 z.1.2.2 z.2) (encProd encInner encUnary) encUnary
  read : (InnerKey × ℕ) × Point → Point
  read_time : ComputableInPolyTime read (encProd (encProd encInner encUnary) encPoint) encPoint
  read_eq : ∀ φ p r j x, read (((φ,p,r),j), List.ofFn x) = List.ofFn ((I φ).answer p r j x)
  check : InnerKey × Point × Point → Bool
  check_time : ComputableInPolyTime check (encProd encInner (encProd encPoint encPoint)) encBool
  check_eq : ∀ φ p r x a, check ((φ,p,r), List.ofFn x, List.ofFn a) =
    decide ((I φ).decode p r x = some a)

namespace Wiring

def key (z : Port) : InnerKey := (z.1,W.route z.1 z.2.1 z.2.2.2,z.2.2.1)

theorem key_poly (slots : ComputableInPolyTime (fun φ => (T φ).slots) encCNF encUnary) :
    ComputableInPolyTime W.key encPort encInner := by
  have z : ComputableInPolyTime (fun p => p) encPort encPort := id'
  exact z.fst'.prod (((W.route_poly slots).comp (z.fst'.prod
    (z.snd'.fst'.prod z.snd'.snd'.snd'))).prod z.snd'.snd'.fst')

def machine (M : InnerMachine I)
    (dim : ComputableInPolyTime m encCNF encUnary)
    (tapes : ComputableInPolyTime (fun φ => (T φ).tapes) encCNF encUnary)
    (slots : ComputableInPolyTime (fun φ => (T φ).slots) encCNF encUnary) :
    PortMachine (W.install I) where
  locs := unary_mul' tapes slots
  coins := M.coins
  degree := W.cost
  reads := M.reads
  read z := M.read ((W.key z.1.1,z.1.2), List.ofFn
    ((W.install I z.1.1.1).block z.2 z.1.1.2.2.2))
  read_time := by
    let E := encProd portQuery encPoint
    have z : ComputableInPolyTime (fun p => p) E E := id'
    have p := z.fst'.fst'
    have a := p.fst'
    exact M.read_time.comp ((((W.key_poly slots).comp p).prod z.fst'.snd').prod
      (shortBlock_poly ((bitBudget_poly A C).comp a) (M.symbol.comp a) (M.width.comp a)
        p.snd'.snd'.snd' z.snd'))
  read_eq _ _ _ _ _ _ := M.read_eq _ _ _ _ _
  query := by
    have z : ComputableInPolyTime (fun p => p) portQuery portQuery := id'
    have a := (W.key_poly slots).comp z.fst'
    exact unary_pair.comp (a.snd'.fst'.fst'.prod (M.query.comp (a.prod z.snd')))
  check := by
    have z : ComputableInPolyTime (fun p => p) portCheck portCheck := id'
    have p := z.fst'
    have a := p.fst'
    have h := M.check_time.comp (((W.key_poly slots).comp p).prod
      ((shortBlock_poly ((bitBudget_poly A C).comp a) (M.symbol.comp a) (M.width.comp a)
        p.snd'.snd'.snd' z.snd').prod
        (shortSlice_poly (dim.comp a) (const 0) (M.symbol.comp a) z.snd')))
    exact h.of_enc_eq fun ⟨⟨φ,i,r,d⟩,w⟩ => congrArg encBool
      (M.check_eq φ (W.route φ i d) r ((W.install I φ).block w d) ((W.install I φ).guess w)).symm

/-- Compile a regularized composition from local decoder data. -/
def compose (M : InnerMachine I)
    (dim : ComputableInPolyTime m encCNF encUnary)
    (tapes : ComputableInPolyTime (fun φ => (T φ).tapes) encCNF encUnary)
    (slots : ComputableInPolyTime (fun φ => (T φ).slots) encCNF encUnary)
    (pos : ∀ φ, 0 < (T φ).tapes ∧ 0 < (T φ).slots)
    (inner : ∀ φ, 0 < (I φ).coins ∧ 0 < (I φ).reads)
    (fit : ∀ φ, (I φ).symbol + W.degree φ * (I φ).width ≤ bitBudget A C φ)
    (short : ∀ φ z r x a, (I φ).decode z r x = some a →
      Short (I φ).symbol a ∧ Short (I φ).width x)
    {ok : CNF ℕ → ℕ → Point → Bool} {δ Δ : CNF ℕ → ℝ} {L : CNF ℕ → ℕ}
    (yes : ∀ φ, φ ∈ ThreeSAT → (T φ).HasProof (ok φ))
    (enc : ∀ φ, φ ∈ ThreeSAT → (W.install I φ).Encodes (W.test φ) (ok φ))
    (no : ∀ φ, φ ∉ ThreeSAT → (T φ).SoundOnViews (ok φ) (Δ φ))
    (list : ∀ φ, φ ∉ ThreeSAT → (W.install I φ).RowSound (W.test φ) (ok φ) (L φ) (δ φ)) :
    LocalVerifier A C (fun φ => δ φ + L φ * (Δ φ + loss φ)) :=
  (W.machine I M dim tapes slots).compose (T := W.test)
    (fun φ => W.regular φ (pos φ) (W.install I φ) rfl rfl rfl rfl (inner φ).1 (inner φ).2)
    (fun φ => (W.install I φ).short_packs _ _ (fit φ) rfl rfl (W.positive φ)
      (fun _ _ _ _ _ _ _ _ => short φ _ _ _ _))
    (fun φ h => W.yes φ (yes φ h)) enc (fun φ h => W.no φ (no φ h)) list

end Wiring
end General.Compressed
