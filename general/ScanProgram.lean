import ScanConfigTime

/-! No scan, circuit or line test is supplied by the caller. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def acceptance (k A C : ℕ) : AcceptanceScan k A C where
  steps z := (Scan.config k A C z).length
  init z := let v := Scan.config k A C z
            Scan.initial v.q v.seed (Scan.ready k A C z)
  base z := let v := Scan.config k A C z
            Scan.addr v.q v.cell
  T z := let v := Scan.config k A C z
         Scan.step v.q v.ops
  count := (Scan.config_time k A C).length_time
  start := (Scan.config_time k A C).initial_time (Scan.ready_time k A C)
  addr := (Scan.config_time k A C).addr_time (fst encTapeKey encUnary) (snd encTapeKey encUnary)
  next := by
    have p := fst (encProd encTapeKey encUnary) encPos
    have v := snd (encProd encTapeKey encUnary) encPos
    exact (Scan.config_time k A C).step_time p.fst' p.snd' v.fst' v.snd'
  valid φ i _ := by
    let u := Scan.config k A C (φ,i)
    have hq : 0 < u.q := (primeFact k (paddedSize A C φ)).out.pos
    refine ⟨u.length_le (Scan.fits k A C _),?_,fun j _ => Scan.addr_ok u.cell hq j,
      fun j _ a _ b _ => Scan.step_ok u.ops hq j a b,
      fun bits => Scan.config_spec k A C (φ,i) (List.ofFn bits)⟩
    unfold Scan.initial
    split
    · exact (Nat.mod_lt _ hq).le
    · exact le_rfl

noncomputable abbrev scalarPower := compilerPower (answerPower 261 3920)
abbrev scalarWidth (A C : ℕ) (φ : CNF ℕ) := width (modulus 261 A C φ)

variable {d b : ℕ} (P : OnePassPlan scalarPower d b)

noncomputable def verifiedView : ViewProgram P (verifiedOuter P.A P.C) :=
  verifiedScan P (acceptance 261 P.A P.C)

noncomputable def verifiedFirst : FirstCircuit P (verifiedOuter P.A P.C)
    (ViewProgram.copies (scalarWidth P.A P.C)) (scalarWidth P.A P.C) :=
  (verifiedView P).first

end General.Compressed.ClauseField
