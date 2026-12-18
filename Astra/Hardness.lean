import Astra.Gap
import Astra.Polynomial
import Astra.Raw

namespace Astra
variable {P : TimeClass}

private theorem block_poly (ops : ListOps P) : P rawBlock := by
  let A := (Nat × Nat × Nat) × Nat
  have e : P (fun x : A => x.2) := ops.snd
  have first : P (fun x : A => x.1.1) := ops.comp ops.fst ops.fst
  have tail : P (fun x : A => x.1.2) := ops.comp ops.fst ops.snd
  have center := ops.pair e ops.zero
  have a := ops.pair e (ops.comp first ops.succ)
  have b := ops.pair e (ops.comp (ops.comp tail ops.fst) ops.succ)
  have c := ops.pair e (ops.comp (ops.comp tail ops.snd) ops.succ)
  exact ops.cons center (ops.cons center (ops.cons a (ops.cons b (ops.cons c ops.nil))))

private theorem entry_poly (ops : ListOps P) :
    P (fun xy : (Nat × Nat) × (Nat × Nat) => rawEntry xy.1 xy.2) := by
  let A := (Nat × Nat) × (Nat × Nat)
  have a : P (fun x : A => x.1.1) := ops.comp ops.fst ops.fst
  have b : P (fun x : A => x.1.2) := ops.comp ops.fst ops.snd
  have c : P (fun x : A => x.2.1) := ops.comp ops.snd ops.fst
  have d : P (fun x : A => x.2.2) := ops.comp ops.snd ops.snd
  have same := ops.comp (ops.pair a c) ops.eqNat
  exact ops.branch (ops.comp (ops.pair b ops.zero) ops.eqNat) same
    (ops.branch (ops.comp (ops.pair d ops.zero) ops.eqNat) same
      (ops.comp (ops.pair b d) ops.eqNat))

/-- The transformation is a fixed composition of list operations, even on
malformed inputs. Its correctness is required on valid source outputs. -/
theorem raw_poly (ops : ListOps P) : P rawMatrix := by
  let V := Nat × Nat
  have blocks : P (fun t : Table => t.zipIdx.map rawBlock) :=
    ops.map (body := fun x => rawBlock x.2) ops.zipIdx (ops.comp ops.snd (block_poly ops))
  have vs := ops.comp blocks ops.flatten
  have row : P (fun p : List V × V => p.1.map (rawEntry p.2)) :=
    ops.map (body := fun x => rawEntry x.1.2 x.2) ops.fst
      (ops.comp (ops.pair (ops.comp ops.fst ops.snd) ops.snd) (entry_poly ops))
  have both : P (fun l : List V => l.map fun x => l.map (rawEntry x)) :=
    ops.map (body := fun p => p.1.map (rawEntry p.2)) ops.ident row
  have h := ops.comp vs both
  exact h

/-- External source premise. Reductions always output a well-formed,
nonempty incidence table, on both YES and NO inputs. -/
def RXC3Hard (P : TimeClass) : Prop :=
  ∀ L, InNP P L → ∃ f : Bits → Table, P f ∧ ∀ x,
    ∃ (n : Nat) (R : RXC3 n), 0 < n ∧ f x = R.table ∧ (L x ↔ Solvable R.toInstance)

/-- Every NP language many-one reduces to the exact 2 versus 3 promise. -/
def GapHard (P : TimeClass) : Prop :=
  ∀ L, InNP P L → ∃ f : Bits → Matrix, P f ∧ ∀ x,
    Complete (f x) ∧ (L x → opt (f x) = 2) ∧ (¬ L x → opt (f x) = 3)

theorem npHard_of_rxc3 (ops : ListOps P) (source : RXC3Hard P) : GapHard P := by
  intro L hL
  obtain ⟨f, hf, red⟩ := source L hL
  refine ⟨fun x => rawMatrix (f x), ops.comp hf (raw_poly ops), fun x => ?_⟩
  obtain ⟨n,R,hn,hx,he⟩ := red x
  simp only [hx, R.raw_eq]
  exact ⟨R.complete, fun h => R.yes hn (he.mp h), fun h => R.no (mt he.mpr h)⟩

def NPSubsetP (P : TimeClass) : Prop :=
  ∀ L, InNP P L → ∃ d : Bits → Bool, P d ∧ ∀ x, L x ↔ d x = true

/-- It suffices to approximate the value from above. A partition algorithm
can supply such a value by counting the errors in its output. -/
theorem approx_implies_np_subset_p (ops : ListOps P) (source : RXC3Hard P)
    (a d : Nat) (ratio : 2*a < 3*d) (value : Matrix → Nat) (poly : P value)
    (guarantee : ∀ G, Complete G → opt G ≤ value G ∧ value G * d ≤ opt G * a) :
    NPSubsetP P := by
  intro L hL
  obtain ⟨f, hf, red⟩ := npHard_of_rxc3 ops source L hL
  have two := ops.comp (ops.comp (ops.zero (A := Bits)) ops.succ) ops.succ
  have dec := ops.comp (ops.pair (ops.comp hf poly) two) ops.eqNat
  refine ⟨fun x => value (f x) == 2, dec, fun x => ?_⟩
  obtain ⟨valid,yes,no⟩ := red x
  obtain ⟨lo,hi⟩ := guarantee _ valid
  simp only [beq_iff_eq]
  constructor
  · intro h
    rw [yes h] at lo hi
    have le : value (f x) ≤ 2 := by
      apply Nat.le_of_not_gt
      intro big
      have := Nat.mul_le_mul_right d (show 3 ≤ value (f x) from big)
      omega
    omega
  · intro h
    apply Classical.byContradiction
    intro hn
    rw [no hn] at lo
    omega

end Astra
