import DecodeProject
import DecodeRate
import DecodeComplete

/-! A uniform description of the tape-specific test. Only the formula
depends on the outer tape. The query generator and the two local
computations are total on every natural index and bit list. -/
namespace General.Compressed.ClauseField
open Cslib.Logic.PL

structure BlockInput where
  θ : CNF ℕ
  b : ℕ
  m : ℕ
  q : ℕ
  s : ℕ
  w : ℕ
  R : ℕ

end General.Compressed.ClauseField

namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable (U : BlockInput)

def size := 3+U.m+U.w
def degree := proofDegree U.b U.m
def tapes := tapesN U.q (U.m+1)
def slots := U.s*U.q

def lookup (v i : ℕ) :=
  let a := U.θ.vars.idxOf v
  if decide (U.b^U.m ≤ a) then 0 else Residues.digit U.b U.m a i

def grid (v : ℕ) (f : ℕ → ℕ) :=
  Residues.grid U.q U.b U.m f (pointArg U.q U.m v)

def node (j v c a : ℕ) :=
  if decide (3+U.m ≤ a) then
    if decide (c = 0) then 0 else U.lookup (j*U.R*U.w+(a-(3+U.m))) (c-1)
  else if decide (3 ≤ a) then
    if decide (c = 0) then a else pointArg U.q U.m v (c-1)
  else if decide (c = 0) then 0 else
    U.grid v (fun z => U.lookup (lit U.θ a z).1 (c-1))

def coord (j v s z c : ℕ) :=
  let t := U.size+s
  Residues.interp U.q U.size (U.node j v c) t +
    Residues.product U.q U.size (fun i => Residues.sub U.q t i) *
      shift U.q (U.m+1) v c z

def ask (j v a : ℕ) :=
  number U.q (U.m+1) (U.coord j v (a/U.q) (a%U.q))

def read (n a : ℕ) (xs : Point) :=
  let y := value U.q (U.size+a/U.q) (a%U.q) xs
  shortSlice n 0 (width U.q) (output U.q y)

def equation (v : ℕ) (xs : Point) :=
  let Y := fun j => value U.q j 0 xs
  let g := U.grid v
  decide (lhs U.q (g (flag U.θ)) (fun j => g (slope U.θ j))
    (fun j => g (offsetValue U.q U.θ j)) Y % U.q =
    rhs U.q U.b U.m (pointArg U.q U.m v) Y % U.q)

def accept (v : ℕ) (xs : Point) :=
  widthOK U.θ && degrees U.q U.s (U.m+U.w) U.degree xs && U.equation v xs

def wordBits (xs : Point) :=
  (List.range U.w).map fun i => decide (value U.q (3+U.m+i) 0 xs = 1)

def guess (l : ℕ) (xs : Point) := shortSlice l 0 U.w (U.wordBits xs)

def decode (l v : ℕ) (xs : Point) : Option (Cube l) :=
  if U.accept v xs then some (U.guess l xs) else none

structure Valid : Prop where
  layout : Layout U.θ U.b U.m
  base : U.b ≤ U.q
  room : U.size+U.s ≤ U.q
  row : U.degree < U.q
  col : U.degree*U.size < U.q

def req := NandCode.request U.w U.R

def index : (Read U.m ⊕ Fin U.w) ≃ Fin U.size :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

namespace Valid
variable {U} (h : U.Valid) [Fact U.q.Prime]

def baseMap := embed h.base
def tags := (tagIndex U.m).trans (marked (ZMod.finEquiv U.q).toEquiv.toEmbedding
  (show 3+U.m ≤ U.q by have := h.room; unfold size at this; omega))
def nodes := U.index.toEmbedding.trans (embed ((Nat.le_add_right _ _).trans h.room))
def rows : Fin U.s ↪ ZMod U.q :=
  (show Fin U.s ↪ Fin U.q from
    ⟨fun i => ⟨U.size+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h.room⟩,
      fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩).trans
        (ZMod.finEquiv U.q).toEquiv.toEmbedding

theorem node_val (i) : (h.nodes i).val = (U.index i).val :=
  val_fin (q := U.q) ⟨_,(U.index i).isLt.trans_le ((Nat.le_add_right _ _).trans h.room)⟩

theorem row_val (s : Fin U.s) : (h.rows s).val = U.size+s.val :=
  val_fin (q := U.q) ⟨_,(Nat.add_lt_add_left s.isLt _).trans_le h.room⟩

theorem disj (s j) : h.rows s ≠ h.nodes j := by
  intro e
  have a := congrArg ZMod.val e
  rw [h.row_val,h.node_val] at a
  have := (U.index j).isLt
  omega

noncomputable def test (j : ℕ) :=
  h.layout.decoderNodes h.baseMap h.tags h.nodes h.rows h.disj (U.req j)

noncomputable def result (j : ℕ) :=
  h.layout.decodeBits h.baseMap h.tags h.nodes h.rows h.disj (U.req j)

end Valid
end General.Compressed.ClauseField.BlockInput
