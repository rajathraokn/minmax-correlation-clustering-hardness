import ScanTime

namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable (k A C : ℕ)

theorem ready_time : ComputableInPolyTime (ready k A C) encTapeKey encBool :=
  let p := fst encCNF encUnary
  ComputableInPolyTime.ite (unary_le' ((tapes_time k A C).comp p) (snd encCNF encUnary))
    (const false) (widthOK_time.comp p)

set_option maxHeartbeats 900000 in
theorem config_time : Uniform encTapeKey (config k A C) := by
  have x := fst encCNF encUnary
  have i := snd encCNF encUnary
  have p := fst encTapeKey encUnary
  have j := snd encTapeKey encUnary
  have t := fst (encProd encTapeKey encUnary) encUnary
  have r := snd (encProd encTapeKey encUnary) encUnary
  have q : ComputableInPolyTime (fun z : TapeKey => modulus k A C z.1)
      encTapeKey encUnary := (scalarPrime_time k A C).comp x
  have pos (z : TapeKey) : 0 < modulus k A C z.1 := (primeFact k (paddedSize A C z.1)).out.pos
  have b := (side_time A C).comp x
  have m := (dim_time A C).comp x
  refine ⟨q,pos,(rows_time k A C).comp x,m,proofDegree_time b m,?_,?_,?_,?_⟩
  · exact atGrid_time k A C x i (f := fun z : TapeKey => flag z.1) (flag_time p.fst' j)
  · exact atGrid_time k A C p.fst' p.snd' (f := fun z : TapeKey × ℕ => slope z.1.1 z.2)
      (slope_time t.fst'.fst' t.snd' r)
  · exact atGrid_time k A C p.fst' p.snd'
      (f := fun z : TapeKey × ℕ => offsetValue (modulus k A C z.1.1) z.1.1 z.2)
      (offsetValue_time (q.comp t.fst') t.fst'.fst' t.snd' r)
  · exact Residues.product_time (u := fun z : TapeKey × ℕ => modulus k A C z.1.1)
      (q.comp p) (fun z => pos z.1) (b.comp p)
      (f := fun z j => Residues.sub (modulus k A C z.1.1)
        (pointArg (modulus k A C z.1.1) (dim (paddedSize A C z.1.1)) z.1.2 z.2) j)
      (Residues.sub_time (q.comp t.fst') ((point_time k A C p.fst' p.snd' j).comp t) r)


end General.Compressed.ClauseField.Scan
