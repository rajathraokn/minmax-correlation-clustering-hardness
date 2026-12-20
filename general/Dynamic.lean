import Runtime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! A single graph compiler for every unary budget. Input stars use lists
of leaves and retain their multiplicities via the enumeration index. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

abbrev Raw := Key × List Key
abbrev encRaw := encProd encK (encList encK)
abbrev encProgram := encProd encUnary (encProd encE (encList encRaw))

def pack {b : ℕ} (t : Test b) : Raw := (t.1,List.ofFn t.2)

private def rawCenter (t : Raw) : Node := .inr (t.1 :: t.2,0,t.1)
private def rawLeaf (t : Raw) (w : Key × ℕ) : Node := .inr (t.1 :: t.2,w.2+1,w.1)

def emitRaw (b : ℕ) (t : Raw) : Signed :=
  wire b (rawCenter t) (hub (key t.1)) ++
    t.2.zipIdx.flatMap fun w =>
      (root (rawCenter t),root (rawLeaf t w),true) ::
        wire b (rawLeaf t w) (hub (key w.1))

def dynamic (p : ℕ × Eqns × List Raw) : Signed :=
  frame p.1 ++ p.2.1.flatMap (fun e => wire p.1 (hub e.1) (hub e.2)) ++
    p.2.2.flatMap (emitRaw p.1)

theorem emitRaw_pack {b : ℕ} (t : Test b) : emitRaw b (pack t) = emit t := by
  have indexed : (pack t).2.zipIdx =
      (List.finRange (b+1)).map fun i => (t.2 i,i.val) := by
    apply List.ext_getElem
    · simp [pack]
    intro i hi _
    rw [List.getElem_zipIdx,List.getElem_map,List.getElem_finRange]
    simp only [pack,List.getElem_ofFn,Nat.zero_add]
    rfl
  unfold emitRaw
  rw [indexed,List.flatMap_map]
  rfl

theorem dynamic_eq (b : ℕ) (E : Eqns) (T : List (Test b)) :
    dynamic (b,E,T.map pack) = compile b E T := by
  simp only [dynamic,List.flatMap_map,emitRaw_pack,compile]

variable {X : Type} {enc : X ↪ List Bool}

private theorem wire_time {r : X → ℕ} {a b : X → Node}
    (hr : ComputableInPolyTime r enc encUnary)
    (ha : ComputableInPolyTime a enc encN) (hb : ComputableInPolyTime b enc encN) :
    ComputableInPolyTime (fun x => wire (r x) (a x) (b x)) enc encG := by
  unfold wire
  refine flatMapWithInput (unary_range' (unary_add' (unary_mul' (const 2) hr) (const 1))) ?_
  have h₁ := ha.comp (fst enc encUnary)
  have h₂ := hb.comp (fst enc encUnary)
  have haux : ComputableInPolyTime (fun p : X × ℕ => aux (a p.1) (b p.1) p.2)
      (encProd enc encUnary) encV :=
    (sumInr _ _).comp (h₁.prod (h₂.prod (snd _ _)))
  exact cons' (((sumInl _ _).comp h₁).prod (haux.prod (const true)))
    (cons' (((sumInl _ _).comp h₂).prod (haux.prod (const true))) (const []))

theorem frame_time : ComputableInPolyTime frame encUnary encG := by
  unfold frame
  refine cons' (const _) (flatMapWithInput (unary_range' (unary_add' id' (const 1))) ?_)
  have hc : ComputableInPolyTime (fun p : ℕ × ℕ => clone p.2)
      (encProd encUnary encUnary) encN :=
    (sumInl _ _).comp ((sumInr _ _).comp ((sumInl _ _).comp (snd _ _)))
  exact cons' ((const _).prod (((sumInl _ _).comp hc).prod (const false)))
    (wire_time (fst _ _) hc (const _))

theorem emitRaw_time {r : X → ℕ} {t : X → Raw}
    (hr : ComputableInPolyTime r enc encUnary) (ht : ComputableInPolyTime t enc encRaw) :
    ComputableInPolyTime (fun x => emitRaw (r x) (t x)) enc encG := by
  have hk : ComputableInPolyTime (fun x => hub (key x)) encK encN :=
    (sumInl _ _).comp ((sumInr _ _).comp (sumInr _ _))
  have hcode := cons' ht.fst' ht.snd'
  have hc : ComputableInPolyTime (fun x => rawCenter (t x)) enc encN :=
    (sumInr _ _).comp (hcode.prod ((const 0).prod ht.fst'))
  unfold emitRaw
  refine listAppend' (wire_time hr hc (hk.comp ht.fst'))
    (flatMapWithInput ((zipIdx encK).comp ht.snd') ?_)
  have h₁ := fst enc (encProd encK encUnary)
  have h₂ := snd enc (encProd encK encUnary)
  have hl : ComputableInPolyTime (fun p : X × Key × ℕ => rawLeaf (t p.1) p.2)
      (encProd enc (encProd encK encUnary)) encN :=
    (sumInr _ _).comp ((hcode.comp h₁).prod ((unary_add' h₂.snd' (const 1)).prod h₂.fst'))
  exact cons' (((sumInl _ _).comp (hc.comp h₁)).prod (((sumInl _ _).comp hl).prod (const true)))
    (wire_time (hr.comp h₁) hl (hk.comp h₂.fst'))

/-- Uniform in the budget, the equalities, the number of stars and every
leaf list. There is no well-formedness promise for the running time. -/
theorem dynamic_poly : ComputableInPolyTime dynamic encProgram encG := by
  have h₁ := fst encUnary (encProd encE (encList encRaw))
  have h₂ := snd encUnary (encProd encE (encList encRaw))
  have he := snd encProgram (encProd encH encH)
  unfold dynamic
  refine listAppend' (listAppend' (frame_time.comp h₁) (flatMapWithInput h₂.fst' ?_))
    (flatMapWithInput h₂.snd' ?_)
  · exact wire_time (h₁.comp (fst _ _)) ((sumInl _ _).comp he.fst') ((sumInl _ _).comp he.snd')
  exact emitRaw_time (h₁.comp (fst _ _)) (snd _ _)

end General.Compressed
