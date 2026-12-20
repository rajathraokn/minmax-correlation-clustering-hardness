import ProjectionRun
import RepeatedSource

namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

abbrev Pattern := Bits × List Bits
abbrev Tables := ℕ × List ArcData × List Bits × List Bits × List Pattern
abbrev encPattern := encProd encBits (encList encBits)
abbrev encTables := encProd encUnary (encProd (encList encArcData)
  (encProd (encList encBits) (encProd (encList encBits) (encList encPattern))))
abbrev encSide := encProd encBool encUnary

variable {b m d : ℕ}

def tables (G : Instance m) (T : Finset (Probe (Cube m) b)) : Tables :=
  (b,G.edges.map arcData,(wordList (targets b m)).map wordKey,
   (wordList (queries G b)).map wordKey,(testList T).map fun t =>
     (wordKey t.1,List.ofFn fun i => wordKey (t.2 i)))

def sides (E : List ArcData) : List Side :=
  E.flatMap fun a => [(true,a.1),(false,a.2.1)]

def tableDict (x : List Bits × List Pattern) : List Token :=
  ([] :: x.1 ++ x.2.flatMap fun t => t.1 :: t.2).flatMap fun w => [(false,w),(true,w)]

def refer (u : Side) (w : Bits) : Ref := (u.2,u.1,w)

def expand (x : List Side × List Pattern) :=
  x.1.flatMap fun u => x.2.map fun t => (refer u t.1,t.2.map (refer u))

def assemble (x : Tables) : Packet :=
  let V := sides x.2.1
  (x.1,tableDict x.2.2.2,V.map (fun u => (refer u [],u.1)),
    joinQueries (x.2.1,x.2.2.1),expand (V,x.2.2.2.2))

private theorem sides_poly :
    ComputableInPolyTime sides (encList encArcData) (encList encSide) := by
  have a := snd (encList encArcData) encArcData
  exact flatMapWithInput id' (cons' ((const true).prod a.fst')
    (cons' ((const false).prod a.snd'.fst') (const [])))

private theorem tableDict_poly : ComputableInPolyTime tableDict
    (encProd (encList encBits) (encList encPattern)) (encList encToken) := by
  let U := encProd (encList encBits) (encList encPattern)
  have t := snd U encPattern
  have w := snd U encBits
  have tests := flatMapWithInput (snd (encList encBits) (encList encPattern))
    (f := fun _ p => p.1 :: p.2) (cons' t.fst' t.snd')
  unfold tableDict
  exact flatMapWithInput (cons' (const []) (listAppend' (fst _ _) tests))
    (cons' ((const false).prod w) (cons' ((const true).prod w) (const [])))

private theorem expand_poly : ComputableInPolyTime expand
    (encProd (encList encSide) (encList encPattern)) (encList (encProd encRef (encList encRef))) := by
  let U := encProd (encList encSide) (encList encPattern)
  let V := encProd U encSide
  let W := encProd V encPattern
  have u := (fst V encPattern).snd'
  have t := snd V encPattern
  have v := u.comp (fst W encBits)
  unfold expand refer
  refine flatMapWithInput (fst _ _) (mapWithInput (fst U encSide).snd' ?_)
  exact (u.snd'.prod (u.fst'.prod t.fst')).prod
    (mapWithInput t.snd' (v.snd'.prod (v.fst'.prod (snd W encBits))))

theorem assemble_poly : ComputableInPolyTime assemble encTables encPacket := by
  have x : ComputableInPolyTime (fun z : Tables => z) encTables encTables := id'
  have V := sides_poly.comp x.snd'.fst'
  have u := snd encTables encSide
  unfold assemble
  refine x.fst'.prod ((tableDict_poly.comp x.snd'.snd'.snd').prod
    ((mapWithInput V ?_).prod ((join_poly.comp (x.snd'.fst'.prod x.snd'.snd'.fst')).prod
      (expand_poly.comp (V.prod x.snd'.snd'.snd'.snd')))))
  exact (u.snd'.prod (u.fst'.prod (const []))).prod u.fst'

private theorem empty_key : wordKey (∅ : Word m) = [] := by
  simp [wordKey,bits,ordered]

theorem assemble_eq (G : Instance m) (T : Finset (Probe (Cube m) b)) :
    assemble (tables G T) = packet G T := by
  have eq : sides (G.edges.map arcData) = vertices G := by
    simp only [sides,List.flatMap_map]
    rfl
  simp only [assemble,tables,eq,join_eq,packet,expand,refer,request,tag,empty_key,
    List.map_map,Function.comp_def,List.map_ofFn]
  have h (W : List (Word m)) :
      (W.flatMap (fun w => [(false,w),(true,w)])).map tag =
        (W.map wordKey).flatMap (fun w => [(false,w),(true,w)]) := by
    simp [List.map_flatMap,List.flatMap_map,tag]
  simp only [labels,h,tableDict,List.map_append,List.map_flatMap,List.map_cons,
    empty_key,List.map_ofFn,List.flatMap_map,Function.comp_def]

def makeTables (N : ℕ) (G : Instance m) := tables G (runTables (scale N) G)

theorem packet_time (S : Source d)
    (time : ComputableInPolyTime (fun φ => (S.N φ,makeTables (S.N φ) (S.game φ)))
      encCNF (encProd encUnary encTables)) :
    ComputableInPolyTime (fun φ => (S.N φ,makePacket (S.N φ) (S.game φ)))
      encCNF (encProd encUnary encPacket) := by
  have eq (φ : CNF ℕ) : makePacket (S.N φ) (S.game φ) =
      assemble (makeTables (S.N φ) (S.game φ)) := (assemble_eq _ _).symm
  simp_rw [eq]
  exact time.fst'.prod (assemble_poly.comp time.snd')

/-- Remaining cost obligation: construct the padded repeated projection
tables, target and query sets, and a single list of shared tests. -/
theorem tables_hardness {A C : ℕ} (S : Repeated A C d)
    (time : ComputableInPolyTime (fun φ => (S.N φ,makeTables (S.N φ)
      (padGame (S.L φ) (S.R φ) (S.game φ)))) encCNF (encProd encUnary encTables))
    (L : Set Padded) (good : ∀ x, Low x → x ∈ L)
    (bad : ∀ x : Padded, ∀ k : ℕ, 1 < k → Sparse x.2 k → Exact x.2 k →
      let n := paddedOrder x.1 x.2
      Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ≤
        Real.sqrt (4 * ((2*d+80 : ℕ) : ℝ)) * k → x ∉ L) :
    NPHard encoding L :=
  front_hardness S.source S.four (packet_time S.source time) L good bad

end General.Compressed
