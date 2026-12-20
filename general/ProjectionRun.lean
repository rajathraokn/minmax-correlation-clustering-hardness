import FrontEnd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

abbrev Point := List Bool
abbrev Bits := List Point
abbrev Table := List (Point × Point)
abbrev ArcData := ℕ × ℕ × Table

abbrev encPoint := encList encBool
abbrev encBits := encList encPoint
abbrev encTable := encList (encProd encPoint encPoint)
abbrev encArcData := encProd encUnary (encProd encUnary encTable)

variable {m : ℕ}

def arcData (e : Link m) : ArcData :=
  (e.src,e.dst,(bits Finset.univ).map fun x => (List.ofFn x,List.ofFn (e.constraint x)))

def exclude (t : Table) (Y : Bits) : Bits :=
  (t.filter fun xy => !(Y.contains xy.2)).map Prod.fst

theorem exclude_poly : ComputableInPolyTime (fun x : Table × Bits => exclude x.1 x.2)
    (encProd encTable encBits) encBits := by
  let U := encProd encTable encBits
  let V := encProd encPoint encPoint
  have h := filterWithInput (test := fun x : Table × Bits => fun xy : Point × Point =>
    !(x.2.contains xy.2)) (fst encTable encBits)
    (bool_not.comp (contains (fst U V).snd' (snd U V).snd'))
  exact mapWithInput h (snd U V).fst'

private theorem ordered_filter {α β : Type} [LinearOrder β]
    {f : α → β} {hf : Function.Injective f} {X Y : Finset α} {p : α → Bool}
    (mem : ∀ x, x ∈ (ordered f hf X).filter p ↔ x ∈ ordered f hf Y) :
    (ordered f hf X).filter p = ordered f hf Y := by
  let _ := LinearOrder.lift' f hf
  have sorted (S : Finset α) : (ordered f hf S).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort S (· ≤ ·)
  exact List.Perm.eq_of_pairwise' ((sorted _).filter _) (sorted _)
    ((List.perm_ext_iff_of_nodup (List.Nodup.filter _ ordered_nd) ordered_nd).mpr mem)

theorem exclude_eq (e : Link m) (Y : Word m) :
    exclude (arcData e).2.2 (wordKey Y) = wordKey (complement e Y) := by
  simp only [exclude,arcData,List.filter_map,List.map_map,Function.comp_def,wordKey]
  apply congrArg (List.map List.ofFn)
  apply ordered_filter
  intro x
  simp [bits,complement,mem_pull,List.ofFn_injective.eq_iff]

def joinQueries (p : List ArcData × List Bits) : List (Ref × Ref) :=
  p.1.flatMap fun a => p.2.map fun y =>
    ((a.1,true,exclude a.2.2 y),(a.2.1,false,y))

theorem join_poly : ComputableInPolyTime joinQueries
    (encProd (encList encArcData) (encList encBits)) (encList (encProd encRef encRef)) := by
  let U := encProd (encList encArcData) (encList encBits)
  let V := encProd U encArcData
  unfold joinQueries
  refine flatMapWithInput (fst _ _) (mapWithInput (fst U encArcData).snd' ?_)
  have a := (fst V encBits).snd'
  have y := snd V encBits
  exact (a.fst'.prod ((const true).prod (exclude_poly.comp (a.snd'.snd'.prod y)))).prod
    (a.snd'.fst'.prod ((const false).prod y))

theorem join_eq (G : Instance m) (b : ℕ) :
    joinQueries (G.edges.map arcData,(wordList (targets b m)).map wordKey) =
      G.edges.flatMap (fun e => (wordList (targets b m)).map fun Y =>
        (request (input e) (complement e Y),request (output e) Y)) := by
  simp only [joinQueries,List.flatMap_map,List.map_map,Function.comp_def,exclude_eq]
  rfl

end General.Compressed
