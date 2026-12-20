import RunGraph
import Resolve
import Dynamic

namespace General.Compressed

open Turing.MultiTapeTM

variable {b m : ℕ}

def tag (x : Bool × Word m) : Token := (x.1, wordKey x.2)

theorem tag_inj : Function.Injective (tag (m := m)) := by
  intro x y h
  exact Prod.ext (congrArg (fun t : Token => t.1) h) (word_inj (congrArg (fun t : Token => t.2) h))

def request (u : Side) (X : Word m) : Ref := (u.2,tag (u.1,X))

private theorem index_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (inj : Function.Injective f) (L : List α) (x : α) :
    (L.map f).idxOf (f x) = L.idxOf x := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,List.idxOf_cons,ih]
    split <;> split <;> simp_all [inj.eq_iff]

theorem locate_request (L : List (Bool × Word m)) (u : Side) (X : Word m) :
    locate (L.map tag) (request u X) = position L u X := by
  let _ : BEq Token := instBEqOfDecidableEq
  exact Prod.ext rfl (index_map tag_inj L (u.1,X))

def packet (G : Instance m) (T : Finset (Probe (Cube m) b)) : Packet :=
  (b,(labels G T).map tag,
    (vertices G).map (fun u => (request u (∅ : Word m),u.1)),
    G.edges.flatMap (fun e => (wordList (targets b m)).map fun Y =>
      (request (input e) (complement e Y),request (output e) Y)),
    (vertices G).flatMap (fun u => (testList T).map (fun t =>
      (request u t.1,List.ofFn (fun i => request u (t.2 i))))))

theorem packet_eq (G : Instance m) (T : Finset (Probe (Cube m) b)) :
    resolve (packet G T) =
      (b,runLinks (labels G T) G b,(runBlocks (labels G T) G T).map pack) := by
  simp only [resolve,packet,runLinks,runBlocks,List.map_flatMap,List.map_map,
    Function.comp_def,locate_request,List.map_ofFn,pack,queryAt]

def back (p : Packet) := dynamic (resolve p)

theorem back_poly : ComputableInPolyTime back encPacket encG :=
  dynamic_poly.comp resolve_poly

theorem back_correct (G : Instance m) (T : Finset (Probe (Cube m) b)) :
    back (packet G T) = generate G T := by
  rw [back,packet_eq,dynamic_eq]
  rfl

def makePacket (N : ℕ) (G : Instance m) := packet G (runTables (scale N) G)

end General.Compressed
