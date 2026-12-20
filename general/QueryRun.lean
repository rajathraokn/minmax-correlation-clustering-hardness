import Canon

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime
variable {m b : ℕ}

def keysOf (Y : Finset (Word m)) := (wordList Y).map wordKey

def allQueries (p : List ArcData × List Bits) :=
  canon (p.2 ++ (joinQueries p).map (fun q => q.1.2.2))

theorem allQueries_poly : ComputableInPolyTime allQueries
    (encProd (encList encArcData) (encList encBits)) (encList encBits) := by
  let U := encProd (encList encArcData) (encList encBits)
  exact canon_poly point_compare.rows (listAppend' (snd _ _)
    (mapWithInput join_poly (snd U (encProd encRef encRef)).fst'.snd'.snd'))

theorem allQueries_eq (G : Instance m) (b : ℕ) :
    allQueries (G.edges.map arcData,keysOf (targets b m)) = keysOf (queries G b) := by
  unfold allQueries keysOf
  rw [join_eq]
  apply canon_eq
  intro u
  simp only [queries,Finset.mem_union,Finset.mem_biUnion,List.mem_toFinset,Finset.mem_image,
    List.mem_append,List.mem_map,mem_wordList,List.mem_flatMap,request,tag]
  constructor
  · rintro (⟨Y,hY,rfl⟩|⟨_,⟨e,he,Y,hy,rfl⟩,rfl⟩)
    · exact ⟨Y,.inl hY,rfl⟩
    · exact ⟨_,.inr ⟨e,he,Y,hy,rfl⟩,rfl⟩
  · rintro ⟨Y,h,rfl⟩
    rcases h with h|⟨e,he,Z,hz,rfl⟩
    · exact .inl ⟨Y,h,rfl⟩
    · exact .inr ⟨_,⟨e,he,Z,hz,rfl⟩,rfl⟩

def parseTest (k : List Bits) : Pattern := (k.headD [],k.tail)

theorem parseTest_poly : ComputableInPolyTime parseTest (encList encBits) encPattern :=
  (listHeadDWithInput id' (const [])).prod (listTail encBits)

theorem parseTests_eq (T : Finset (Probe (Cube m) b)) {ks : List (List Bits)}
    (h : ∀ a, a ∈ ks ↔ ∃ z ∈ T, testKey z = a) :
    (canon ks).map parseTest =
      (testList T).map (fun t => (wordKey t.1,List.ofFn fun i => wordKey (t.2 i))) := by
  rw [canon_eq (hf := test_inj) h,List.map_map]
  rfl

end General.Compressed
