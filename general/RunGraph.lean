import RunTables

namespace General.Compressed

variable {b m : ℕ}

def labels (G : Instance m) (T : Finset (Probe (Cube m) b)) :=
  let W := ∅ :: wordList (queries G b) ++ (testList T).flatMap fun t =>
    t.1 :: List.ofFn t.2
  W.flatMap fun X => [(false,X),(true,X)]

/-- The extension outside the dictionary belongs to the correctness proof
only. The graph generator performs just a list lookup. -/
noncomputable def number (G : Instance m) (T : Finset (Probe (Cube m) b)) : Names m :=
  short (labels G T) ((Finite.equivFin _).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩)

def position (L : List (Bool × Word m)) (u : Side) (X : Word m) : Key :=
  (u.2,L.idxOf (u.1,X))

def queryAt (L : List (Bool × Word m)) (u : Side) (t : Probe (Cube m) b) : Test b :=
  (position L u t.1,fun i => position L u (t.2 i))

def runBlocks (L : List (Bool × Word m)) (G : Instance m) (T : Finset (Probe (Cube m) b)) :=
  (vertices G).flatMap fun u => (testList T).map (queryAt L u)

def runLinks (L : List (Bool × Word m)) (G : Instance m) (b : ℕ) : Eqns :=
  ((vertices G).map fun u => (key (position L u ∅),.inl u.1)) ++
    G.edges.flatMap fun e => (wordList (targets b m)).map fun Y =>
      (key (position L (input e) (complement e Y)),key (position L (output e) Y))

def generate (G : Instance m) (T : Finset (Probe (Cube m) b)) :=
  let L := labels G T
  compile b (runLinks L G b) (runBlocks L G T)

def runGraph (N : ℕ) (G : Instance m) : Signed := generate G (runTables (scale N) G)

variable {G : Instance m} {T : Finset (Probe (Cube m) b)}

theorem pos_eq (u : Side) (X : Word m)
    (used : X = ∅ ∨ X ∈ queries G b ∨ ∃ t ∈ T, X = t.1 ∨ ∃ i, t.2 i = X) :
    position (labels G T) u X = addr (number G T) u X := by
  have hx : (u.1,X) ∈ labels G T := by
    refine List.mem_flatMap.mpr ⟨X,?_,by cases u.1 <;> simp⟩
    simpa only [List.mem_append,List.mem_cons,mem_wordList,mem_testList,List.mem_flatMap,
      List.mem_ofFn,Set.mem_range,or_assoc] using used
  exact Prod.ext rfl (short_mem hx _).1.symm

theorem block_iff (z : Test b) :
    z ∈ runBlocks (labels G T) G T ↔ z ∈ blocks (number G T) G T := by
  have eq (u : Side) (t : Probe (Cube m) b) (ht : t ∈ T) :
      queryAt (labels G T) u t = ask (number G T) u t :=
    Prod.ext (pos_eq _ _ (.inr (.inr ⟨t,ht,.inl rfl⟩))) (funext fun i =>
      pos_eq _ _ (.inr (.inr ⟨t,ht,.inr ⟨i,rfl⟩⟩)))
  simp only [runBlocks,blocks,List.mem_flatMap,List.mem_map,Finset.mem_toList,mem_testList]
  exact exists_congr fun u => and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun ht => by rw [eq u t ht]

theorem link_iff (z : Hub × Hub) :
    z ∈ runLinks (labels G T) G b ↔ z ∈ links (number G T) G b := by
  simp only [runLinks,links,List.mem_append,List.mem_flatMap,List.mem_map,
    Finset.mem_toList,mem_wordList]
  apply or_congr
  · exact exists_congr fun u => and_congr_right fun _ => by
      rw [pos_eq (G := G) (T := T) u ∅ (.inl rfl)]
  refine exists_congr fun e => and_congr_right fun he => exists_congr fun Y =>
    and_congr_right fun hy => ?_
  have hi : complement e Y ∈ queries G b := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,Finset.mem_image_of_mem _ hy⟩)
  have ho : Y ∈ queries G b := Finset.mem_union_left _ hy
  rw [pos_eq (T := T) _ _ (.inr (.inl hi)),pos_eq (T := T) _ _ (.inr (.inl ho))]

theorem generated_same (G : Instance m) (T : Finset (Probe (Cube m) b)) :
    Same (generate G T) (build (number G T) G T) := by
  intro e
  simp only [generate,build,compile,List.mem_append,List.mem_flatMap,link_iff,block_iff]

end General.Compressed
