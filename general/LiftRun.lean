import Canon

/-! A single inverse image under the first-bit pairing. Enumerate the
two points of each fiber directly and restore the canonical word order. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {m b : ℕ}

def xorPoint (x t : Point) : Point := (x.zip t).map fun p => p.1 ^^ p.2

theorem xorPoint_poly : ComputableInPolyTime (fun p : Point × Point => xorPoint p.1 p.2)
    (encProd encPoint encPoint) encPoint := by
  let U := encProd encPoint encPoint
  exact mapWithInput (f := fun _ (p : Bool × Bool) => p.1 ^^ p.2) (zip encBool encBool)
    (bool_xor.comp (snd U (encProd encBool encBool)))

theorem xorPoint_eq (x t : Cube m) :
    xorPoint (List.ofFn x) (List.ofFn t) = List.ofFn (fun i => x i ^^ t i) := by
  unfold xorPoint
  rw [List.map_zip_eq_zipWith]
  apply List.ext_getElem <;> simp [Function.curry]

def liftWord (t : Point) (X : Bits) : Bits :=
  canon (X.flatMap fun x => [false :: x, true :: xorPoint x t])

def liftKey (t : Point) (k : List Bits) : List Bits :=
  k.map (liftWord t)

theorem liftWord_poly : ComputableInPolyTime (fun p : Point × Bits => liftWord p.1 p.2)
    (encProd encPoint encBits) encBits := by
  let U := encProd encPoint encBits
  have t := (fst U encPoint).fst'
  have x := snd U encPoint
  exact canon_poly point_compare (flatMapWithInput (snd encPoint encBits)
    (cons' (cons' (const false) x)
      (cons' (cons' (const true) (xorPoint_poly.comp (x.prod t))) (const []))))

theorem liftKey_poly : ComputableInPolyTime (fun p : Point × List Bits => liftKey p.1 p.2)
    (encProd encPoint (encList encBits)) (encList encBits) := by
  let U := encProd encPoint (encList encBits)
  exact mapWithInput (snd encPoint (encList encBits))
    (liftWord_poly.comp ((fst U encBits).fst'.prod (snd U encBits)))

private def zeroPoint (x : Cube m) : Cube (m+1) := Fin.cons false x

private theorem fold_zero (x t : Cube m) : fold t (zeroPoint x) = x := by
  funext i
  simp [fold,zeroPoint]

private theorem pair_key (x t : Cube m) :
    [false :: List.ofFn x,true :: xorPoint (List.ofFn x) (List.ofFn t)] =
      [List.ofFn (zeroPoint x), List.ofFn (mate t (zeroPoint x))] := by
  rw [xorPoint_eq,List.ofFn_succ (f := zeroPoint x),List.ofFn_succ (f := mate t (zeroPoint x))]
  simp [mate,zeroPoint]

theorem liftWord_eq (t : Cube m) (X : Word m) :
    liftWord (List.ofFn t) (wordKey X) = wordKey (pull (fold t) X) := by
  unfold liftWord wordKey bits
  apply canon_eq
  intro a
  simp only [List.flatMap_map,pair_key,List.mem_flatMap,ordered_mem,List.mem_cons,
    List.not_mem_nil,or_false,mem_pull]
  constructor
  · rintro ⟨x,hx,rfl|rfl⟩
    · exact ⟨_,(fold_zero x t).symm ▸ hx,rfl⟩
    · have h := (fiber t (zeroPoint x) _).mpr (.inr rfl)
      exact ⟨_,by rw [← h,fold_zero]; exact hx,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨fold t y,hy,?_⟩
    rcases (fiber t _ y).mp (fold_zero (fold t y) t) with h|h
    · exact .inl (congrArg List.ofFn h)
    · exact .inr (congrArg List.ofFn h)

theorem liftKey_eq (t : Cube m) (z : Probe (Cube m) b) :
    liftKey (List.ofFn t) (testKey z) = testKey (liftTest t z) := by
  simp [liftKey,testKey,liftTest,List.map_ofFn,Function.comp_def,liftWord_eq]

end General.Compressed
