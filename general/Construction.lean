import Queries
import Yes
import Sound
import Sparse
import Size

namespace General.Compressed

variable {b m : ℕ}

abbrev Side := Bool × ℕ
abbrev Word (m : ℕ) := Finset (Cube m)
abbrev Names (m : ℕ) := (Bool × Word m) ↪ ℕ

def input (e : Link m) : Side := (true,e.src)
def output (e : Link m) : Side := (false,e.dst)
def vertices (G : Instance m) : List Side :=
  G.edges.flatMap fun e => [input e,output e]

def addr (c : Names m) (u : Side) (X : Word m) : Key := (u.2,c (u.1,X))

def ask (c : Names m) (u : Side) (t : Probe (Cube m) b) : Test b :=
  (addr c u t.1,fun i => addr c u (t.2 i))

noncomputable def blocks (c : Names m) (G : Instance m) (T : Finset (Probe (Cube m) b)) :=
  (vertices G).flatMap fun u => T.toList.map (ask c u)

noncomputable def links (c : Names m) (G : Instance m) (b : ℕ) : Eqns :=
  ((vertices G).map fun u => (key (addr c u ∅),.inl u.1)) ++
    G.edges.flatMap fun e => (targets b m).toList.map fun Y =>
      (key (addr c (input e) (complement e Y)),key (addr c (output e) Y))

noncomputable def build (c : Names m) (G : Instance m) (T : Finset (Probe (Cube m) b)) :=
  compile b (links c G b) (blocks c G T)

def bit (p : Bool) (x : Cube m) (X : Word m) := if x ∈ X then !p else p

theorem bit_eq {X Y : Word m} {x : Cube m} {p : Bool} :
    bit p x X = bit p x Y ↔ (x ∈ X ↔ x ∈ Y) := by
  by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [bit,hx,hy]

noncomputable def color (c : Names m) (d : Side → Cube m) : Hub → Bool :=
  Sum.elim id (Sum.elim (fun _ => false) fun w =>
    Function.extend c (fun a => bit a.1 (d (a.1,w.1)) a.2) (fun _ => false) w.2)

@[simp] theorem lookup (c : Names m) (d : Side → Cube m) (u : Side) (X : Word m) :
    color c d (key (addr c u X)) = bit u.1 (d u) X := by
  simp [color,key,addr,c.injective.extend_apply]

variable {G : Instance m} {T : Finset (Probe (Cube m) b)}

theorem positive (c : Names m) (leg : ∀ t ∈ T, Legal t) (d : Side → Cube m)
    (sat : ∀ e ∈ G.edges, e.constraint (d (input e)) = d (output e)) :
    Exact (build c G T) 1 := by
  refine ⟨⟨paint (color c d),yes _ (fun _ => rfl) (fun _ => rfl) ?_ ?_⟩,?_⟩
  · intro a a' ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨u,_,h⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [lookup]
      exact (show bit u.1 (d u) ∅ = u.1 by simp [bit])
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp h
    obtain ⟨Y,_,h⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [lookup,lookup]
    simp only [bit,complement,Finset.mem_compl,mem_pull,sat e he]
    change (if d (output e) ∉ Y then false else true) =
      (if d (output e) ∈ Y then true else false)
    split <;> simp_all
  · intro t ht
    obtain ⟨u,_,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    intro i j hij
    simp only [ask,lookup,ne_eq,bit_eq]
    exact leg _ (Finset.mem_toList.mp hz) i j hij _
  · intro j hj p
    have eq : j = 0 := by omega
    subst j
    exact nonzero p

def active (c : Names m) (f : Hub → Bool) (u : Side) (X : Word m) :=
  f (key (addr c u X)) ≠ u.1

theorem recover (c : Names m) (cover : Covers G T) (f : Hub → Bool)
    (pins : ∀ p, f (.inl p) = p)
    (eqs : ∀ a a', (a,a') ∈ links c G b → f a = f a')
    (weak : ∀ t ∈ blocks c G T, ∃ i, f (key (t.2 i)) = f (key t.1)) (u : Side) :
    ∃ L : Word m, L.card ≤ b*b ∧ (u ∈ vertices G →
      ∀ X ∈ queries G b, active c f u X → ¬ Disjoint X L) := by
  by_cases hu : u ∈ vertices G
  · have zero : ¬ active c f u ∅ := by
      exact not_not.mpr ((eqs _ _ (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨u,hu,rfl⟩)))).trans (pins _))
    have valid : ∀ t ∈ T, Pass (active c f u) t := by
      intro t ht
      obtain ⟨i,hi⟩ := weak _ (List.mem_flatMap.mpr
        ⟨u,hu,List.mem_map.mpr ⟨t,Finset.mem_toList.mpr ht,rfl⟩⟩)
      simp only [ask] at hi
      exact ⟨i,by simp only [active,hi]⟩
    obtain ⟨L,sz,meet⟩ := cover _ zero valid
    exact ⟨L,sz,fun _ => meet⟩
  exact ⟨∅,by simp,fun h => (hu h).elim⟩


open Cslib.Complexity

theorem negative (c : Names m) (hb : 1 ≤ b) (cover : Covers G T)
    (low : 1 - (G.toGraph projectionEval).unsatVal < 1 / ((b : ℝ) * b * (b * b))) :
    Exact (build c G T) (b+1) := by
  refine ⟨⟨_,upper⟩,?_⟩
  intro j hj p hp
  obtain ⟨f,pinF,eqF,weak⟩ := extract (hp.mono (show j ≤ b by omega))
  choose L small hits using recover c cover f pinF eqF weak
  apply low.not_ge
  apply list_decode hb G (fun u => L (true,u)) (fun v => L (false,v))
    (fun u => small _) (fun v => small _)
  intro e he
  apply meet he (small (input e)) (small (output e))
    (hits (input e) (List.mem_flatMap.mpr ⟨e,he,by simp⟩))
    (hits (output e) (List.mem_flatMap.mpr ⟨e,he,by simp⟩))
  intro Y hy
  have pair : (key (addr c (input e) (complement e Y)),key (addr c (output e) Y)) ∈ links c G b :=
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨e,he,List.mem_map.mpr ⟨Y,Finset.mem_toList.mpr hy,rfl⟩⟩))
  unfold active
  rw [eqF _ _ pair]
  cases f (key (addr c (output e) Y)) <;> simp [input,output]

theorem exact_gap (c : Names m) (hb : 1 ≤ b)
    (leg : ∀ t ∈ T, Legal t) (cover : Covers G T) :
    Sparse (build c G T) (b+1) ∧
    ((G.toGraph projectionEval).Satisfiable → Exact (build c G T) 1) ∧
    (1 - (G.toGraph projectionEval).unsatVal < 1 / ((b : ℝ) * b * (b * b)) →
      Exact (build c G T) (b+1)) := by
  refine ⟨sparse,?_,negative c hb cover⟩
  intro h
  obtain ⟨l,r,sat⟩ := (satisfiable_toGraph_projectionEval_iff G).mp h
  exact positive c leg (fun u => if u.1 then l u.2 else r u.2) sat

end General.Compressed
