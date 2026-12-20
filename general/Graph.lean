import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace General

abbrev Key := ℕ × ℕ
abbrev Hub := Bool ⊕ ℕ ⊕ Key
abbrev Node := Hub ⊕ (List Key × ℕ × Key)
abbrev V := Node ⊕ (Node × Node × ℕ)
abbrev Edge := V × V × Bool
abbrev Signed := List Edge

/-- Edges are undirected. Repetitions in a list represent one pair. -/
def Adj (G : Signed) (u v : V) (b : Bool) := (u,v,b) ∈ G ∨ (v,u,b) ∈ G

def Simple (G : Signed) := (∀ u b, ¬ Adj G u u b) ∧ ∀ u v, Adj G u v true → ¬ Adj G u v false

def Bad (G : Signed) (p : V → ℕ) (u v : V) :=
  (Adj G u v true ∧ p u ≠ p v) ∨ (Adj G u v false ∧ p u = p v)

/-- No vertex has k+1 distinct disagreeing neighbors. Only listed endpoints
matter, so labels on other names are immaterial. -/
def Cost (G : Signed) (p : V → ℕ) (k : ℕ) :=
  ∀ u (f : Fin (k+1) → V), Function.Injective f → ¬ ∀ i, Bad G p u (f i)

def Exact (G : Signed) (k : ℕ) := (∃ p, Cost G p k) ∧ ∀ j, j < k → ∀ p, ¬ Cost G p j

def hub (a : Hub) : Node := .inl a
def key (a : Key) : Hub := .inr (.inr a)
def pin (b : Bool) : Node := hub (.inl b)
def clone (i : ℕ) : Node := hub (.inr (.inl i))
def root (a : Node) : V := .inl a
def aux (a b : Node) (i : ℕ) : V := .inr (a,b,i)

def wire (R : ℕ) (a b : Node) : Signed :=
  (List.range (2*R+1)).flatMap fun i =>
    [(root a,aux a b i,true), (root b,aux a b i,true)]

def frame (R : ℕ) : Signed :=
  (root (pin false), root (pin true), true) ::
    (List.range (R+1)).flatMap fun i =>
      (root (pin true), root (clone i), false) :: wire R (clone i) (pin false)

abbrev Test (R : ℕ) := Key × (Fin (R+1) → Key)
variable {R : ℕ}
def code (t : Test R) := t.1 :: List.ofFn t.2
def center (t : Test R) : Node := .inr (code t,0,t.1)
def leaf (t : Test R) (i : Fin (R+1)) : Node := .inr (code t,i.val+1,t.2 i)

def emit (t : Test R) : Signed :=
  wire R (center t) (hub (key t.1)) ++
    (List.finRange (R+1)).flatMap fun i =>
      (root (center t),root (leaf t i),true) :: wire R (leaf t i) (hub (key (t.2 i)))

abbrev Eqns := List (Hub × Hub)
def compile (R : ℕ) (E : Eqns) (T : List (Test R)) : Signed :=
  frame R ++ E.flatMap (fun e => wire R (hub e.1) (hub e.2)) ++ T.flatMap emit

theorem code_inj {s t : Test R} (h : code s = code t) : s = t := by
  simp only [code, List.cons.injEq, List.ofFn_injective.eq_iff] at h
  exact Prod.ext h.1 h.2

theorem leaf_inj (t : Test R) : Function.Injective (fun i => root (leaf t i)) := by
  intro i j h
  simp only [root, leaf, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Nat.succ.injEq] at h
  exact Fin.ext h.2.1

def val (f : Hub → Bool) : Node → Bool := Sum.elim f (fun w => f (key w.2.2))
def paint (f : Hub → Bool) : V → ℕ :=
  Sum.elim (fun a => (val f a).toNat) (fun w => (val f w.1).toNat)

def Shape (R : ℕ) (T : List (Test R)) (f : Hub → Bool) (e : Edge) : Prop :=
  e = (root (pin false),root (pin true),true) ∨
  (∃ i : Fin (R+1), e = (root (pin true),root (clone i.val),false)) ∨
  (∃ a b i, val f a = val f b ∧ (e = (root a,aux a b i,true) ∨ e = (root b,aux a b i,true))) ∨
  ∃ t ∈ T, ∃ i, e = (root (center t),root (leaf t i),true)

variable {E : Eqns} {T : List (Test R)} {f : Hub → Bool}
theorem wire_shape {e : Edge} {a b : Node} (h : e ∈ wire R a b) (he : val f a = val f b) :
    Shape R T f e := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  exact .inr (.inr (.inl ⟨a,b,i,he,by simpa using hi⟩))

theorem shape {e : Edge} (h : e ∈ compile R E T)
    (hc : ∀ i, val f (clone i) = val f (pin false))
    (hf : ∀ a b, (a,b) ∈ E → f a = f b) : Shape R T f e := by
  simp only [compile, List.mem_append] at h
  rcases h with (h|h)|h
  · rcases List.mem_cons.mp h with h|h
    · exact .inl h
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp he with he|he
    · exact .inr (.inl ⟨⟨i,List.mem_range.mp hi⟩,he⟩)
    exact wire_shape he (hc i)
  · obtain ⟨e,hm,he⟩ := List.mem_flatMap.mp h
    exact wire_shape he (hf _ _ hm)
  · obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp he with he|he
    · exact wire_shape he rfl
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    rcases List.mem_cons.mp hi with hi|hi
    · exact .inr (.inr (.inr ⟨t,ht,i,hi⟩))
    exact wire_shape hi rfl

theorem plain {e : Edge} (h : e ∈ compile R E T) : Shape R T (fun _ => false) e :=
  shape h (fun _ => rfl) (fun _ _ _ => rfl)

theorem neg {a b} (h : (a,b,false) ∈ compile R E T) :
    ∃ i : Fin (R+1), a = root (pin true) ∧ b = root (clone i.val) := by
  rcases plain h with h|⟨i,h⟩|⟨x,y,i,_,h|h⟩|⟨t,_,i,h⟩ <;> simp at h
  exact ⟨i,h⟩

theorem simple : Simple (compile R E T) := by
  have pos {a b} (h : (a,b,true) ∈ compile R E T) :
      a ≠ b ∧ (∀ i, a ≠ root (clone i) ∨ b ≠ root (pin true)) ∧
        ∀ i, a ≠ root (pin true) ∨ b ≠ root (clone i) := by
    rcases plain h with h|⟨_,h⟩|⟨x,y,i,_,h|h⟩|⟨t,_,i,h⟩ <;>
      simp at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [root, pin, clone, hub, aux, center, leaf]
  constructor
  · rintro a (_|_) (h|h)
    all_goals first | exact (pos h).1 rfl | obtain ⟨_,rfl,h⟩ := neg h; simp [root,pin,clone,hub] at h
  · rintro a b (p|p) (n|n) <;> obtain ⟨i,rfl,rfl⟩ := neg n
    all_goals first | simpa using (pos p).2.1 i.val | simpa using (pos p).2.2 i.val

end General
