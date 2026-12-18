import Astra.Gap

/-! Adapter for the ordered triples produced by CSLib Frontier's reduce3Reg.
Different permutations remain different sets. The universe is [0, C.length). -/
namespace Astra.Ordered
open Vertex
abbrev Family := List (List Nat)
abbrev Code := Nat × List Nat

def incident (C : Family) (e : Nat) := C.filter fun s => decide (e ∈ s)

def codes (C : Family) (e : Nat) : List Code :=
  (e,[]) :: (e,[]) :: (incident C e).map (fun s => (e,s))

def entry (a b : Code) : Bool :=
  if a.2.isEmpty || b.2.isEmpty then a.1 == b.1 else a.2 == b.2

def reduce (C : Family) : Matrix :=
  let vs := (List.range C.length).flatMap (codes C)
  vs.map fun x => vs.map (entry x)

/-- Structural guarantees proved for every output of reduce3Reg. -/
structure Regular (C : Family) : Prop where
  distinct : C.Nodup
  triples : ∀ s ∈ C, s.length = 3 ∧ s.Nodup
  frequency : ∀ e ∈ C.flatten, C.countP (fun s => decide (e ∈ s)) = 3
  dense : ∀ e, e ∈ C.flatten ↔ e < C.length
  positive : 0 < C.length

def Exact (C : Family) : Prop :=
  ∃ use : List Nat → Prop, ∀ e ∈ C.flatten,
    ∃ s, s ∈ C ∧ e ∈ s ∧ use s ∧ ∀ t, t ∈ C → e ∈ t → use t → t = s

private theorem as_three {A : Type} (l : List A) (hl : l.length = 3) (hd : l.Nodup) :
    Three (fun x => x ∈ l) := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ <;> simp at hl
  simp at hd
  exact ⟨a,b,c,hd.1.1,hd.1.2,hd.2,by simp⟩

namespace Regular
variable {C : Family} (h : Regular C)

include h in
theorem local_three (e : Fin C.length) : Three (fun s => s ∈ incident C e) :=
  as_three _ (by rw [incident, ← List.countP_eq_length_filter]
                 exact h.frequency e ((h.dense e).mpr e.isLt))
    (h.distinct.sublist (List.filter_sublist ..))

def instanceOf : Instance (Fin C.length) {s // s ∈ C} where
  inc e s := e.val ∈ s.val
  row e := by
    obtain ⟨a,b,c,hab,hac,hbc,ex⟩ := h.local_three e
    have mem (s) (p : s = a ∨ s = b ∨ s = c) : s ∈ C :=
      (List.mem_filter.mp ((ex s).mpr p)).1
    refine ⟨⟨a,mem a (by simp)⟩,⟨b,mem b (by simp)⟩,⟨c,mem c (by simp)⟩,
      by simp [hab], by simp [hac], by simp [hbc], ?_⟩
    rintro ⟨s,hs⟩
    simpa [incident,hs] using ex s
  col s := by
    have hs := h.triples s.val s.property
    obtain ⟨a,b,c,hab,hac,hbc,ex⟩ := as_three s.val hs.1 hs.2
    have lt (e) (p : e = a ∨ e = b ∨ e = c) : e < C.length :=
      (h.dense e).mp (List.mem_flatten.mpr ⟨_,s.property,(ex e).mpr p⟩)
    refine ⟨⟨a,lt a (by simp)⟩,⟨b,lt b (by simp)⟩,⟨c,lt c (by simp)⟩,
      by simp [hab], by simp [hac], by simp [hbc], ?_⟩
    intro e
    simpa [Fin.ext_iff] using ex e.val

theorem solvable : Solvable h.instanceOf ↔ Exact C := by
  constructor
  · rintro ⟨s,cover⟩
    refine ⟨fun t => ∃ ht : t ∈ C, s ⟨t,ht⟩, fun e he => ?_⟩
    obtain ⟨t,ht,st,uniq⟩ := cover ⟨e,(h.dense e).mp he⟩
    refine ⟨t.val,t.property,ht,⟨t.property,st⟩,?_⟩
    rintro r hr er ⟨_,sr⟩
    exact congrArg Subtype.val (uniq ⟨r,hr⟩ er sr)
  · rintro ⟨s,cover⟩
    refine ⟨fun t => s t.val, fun e => ?_⟩
    obtain ⟨t,ht,et,st,uniq⟩ := cover e ((h.dense e).mpr e.isLt)
    exact ⟨⟨t,ht⟩,et,st,fun r er sr => Subtype.ext (uniq r.val r.property er sr)⟩

def code : Vertex h.instanceOf → Code
  | hub e _ => (e.val,[])
  | pin e s _ => (e.val,s.val)

def asPin (e : Fin C.length) (s : {s // s ∈ incident C e}) : Vertex h.instanceOf :=
  pin e ⟨s.val,(List.mem_filter.mp s.property).1⟩
    (show e.val ∈ s.val from by simpa using (List.mem_filter.mp s.property).2)

def block (e : Fin C.length) : List (Vertex h.instanceOf) :=
  hub e false :: hub e true :: (incident C e).attach.map (h.asPin e)

theorem code_block (e) : (h.block e).map h.code = codes C e := by
  simp only [block,codes,List.map_cons,List.map_map,code,List.cons.injEq,true_and]
  exact List.map_subtype (g := fun s => (e.val,s)) (fun s hs => rfl) |>.trans
    (by simp)

theorem block_mem (e) (v : Vertex h.instanceOf) :
    v ∈ h.block e ↔ (h.code v).1 = e.val := by
  cases v with
  | hub f i =>
    cases i <;> simp [block,code,asPin,Fin.ext_iff]
  | pin f t i =>
    by_cases fe : f = e
    · subst f
      have hm : t.val ∈ incident C e :=
        List.mem_filter.mpr ⟨t.property,decide_eq_true i⟩
      exact iff_of_true (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨⟨t.val,hm⟩,List.mem_attach _ _,rfl⟩))) rfl
    · simp [block,code,asPin,fe,← Fin.ext_iff]; grind

theorem block_nodup (e) : (h.block e).Nodup := by
  have nd : (incident C e).Nodup := h.distinct.sublist (List.filter_sublist ..)
  have aux : ((incident C e).attach.map (h.asPin e)).Nodup := by
    have nd' : ((incident C e).attach.map Subtype.val).Nodup := by simpa
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at nd' ⊢
    apply nd'.imp
    intro x y ne eq
    exact ne (congrArg (fun z => (h.code z).2) eq)
  simp only [block,List.nodup_cons,aux]
  simp [asPin]

def enumeration : Enum (Vertex h.instanceOf) where
  all := (List.finRange C.length).flatMap h.block
  nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun e _ => h.block_nodup e, List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
    intro e f hef x hx y hy eq
    subst y
    exact hef (Fin.ext (((h.block_mem e x).mp hx).symm.trans ((h.block_mem f x).mp hy)))
  mem v := by
    cases v with
    | hub e i | pin e t i => exact List.mem_flatMap.mpr ⟨e,List.mem_finRange _,(h.block_mem _ _).mpr rfl⟩

theorem entry_spec (x y : Vertex h.instanceOf) :
    entry (h.code x) (h.code y) = true ↔ near h.instanceOf x y := by
  have hn (s : {s // s ∈ C}) : s.val.isEmpty = false := by
    have := (h.triples s.val s.property).1
    cases he : s.val <;> simp_all
  cases x <;> cases y <;> simp [entry,code,near,hn,Fin.ext_iff,Subtype.ext_iff]

def present : Presentation h.instanceOf :=
  ⟨h.enumeration,fun x y => entry (h.code x) (h.code y),h.entry_spec⟩

theorem reduction_eq : reduce C = h.present.matrix := by
  have range : List.range C.length = (List.finRange C.length).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  have vs : (List.range C.length).flatMap (codes C) = h.enumeration.all.map h.code := by
    rw [range,List.flatMap_map]
    simp [enumeration, List.map_flatMap,code_block]
  simp [reduce,vs,present,Presentation.matrix,Function.comp_def]

include h in
theorem gap : Complete (reduce C) ∧ (reduce C).length = 5 * C.length ∧
    (Exact C → opt (reduce C) = 2) ∧ (¬ Exact C → opt (reduce C) = 3) := by
  have size (e : Fin C.length) : (h.block e).length = 5 := by
    have freq := h.frequency e ((h.dense e).mpr e.isLt)
    rw [List.countP_eq_length_filter] at freq
    have hl := congrArg List.length (h.code_block e)
    simpa [codes, incident, freq] using hl
  rw [h.reduction_eq, ← h.solvable]
  refine ⟨h.present.complete,?_,?_,?_⟩
  · rw [Presentation.matrix_length]
    change h.enumeration.all.length = _
    simp [enumeration, List.length_flatMap, size, List.map_const', Nat.mul_comm]
  · rintro ⟨s,hs⟩
    have ub := (h.present.transfer 2).mpr
      ⟨_, fun x => Nat.le_of_eq (completeness h.enumeration hs x)⟩
    have lb : ¬ opt h.present.matrix ≤ 1 := by
      intro low
      obtain ⟨P,b⟩ := (h.present.transfer 1).mp low
      have := hub_lower h.present.enum (P := P) (fun x => Nat.le_trans (b x) (by decide)) ⟨0,h.positive⟩
      have := b (hub ⟨0,h.positive⟩ false)
      omega
    omega
  · intro hn
    have lo : ¬ opt h.present.matrix ≤ 2 := by
      intro good
      obtain ⟨_,b⟩ := (h.present.transfer 2).mp good
      exact hn (soundness b)
    have hi := (h.present.transfer 3).mpr ⟨_,fallback _⟩
    omega

end Regular
end Astra.Ordered
