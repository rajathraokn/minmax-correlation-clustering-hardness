import Std

/-! Padding of nonempty short clauses. An empty clause must stay a rejection.
The initial generic padding lemma was drafted with Claude Code. -/
namespace Astra.SAT
variable {α : Type}

def pad3 : List α → Option (α × α × α)
  | [a] => some (a, a, a)
  | [a, b] => some (a, a, b)
  | [a, b, c] => some (a, b, c)
  | _ => none

def toList3 (t : α × α × α) : List α := [t.1, t.2.1, t.2.2]

theorem pad3_spec (p : α → Bool) :
    ∀ l : List α, l ≠ [] → l.length ≤ 3 →
      ∃ t, pad3 l = some t ∧ (toList3 t).any p = l.any p
  | [], h, _ => absurd rfl h
  | [a], _, _ => ⟨(a,a,a), rfl, by cases ha : p a <;> simp [toList3, ha]⟩
  | [a,b], _, _ => ⟨(a,a,b), rfl, by cases ha : p a <;> simp [toList3, ha]⟩
  | [a,b,c], _, _ => ⟨(a,b,c), rfl, rfl⟩
  | _ :: _ :: _ :: _ :: _, _, h => by simp at h <;> omega

/-- Total reduction on a list of clauses. Even a single empty or overlong
clause prevents acceptance, in agreement with the width-three language. -/
theorem pad_formula (p : α → Bool) (cs : List (List α)) :
    (∃ ts, cs.mapM pad3 = some ts ∧ ∀ t ∈ ts, (toList3 t).any p = true) ↔
      ∀ c ∈ cs, c.length ≤ 3 ∧ c.any p = true := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    by_cases valid : c ≠ [] ∧ c.length ≤ 3
    · obtain ⟨t,ht,he⟩ := pad3_spec p c valid.1 valid.2
      rw [List.forall_mem_cons, ← ih]
      cases h : cs.mapM pad3 <;>
        simp [List.mapM_cons, ht, h, valid.2, he, -Prod.forall, -List.any_eq_true]
    · rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨e,l⟩⟩⟩⟩ <;> simp [pad3,List.mapM_cons] at * <;> omega

end Astra.SAT
