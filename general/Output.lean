import Construction
import Parameters

namespace General.Compressed

variable {b m : ℕ}

private theorem length_flat {X Y : Type} (l : List X) (f : X → List Y) (k : ℕ)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

/-- Number of output edge records. Repeated records only make this bound looser. -/
theorem record_count (c : Names m) (G : Instance m) (T : Finset (Probe (Cube m) b)) :
    (build c G T).length = frameSize b +
      (G.edges.length*2 + G.edges.length * (targets b m).card) * wires b +
      (G.edges.length*2 * T.card) * testSize b := by
  have vlen : (vertices G).length = G.edges.length*2 :=
    length_flat G.edges (fun e => [input e,output e]) 2 (fun _ => rfl)
  have elen : (links c G b).length = G.edges.length*2 + G.edges.length * (targets b m).card := by
    unfold links
    rw [List.length_append,List.length_map,vlen,length_flat _ _ (targets b m).card
      (fun _ => by rw [List.length_map,Finset.length_toList])]
  have tlen : (blocks c G T).length = G.edges.length*2 * T.card := by
    unfold blocks
    rw [length_flat _ _ T.card (fun _ => by rw [List.length_map,Finset.length_toList]),vlen]
  rw [build,compiler_length,elen,tlen]

noncomputable section
open scoped Classical
def support (H : Signed) : Finset V :=
  (H.map Prod.fst).toFinset ∪ (H.map (fun e => e.2.1)).toFinset

/-- Count the endpoints, with N isolated vertices for the size convention
in the manuscript. These additional names have no effect on any cost. -/
def paddedOrder (N : ℕ) (H : Signed) := N + (support H).card

theorem support_bound (H : Signed) : (support H).card ≤ 2*H.length := by
  unfold support
  refine (Finset.card_union_le ..).trans ((Nat.add_le_add (List.toFinset_card_le _)
    (List.toFinset_card_le _)).trans ?_)
  rw [List.length_map,List.length_map,two_mul]

theorem record_bound {N : ℕ} (hN : 2 ≤ N) (hm : m ≤ scale N)
    (c : Names m) (G : Instance m) (T : Finset (Probe (Cube m) (scale N)))
    (ht : T.card ≤ total (scale N) m G.edges.length) :
    (build c G T).length ≤ frameSize (scale N) +
      (G.edges.length*2 + G.edges.length * cap (scale N)) * wires (scale N) +
      (G.edges.length*2 * total (scale N) m G.edges.length) * testSize (scale N) := by
  rw [record_count]
  have hy : (targets (scale N) m).card ≤ cap (scale N) :=
    (cascade (scale N) m).2.2.2.2.trans (budget_le (scale_pos hN) hm)
  gcongr

end
end General.Compressed
