import FullQueue.ParentTree

namespace FullQueue.RootedParent

variable {V W : Type} (T : FullQueue.RootedParent V)

theorem occurrence_path_to_anchor (occurs : W → Option V → Prop) (anchor : W → Option V)
    (hroot : ∀ w, occurs w none → anchor w = none)
    (hstep : ∀ w v, occurs w (some v) → anchor w ≠ some v → occurs w (T.parent v))
    (w : W) (s : Option V) (hs : occurs w s) :
    ∃ path : T.graph.Walk s (anchor w), ∀ x ∈ path.support, occurs w x := by
  classical
  have hsome : ∀ m, ∀ v : V, T.rank v = m → occurs w (some v) →
      ∃ path : T.graph.Walk (some v) (anchor w), ∀ x ∈ path.support, occurs w x := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v hvm hv
      by_cases ha : anchor w = some v
      · rw [ha]
        exact ⟨.nil,by simpa using hv⟩
      · have hpOccurs := hstep w v hv ha
        cases hp : T.parent v with
        | none =>
          have hnone : occurs w none := by simpa [hp] using hpOccurs
          have haNone := hroot w hnone
          rw [haNone]
          have he : T.graph.Adj (some v) none := by simpa [hp] using T.child_adj_parent v
          refine ⟨.cons he .nil,?_⟩
          intro x hx
          simp only [SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.mem_cons,
            List.not_mem_nil,or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        | some u =>
          have hd := T.decrease v u hp
          have hu : occurs w (some u) := by simpa [hp] using hpOccurs
          obtain ⟨path,hpath⟩ := ih (T.rank u) (by omega) u rfl hu
          have he : T.graph.Adj (some v) (some u) := by simpa [hp] using T.child_adj_parent v
          refine ⟨.cons he path,?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hv
          · exact hpath x hx
  cases s with
  | none =>
    have ha := hroot w hs
    rw [ha]
    exact ⟨.nil,by simpa using hs⟩
  | some v => exact hsome (T.rank v) v rfl hs

theorem occurrence_paths (occurs : W → Option V → Prop) (anchor : W → Option V)
    (hroot : ∀ w, occurs w none → anchor w = none)
    (hstep : ∀ w v, occurs w (some v) → anchor w ≠ some v → occurs w (T.parent v))
    (w : W) (s t : Option V) (hs : occurs w s) (ht : occurs w t) :
    ∃ path : T.graph.Walk s t, ∀ x ∈ path.support, occurs w x := by
  obtain ⟨ps,hps⟩ := T.occurrence_path_to_anchor occurs anchor hroot hstep w s hs
  obtain ⟨pt,hpt⟩ := T.occurrence_path_to_anchor occurs anchor hroot hstep w t ht
  refine ⟨ps.append pt.reverse,?_⟩
  intro x hx
  rcases (SimpleGraph.Walk.mem_support_append_iff ps pt.reverse).mp hx with hx | hx
  · exact hps x hx
  · apply hpt x
    simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse] using hx

end FullQueue.RootedParent
