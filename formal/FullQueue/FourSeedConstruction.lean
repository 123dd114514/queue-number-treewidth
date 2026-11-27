import FullQueue.TwoSeed
import FullQueue.FourSeed
import FullQueue.CopiesFrameTwo
import FullQueue.ApexAmplification

namespace FullQueue

/-- Construct the four-rainbow seed from the internally proved ordinary
two-queue obstruction. This discharges the seed proof obligation. -/
theorem exists_four_seed : Nonempty FourSeed := by
  classical
  obtain ⟨J⟩ := exists_two_seed
  letI := J.fintype
  let m := apexCopyCount 3
  let F := J.frame.disjointCopies m
  let emb : Option (Fin m × J.S) ↪ Option (Fin 2 ⊕ (Fin m × J.S)) := {
    toFun := Option.map Sum.inr
    inj' := by
      intro x y he
      cases x <;> cases y <;> simpa using he }
  have hEdges : ∀ {u v}, (coneGraph (Copies J.frame.graph m)).Adj u v →
      (coneGraph F.graph).Adj (emb u) (emb v) := by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact False.elim huv
      | some v => trivial
    | some u =>
      cases v with
      | none => trivial
      | some v =>
        have hh : u.1=v.1 ∧ J.frame.graph.Adj u.2 v.2 := huv
        obtain ⟨i,s⟩ := u
        obtain ⟨j,t⟩ := v
        have he : i=j := hh.1
        subst j
        exact J.frame.disjointCopy_source_edge m i hh.2
  have hNo : ¬ HasQueueLayout F.cone.graph 3 := by
    rw [F.cone_graph]
    rintro ⟨L⟩
    exact cone_copies_no_layout J.frame.graph 3 (by decide) J.no_layout
      ⟨L.restrict emb hEdges⟩
  exact ⟨{
    S := Option (Fin 2 ⊕ (Fin m × J.S))
    fintype := inferInstance
    frame := F.cone
    no_layout := hNo }⟩

end FullQueue
