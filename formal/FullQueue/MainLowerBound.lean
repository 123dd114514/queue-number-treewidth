import FullQueue.FiveQueueWitness
import FullQueue.ParentDecomposition

namespace FullQueue

/-- A finite graph with a standard tree decomposition of width k and no
ordinary layout with k+1 queues. The parent presentation is retained only
to construct the next standard tree decomposition. -/
structure QueueLowerWitness (k : Nat) where
  S : Type
  fintype : Fintype S
  graph : SimpleGraph S
  decomposition : ParentDecomposition graph k
  no_layout : ¬ HasQueueLayout graph (k+1)

namespace QueueLowerWitness

noncomputable def next {k : Nat} (W : QueueLowerWitness k) : QueueLowerWitness (k+1) := by
  letI := W.fintype
  let m := apexCopyCount (k+2)
  exact {
    S := Option (Fin m × W.S)
    fintype := inferInstance
    graph := coneGraph (Copies W.graph m)
    decomposition := W.decomposition.coneCopies m
    no_layout := by
      change ¬ HasQueueLayout (coneGraph (Copies W.graph (apexCopyCount (k+2)))) (k+2)
      apply cone_copies_no_layout W.graph (k+2) (by omega)
      have heq : k+2-1=k+1 := by omega
      simpa only [heq] using W.no_layout }

end QueueLowerWitness

theorem exists_queue_lower_witness (n : Nat) : Nonempty (QueueLowerWitness (n+3)) := by
  induction n with
  | zero =>
    obtain ⟨W⟩ := exists_five_queue_witness
    letI := W.fintype
    exact ⟨{
      S := W.S
      fintype := W.fintype
      graph := W.frame.graph
      decomposition := W.frame.parentDecomposition
      no_layout := W.no_four_layout }⟩
  | succ n ih =>
    obtain ⟨W⟩ := ih
    exact ⟨W.next⟩

/-- The full candidate lower bound, stated solely for actual finite simple
graphs, ordinary queue layouts and standard treewidth. There are no seed,
normalization, reserve, track, or support hypotheses. -/
theorem treewidth_queue_lower_bound (k : Nat) (hk : 3≤k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      HasTreewidthAtMost G k ∧ ¬ HasQueueLayout G (k+1) := by
  obtain ⟨W⟩ := exists_queue_lower_witness (k-3)
  have heq : k-3+3=k := Nat.sub_add_cancel hk
  refine ⟨W.S,W.fintype,W.graph,?_,?_⟩
  · simpa only [heq] using W.decomposition.hasTreewidthAtMost
  · simpa only [heq] using W.no_layout

end FullQueue
