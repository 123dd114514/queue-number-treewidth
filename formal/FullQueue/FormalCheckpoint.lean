import FullQueue.FourSeedConstruction
import FullQueue.CoreIndependence

namespace FullQueue

/-- An unconditional seed, selected from the proved internal construction. -/
noncomputable def constructedFourSeed : FourSeed := Classical.choice exists_four_seed

/-- This certified lower bound is the seed bound Q(3)≥4. It is kept distinct
from the stronger Q(3)≥5 theorem in FiveQueueWitness. -/
theorem finite_treewidth_three_requires_four_queues :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      HasTreewidthAtMost G 3 ∧ ¬ HasQueueLayout G 3 := by
  let J := constructedFourSeed
  letI := J.fintype
  exact ⟨J.S,J.fintype,J.frame.graph,J.frame.hasTreewidthAtMost,J.no_layout⟩

namespace NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- The independence conclusion with the seed input discharged. -/
theorem constructed_seed_core_independence (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : independenceBaseBudget constructedFourSeed+3≤depth)
    (p q : P) (hp : Sum.inl p∈K.vertices) (hq : Sum.inl q∈K.vertices)
    (hpq : H.Adj (Sum.inl p) (Sum.inl q)) :
    D.project (Sum.inl p)≠D.project (Sum.inl q) :=
  D.core_private_edge_separates constructedFourSeed c₀ hconn K hdepth p q hp hq hpq

end NormalizedSample
end FullQueue
