import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace FullQueue

variable {V : Type}

/-- The usual finite tree decomposition: a finite tree of bags, vertex and edge
coverage, and connected occurrences of each vertex. No elimination-order proxy
or queue-specific hypothesis is included in this definition. -/
structure TreeDecomposition (G : SimpleGraph V) where
  Node : Type
  nodeFintype : Fintype Node
  tree : SimpleGraph Node
  isTree : tree.IsTree
  bag : Node → Finset V
  vertex_covered : ∀ v, ∃ t, v ∈ bag t
  edge_covered : ∀ {u v}, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  running_intersection : ∀ v s t, v ∈ bag s → v ∈ bag t →
    ∃ path : tree.Walk s t, ∀ x ∈ path.support, v ∈ bag x

def TreeDecomposition.WidthAtMost {G : SimpleGraph V} (D : TreeDecomposition G)
    (k : Nat) : Prop := ∀ t, (D.bag t).card ≤ k + 1

def HasTreewidthAtMost (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ D : TreeDecomposition G, D.WidthAtMost k

theorem HasTreewidthAtMost.mono {G H : SimpleGraph V} {k : Nat}
    (hG : HasTreewidthAtMost G k) (hHG : H ≤ G) : HasTreewidthAtMost H k := by
  obtain ⟨D, hD⟩ := hG
  refine ⟨{ D with edge_covered := fun h => D.edge_covered (hHG h) }, hD⟩

end FullQueue
