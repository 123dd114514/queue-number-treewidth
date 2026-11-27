import FullQueue.RootedFrame
import FullQueue.OccurrencePaths

namespace FullQueue.RootedFrame

variable {V : Type} {k : Nat} (F : FullQueue.RootedFrame k V)

noncomputable def anchor (v : V) : Option V := by
  classical
  exact if v ∈ F.roots then none else some v

theorem anchor_at_root (v : V) (h : v ∈ F.bag none) : F.anchor v = none := by
  classical
  simpa [anchor] using h

theorem bag_parent_closed (v w : V) (h : v ∈ F.bag (some w))
    (ha : F.anchor v ≠ some w) : v ∈ F.bag (F.parent w) := by
  classical
  by_cases hw : w ∈ F.roots
  · have hvw : v = w := by simpa [bag,hw] using h
    subst v
    simpa [parent,hw,bag] using hw
  · have hm : v = w ∨ v ∈ F.parents w := by simpa [bag,hw] using h
    rcases hm with rfl | hp
    · exact False.elim (ha (by simp [anchor,hw]))
    · exact F.parent_covers w hw hp

noncomputable def decomposition [Fintype V] : TreeDecomposition F.graph where
  Node := Option V
  nodeFintype := inferInstance
  tree := F.parentSystem.graph
  isTree := F.parentSystem.isTree
  bag := F.bag
  vertex_covered := fun v => ⟨some v,F.bag_contains_vertex v⟩
  edge_covered := by
    classical
    intro u v h
    rcases h with ⟨hu,hv,_⟩ | hp | hp
    · exact ⟨none,hu,hv⟩
    · have hv : v ∉ F.roots := by
        intro hv
        rw [F.root_parents v hv] at hp
        simp at hp
      exact ⟨some v,by simp [bag,hv,hp],F.bag_contains_vertex v⟩
    · have hu : u ∉ F.roots := by
        intro hu
        rw [F.root_parents u hu] at hp
        simp at hp
      exact ⟨some u,F.bag_contains_vertex u,by simp [bag,hu,hp]⟩
  running_intersection :=
    F.parentSystem.occurrence_paths (fun v t => v ∈ F.bag t) F.anchor
      F.anchor_at_root F.bag_parent_closed

theorem hasTreewidthAtMost [Fintype V] : HasTreewidthAtMost F.graph k :=
  ⟨F.decomposition,F.bag_size⟩

end FullQueue.RootedFrame
