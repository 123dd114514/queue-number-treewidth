import FullQueue.RootedFrame

namespace FullQueue.RootedFrame

variable {V : Type} {k : Nat} (F : FullQueue.RootedFrame k V)

theorem nonroot_bag_clique (v : V) (hv : v ∉ F.roots) :
    F.graph.IsNClique (k+1) (F.bag (some v)) := by
  classical
  constructor
  · intro x hx y hy hne
    have hx' : x=v ∨ x ∈ F.parents v := by simpa [bag,hv] using hx
    have hy' : y=v ∨ y ∈ F.parents v := by simpa [bag,hv] using hy
    rcases hx' with rfl | hx'
    · rcases hy' with rfl | hy'
      · exact False.elim (hne rfl)
      · exact (F.parent_adj hy').symm
    · rcases hy' with rfl | hy'
      · exact F.parent_adj hx'
      · exact F.parent_clique v hv hx' hy' hne
  · have hself : v ∉ F.parents v := by intro h; exact (Nat.lt_irrefl _) (F.earlier v v h)
    simp [bag,hv,hself,F.parent_card v hv]

theorem initial_private_vertex [Fintype V] (hex : ∃ a, a ∉ F.roots) :
    ∃ v, v ∉ F.roots ∧ F.parents v = F.roots := by
  classical
  let nonroots := (Finset.univ : Finset V).filter (fun v => v ∉ F.roots)
  have hne : nonroots.Nonempty := by obtain ⟨a,ha⟩ := hex; exact ⟨a,by simp [nonroots,ha]⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image nonroots F.rank hne
  have hvRoot : v ∉ F.roots := (Finset.mem_filter.mp hv).2
  have hsub : F.parents v ⊆ F.roots := by
    intro u hu
    by_contra huRoot
    have hle := hmin u (by simp [nonroots,huRoot])
    have hlt := F.earlier v u hu
    omega
  refine ⟨v,hvRoot,Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [F.root_card,F.parent_card v hvRoot]

theorem edge_clique_of_later {u v : V} (huv : F.graph.Adj u v)
    (hv : v ∉ F.roots) (hrank : F.rank u < F.rank v) :
    ∃ S : Finset V, F.graph.IsNClique (k+1) S ∧ u ∈ S ∧ v ∈ S := by
  classical
  have hp := F.adjacent_older_parent huv hv hrank
  exact ⟨F.bag (some v),F.nonroot_bag_clique v hv,by simp [bag,hv,hp],F.bag_contains_vertex v⟩

theorem edge_full_clique [Fintype V] (hex : ∃ a, a ∉ F.roots)
    {u v : V} (huv : F.graph.Adj u v) :
    ∃ S : Finset V, F.graph.IsNClique (k+1) S ∧ u ∈ S ∧ v ∈ S := by
  classical
  by_cases hu : u ∈ F.roots
  · by_cases hv : v ∈ F.roots
    · obtain ⟨p,hp,hParents⟩ := F.initial_private_vertex hex
      exact ⟨F.bag (some p),F.nonroot_bag_clique p hp,
        by simp [bag,hp,hParents,hu],by simp [bag,hp,hParents,hv]⟩
    · exact F.edge_clique_of_later huv hv (F.root_before u hu v hv)
  · by_cases hv : v ∈ F.roots
    · obtain ⟨S,hS,hvS,huS⟩ := F.edge_clique_of_later huv.symm hu (F.root_before v hv u hu)
      exact ⟨S,hS,huS,hvS⟩
    · have hneq : F.rank u ≠ F.rank v := fun h => huv.ne (F.rank_injective h)
      by_cases hlt : F.rank u < F.rank v
      · exact F.edge_clique_of_later huv hv hlt
      · obtain ⟨S,hS,hvS,huS⟩ := F.edge_clique_of_later huv.symm hu (by omega)
        exact ⟨S,hS,huS,hvS⟩

end FullQueue.RootedFrame
