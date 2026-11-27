import FullQueue.CoreTwoConeEmbedding

namespace FullQueue

structure ThreeTrackCore where
  S : Type
  fintype : Fintype S
  frame : RootedFrame 3 S
  has_nonroot : ∃ a, a∉frame.roots
  no_neighbor_bound : ∀ T : TrackLayout frame.graph, ¬ NeighborBound T 8

/-- A finite 3-tree with seventeen root-clique apices and internally realized
six-track attachments. The nine-neighbour obstruction has no external input. -/
theorem exists_three_track_core : Nonempty ThreeTrackCore := by
  classical
  let B₀ := (RootedFrame.cliqueFrame 3).extend
    (fun _ : Fin 17 => (RootedFrame.cliqueFrame 3).roots)
    (fun _ => (RootedFrame.cliqueFrame 3).root_card)
    (fun _ => (RootedFrame.cliqueFrame 3).roots_clique)
  obtain ⟨E⟩ := exists_saturated_expansion 3 (Fintype.card (Option CoreTwoVertex)+2) _ B₀
  letI := E.fintype
  let root : Fin 3 → E.W := fun i => E.emb (Sum.inl i)
  let apex : Fin 17 → E.W := fun i => E.emb (Sum.inr i)
  let X := Finset.univ.map E.emb.toEmbedding
  have hRoot : ∀ i, root i∈E.frame.roots := by
    intro i
    rw [E.toFrameExpansion.emb_root_iff]
    simp [B₀,RootedFrame.extend,RootedFrame.extensionRoots,RootedFrame.cliqueFrame]
  have hApexPrivate : ∀ i, apex i∉E.frame.roots := by
    intro i
    rw [E.toFrameExpansion.emb_root_iff]
    simp [B₀,RootedFrame.extend,RootedFrame.extensionRoots]
  have hRootsX : E.frame.roots⊆X := by rw [E.root_eq]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hRootX : ∀ i, root i∈X := fun i => Finset.mem_map.mpr ⟨Sum.inl i,Finset.mem_univ _,rfl⟩
  have hApexX : ∀ i, apex i∈X := fun i => Finset.mem_map.mpr ⟨Sum.inr i,Finset.mem_univ _,rfl⟩
  have hAttach : ∀ i j, E.frame.graph.Adj (root i) (apex j) := by
    intro i j
    apply E.emb.map_rel_iff'.mpr
    exact Or.inr (Or.inl (by
      simp [B₀,RootedFrame.extend,RootedFrame.extensionParents,RootedFrame.cliqueFrame]))
  have hRootClique : ∀ i j, i≠j → E.frame.graph.Adj (root i) (root j) := by
    intro i j hij
    apply E.frame.roots_clique (hRoot i) (hRoot j)
    intro he
    exact hij (Sum.inl.inj (E.emb.injective he))
  have hEmbed : ∀ i : Fin 17, ∃ f : Option CoreTwoVertex ↪ E.W,
      f none=apex i ∧ (∀ v, f v∉E.frame.roots) ∧
      ∀ {u v}, CoreTwo.sourceCone.graph.Adj u v → E.frame.graph.Adj (f u) (f v) := by
    intro i
    exact embed_core_two_cone_at_apex E.frame.roots X hRootsX E.reserve (apex i) (root 1) (root 2)
      (hApexX i) (hRootX 1) (hRootX 2) (hApexPrivate i)
      (hAttach 1 i).symm (hAttach 2 i).symm (hRootClique 1 2 (by decide))
  choose f hApexEq hPrivate hEdges using hEmbed
  let partEmb (i : Fin 17) : CoreTwoVertex ↪ E.W := Function.Embedding.some.trans (f i)
  have hPartEdges (i : Fin 17) {u v : CoreTwoVertex} (huv : CoreTwo.graph.Adj u v) :
      E.frame.graph.Adj (partEmb i u) (partEmb i v) := by
    apply hEdges i
    change CoreTwo.frame.cone.graph.Adj (some u) (some v)
    rw [CoreTwo.frame.cone_graph]
    exact huv
  have hPartApex (i : Fin 17) (v : CoreTwoVertex) : E.frame.graph.Adj (partEmb i v) (apex i) := by
    have he : CoreTwo.sourceCone.graph.Adj (some v) none := by
      change CoreTwo.frame.cone.graph.Adj (some v) none
      rw [CoreTwo.frame.cone_graph]
      trivial
    have hh := hEdges i he
    simpa only [hApexEq i] using hh
  have hBad : ∀ T : TrackLayout E.frame.graph, ¬ NeighborBound T 8 := by
    intro T
    let rs := (List.finRange 3).map root
    let aa := (List.finRange 17).map apex
    have hRootInj : Function.Injective root := fun _ _ he => Sum.inl.inj (E.emb.injective he)
    have hApexInj : Function.Injective apex := fun _ _ he => Sum.inr.inj (E.emb.injective he)
    have hRM : ∀ p∈rs, ∃ i, p=root i := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨i,rfl⟩
    have hAM : ∀ a∈aa, ∃ i, a=apex i := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨i,rfl⟩
    let part : E.W → E.W → Prop := fun a v => ∃ i : Fin 17, a=apex i ∧ ∃ s, v=partEmb i s
    refine clone_neighbor_obstruction T 8 6 rs aa (root 0) (by simp [rs])
      ((List.nodup_finRange 3).map hRootInj) ((List.nodup_finRange 17).map hApexInj)
      (by simp [aa]) (by simp [rs]) ?_ ?_ part ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨i,rfl⟩ := hRM p hp
      obtain ⟨j,rfl⟩ := hRM q hq
      exact hRootClique i j (fun he => hpq (congrArg root he))
    · intro a ha p hp
      obtain ⟨j,rfl⟩ := hAM a ha
      obtain ⟨i,rfl⟩ := hRM p hp
      exact hAttach i j
    · intro a ha v hv
      obtain ⟨i,rfl,s,rfl⟩ := hv
      refine ⟨hPartApex i s,?_⟩
      intro p hp he
      obtain ⟨j,rfl⟩ := hRM p hp
      have hh : partEmb i s∈E.frame.roots := he ▸ hRoot j
      exact hPrivate i (some s) hh
    · intro a ha
      obtain ⟨i,rfl⟩ := hAM a ha
      let Ts := T.restrict (partEmb i) (fun h => hPartEdges i h)
      obtain ⟨vs,hlen,hnd⟩ := CoreTwo.needs_six_tracks.witness Ts
      refine ⟨vs.map (partEmb i),by simp [hlen],?_,?_⟩
      · simpa only [List.map_map] using hnd
      · intro v hv
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
        exact ⟨i,rfl,s,rfl⟩
  exact ⟨{
    S := E.W
    fintype := E.fintype
    frame := E.frame
    has_nonroot := ⟨apex 0,hApexPrivate 0⟩
    no_neighbor_bound := hBad }⟩

end FullQueue
