import FullQueue.ThreeTrackCore
import FullQueue.PrivateFrameUnit
import FullQueue.FormalCheckpoint
import FullQueue.StrongReserveRelabel

namespace FullQueue

structure FiveQueueWitness where
  S : Type
  fintype : Fintype S
  frame : RootedFrame 3 S
  no_four_layout : ¬ HasQueueLayout frame.graph 4

/-- A fixed finite ordinary five-queue witness. All cores, reserves and Ramsey
copies are selected before a layout is assumed, and the seed and neighbour
obstructions are constructed internally. -/
theorem exists_five_queue_witness : Nonempty FiveQueueWitness := by
  classical
  obtain ⟨J⟩ := exists_three_track_core
  letI := J.fintype
  obtain ⟨K⟩ := exists_private_three_container J.frame
  letI := K.fintype
  let budget := independenceBaseBudget constructedFourSeed+10
  obtain ⟨E⟩ := exists_saturated_expansion 3 budget _ K.frame
  letI := E.fintype
  let P := {v : E.W // v∉E.frame.roots}
  let C := {v : E.W // v∈E.frame.roots}
  letI : Fintype P := inferInstance
  letI : Fintype C := inferInstance
  have hAnchor := E.anchor_preserved K.anchor
  obtain ⟨a,ha,_⟩ := hAnchor
  letI : Nonempty P := ⟨⟨a,ha⟩⟩
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0<E.frame.roots.card by rw [E.frame.root_card]; decide)
  let c₀ : C := ⟨c,hc⟩
  let H := E.frame.splitRoots.graph
  let iso := E.frame.relabelIso E.frame.rootSplitEquiv
  let oldEmb : K.frame.graph ↪g H := E.emb.trans iso.toEmbedding
  let roots : Finset (P ⊕ C) := (Finset.univ : Finset C).map Function.Embedding.inr
  have hRootsEq : E.frame.roots.map iso.toEquiv.toEmbedding=roots := E.frame.splitRoots_root_eq
  have hOldRoots : K.frame.roots.map oldEmb.toEmbedding=roots := by
    have hMap : K.frame.roots.map oldEmb.toEmbedding=
        (K.frame.roots.map E.emb.toEmbedding).map iso.toEquiv.toEmbedding := by rw [Finset.map_map]; rfl
    exact hMap.trans ((congrArg (fun R : Finset E.W => R.map iso.toEquiv.toEmbedding) E.root_eq.symm).trans hRootsEq)
  have hStrong : HasStrongReserve 3 H roots budget (Finset.univ.map oldEmb.toEmbedding) := by
    have hh := strong_reserve_relabel iso 3 budget E.frame.roots
      (Finset.univ.map E.emb.toEmbedding) E.strong_reserve
    have hrootCast := congrArg (fun R : Finset (P ⊕ C) => HasStrongReserve 3 H R budget
      ((Finset.univ.map E.emb.toEmbedding).map iso.toEquiv.toEmbedding)) hRootsEq
    have hh' := Eq.mp hrootCast hh
    simpa only [Finset.map_map] using hh'
  let core : CoreState 3 H roots budget := {
    V := K.V
    fintype := K.fintype
    frame := K.frame
    emb := oldEmb
    root_eq := hOldRoots
    strong_reserve := hStrong }
  have hPrivate : ∀ s, E.emb (K.emb s)∉E.frame.roots := by
    intro s
    rw [E.toFrameExpansion.emb_root_iff]
    exact K.image_nonroot s
  let g : J.S ↪ P := {
    toFun := fun s => ⟨E.emb (K.emb s),hPrivate s⟩
    inj' := fun _ _ he => K.emb.injective (E.emb.injective (congrArg Subtype.val he)) }
  have hG (s : J.S) : (Sum.inl (g s) : P ⊕ C)=oldEmb (K.emb s) := by
    simp [g,oldEmb,iso,RootedFrame.relabelIso,RootedFrame.rootSplitEquiv,hPrivate s]
  have hGX : ∀ s, Sum.inl (g s)∈core.vertices := by
    intro s
    rw [hG s]
    exact core.image_mem (K.emb s)
  have hEdges : ∀ {u v}, J.frame.graph.Adj u v → H.Adj (Sum.inl (g u)) (Sum.inl (g v)) := by
    intro u v huv
    rw [hG u,hG v]
    exact oldEmb.map_rel_iff'.mpr (K.edges huv)
  let n := homogeneousBound P C
  have hNo : ¬ HasQueueLayout (ParallelGraph H n) 4 := by
    rintro ⟨L⟩
    obtain ⟨D⟩ := extract_normalized_sample H
      (E.frame.splitRoots_private_connected (E.anchor_preserved K.anchor)).preconnected
      L (by decide) (le_refl n)
    exact D.no_four_queue_private_frame J.frame J.has_nonroot J.no_neighbor_bound
      constructedFourSeed c₀ (E.frame.splitRoots.connected (by decide)) core (le_refl _) g hGX hEdges
  have hroots := E.frame.splitRoots_root_eq
  refine ⟨{
    S := (Fin n × P) ⊕ C
    fintype := inferInstance
    frame := E.frame.splitRoots.parallel hroots
    no_four_layout := ?_ }⟩
  change ¬ HasQueueLayout (E.frame.splitRoots.parallelGraphData (n := n)) 4
  rw [E.frame.splitRoots.parallelGraphData_eq hroots]
  exact hNo

theorem finite_treewidth_three_requires_five_queues :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      HasTreewidthAtMost G 3 ∧ ¬ HasQueueLayout G 4 := by
  obtain ⟨W⟩ := exists_five_queue_witness
  letI := W.fintype
  exact ⟨W.S,W.fintype,W.frame.graph,W.frame.hasTreewidthAtMost,W.no_four_layout⟩

end FullQueue
