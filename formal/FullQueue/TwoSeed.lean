import FullQueue.CloneCoreTwo
import FullQueue.PrivateTwoContainer
import FullQueue.TwoQueueFrameObstruction
import FullQueue.ParallelFrame
import FullQueue.ReserveRelabel

namespace FullQueue

/-- An actual finite 2-tree obstructing an ordinary two-queue layout. -/
structure TwoSeed where
  S : Type
  fintype : Fintype S
  frame : RootedFrame 2 S
  no_layout : ¬ HasQueueLayout frame.graph 2

/-- The two-queue seed is constructed internally. Neither a track lower bound
nor an order-normalization premise remains as an input. -/
theorem exists_two_seed : Nonempty TwoSeed := by
  classical
  obtain ⟨K⟩ := exists_private_two_container CoreTwo.frame 8
  letI := K.fintype
  let P := {v : K.V // v ∉ K.frame.roots}
  let C := {v : K.V // v ∈ K.frame.roots}
  letI : Fintype P := inferInstance
  letI : Fintype C := inferInstance
  obtain ⟨a,ha,_⟩ := K.anchor
  letI : Nonempty P := ⟨⟨a,ha⟩⟩
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0<K.frame.roots.card by rw [K.frame.root_card]; decide)
  let c₀ : C := ⟨c,hc⟩
  let H := K.frame.splitRoots.graph
  let iso := K.frame.relabelIso K.frame.rootSplitEquiv
  let X := K.X.map iso.toEquiv.toEmbedding
  let n := homogeneousBound P C
  have hRootsEq : K.frame.roots.map iso.toEquiv.toEmbedding =
      (Finset.univ : Finset C).map Function.Embedding.inr := K.frame.splitRoots_root_eq
  have hRootsX : (Finset.univ : Finset C).map Function.Embedding.inr ⊆ X := by
    rw [← hRootsEq]
    exact Finset.map_subset_map.mpr K.roots_subset
  have hReserve : HasReserve 2 H ((Finset.univ : Finset C).map Function.Embedding.inr) 8 X := by
    have hh := reserve_relabel iso 2 8 K.frame.roots K.X K.reserve
    rw [hRootsEq] at hh
    exact hh
  let g : CoreTwoVertex ↪ P := {
    toFun := fun v => ⟨K.emb v,K.image_nonroot v⟩
    inj' := fun _ _ h => K.emb.injective (congrArg Subtype.val h) }
  have hG (v : CoreTwoVertex) : (Sum.inl (g v) : P ⊕ C)=iso (K.emb v) := by
    simp [g,iso,RootedFrame.relabelIso,RootedFrame.rootSplitEquiv,K.image_nonroot v]
  have hGX : ∀ v, Sum.inl (g v) ∈ X := by
    intro v
    rw [hG v]
    exact Finset.mem_map.mpr ⟨K.emb v,K.image_subset v,rfl⟩
  have hEdges : ∀ {u v}, CoreTwo.graph.Adj u v → H.Adj (Sum.inl (g u)) (Sum.inl (g v)) := by
    intro u v huv
    rw [hG u,hG v]
    exact iso.map_rel_iff'.mpr (K.edges huv)
  have hNo : ¬ HasQueueLayout (ParallelGraph H n) 2 := by
    rintro ⟨L⟩
    obtain ⟨D⟩ := extract_normalized_sample H (K.frame.splitRoots_private_connected K.anchor).preconnected
      L (by decide) (le_refl n)
    exact D.no_two_queue_private_frame CoreTwo.frame
      ⟨CoreTwo.apex 0,by simp [CoreTwo.frame,CoreTwo.roots,CoreTwo.apex,CoreTwo.node,CoreTwo.root]⟩
      CoreTwo.no_neighbor_bound_four c₀ (K.frame.splitRoots.connected (by decide)) X
      hRootsX hReserve g hGX hEdges
  have hroots := K.frame.splitRoots_root_eq
  refine ⟨{
    S := (Fin n × P) ⊕ C
    fintype := inferInstance
    frame := K.frame.splitRoots.parallel hroots
    no_layout := ?_ }⟩
  change ¬ HasQueueLayout (K.frame.splitRoots.parallelGraphData (n := n)) 2
  rw [K.frame.splitRoots.parallelGraphData_eq hroots]
  exact hNo

end FullQueue
