import FullQueue.FrameSaturation
import FullQueue.PrivateAnchor
import FullQueue.Reserve
import FullQueue.StrongReserve
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace FullQueue

theorem finset_pullback_on_image {V W : Type} [Fintype V]
    (f : V ↪ W) (S : Finset W) (hS : S ⊆ Finset.univ.map f) :
    ∃ T : Finset V, T.map f = S := by
  classical
  refine ⟨Finset.univ.filter (fun v => f v ∈ S),?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    exact (Finset.mem_filter.mp hv).2
  · intro hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp (hS hw)
    exact Finset.mem_map.mpr ⟨v,by simp [hw],rfl⟩

structure FrameExpansion {k : Nat} {V : Type} (F : RootedFrame k V) where
  W : Type
  fintype : Fintype W
  frame : RootedFrame k W
  emb : F.graph ↪g frame.graph
  root_eq : frame.roots = F.roots.map emb.toEmbedding

structure SaturatedExpansion {k : Nat} {V : Type} [Fintype V]
    (F : RootedFrame k V) (depth : Nat) extends FrameExpansion F where
  strong_reserve : HasStrongReserve k frame.graph frame.roots depth (Finset.univ.map emb.toEmbedding)
  anchor_preserved : F.HasPrivateAnchor → frame.HasPrivateAnchor

theorem SaturatedExpansion.reserve {k depth : Nat} {V : Type} [Fintype V] {F : RootedFrame k V}
    (E : SaturatedExpansion F depth) :
    HasReserve k E.frame.graph E.frame.roots depth (Finset.univ.map E.emb.toEmbedding) :=
  strong_reserve_weak E.strong_reserve

/-- Build one finite k-tree containing the original graph and enough fixed
extensions for every adaptive choice of at most depth faces. -/
theorem exists_saturated_expansion (k depth : Nat) :
    ∀ (V : Type) [Fintype V] (F : RootedFrame k V), Nonempty (SaturatedExpansion F depth) := by
  classical
  induction depth with
  | zero =>
    intro V inst F
    exact ⟨{
      W := V
      fintype := inst
      frame := F
      emb := SimpleGraph.Embedding.refl
      root_eq := by
        change F.roots = F.roots.map (Function.Embedding.refl V)
        simp
      strong_reserve := by trivial
      anchor_preserved := fun h => h }⟩
  | succ depth ih =>
    intro V inst F
    obtain ⟨E⟩ := ih _ F.saturate
    letI : Fintype E.W := E.fintype
    let old : F.graph ↪g F.saturate.graph := {
      toEmbedding := Function.Embedding.inl
      map_rel_iff' := F.saturate_old_adj }
    let emb : F.graph ↪g E.frame.graph := old.trans E.emb
    have hroot : E.frame.roots = F.roots.map emb.toEmbedding := by
      have h := E.root_eq
      change E.frame.roots = (F.roots.map Function.Embedding.inl).map E.emb.toEmbedding at h
      simpa only [Finset.map_map] using h
    refine ⟨{
      W := E.W
      fintype := E.fintype
      frame := E.frame
      emb := emb
      root_eq := hroot
      strong_reserve := ?_
      anchor_preserved := fun h => E.anchor_preserved (F.saturate_hasPrivateAnchor h) }⟩
    intro S hSA hcard hclique hneq
    obtain ⟨T,hTmap⟩ := finset_pullback_on_image emb.toEmbedding S hSA
    have hTcard : T.card = k := by
      have h := congrArg Finset.card hTmap
      simpa using h.trans hcard
    have hTclique : F.graph.IsClique T := by
      intro u hu v hv hne
      have huS : emb u ∈ S := by rw [← hTmap]; exact Finset.mem_map.mpr ⟨u,hu,rfl⟩
      have hvS : emb v ∈ S := by rw [← hTmap]; exact Finset.mem_map.mpr ⟨v,hv,rfl⟩
      exact emb.map_rel_iff'.mp (hclique huS hvS (emb.injective.ne hne))
    have hTneq : T ≠ F.roots := by
      intro h
      apply hneq
      rw [← hTmap,h]
      exact hroot.symm
    let face : F.Face := ⟨T,hTcard,hTclique,hTneq⟩
    let children : Fin 49 → E.W := fun i => E.emb (F.saturationChild face i)
    have hchildren : Function.Injective children := E.emb.injective.comp (F.saturationChild_injective face)
    have hfresh : ∀ i, children i ∉ Finset.univ.map emb.toEmbedding := by
      intro i hi
      obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hi
      have h := E.emb.injective hv
      exact (F.saturationChild_fresh face i v) h.symm
    have hexact : ∀ i, ∀ v ∈ Finset.univ.map emb.toEmbedding,
        E.frame.graph.Adj (children i) v ↔ v ∈ S := by
      intro i v hv
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
      have hmem : emb u ∈ S ↔ u ∈ T := by
        rw [← hTmap]
        exact Finset.mem_map' emb.toEmbedding
      change E.frame.graph.Adj (children i) (emb u) ↔ emb u ∈ S
      rw [hmem]
      have hEdge := E.emb.map_rel_iff' (a := F.saturationChild face i) (b := Sum.inl u)
      exact hEdge.trans (F.extensionGraph_new_old (fun w : F.Face × Fin 49 => w.1.val) (face,i) u)
    have hsiblings : ∀ i j, ¬ E.frame.graph.Adj (children i) (children j) := by
      intro i j h
      have he := E.emb.map_rel_iff'.mp h
      exact F.extensionGraph_new_new (fun w : F.Face × Fin 49 => w.1.val) (face,i) (face,j) he
    have hsub : (Finset.univ.map emb.toEmbedding) ∪ Finset.univ.image children ⊆
        Finset.univ.map E.emb.toEmbedding := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
        exact Finset.mem_map.mpr ⟨Sum.inl v,Finset.mem_univ _,rfl⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_map.mpr ⟨F.saturationChild face i,Finset.mem_univ _,rfl⟩
    exact ⟨children,hchildren,hfresh,hexact,hsiblings,strong_reserve_mono hsub E.strong_reserve⟩

end FullQueue
