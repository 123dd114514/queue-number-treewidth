import FullQueue.SaturatedExpansion
import FullQueue.InitialRealization
import FullQueue.Realization

namespace FullQueue

theorem FrameExpansion.emb_root_iff {k : Nat} {V : Type} {F : RootedFrame k V}
    (E : FrameExpansion F) (v : V) : E.emb v ∈ E.frame.roots ↔ v ∈ F.roots := by
  rw [E.root_eq]
  exact Finset.mem_map' E.emb.toEmbedding

theorem RootedFrame.connected {k : Nat} {V : Type} (F : RootedFrame k V) (hk : 0<k) :
    F.graph.Connected := by
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (F.root_card ▸ hk)
  apply (SimpleGraph.connected_iff_exists_forall_reachable F.graph).mpr
  exact ⟨r,fun v => (F.reaches_root hr hk v).symm⟩

/-- One fixed finite host contains the source frame privately, leaves a reserve
tail, and has connected private vertices after splitting its public roots. -/
structure PrivateTwoContainer {S : Type} (F : RootedFrame 2 S) (tail : Nat) where
  V : Type
  fintype : Fintype V
  frame : RootedFrame 2 V
  anchor : frame.HasPrivateAnchor
  emb : S ↪ V
  edges : ∀ {u v}, F.graph.Adj u v → frame.graph.Adj (emb u) (emb v)
  image_nonroot : ∀ v, emb v ∉ frame.roots
  X : Finset V
  roots_subset : frame.roots ⊆ X
  image_subset : ∀ v, emb v ∈ X
  reserve : HasReserve 2 frame.graph frame.roots tail X

/-- This construction is made before any target vertex order or queue layout
is chosen. It uses one private-root step and the proved finite realizer. -/
theorem exists_private_two_container {S : Type} [Fintype S]
    (F : RootedFrame 2 S) (tail : Nat) : Nonempty (PrivateTwoContainer F tail) := by
  classical
  let B₀ := RootedFrame.onePrivateFrame 2
  obtain ⟨E⟩ := exists_saturated_expansion 2 (Fintype.card S+tail+1) _ B₀
  letI := E.fintype
  let a := E.emb (Sum.inr (0 : Fin 1))
  let b := E.emb (Sum.inl (0 : Fin 2))
  let X₀ := Finset.univ.map E.emb.toEmbedding
  have haNonroot : a ∉ E.frame.roots := by
    rw [E.toFrameExpansion.emb_root_iff]
    simp [B₀,RootedFrame.onePrivateFrame,RootedFrame.extend,RootedFrame.extensionRoots]
  have haX : a ∈ X₀ := Finset.mem_map.mpr ⟨Sum.inr 0,Finset.mem_univ _,rfl⟩
  have hbX : b ∈ X₀ := Finset.mem_map.mpr ⟨Sum.inl 0,Finset.mem_univ _,rfl⟩
  have hRootsX : E.frame.roots ⊆ X₀ := by
    rw [E.root_eq]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hab : E.frame.graph.Adj a b := by
    apply E.emb.map_rel_iff'.mpr
    exact Or.inr (Or.inr (by
      simp [B₀,RootedFrame.onePrivateFrame,RootedFrame.extend,RootedFrame.extensionParents,
        RootedFrame.cliqueFrame]))
  let face : Finset E.W := {a,b}
  have hFaceX : face ⊆ X₀ := by
    intro v hv
    simp only [face,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hFaceCard : face.card=2 := by simp [face,hab.ne]
  have hFaceClique : E.frame.graph.IsClique face := by
    simpa only [face,Finset.coe_insert,Finset.coe_singleton] using
      (SimpleGraph.isClique_pair.mpr (fun _ => hab))
  have hFaceNe : face ≠ E.frame.roots := by
    intro he
    exact haNonroot (he ▸ (by simp [face]))
  obtain ⟨children,B,hinj,hfresh,hadj,hXB,hChildB,hNext⟩ :=
    reserve_step E.reserve face hFaceX hFaceCard hFaceClique hFaceNe
  let x := children 0
  have hxNonroot : x ∉ E.frame.roots := fun hx => hfresh 0 (hRootsX hx)
  have hax : E.frame.graph.Adj a x := (hadj 0 a (by simp [face])).symm
  let target : Fin 2 ↪ E.W := {
    toFun := ![a,x]
    inj' := by
      intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hax.ne he)
      · exact False.elim (hax.ne he.symm)
      · rfl }
  have hTargetClique : ∀ i j, i≠j → E.frame.graph.Adj (target i) (target j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hax
    · exact hax.symm
    · exact False.elim (hij rfl)
  have hTargetB : ∀ i, target i ∈ B := by
    intro i
    fin_cases i
    · exact hXB haX
    · exact hChildB 0
  have hTargetAllowed : ∀ i, target i ∉ E.frame.roots := by intro i; fin_cases i <;> assumption
  let R := PartialRealization.startFromRoots F (G := E.frame.graph)
    (Allowed := fun v => v ∉ E.frame.roots) (by decide) target hTargetClique hTargetB hTargetAllowed
  have hCount : (Finset.univ \ R.assigned).card ≤ Fintype.card S :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
  obtain ⟨Xfinal,f,hBFinal,hFinalReserve,hf,hEdges,hAllowed,_,_⟩ :=
    R.realize (Fintype.card S) tail (by decide)
      (private_extension_rule 2 tail E.frame.graph E.frame.roots)
      (fun _ h => h) (hRootsX.trans hXB) hNext hCount
  exact ⟨{
    V := E.W
    fintype := E.fintype
    frame := E.frame
    anchor := E.anchor_preserved (RootedFrame.onePrivateFrame_anchor 2)
    emb := ⟨f,hf⟩
    edges := fun h => hEdges _ _ h
    image_nonroot := fun v => (hAllowed v).1
    X := Xfinal
    roots_subset := (hRootsX.trans hXB).trans hBFinal
    image_subset := fun v => (hAllowed v).2
    reserve := hFinalReserve }⟩

end FullQueue
