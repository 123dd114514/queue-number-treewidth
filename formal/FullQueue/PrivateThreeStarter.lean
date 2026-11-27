import FullQueue.PrivateTwoContainer
import FullQueue.ParentFamily

namespace FullQueue

/-- Two fresh face extensions turn a supported private apex into a private
triangle, with the apex fixed and an arbitrary reserve tail preserved. -/
theorem private_triangle_reserve {V : Type} {G : SimpleGraph V} (roots X : Finset V)
    (depth : Nat) (hroots : roots⊆X) (hreserve : HasReserve 3 G roots (depth+2) X)
    (a b c : V) (haX : a∈X) (hbX : b∈X) (hcX : c∈X) (haRoot : a∉roots)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ∃ Y : Finset V, ∃ x y : V, X⊆Y ∧ HasReserve 3 G roots depth Y ∧
      x∈Y ∧ y∈Y ∧ x∉roots ∧ y∉roots ∧ G.Adj a x ∧ G.Adj a y ∧ G.Adj x y := by
  classical
  let face : Finset V := {a,b,c}
  have hFace : G.IsNClique 3 face := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
  have hFaceX : face⊆X := by
    intro v hv
    simp only [face,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hNe : face≠roots := by intro he; exact haRoot (he ▸ (by simp [face]))
  obtain ⟨children,B,_,hFresh,hAdj,hXB,hChildB,hNext⟩ :=
    reserve_step hreserve face hFaceX hFace.card_eq hFace.isClique hNe
  let x := children 0
  have hxRoot : x∉roots := fun h => hFresh 0 (hroots h)
  have hax : G.Adj a x := (hAdj 0 a (by simp [face])).symm
  have hxc : G.Adj x c := hAdj 0 c (by simp [face])
  let face₂ : Finset V := {a,x,c}
  have hFace₂ : G.IsNClique 3 face₂ := SimpleGraph.is3Clique_triple_iff.mpr ⟨hax,hac,hxc⟩
  have hFace₂B : face₂⊆B := by
    intro v hv
    simp only [face₂,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hXB haX
    · exact hChildB 0
    · exact hXB hcX
  have hNe₂ : face₂≠roots := by intro he; exact haRoot (he ▸ (by simp [face₂]))
  obtain ⟨children₂,Y,_,hFresh₂,hAdj₂,hBY,hChildY,hTail⟩ :=
    reserve_step hNext face₂ hFace₂B hFace₂.card_eq hFace₂.isClique hNe₂
  let y := children₂ 0
  exact ⟨Y,x,y,hXB.trans hBY,hTail,hBY (hChildB 0),hChildY 0,hxRoot,
    (fun h => hFresh₂ 0 ((hroots.trans hXB) h)),hax,
    (hAdj₂ 0 a (by simp [face₂])).symm,(hAdj₂ 0 x (by simp [face₂])).symm⟩

structure PrivateThreeContainer {S : Type} (F : RootedFrame 3 S) where
  V : Type
  fintype : Fintype V
  frame : RootedFrame 3 V
  anchor : frame.HasPrivateAnchor
  emb : S ↪ V
  edges : ∀ {u v}, F.graph.Adj u v → frame.graph.Adj (emb u) (emb v)
  image_nonroot : ∀ v, emb v∉frame.roots

theorem exists_private_three_container {S : Type} [Fintype S] (F : RootedFrame 3 S) :
    Nonempty (PrivateThreeContainer F) := by
  classical
  let B₀ := RootedFrame.onePrivateFrame 3
  obtain ⟨E⟩ := exists_saturated_expansion 3 (Fintype.card S+2) _ B₀
  letI := E.fintype
  let a := E.emb (Sum.inr (0 : Fin 1))
  let b := E.emb (Sum.inl (1 : Fin 3))
  let c := E.emb (Sum.inl (2 : Fin 3))
  let X := Finset.univ.map E.emb.toEmbedding
  have haRoot : a∉E.frame.roots := by
    rw [E.toFrameExpansion.emb_root_iff]
    simp [B₀,RootedFrame.onePrivateFrame,RootedFrame.extend,RootedFrame.extensionRoots]
  have hRootsX : E.frame.roots⊆X := by rw [E.root_eq]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hAX : a∈X := Finset.mem_map.mpr ⟨Sum.inr 0,Finset.mem_univ _,rfl⟩
  have hBX : b∈X := Finset.mem_map.mpr ⟨Sum.inl 1,Finset.mem_univ _,rfl⟩
  have hCX : c∈X := Finset.mem_map.mpr ⟨Sum.inl 2,Finset.mem_univ _,rfl⟩
  have hab : E.frame.graph.Adj a b := E.emb.map_rel_iff'.mpr (Or.inr (Or.inr (by
    simp [B₀,RootedFrame.onePrivateFrame,RootedFrame.extend,RootedFrame.extensionParents,RootedFrame.cliqueFrame])))
  have hac : E.frame.graph.Adj a c := E.emb.map_rel_iff'.mpr (Or.inr (Or.inr (by
    simp [B₀,RootedFrame.onePrivateFrame,RootedFrame.extend,RootedFrame.extensionParents,RootedFrame.cliqueFrame])))
  have hbc : E.frame.graph.Adj b c := E.emb.map_rel_iff'.mpr (Or.inl ⟨by
    simp [B₀,RootedFrame.onePrivateFrame,RootedFrame.extend,RootedFrame.extensionRoots,RootedFrame.cliqueFrame],by
    simp [B₀,RootedFrame.onePrivateFrame,RootedFrame.extend,RootedFrame.extensionRoots,RootedFrame.cliqueFrame],by decide⟩)
  obtain ⟨Y,x,y,hXY,hTail,hxY,hyY,hxRoot,hyRoot,hax,hay,hxy⟩ :=
    private_triangle_reserve E.frame.roots X (Fintype.card S) hRootsX E.reserve a b c hAX hBX hCX haRoot hab hac hbc
  let target := triangleEmbedding E.frame.graph a x y hax hay hxy
  have hTargetY : ∀ i, target i∈Y := by intro i; fin_cases i; exact hXY hAX; exact hxY; exact hyY
  have hTargetAllowed : ∀ i, target i∉E.frame.roots := by intro i; fin_cases i <;> assumption
  let R := PartialRealization.startFromRoots F (G := E.frame.graph) (Allowed := fun v => v∉E.frame.roots)
    (by decide) target (triple_clique_family _ _ _ _ hax hay hxy) hTargetY hTargetAllowed
  have hCount : (Finset.univ \ R.assigned).card≤Fintype.card S :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
  obtain ⟨_,f,_,_,hf,hEdges,hAllowed,_,_⟩ := R.realize (Fintype.card S) 0 (by decide)
    (private_extension_rule 3 0 E.frame.graph E.frame.roots) (fun _ h => h)
    (hRootsX.trans hXY) (by simpa using hTail) hCount
  exact ⟨{
    V := E.W
    fintype := E.fintype
    frame := E.frame
    anchor := E.anchor_preserved (RootedFrame.onePrivateFrame_anchor 3)
    emb := ⟨f,hf⟩
    edges := fun h => hEdges _ _ h
    image_nonroot := fun v => (hAllowed v).1 }⟩

end FullQueue
