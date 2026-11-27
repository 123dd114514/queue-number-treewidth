import FullQueue.FrameSaturation
import FullQueue.FrameRelabel

namespace FullQueue.RootedFrame

variable {V : Type} {k : Nat} (F : FullQueue.RootedFrame k V)

def HasPrivateAnchor : Prop := ∃ a : V, a ∉ F.roots ∧
  ∀ v, v ∉ F.roots → v ≠ a → ∃ u ∈ F.parents v, u ∉ F.roots

def privateGraph : SimpleGraph {v // v ∉ F.roots} := F.graph.comap Subtype.val

theorem private_connected (h : F.HasPrivateAnchor) : F.privateGraph.Connected := by
  classical
  obtain ⟨a,ha,hparent⟩ := h
  let anchor : {v // v ∉ F.roots} := ⟨a,ha⟩
  have hreach : ∀ m, ∀ v : {v // v ∉ F.roots}, F.rank v.val=m →
      F.privateGraph.Reachable v anchor := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v hvm
      by_cases hv : v.val=a
      · have heq : v=anchor := Subtype.ext hv
        rw [heq]
      · obtain ⟨u,hu,huRoot⟩ := hparent v.val v.property hv
        have hd := F.earlier v.val u hu
        have hru := ih (F.rank u) (by omega) ⟨u,huRoot⟩ rfl
        have hadj : F.privateGraph.Adj v ⟨u,huRoot⟩ := (F.parent_adj hu).symm
        exact hadj.reachable.trans hru
  apply (SimpleGraph.connected_iff_exists_forall_reachable F.privateGraph).mpr
  exact ⟨anchor,fun v => (hreach _ v rfl).symm⟩

theorem saturate_hasPrivateAnchor [Fintype V] (h : F.HasPrivateAnchor) : F.saturate.HasPrivateAnchor := by
  classical
  obtain ⟨a,ha,hparent⟩ := h
  refine ⟨Sum.inl a,?_,?_⟩
  · simpa [saturate,extend,extensionRoots] using ha
  · intro x hx hxa
    cases x with
    | inl v =>
      have hv : v ∉ F.roots := by simpa [saturate,extend,extensionRoots] using hx
      have hva : v ≠ a := fun heq => hxa (congrArg Sum.inl heq)
      obtain ⟨u,hu,huRoot⟩ := hparent v hv hva
      refine ⟨Sum.inl u,?_,?_⟩
      · exact Finset.mem_map.mpr ⟨u,hu,rfl⟩
      · simpa [saturate,extend,extensionRoots] using huRoot
    | inr w =>
      obtain ⟨u,hu,huRoot⟩ := F.face_has_private_vertex w.1
      refine ⟨Sum.inl u,?_,?_⟩
      · exact Finset.mem_map.mpr ⟨u,hu,rfl⟩
      · simpa [saturate,extend,extensionRoots] using huRoot

theorem splitRoots_private_adj (u v : {v // v ∉ F.roots}) :
    (F.splitRoots.graph.comap Sum.inl).Adj u v ↔ F.privateGraph.Adj u v := by
  have h := F.relabelGraphData_adj F.rootSplitEquiv u.val v.val
  simpa [rootSplitEquiv,u.property,v.property,privateGraph] using h

theorem splitRoots_private_connected (h : F.HasPrivateAnchor) :
    (F.splitRoots.graph.comap Sum.inl).Connected := by
  have heq : F.splitRoots.graph.comap Sum.inl = F.privateGraph := by
    ext u v
    exact F.splitRoots_private_adj u v
  rw [heq]
  exact F.private_connected h

noncomputable def onePrivateFrame (k : Nat) :
    FullQueue.RootedFrame k (Fin k ⊕ Fin 1) :=
  (cliqueFrame k).extend (fun _ : Fin 1 => (cliqueFrame k).roots)
    (fun _ => (cliqueFrame k).root_card) (fun _ => (cliqueFrame k).roots_clique)

theorem onePrivateFrame_anchor (k : Nat) : (onePrivateFrame k).HasPrivateAnchor := by
  classical
  refine ⟨Sum.inr 0,by simp [onePrivateFrame,extend,extensionRoots],?_⟩
  intro x hx hneq
  cases x with
  | inl v => simp [onePrivateFrame,extend,extensionRoots,cliqueFrame] at hx
  | inr i =>
    have hi : i=0 := Subsingleton.elim _ _
    exact False.elim (hneq (congrArg Sum.inr hi))

end FullQueue.RootedFrame
