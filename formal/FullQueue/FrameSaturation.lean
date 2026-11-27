import FullQueue.FrameExtension
import FullQueue.FrameDecomposition

namespace FullQueue.RootedFrame

variable {V : Type} {k : Nat} [Fintype V] (F : FullQueue.RootedFrame k V)

def Face : Type := {S : Finset V // S.card = k ∧ F.graph.IsClique S ∧ S ≠ F.roots}

noncomputable instance : Fintype F.Face := by
  classical
  unfold Face
  infer_instance

noncomputable def saturate : FullQueue.RootedFrame k (V ⊕ (F.Face × Fin 49)) :=
  F.extend (fun w : F.Face × Fin 49 => w.1.val)
    (fun w => w.1.property.1) (fun w => w.1.property.2.1)

theorem saturate_old_adj {u v : V} :
    F.saturate.graph.Adj (Sum.inl u) (Sum.inl v) ↔ F.graph.Adj u v :=
  F.extensionGraph_old (fun w : F.Face × Fin 49 => w.1.val)

def saturationChild (S : F.Face) (i : Fin 49) : V ⊕ (F.Face × Fin 49) := Sum.inr (S,i)

theorem saturationChild_injective (S : F.Face) : Function.Injective (F.saturationChild S) := by
  intro i j h
  exact congrArg Prod.snd (Sum.inr.inj h)

theorem saturationChild_fresh (S : F.Face) (i : Fin 49) (v : V) :
    F.saturationChild S i ≠ Sum.inl v := by simp [saturationChild]

theorem saturationChild_adj (S : F.Face) (i : Fin 49) {v : V} (hv : v ∈ S.val) :
    F.saturate.graph.Adj (F.saturationChild S i) (Sum.inl v) := by
  apply Or.inr
  apply Or.inr
  exact Finset.mem_map.mpr ⟨v,hv,rfl⟩

theorem face_has_private_vertex (S : F.Face) : ∃ v ∈ S.val, v ∉ F.roots := by
  classical
  by_contra hn
  have hsub : S.val ⊆ F.roots := by
    intro v hv
    by_contra hvr
    exact hn ⟨v,hv,hvr⟩
  have heq : S.val = F.roots := Finset.eq_of_subset_of_card_le hsub
    (by rw [F.root_card,S.property.1])
  exact S.property.2.2 heq

noncomputable def cliqueFrame (k : Nat) : FullQueue.RootedFrame k (Fin k) where
  roots := Finset.univ
  rank := Fin.val
  rank_injective := Fin.val_injective
  parents := fun _ => ∅
  earlier := by intro v u h; simp at h
  root_card := by simp
  root_parents := fun _ _ => rfl
  root_before := by intro u hu v hv; exact False.elim (hv (Finset.mem_univ v))
  parent_card := by intro v hv; exact False.elim (hv (Finset.mem_univ v))
  parent_clique := by intro v hv; exact False.elim (hv (Finset.mem_univ v))

end FullQueue.RootedFrame
