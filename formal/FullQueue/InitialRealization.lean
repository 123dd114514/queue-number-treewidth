import FullQueue.PartialRealization
import Mathlib.Data.Fintype.EquivFin

namespace FullQueue

variable {S T : Type} [Fintype S] {k : Nat} (F : RootedFrame k S)

namespace RootedFrame

noncomputable def rootIndex : {v // v ∈ F.roots} ≃ Fin k := by
  classical
  exact Fintype.equivFinOfCardEq (by simpa using F.root_card)

end RootedFrame

namespace PartialRealization

variable {G : SimpleGraph T} {Allowed : T → Prop} {A : Finset T}

/-- Prescribe the image of each actual source root. In particular this fixes
the cone apex without making any assumption about an arbitrary root index. -/
noncomputable def startFromRootMap (rootMap : {v // v ∈ F.roots} ↪ T) (default : T)
    (hclique : ∀ i j, i ≠ j → G.Adj (rootMap i) (rootMap j))
    (hA : ∀ i, rootMap i ∈ A) (hAllowed : ∀ i, Allowed (rootMap i)) :
    PartialRealization F G Allowed A := by
  classical
  let f : S → T := fun v => if hv : v ∈ F.roots then rootMap ⟨v,hv⟩ else default
  have hf : ∀ v (hv : v ∈ F.roots), f v = rootMap ⟨v,hv⟩ := by
    intro v hv
    simp [f,hv]
  refine {
    assigned := F.roots
    root_assigned := Finset.Subset.refl _
    down_closed := F.root_before
    map := f
    inj_on := ?_
    edges := ?_
    image_in := ?_
    allowed := ?_ }
  · intro u hu v hv h
    rw [hf u hu,hf v hv] at h
    exact congrArg Subtype.val (rootMap.injective h)
  · intro u hu v hv huv
    rw [hf u hu,hf v hv]
    apply hclique
    intro heq
    exact huv.ne (congrArg Subtype.val heq)
  · intro u hu
    rw [hf u hu]
    exact hA _
  · intro u hu
    rw [hf u hu]
    exact hAllowed _

@[simp] theorem startFromRootMap_assigned (rootMap : {v // v ∈ F.roots} ↪ T) (default : T)
    (hclique : ∀ i j, i ≠ j → G.Adj (rootMap i) (rootMap j))
    (hA : ∀ i, rootMap i ∈ A) (hAllowed : ∀ i, Allowed (rootMap i)) :
    (startFromRootMap F rootMap default hclique hA hAllowed).assigned = F.roots := rfl

@[simp] theorem startFromRootMap_map_root (rootMap : {v // v ∈ F.roots} ↪ T) (default : T)
    (hclique : ∀ i j, i ≠ j → G.Adj (rootMap i) (rootMap j))
    (hA : ∀ i, rootMap i ∈ A) (hAllowed : ∀ i, Allowed (rootMap i))
    (v : S) (hv : v ∈ F.roots) :
    (startFromRootMap F rootMap default hclique hA hAllowed).map v = rootMap ⟨v,hv⟩ := by
  classical
  simp [startFromRootMap,hv]

noncomputable def startFromRoots (hk : 0 < k) (targetRoots : Fin k ↪ T)
    (hclique : ∀ i j, i ≠ j → G.Adj (targetRoots i) (targetRoots j))
    (hA : ∀ i, targetRoots i ∈ A) (hAllowed : ∀ i, Allowed (targetRoots i)) :
    PartialRealization F G Allowed A := by
  classical
  let rootMap : {v // v ∈ F.roots} ↪ T := (F.rootIndex.toEmbedding).trans targetRoots
  let f : S → T := fun v => if hv : v ∈ F.roots then rootMap ⟨v,hv⟩ else targetRoots ⟨0,hk⟩
  have hf : ∀ v (hv : v ∈ F.roots), f v = rootMap ⟨v,hv⟩ := by
    intro v hv
    simp [f,hv]
  refine {
    assigned := F.roots
    root_assigned := Finset.Subset.refl _
    down_closed := F.root_before
    map := f
    inj_on := ?_
    edges := ?_
    image_in := ?_
    allowed := ?_ }
  · intro u hu v hv h
    rw [hf u hu,hf v hv] at h
    exact congrArg Subtype.val (rootMap.injective h)
  · intro u hu v hv huv
    rw [hf u hu,hf v hv]
    apply hclique
    intro heq
    have hh : (⟨u,hu⟩ : {v // v ∈ F.roots}) = ⟨v,hv⟩ := F.rootIndex.injective heq
    exact huv.ne (congrArg Subtype.val hh)
  · intro u hu
    rw [hf u hu]
    exact hA _
  · intro u hu
    rw [hf u hu]
    exact hAllowed _

@[simp] theorem startFromRoots_assigned (hk : 0 < k) (targetRoots : Fin k ↪ T)
    (hclique : ∀ i j, i ≠ j → G.Adj (targetRoots i) (targetRoots j))
    (hA : ∀ i, targetRoots i ∈ A) (hAllowed : ∀ i, Allowed (targetRoots i)) :
    (startFromRoots F hk targetRoots hclique hA hAllowed).assigned = F.roots := rfl

end PartialRealization
end FullQueue
