import FullQueue.StrongReserve
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace FullQueue

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Exact old neighbours and independent siblings survive a graph isomorphism. -/
theorem strong_reserve_relabel (f : G ≃g H) (k depth : Nat) (roots A : Finset V)
    (h : HasStrongReserve k G roots depth A) :
    HasStrongReserve k H (roots.map f.toEquiv.toEmbedding) depth
      (A.map f.toEquiv.toEmbedding) := by
  classical
  induction depth generalizing A with
  | zero => trivial
  | succ depth ih =>
    intro S hSA hcard hclique hne
    let oldS := S.map f.symm.toEquiv.toEmbedding
    have hOldSubset : oldS ⊆ A := by
      intro v hv
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨a,ha,hea⟩ := Finset.mem_map.mp (hSA hs)
      have heq : f.symm s=a := by rw [← hea]; exact f.toEquiv.left_inv a
      exact heq.symm ▸ ha
    have hMap : oldS.map f.toEquiv.toEmbedding = S := by
      ext w
      constructor
      · intro hw
        obtain ⟨v,hv,heq⟩ := Finset.mem_map.mp hw
        obtain ⟨s,hs,hsv⟩ := Finset.mem_map.mp hv
        have hsw : s=w := by
          calc s = f (f.symm s) := (f.toEquiv.right_inv s).symm
               _ = f v := congrArg f hsv
               _ = w := heq
        exact hsw ▸ hs
      · intro hw
        exact Finset.mem_map.mpr
          ⟨f.symm w,Finset.mem_map.mpr ⟨w,hw,rfl⟩,f.toEquiv.right_inv w⟩
    have hOldCard : oldS.card=k := by
      have hc := congrArg Finset.card hMap
      simpa using hc.trans hcard
    have hOldClique : G.IsClique oldS := by
      intro u hu v hv huv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
      have hab : a ≠ b := fun h => huv (congrArg f.symm h)
      exact f.symm.map_rel_iff'.mpr (hclique ha hb hab)
    have hOldNe : oldS ≠ roots := by
      intro heq
      apply hne
      rw [← hMap,heq]
    obtain ⟨children,hinj,hfresh,hexact,hsiblings,hNext⟩ :=
      h oldS hOldSubset hOldCard hOldClique hOldNe
    let newChildren : Fin 49 → W := fun i => f (children i)
    have hNewInj : Function.Injective newChildren := f.injective.comp hinj
    have hNewFresh : ∀ i, newChildren i ∉ A.map f.toEquiv.toEmbedding := by
      intro i hi
      obtain ⟨v,hv,heq⟩ := Finset.mem_map.mp hi
      exact hfresh i (f.injective heq ▸ hv)
    have hNewExact : ∀ i, ∀ v ∈ A.map f.toEquiv.toEmbedding,
        H.Adj (newChildren i) v ↔ v ∈ S := by
      intro i v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
      change H.Adj (f (children i)) (f u) ↔ f u ∈ S
      have hedge : H.Adj (f (children i)) (f u) ↔ G.Adj (children i) u :=
        f.map_rel_iff'
      have hmem : f u ∈ S ↔ u ∈ oldS := by
        rw [← hMap]
        exact Finset.mem_map' f.toEquiv.toEmbedding
      exact hedge.trans ((hexact i u hu).trans hmem.symm)
    have hNewSiblings : ∀ i j, ¬ H.Adj (newChildren i) (newChildren j) := by
      intro i j hij
      exact hsiblings i j (f.map_rel_iff'.mp hij)
    have hUnion : (A ∪ Finset.univ.image children).map f.toEquiv.toEmbedding =
        A.map f.toEquiv.toEmbedding ∪ Finset.univ.image newChildren := by
      ext v
      simp only [Finset.mem_map,Finset.mem_union,Finset.mem_image,Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨u,hu,he⟩
        rcases hu with hu | ⟨i,rfl⟩
        · exact Or.inl ⟨u,hu,he⟩
        · exact Or.inr ⟨i,he⟩
      · rintro (⟨u,hu,he⟩ | ⟨i,he⟩)
        · exact ⟨u,Or.inl hu,he⟩
        · exact ⟨children i,Or.inr ⟨i,rfl⟩,he⟩
    exact ⟨newChildren,hNewInj,hNewFresh,hNewExact,hNewSiblings,
      hUnion ▸ ih _ hNext⟩

end FullQueue
