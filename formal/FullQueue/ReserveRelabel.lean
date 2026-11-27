import FullQueue.Reserve
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace FullQueue

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem reserve_relabel (f : G ≃g H) (k depth : Nat) (roots A : Finset V)
    (h : HasReserve k G roots depth A) :
    HasReserve k H (roots.map f.toEquiv.toEmbedding) depth (A.map f.toEquiv.toEmbedding) := by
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
        exact Finset.mem_map.mpr ⟨f.symm w,Finset.mem_map.mpr ⟨w,hw,rfl⟩,f.toEquiv.right_inv w⟩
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
    obtain ⟨children,B,hinj,hfresh,hadj,hAB,hChildB,hNext⟩ :=
      reserve_step h oldS hOldSubset hOldCard hOldClique hOldNe
    let newChildren : Fin 49 → W := fun i => f (children i)
    have hNewInj : Function.Injective newChildren := f.injective.comp hinj
    have hNewFresh : ∀ i, newChildren i ∉ A.map f.toEquiv.toEmbedding := by
      intro i hi
      obtain ⟨v,hv,heq⟩ := Finset.mem_map.mp hi
      exact hfresh i (f.injective heq ▸ hv)
    have hNewAdj : ∀ i, ∀ v ∈ S, H.Adj (newChildren i) v := by
      intro i v hv
      have hOld : f.symm v ∈ oldS := Finset.mem_map.mpr ⟨v,hv,rfl⟩
      have he := f.map_rel_iff'.mpr (hadj i _ hOld)
      simpa using he
    have hSub : A.map f.toEquiv.toEmbedding ∪ Finset.univ.image newChildren ⊆
        B.map f.toEquiv.toEmbedding := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_map.mpr ⟨u,hAB hu,rfl⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_map.mpr ⟨children i,hChildB i,rfl⟩
    exact ⟨newChildren,hNewInj,hNewFresh,hNewAdj,reserve_mono hSub (ih B hNext)⟩

end FullQueue
