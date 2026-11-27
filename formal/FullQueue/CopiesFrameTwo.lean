import FullQueue.InitialRealization
import FullQueue.FrameExtension

namespace FullQueue.RootedFrame

open scoped Classical

variable {S : Type} [Fintype S] (F : FullQueue.RootedFrame 2 S) (m : Nat)

noncomputable def copyLocalRank (s : S) : Nat :=
  if hs : s∈F.roots then (F.rootIndex ⟨s,hs⟩).val else F.rank s+2

theorem copyLocalRank_injective : Function.Injective F.copyLocalRank := by
  intro u v he
  by_cases hu : u∈F.roots <;> by_cases hv : v∈F.roots
  · have hh : F.rootIndex ⟨u,hu⟩=F.rootIndex ⟨v,hv⟩ := Fin.ext (by simpa [copyLocalRank,hu,hv] using he)
    exact congrArg Subtype.val (F.rootIndex.injective hh)
  · have hb := (F.rootIndex ⟨u,hu⟩).isLt
    simp only [copyLocalRank,dif_pos hu,dif_neg hv] at he
    omega
  · have hb := (F.rootIndex ⟨v,hv⟩).isLt
    simp only [copyLocalRank,dif_neg hu,dif_pos hv] at he
    omega
  · apply F.rank_injective
    simp only [copyLocalRank,dif_neg hu,dif_neg hv] at he
    omega

theorem copyLocalRank_bound (s : S) : F.copyLocalRank s < F.rankBase+2 := by
  by_cases hs : s∈F.roots
  · have hb := (F.rootIndex ⟨s,hs⟩).isLt
    simp only [copyLocalRank,dif_pos hs]
    omega
  · have hb := F.rank_lt_base s
    simp only [copyLocalRank,dif_neg hs]
    omega

noncomputable def copyFirst : S := (F.rootIndex.symm 0).val

theorem copyFirst_mem : F.copyFirst∈F.roots := (F.rootIndex.symm 0).property

theorem copyFirst_index : F.rootIndex ⟨F.copyFirst,F.copyFirst_mem⟩=0 := F.rootIndex.apply_symm_apply 0

def disjointCopyEmb (_F : FullQueue.RootedFrame 2 S) (i : Fin m) : S ↪ Fin 2 ⊕ (Fin m × S) where
  toFun := fun s => Sum.inr (i,s)
  inj' := fun _ _ he => congrArg Prod.snd (Sum.inr.inj he)

def disjointCopyRoots (_F : FullQueue.RootedFrame 2 S) : Finset (Fin 2 ⊕ (Fin m × S)) :=
  Finset.univ.map Function.Embedding.inl

noncomputable def disjointCopyRank : Fin 2 ⊕ (Fin m × S) → Nat
  | Sum.inl i => i.val
  | Sum.inr (i,s) => 2+(F.rankBase+2)*i.val+F.copyLocalRank s

noncomputable def disjointCopyParents : Fin 2 ⊕ (Fin m × S) → Finset (Fin 2 ⊕ (Fin m × S))
  | Sum.inl _ => ∅
  | Sum.inr (i,s) => if hs : s∈F.roots then
      if F.rootIndex ⟨s,hs⟩=0 then F.disjointCopyRoots m
      else {Sum.inl 1,F.disjointCopyEmb m i F.copyFirst}
    else (F.parents s).map (F.disjointCopyEmb m i)

theorem disjointCopyRank_injective : Function.Injective (F.disjointCopyRank m) := by
  intro x y he
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (Fin.ext he)
    | inr z =>
      have hi := i.isLt
      change i.val=2+(F.rankBase+2)*z.1.val+F.copyLocalRank z.2 at he
      omega
  | inr x =>
    cases y with
    | inl i =>
      have hi := i.isLt
      change 2+(F.rankBase+2)*x.1.val+F.copyLocalRank x.2=i.val at he
      omega
    | inr y =>
      have hx := F.copyLocalRank_bound x.2
      have hy := F.copyLocalRank_bound y.2
      change 2+(F.rankBase+2)*x.1.val+F.copyLocalRank x.2=
        2+(F.rankBase+2)*y.1.val+F.copyLocalRank y.2 at he
      have hcopy : x.1=y.1 := by
        by_contra hn
        have hne := Fin.val_ne_of_ne hn
        by_cases hlt : x.1.val<y.1.val
        · have hm := Nat.mul_le_mul_left (F.rankBase+2) (show x.1.val+1≤y.1.val by omega)
          rw [Nat.mul_add,Nat.mul_one] at hm
          omega
        · have hm := Nat.mul_le_mul_left (F.rankBase+2) (show y.1.val+1≤x.1.val by omega)
          rw [Nat.mul_add,Nat.mul_one] at hm
          omega
      have hlocal : F.copyLocalRank x.2=F.copyLocalRank y.2 := by rw [hcopy] at he; omega
      exact congrArg Sum.inr (Prod.ext hcopy (F.copyLocalRank_injective hlocal))

theorem disjointCopyEarlier (v u : Fin 2 ⊕ (Fin m × S))
    (h : u∈F.disjointCopyParents m v) : F.disjointCopyRank m u<F.disjointCopyRank m v := by
  cases v with
  | inl j => simp [disjointCopyParents] at h
  | inr z =>
    obtain ⟨i,s⟩ := z
    by_cases hs : s∈F.roots
    · by_cases hzero : F.rootIndex ⟨s,hs⟩=0
      · have hm : u∈F.disjointCopyRoots m := by simpa [disjointCopyParents,hs,hzero] using h
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hm
        have hj := j.isLt
        change j.val<2+(F.rankBase+2)*i.val+F.copyLocalRank s
        omega
      · have hm : u=Sum.inl 1 ∨ u=F.disjointCopyEmb m i F.copyFirst := by
          simpa [disjointCopyParents,hs,hzero] using h
        rcases hm with rfl | rfl
        · change 1<2+(F.rankBase+2)*i.val+F.copyLocalRank s
          omega
        · have hidx : 0<(F.rootIndex ⟨s,hs⟩).val := by
            have hn : (F.rootIndex ⟨s,hs⟩).val≠0 := fun he => hzero (Fin.ext he)
            omega
          simp only [disjointCopyRank,disjointCopyEmb,copyLocalRank,dif_pos hs,
            dif_pos F.copyFirst_mem,F.copyFirst_index]
          omega
    · have hm : u∈(F.parents s).map (F.disjointCopyEmb m i) := by
        simpa [disjointCopyParents,hs] using h
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hm
      have he := F.earlier s t ht
      by_cases htRoot : t∈F.roots
      · have hi := (F.rootIndex ⟨t,htRoot⟩).isLt
        simp only [disjointCopyRank,disjointCopyEmb,copyLocalRank,dif_neg hs,dif_pos htRoot]
        omega
      · simp only [disjointCopyRank,disjointCopyEmb,copyLocalRank,dif_neg hs,dif_neg htRoot]
        omega

noncomputable def disjointCopyGraph : SimpleGraph (Fin 2 ⊕ (Fin m × S)) :=
  frameGraph (F.disjointCopyRoots m) (F.disjointCopyRank m) (F.disjointCopyParents m) (F.disjointCopyEarlier m)

theorem disjointCopy_source_edge (i : Fin m) {u v : S} (huv : F.graph.Adj u v) :
    (F.disjointCopyGraph m).Adj (F.disjointCopyEmb m i u) (F.disjointCopyEmb m i v) := by
  rcases huv with ⟨hu,hv,hne⟩ | hp | hp
  · have hidxne : F.rootIndex ⟨u,hu⟩≠F.rootIndex ⟨v,hv⟩ := by
      intro he
      exact hne (congrArg Subtype.val (F.rootIndex.injective he))
    have hiu := (F.rootIndex ⟨u,hu⟩).isLt
    have hiv := (F.rootIndex ⟨v,hv⟩).isLt
    by_cases hzero : F.rootIndex ⟨u,hu⟩=0
    · have hfirst : u=F.copyFirst := by
        have he : (⟨u,hu⟩ : {s // s∈F.roots})=F.rootIndex.symm 0 := F.rootIndex.eq_symm_apply.mpr hzero
        exact congrArg Subtype.val he
      have hvzero : F.rootIndex ⟨v,hv⟩≠0 := by intro he; exact hidxne (hzero.trans he.symm)
      exact Or.inr (Or.inl (by simp [disjointCopyEmb,disjointCopyParents,hv,hvzero,hfirst]))
    · have hvzero : F.rootIndex ⟨v,hv⟩=0 := by
        apply Fin.ext
        have hune : (F.rootIndex ⟨u,hu⟩).val≠0 := fun he => hzero (Fin.ext he)
        have hdiff := Fin.val_ne_of_ne hidxne
        omega
      have hfirst : v=F.copyFirst := by
        have he : (⟨v,hv⟩ : {s // s∈F.roots})=F.rootIndex.symm 0 := F.rootIndex.eq_symm_apply.mpr hvzero
        exact congrArg Subtype.val he
      exact Or.inr (Or.inr (by simp [disjointCopyEmb,disjointCopyParents,hu,hzero,hfirst]))
  · have hv : v∉F.roots := by intro hv; rw [F.root_parents v hv] at hp; simp at hp
    exact Or.inr (Or.inl (by
      change F.disjointCopyEmb m i u∈F.disjointCopyParents m (Sum.inr (i,v))
      simp only [disjointCopyParents,dif_neg hv]
      exact Finset.mem_map.mpr ⟨u,hp,rfl⟩))
  · have hu : u∉F.roots := by intro hu; rw [F.root_parents u hu] at hp; simp at hp
    exact Or.inr (Or.inr (by
      change F.disjointCopyEmb m i v∈F.disjointCopyParents m (Sum.inr (i,u))
      simp only [disjointCopyParents,dif_neg hu]
      exact Finset.mem_map.mpr ⟨v,hp,rfl⟩))

/-- A finite 2-tree containing m disjoint positive copies of an arbitrary
finite 2-tree. Its two public roots are external to every copy. -/
noncomputable def disjointCopies : FullQueue.RootedFrame 2 (Fin 2 ⊕ (Fin m × S)) where
  roots := F.disjointCopyRoots m
  rank := F.disjointCopyRank m
  rank_injective := F.disjointCopyRank_injective m
  parents := F.disjointCopyParents m
  earlier := F.disjointCopyEarlier m
  root_card := by simp [disjointCopyRoots]
  root_parents := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    rfl
  root_before := by
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    cases v with
    | inl j => exact False.elim (hv (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    | inr z => have hi := i.isLt; change i.val<2+(F.rankBase+2)*z.1.val+F.copyLocalRank z.2; omega
  parent_card := by
    intro v hv
    cases v with
    | inl j => exact False.elim (hv (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    | inr z =>
      obtain ⟨i,s⟩ := z
      by_cases hs : s∈F.roots
      · by_cases hz : F.rootIndex ⟨s,hs⟩=0 <;>
          simp [disjointCopyParents,hs,hz,disjointCopyRoots,disjointCopyEmb]
      · simp [disjointCopyParents,hs,F.parent_card s hs]
  parent_clique := by
    intro v hv
    change (F.disjointCopyGraph m).IsClique (F.disjointCopyParents m v)
    cases v with
    | inl j => simp [disjointCopyParents]
    | inr z =>
      obtain ⟨i,s⟩ := z
      by_cases hs : s∈F.roots
      · by_cases hz : F.rootIndex ⟨s,hs⟩=0
        · simp only [disjointCopyParents,dif_pos hs,if_pos hz]
          intro a ha b hb hne
          exact Or.inl ⟨ha,hb,hne⟩
        · simp only [disjointCopyParents,dif_pos hs,if_neg hz,Finset.coe_insert,Finset.coe_singleton]
          apply SimpleGraph.isClique_pair.mpr
          intro _
          exact Or.inr (Or.inl (by
            simp [disjointCopyParents,disjointCopyEmb,F.copyFirst_mem,F.copyFirst_index,disjointCopyRoots]))
      · simp only [disjointCopyParents,dif_neg hs]
        intro a ha b hb hne
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
        exact F.disjointCopy_source_edge m i
          (F.parent_clique s hs hu hv (fun he => hne (congrArg (F.disjointCopyEmb m i) he)))

end FullQueue.RootedFrame
