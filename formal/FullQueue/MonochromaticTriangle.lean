import FullQueue.MonochromaticK4
import FullQueue.FanLock
import FullQueue.OrderedChildren
import FullQueue.LockedPath
import FullQueue.FanPathWidth
import FullQueue.CliqueHelpers

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem no_monochromatic_triangle (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (max (J.size+1) 8) X)
    (parents : Fin 3 → P) (hinj : Function.Injective parents)
    (hX : ∀ i, Sum.inl (parents i) ∈ X)
    (hclique : ∀ i j, i ≠ j → H.Adj (Sum.inl (parents i)) (Sum.inl (parents j)))
    (A : Nat) (hproj : ∀ i, D.project (Sum.inl (parents i))=A) : False := by
  classical
  let d := max (J.size+1) 8
  have hdJ : J.size+1 ≤ d := Nat.le_max_left _ _
  have hd8 : 8 ≤ d := Nat.le_max_right _ _
  let emb : Fin 3 ↪ P ⊕ C := ⟨fun i => Sum.inl (parents i),fun _ _ h => hinj (Sum.inl.inj h)⟩
  let face := Finset.univ.map emb
  have hFaceX : face ⊆ X := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact hX i
  have hFaceCard : face.card=3 := by simp [face]
  have hFaceClique : H.IsClique face := family_clique_finset H emb hclique
  have hFaceNe : face ≠ D.publicRoots := by
    intro h
    have hm : Sum.inl (parents 0) ∈ D.publicRoots :=
      h ▸ (Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩)
    simp [publicRoots] at hm
  have hRes : HasReserve 3 H D.publicRoots ((d-1)+1) X := by
    convert hreserve using 1 <;> omega
  obtain ⟨children,B,hinjChildren,hfresh,hadj,hXB,hChildrenB,hNext⟩ :=
    reserve_step hRes face hFaceX hFaceCard hFaceClique hFaceNe
  have hRootsB := hroots.trans hXB
  have hpublic : ∀ c : C, Sum.inr c ∈ X := fun c => hroots (by simp [publicRoots])
  obtain ⟨priv,hpriv,heq⟩ := fresh_children_private X hpublic children hinjChildren hfresh
  have hAdjParents : ∀ i j, H.Adj (Sum.inl (priv i)) (Sum.inl (parents j)) := by
    intro i j
    rw [← heq i]
    exact hadj i _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hParentsB : ∀ j, Sum.inl (parents j) ∈ B := fun j => hXB (hX j)
  have hPrivB : ∀ i, Sum.inl (priv i) ∈ B := by intro i; simpa only [heq i] using hChildrenB i
  have hNoInside : ∀ i, D.project (Sum.inl (priv i)) ≠ A := by
    intro i hi
    have hnot : priv i ∉ Set.range parents := by
      rintro ⟨j,hj⟩
      apply hfresh i
      rw [heq i,← hj]
      exact hX j
    let four : Fin 4 → P := Fin.cons (priv i) parents
    have hFourInj : Function.Injective four := Fin.cons_injective_of_injective hnot hinj
    have hFourClique : ∀ a b, a ≠ b → H.Adj (Sum.inl (four a)) (Sum.inl (four b)) :=
      cons_clique_family (H.comap Sum.inl) parents (priv i) hclique (hAdjParents i)
    have hFourX : ∀ j, Sum.inl (four j) ∈ B := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hPrivB i
      · exact hParentsB j
    have hFourProj : ∀ j, D.project (Sum.inl (four j))=A := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hi
      · exact hproj j
    exact D.no_monochromatic_K4 J c₀ hconn B hRootsB
      (reserve_shorten (by omega) hNext) four hFourInj hFourX hFourClique A hFourProj
  have hOutside : ∀ i, D.project (Sum.inl (priv i)) ≠ D.project (Sum.inl (parents 0)) := by
    intro i h
    exact hNoInside i (h.trans (hproj 0))
  obtain ⟨E,hE,hEA,I,hI,hFiber⟩ := D.many_children_same_project (parents 0) priv (by decide)
    (fun i => (hAdjParents i 0).symm) hOutside 6 (by decide)
  have hENA : E ≠ A := by simpa only [hproj 0] using hEA
  have hAE : A ≠ E := hENA.symm
  obtain ⟨ys,hys,hChoose⟩ := D.ordered_children (m := 7) priv hpriv I (by omega)
  have hYProject : ∀ j, D.project (Sum.inl (ys j))=E := by
    intro j
    obtain ⟨i,hi,he⟩ := hChoose j
    rw [he]
    exact hFiber i hi
  have hYB : ∀ j, Sum.inl (ys j) ∈ B := by
    intro j
    obtain ⟨i,hi,he⟩ := hChoose j
    rw [he]
    exact hPrivB i
  have hYAdj : ∀ i j, H.Adj (Sum.inl (parents i)) (Sum.inl (ys j)) := by
    intro i j
    obtain ⟨a,ha,he⟩ := hChoose j
    rw [he]
    exact (hAdjParents a i).symm
  let cast : Fin 3 → Fin 7 := Fin.castLE (by decide)
  have hYThreeInj : Function.Injective (fun i : Fin 3 => (Sum.inl (ys (cast i)) : P ⊕ C)) := by
    intro i j h
    exact Fin.castLE_injective (by decide) (hys.injective (congrArg D.rolePos h))
  have hCross : 3 ≤ D.width ⟨min A E,max A E⟩ :=
    D.complete_bipartite_width (fun i => Sum.inl (parents i)) (fun i => Sum.inl (ys (cast i)))
      hproj (fun i => hYProject (cast i)) hAE emb.injective hYThreeInj (fun i j => hYAdj i (cast j))
  have hDiag : 1 ≤ D.width ⟨A,A⟩ := by
    have hh := D.edge_positive_width (hclique 0 1 (by decide))
    simpa only [hproj 0,hproj 1,Nat.min_self,Nat.max_self] using hh
  have hLock : ∀ x : P, Sum.inl x ∉ B → H.Adj (Sum.inl x) (Sum.inl (parents 0)) →
      H.Adj (Sum.inl x) (Sum.inl (ys 3)) → D.project (Sum.inl x)=E := by
    intro x hx hxa hxy
    have hnot : x ∉ Set.range parents := by
      rintro ⟨i,hi⟩
      apply hx
      rw [← hi]
      exact hParentsB i
    exact D.fan_lock (r := 3) (diag := 1) (by decide) parents ys hinj hproj hYProject hAE hYAdj hys
      hCross hDiag (by decide) (by decide) x hnot hxa hxy
  obtain ⟨Bfinal,zs,_,_,hLen,hNd,hPoints,hChain⟩ := D.locked_path 7 0 B B (Finset.Subset.refl _)
    hRootsB (parents 0) (ys 3) (parents 1) (hParentsB 0) (hYB 3) (hParentsB 1)
    (hYAdj 0 3) (hclique 0 1 (by decide)) (hYAdj 1 3).symm E hLock
    (reserve_shorten (by omega) hNext)
  have hDiagE := D.fan_path_width (ys 3) zs hLen hNd
    (fun z hz => (hPoints z hz).2.2.2.1) hChain.tail E (hYProject 3)
    (fun z hz => (hPoints z hz).2.2.1)
  have hCost := D.cross_diagonal_cost E A hE hENA
  simp only [Nat.min_comm E A,Nat.max_comm E A] at hCost
  omega

end FullQueue.NormalizedSample
