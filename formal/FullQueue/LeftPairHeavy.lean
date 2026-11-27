import FullQueue.TwoSupportExit
import FullQueue.CentralMiddleLeaf

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- Two supporting cliques restrict a shared face batch to F or D. A central
leaf then either contradicts the light B-D pair or makes F-B heavy. -/
theorem left_pair_heavy (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots (depth+2))
    (hdepth : independenceBaseBudget J+3≤depth) (Q : OrderedCoreQuad D K)
    (hHeavy : 2≤D.width ⟨Q.layer 1,Q.layer 2⟩)
    (f : P) (hfX : Sum.inl f∈K.vertices) (hf : D.project (Sum.inl f)<Q.layer 0)
    (hfA : H.Adj (Sum.inl f) (Sum.inl (Q.vertex 0)))
    (hfB : H.Adj (Sum.inl f) (Sum.inl (Q.vertex 1)))
    (hfC : H.Adj (Sum.inl f) (Sum.inl (Q.vertex 2))) :
    ∃ K' : CoreState 3 H D.publicRoots depth, K.vertices⊆K'.vertices ∧
      2≤D.width ⟨D.project (Sum.inl f),Q.layer 1⟩ := by
  classical
  let QF := Q.prepend K (Finset.Subset.refl _) f hfX hf hfA hfB hfC
  let target := triangleEmbedding H (Sum.inl (Q.vertex 0)) (Sum.inl (Q.vertex 1)) (Sum.inl (Q.vertex 2))
    (Q.clique 0 1 (by decide)) (Q.clique 0 2 (by decide)) (Q.clique 1 2 (by decide))
  have hTX : ∀ i, target i∈K.vertices := by intro i; fin_cases i <;> exact Q.image _
  have hTC := triple_clique_family H _ _ _ (Q.clique 0 1 (by decide)) (Q.clique 0 2 (by decide)) (Q.clique 1 2 (by decide))
  obtain ⟨K₁,children,hinj,_,hOld,hChildX,hAdj⟩ := D.private_core_face_step K target hTX hTC
    (by simp [target,triangleEmbedding,publicRoots])
  have hFD : ∀ z, D.project (Sum.inl (children z))=D.project (Sum.inl f) ∨
      D.project (Sum.inl (children z))=Q.layer 3 := by
    intro z
    have hAdjOld : ∀ i : Fin 4, i≠3 → H.Adj (Sum.inl (children z)) (Sum.inl (Q.vertex i)) := by
      intro i hi
      fin_cases i
      · exact hAdj z 0
      · exact hAdj z 1
      · exact hAdj z 2
      · exact False.elim (hi rfl)
    have hNeOld : ∀ i : Fin 4, i≠3 → D.project (Sum.inl (children z))≠Q.layer i := by
      intro i hi
      exact D.core_private_edge_separates J c₀ hconn K₁ (by omega) (children z) (Q.vertex i)
        (hChildX z) (hOld (Q.image i)) (hAdjOld i hi)
    have hAdjF : ∀ i : Fin 4, i≠0 → H.Adj (Sum.inl (children z)) (Sum.inl (QF.vertex i)) := by
      intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · exact hAdj z 0
      · exact hAdj z 1
      · exact hAdj z 2
    have hNeF : ∀ i : Fin 4, i≠0 → D.project (Sum.inl (children z))≠QF.layer i := by
      intro i hi
      exact D.core_private_edge_separates J c₀ hconn K₁ (by omega) (children z) (QF.vertex i)
        (hChildX z) (hOld (QF.image i)) (hAdjF i hi)
    have hRight := D.quad_right_exit_of_independence Q hHeavy (children z) hNeOld hAdjOld
    have hLeft := D.quad_left_exit_of_independence QF hHeavy (children z) hNeF hAdjF
    rcases hRight with hD | hLow
    · exact Or.inr hD
    · rcases hLeft with hF | hHigh
      · exact Or.inl hF
      · have hAC : Q.layer 0<Q.layer 2 := Q.ordered (by decide)
        change Q.layer 2<D.project (Sum.inl (children z)) at hHigh
        omega
  have hOutside : ∀ z, D.project (Sum.inl (children z))≠D.project (Sum.inl (Q.vertex 0)) := by
    intro z he
    exact D.core_private_edge_separates J c₀ hconn K₁ (by omega) (children z) (Q.vertex 0)
      (hChildX z) (hOld (Q.image 0)) (hAdj z 0) he
  obtain ⟨E,hE,_,I,hI,hFiber⟩ := D.many_children_same_project (Q.vertex 0) children (by decide)
    (fun z => (hAdj z 0).symm) hOutside 2 (by decide)
  obtain ⟨ys,hys,hChoose⟩ := D.ordered_children (m := 3) children hinj I (by omega)
  have hYsE : ∀ j, D.project (Sum.inl (ys j))=E := by
    intro j
    obtain ⟨i,hi,he⟩ := hChoose j
    rw [he]
    exact hFiber i hi
  have hYsX : ∀ j, Sum.inl (ys j)∈K₁.vertices := by
    intro j
    obtain ⟨i,_,he⟩ := hChoose j
    rw [he]
    exact hChildX i
  have hFan : ∀ j i : Fin 3, H.Adj (Sum.inl (ys j)) (target i) := by
    intro j i
    obtain ⟨a,_,he⟩ := hChoose j
    rw [he]
    exact hAdj a i
  have hEFD : E=D.project (Sum.inl f) ∨ E=Q.layer 3 := by
    obtain ⟨i,hi,_⟩ := hChoose 0
    exact (hFD i).imp (fun h => (hFiber i hi).symm.trans h) (fun h => (hFiber i hi).symm.trans h)
  have hBC : Q.layer 1<Q.layer 2 := Q.ordered (by decide)
  rcases hEFD with hEF | hED
  · let QF₁ := QF.lift K₁ hOld
    have hHeavyF : 2≤D.width ⟨min (QF₁.layer 2) (QF₁.layer 3),max (QF₁.layer 2) (QF₁.layer 3)⟩ := by
      change 2≤D.width ⟨min (Q.layer 1) (Q.layer 2),max (Q.layer 1) (Q.layer 2)⟩
      simpa only [Nat.min_eq_left hBC.le,Nat.max_eq_right hBC.le] using hHeavy
    have hYsF : ∀ j, D.project (Sum.inl (ys j))=QF₁.layer 0 := fun j => (hYsE j).trans hEF
    have hFanF : ∀ j i, i≠0 → H.Adj (Sum.inl (ys j)) (Sum.inl (QF₁.vertex i)) := by
      intro j i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · exact hFan j 0
      · exact hFan j 1
      · exact hFan j 2
    obtain ⟨K₂,hOld₂,hFB⟩ := D.central_middle_leaf J c₀ hconn K₁ hdepth QF₁ 2 3 (by decide) hHeavyF
      2 0 ⟨by decide,by decide⟩ (by decide) 1 (by decide) ys hys hYsX hYsF hFanF
    have hFBord : D.project (Sum.inl f)<Q.layer 1 := lt_trans hf (Q.ordered (by decide : (0 : Fin 4)<1))
    refine ⟨K₂,hOld.trans hOld₂,?_⟩
    change 2≤D.width ⟨min (Q.layer 1) (D.project (Sum.inl f)),max (Q.layer 1) (D.project (Sum.inl f))⟩ at hFB
    simpa only [Nat.min_eq_right hFBord.le,Nat.max_eq_left hFBord.le] using hFB
  · let Q₁ := Q.lift K₁ hOld
    have hHeavy₁ : 2≤D.width ⟨min (Q₁.layer 1) (Q₁.layer 2),max (Q₁.layer 1) (Q₁.layer 2)⟩ := by
      change 2≤D.width ⟨min (Q.layer 1) (Q.layer 2),max (Q.layer 1) (Q.layer 2)⟩
      simpa only [Nat.min_eq_left hBC.le,Nat.max_eq_right hBC.le] using hHeavy
    have hYsD : ∀ j, D.project (Sum.inl (ys j))=Q₁.layer 3 := fun j => (hYsE j).trans hED
    have hFanD : ∀ j i, i≠3 → H.Adj (Sum.inl (ys j)) (Sum.inl (Q₁.vertex i)) := by
      intro j i hi
      fin_cases i
      · exact hFan j 0
      · exact hFan j 1
      · exact hFan j 2
      · exact False.elim (hi rfl)
    obtain ⟨_,_,hBD⟩ := D.central_middle_leaf J c₀ hconn K₁ hdepth Q₁ 1 2 (by decide) hHeavy₁
      1 3 ⟨by decide,by decide⟩ (by decide) 2 (by decide) ys hys hYsX hYsD hFanD
    have hBDord : Q.layer 1<Q.layer 3 := Q.ordered (by decide)
    change 2≤D.width ⟨min (Q.layer 1) (Q.layer 3),max (Q.layer 1) (Q.layer 3)⟩ at hBD
    simp only [Nat.min_eq_left hBDord.le,Nat.max_eq_right hBDord.le] at hBD
    have hLight := D.quad_middle_right_light Q hHeavy
    omega

end FullQueue.NormalizedSample
