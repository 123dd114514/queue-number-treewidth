import FullQueue.ExtremeMissingRule
import FullQueue.MiddleHeavyPromotion

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- A heavy middle pair forces a private left exit on the complementary
three-vertex face. A second batch is reserved only for the contradiction. -/
theorem heavy_quad_left_exit (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots (depth+2))
    (hdepth : independenceBaseBudget J+3≤depth) (Q : OrderedCoreQuad D K)
    (hHeavy : 2≤D.width ⟨Q.layer 1,Q.layer 2⟩) :
    ∃ K' : CoreState 3 H D.publicRoots (depth+1), ∃ x : P,
      K.vertices⊆K'.vertices ∧ Sum.inl x∈K'.vertices ∧
      D.project (Sum.inl x)<Q.layer 0 ∧
      H.Adj (Sum.inl x) (Sum.inl (Q.vertex 0)) ∧
      H.Adj (Sum.inl x) (Sum.inl (Q.vertex 1)) ∧
      H.Adj (Sum.inl x) (Sum.inl (Q.vertex 2)) := by
  classical
  have hBC : Q.layer 1<Q.layer 2 := Q.ordered (by decide)
  let target := triangleEmbedding H (Sum.inl (Q.vertex 0)) (Sum.inl (Q.vertex 1)) (Sum.inl (Q.vertex 2))
    (Q.clique 0 1 (by decide)) (Q.clique 0 2 (by decide)) (Q.clique 1 2 (by decide))
  have hTX : ∀ i, target i∈K.vertices := by intro i; fin_cases i <;> exact Q.image _
  have hTC := triple_clique_family H _ _ _ (Q.clique 0 1 (by decide)) (Q.clique 0 2 (by decide)) (Q.clique 1 2 (by decide))
  obtain ⟨K₁,children,hinj,hfresh,hOld,hChildX,hAdj⟩ := D.private_core_face_step K target hTX hTC
    (by simp [target,triangleEmbedding,publicRoots])
  have hExit : ∀ z, D.project (Sum.inl (children z))=Q.layer 3 ∨ D.project (Sum.inl (children z))<Q.layer 0 := by
    intro z
    by_cases hD : D.project (Sum.inl (children z))=Q.layer 3
    · exact Or.inl hD
    · right
      apply Classical.byContradiction
      intro hn
      have hAdjOld : ∀ i : Fin 4, i≠3 → H.Adj (Sum.inl (children z)) (Sum.inl (Q.vertex i)) := by
        intro i hi
        fin_cases i
        · exact hAdj z 0
        · exact hAdj z 1
        · exact hAdj z 2
        · exact False.elim (hi rfl)
      have hNew : ∀ i, D.project (Sum.inl (children z))≠Q.layer i := by
        intro i
        by_cases hi : i=3
        · simpa only [hi] using hD
        · exact D.core_private_edge_separates J c₀ hconn K₁ (by omega) (children z) (Q.vertex i)
            (hChildX z) (hOld (Q.image i)) (hAdjOld i hi)
      have hLower : Q.layer 0<D.project (Sum.inl (children z)) := by have hh := hNew 0; omega
      exact D.quad_new_project_forbidden Q.vertex Q.ordered.injective Q.clique 3 1 2
        (by decide) (by decide) (by decide)
        (by
          change 2≤D.width ⟨min (Q.layer 1) (Q.layer 2),max (Q.layer 1) (Q.layer 2)⟩
          simpa only [Nat.min_eq_left hBC.le,Nat.max_eq_right hBC.le] using hHeavy)
        (children z) hNew hAdjOld (Or.inl ⟨0,Q.ordered (by decide),hLower⟩)
  have hExists : ∃ z, D.project (Sum.inl (children z))<Q.layer 0 := by
    apply Classical.byContradiction
    intro hn
    have hAllD : ∀ z, D.project (Sum.inl (children z))=Q.layer 3 := by
      intro z
      exact (hExit z).resolve_right (fun hz => hn ⟨z,hz⟩)
    obtain ⟨ys,hys,hChoose⟩ := D.ordered_children (m := 3) children hinj Finset.univ (by decide)
    have hYsProj : ∀ j, D.project (Sum.inl (ys j))=Q.layer 3 := by
      intro j
      obtain ⟨i,_,he⟩ := hChoose j
      rw [he]
      exact hAllD i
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
    have hReplaceAdj : ∀ i : Fin 4, i≠3 → H.Adj (Sum.inl (ys 1)) (Sum.inl (Q.vertex i)) := by
      intro i hi
      fin_cases i
      · exact hFan 1 0
      · exact hFan 1 1
      · exact hFan 1 2
      · exact False.elim (hi rfl)
    let Q₁ := Q.replace K₁ hOld 3 (ys 1) (hYsX 1) (hYsProj 1) hReplaceAdj
    have hQ₁Layer : ∀ i, Q₁.layer i=Q.layer i := by
      intro i
      by_cases hi : i=3
      · subst i; exact hYsProj 1
      · simp [Q₁,OrderedCoreQuad.replace,OrderedCoreQuad.layer,hi]
    have hHeavy₁ : 2≤D.width ⟨min (Q₁.layer 1) (Q₁.layer 2),max (Q₁.layer 1) (Q₁.layer 2)⟩ := by
      simpa only [hQ₁Layer,Nat.min_eq_left hBC.le,Nat.max_eq_right hBC.le] using hHeavy
    obtain ⟨K₂,children₂,_,hfresh₂,_,_,hAdj₂,hProj₂⟩ :=
      D.ordered_quad_middle_batch J c₀ hconn K₁ hdepth Q₁ 1 ⟨by decide,by decide⟩ 1 2 (by decide) hHeavy₁
    let x := children₂ 0
    have hxB : D.project (Sum.inl x)=Q.layer 1 := (hProj₂ 0).trans (hQ₁Layer 1)
    have hxFresh : Sum.inl x∉K₁.vertices := hfresh₂ 0
    have hCentral : H.Adj (Sum.inl x) (Sum.inl (ys 1)) := by
      simpa [Q₁,OrderedCoreQuad.replace,OrderedCoreQuad.faceParents,Equiv.swap_apply_def] using hAdj₂ 0 2
    let pair : Fin 2 → P ⊕ C := ![Sum.inl x,Sum.inl (Q.vertex 1)]
    have hPair : Function.Injective pair := by
      intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · change (Sum.inl x : P ⊕ C)=Sum.inl (Q.vertex 1) at he
        exact False.elim (hxFresh (he.symm ▸ hOld (Q.image 1)))
      · change (Sum.inl (Q.vertex 1) : P ⊕ C)=Sum.inl x at he
        exact False.elim (hxFresh (he ▸ hOld (Q.image 1)))
      · rfl
    have hPairB : ∀ i, D.project (pair i)=Q.layer 1 := by intro i; fin_cases i; exact hxB; rfl
    have hOldFan : ∀ i : Fin 2, i≠0 → ∀ j, H.Adj (pair i) (Sum.inl (ys j)) := by
      intro i hi j
      fin_cases i
      · exact False.elim (hi rfl)
      · exact (hFan j 1).symm
    have hBD : Q.layer 1<Q.layer 3 := Q.ordered (by decide : (1 : Fin 4)<3)
    have hw := D.central_fan_width pair (fun j => Sum.inl (ys j)) hPairB hYsProj hBD.ne
      hPair hys hOldFan hCentral
    simp only [Nat.min_eq_left hBD.le,Nat.max_eq_right hBD.le] at hw
    have hLight := D.quad_middle_right_light Q hHeavy
    omega
  obtain ⟨z,hz⟩ := hExists
  exact ⟨K₁,children z,hOld,hChildX z,hz,hAdj z 0,hAdj z 1,hAdj z 2⟩

end FullQueue.NormalizedSample
