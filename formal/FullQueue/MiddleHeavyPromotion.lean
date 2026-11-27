import FullQueue.OrderedCoreQuad

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- Two whole face batches promote an arbitrary heavy pair of a private K4
to its middle pair. The central fan matching replaces a longer arm-by-arm
construction while keeping all order arguments symbolic. -/
theorem middle_heavy_promotion (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots (depth+2))
    (hdepth : independenceBaseBudget J+3≤depth) (Q : OrderedCoreQuad D K)
    (a b : Fin 4) (hab : a≠b)
    (hHeavy : 2≤D.width ⟨min (Q.layer a) (Q.layer b),max (Q.layer a) (Q.layer b)⟩) :
    ∃ K' : CoreState 3 H D.publicRoots depth, K.vertices⊆K'.vertices ∧
      2≤D.width ⟨Q.layer 1,Q.layer 2⟩ := by
  classical
  obtain ⟨K₁,children,hinj,hfresh,hOld,hChildX,hAdj,hProj⟩ :=
    D.ordered_quad_middle_batch J c₀ hconn K (by omega) Q 1 ⟨by decide,by decide⟩ a b hab hHeavy
  obtain ⟨ys,hys,hChoose⟩ := D.ordered_children (m := 3) children hinj Finset.univ (by decide)
  have hYsProj : ∀ j, D.project (Sum.inl (ys j))=Q.layer 1 := by
    intro j
    obtain ⟨i,_,he⟩ := hChoose j
    rw [he]
    exact hProj i
  have hYsX : ∀ j, Sum.inl (ys j)∈K₁.vertices := by
    intro j
    obtain ⟨i,_,he⟩ := hChoose j
    rw [he]
    exact hChildX i
  have hFanA : ∀ j, H.Adj (Sum.inl (ys j)) (Sum.inl (Q.vertex 0)) := by
    intro j
    obtain ⟨i,_,he⟩ := hChoose j
    rw [he]
    simpa [OrderedCoreQuad.faceParents,Equiv.swap_apply_def] using hAdj i 0
  have hFanC : ∀ j, H.Adj (Sum.inl (ys j)) (Sum.inl (Q.vertex 2)) := by
    intro j
    obtain ⟨i,_,he⟩ := hChoose j
    rw [he]
    simpa [OrderedCoreQuad.faceParents,Equiv.swap_apply_def] using hAdj i 1
  have hFanD : ∀ j, H.Adj (Sum.inl (ys j)) (Sum.inl (Q.vertex 3)) := by
    intro j
    obtain ⟨i,_,he⟩ := hChoose j
    rw [he]
    simpa [OrderedCoreQuad.faceParents,Equiv.swap_apply_def] using hAdj i 2
  have hReplaceAdj : ∀ i : Fin 4, i≠1 → H.Adj (Sum.inl (ys 1)) (Sum.inl (Q.vertex i)) := by
    intro i hi
    fin_cases i
    · exact hFanA 1
    · exact False.elim (hi rfl)
    · exact hFanC 1
    · exact hFanD 1
  let Q₁ := Q.replace K₁ hOld 1 (ys 1) (hYsX 1) (hYsProj 1) hReplaceAdj
  have hQ₁Layer : ∀ i, Q₁.layer i=Q.layer i := by
    intro i
    by_cases hi : i=1
    · subst i; exact hYsProj 1
    · simp [Q₁,OrderedCoreQuad.replace,OrderedCoreQuad.layer,hi]
  have hHeavy₁ : 2≤D.width ⟨min (Q₁.layer a) (Q₁.layer b),max (Q₁.layer a) (Q₁.layer b)⟩ := by
    simpa only [hQ₁Layer] using hHeavy
  obtain ⟨K₂,children₂,_,hfresh₂,hOld₂,hChild₂X,hAdj₂,hProj₂⟩ :=
    D.ordered_quad_middle_batch J c₀ hconn K₁ hdepth Q₁ 2 ⟨by decide,by decide⟩ a b hab hHeavy₁
  let x := children₂ 0
  have hxC : D.project (Sum.inl x)=Q.layer 2 := (hProj₂ 0).trans (hQ₁Layer 2)
  have hxFresh : Sum.inl x∉K₁.vertices := hfresh₂ 0
  have hCentral : H.Adj (Sum.inl x) (Sum.inl (ys 1)) := by
    simpa [Q₁,OrderedCoreQuad.replace,OrderedCoreQuad.faceParents,Equiv.swap_apply_def] using hAdj₂ 0 0
  let pair : Fin 2 → P ⊕ C := ![Sum.inl x,Sum.inl (Q.vertex 2)]
  have hPairInj : Function.Injective pair := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · change (Sum.inl x : P ⊕ C)=Sum.inl (Q.vertex 2) at he
      exact False.elim (hxFresh (he.symm ▸ hOld (Q.image 2)))
    · change (Sum.inl (Q.vertex 2) : P ⊕ C)=Sum.inl x at he
      exact False.elim (hxFresh (he ▸ hOld (Q.image 2)))
    · rfl
  have hPairC : ∀ i, D.project (pair i)=Q.layer 2 := by
    intro i
    fin_cases i
    · exact hxC
    · rfl
  have hOldFan : ∀ i : Fin 2, i≠0 → ∀ j, H.Adj (pair i) (Sum.inl (ys j)) := by
    intro i hi j
    fin_cases i
    · exact False.elim (hi rfl)
    · exact (hFanC j).symm
  have hBC : Q.layer 1<Q.layer 2 := Q.ordered (by decide)
  have hw := D.central_fan_width pair (fun j => Sum.inl (ys j)) hPairC hYsProj (Ne.symm hBC.ne)
    hPairInj hys hOldFan hCentral
  refine ⟨K₂,hOld.trans hOld₂,?_⟩
  simpa only [Nat.min_eq_right hBC.le,Nat.max_eq_left hBC.le] using hw

end FullQueue.NormalizedSample
