import FullQueue.MiddleHeavyPromotion

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- Attach a forced middle-project leaf to the central point of a three-point
fan. This creates a second real rainbow edge across that pair of projects. -/
theorem central_middle_leaf (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots (depth+1))
    (hdepth : independenceBaseBudget J+3≤depth) (Q : OrderedCoreQuad D K)
    (a b : Fin 4) (hab : a≠b)
    (hHeavy : 2≤D.width ⟨min (Q.layer a) (Q.layer b),max (Q.layer a) (Q.layer b)⟩)
    (m j : Fin 4) (hm : 0<m.val ∧ m.val<3) (hmj : m≠j)
    (k : Fin 3) (hIndex : (Equiv.swap 0 m) k.succ=j)
    (ys : Fin 3 → P) (hys : StrictMono (fun i => D.rolePos (Sum.inl (ys i))))
    (hYsX : ∀ i, Sum.inl (ys i)∈K.vertices) (hYsProj : ∀ i, D.project (Sum.inl (ys i))=Q.layer j)
    (hFan : ∀ l i, i≠j → H.Adj (Sum.inl (ys l)) (Sum.inl (Q.vertex i))) :
    ∃ K' : CoreState 3 H D.publicRoots depth, K.vertices⊆K'.vertices ∧
      2≤D.width ⟨min (Q.layer m) (Q.layer j),max (Q.layer m) (Q.layer j)⟩ := by
  classical
  let Q₁ := Q.replace K (Finset.Subset.refl _) j (ys 1) (hYsX 1) (hYsProj 1) (hFan 1)
  have hQ₁Layer : ∀ i, Q₁.layer i=Q.layer i := by
    intro i
    by_cases hi : i=j
    · subst i
      simpa [Q₁,OrderedCoreQuad.replace,OrderedCoreQuad.layer] using hYsProj 1
    · simp [Q₁,OrderedCoreQuad.replace,OrderedCoreQuad.layer,hi]
  have hHeavy₁ : 2≤D.width ⟨min (Q₁.layer a) (Q₁.layer b),max (Q₁.layer a) (Q₁.layer b)⟩ := by
    simpa only [hQ₁Layer] using hHeavy
  obtain ⟨K',children,_,hFresh,hOld,_,hAdj,hProj⟩ :=
    D.ordered_quad_middle_batch J c₀ hconn K hdepth Q₁ m hm a b hab hHeavy₁
  let x := children 0
  have hxProj : D.project (Sum.inl x)=Q.layer m := (hProj 0).trans (hQ₁Layer m)
  have hxFresh : Sum.inl x∉K.vertices := hFresh 0
  have hCentral : H.Adj (Sum.inl x) (Sum.inl (ys 1)) := by
    have he := hAdj 0 k
    change H.Adj (Sum.inl x) (Sum.inl (Q₁.vertex ((Equiv.swap 0 m) k.succ))) at he
    rw [hIndex] at he
    simpa [Q₁,OrderedCoreQuad.replace] using he
  let pair : Fin 2 → P ⊕ C := ![Sum.inl x,Sum.inl (Q.vertex m)]
  have hPair : Function.Injective pair := by
    intro i l he
    fin_cases i <;> fin_cases l
    · rfl
    · change (Sum.inl x : P ⊕ C)=Sum.inl (Q.vertex m) at he
      exact False.elim (hxFresh (he.symm ▸ Q.image m))
    · change (Sum.inl (Q.vertex m) : P ⊕ C)=Sum.inl x at he
      exact False.elim (hxFresh (he ▸ Q.image m))
    · rfl
  have hPairProj : ∀ i, D.project (pair i)=Q.layer m := by
    intro i
    fin_cases i
    · exact hxProj
    · rfl
  have hOldFan : ∀ i : Fin 2, i≠0 → ∀ l, H.Adj (pair i) (Sum.inl (ys l)) := by
    intro i hi l
    fin_cases i
    · exact False.elim (hi rfl)
    · exact (hFan l m hmj).symm
  have hne : Q.layer m≠Q.layer j := Q.ordered.injective.ne hmj
  exact ⟨K',hOld,D.central_fan_width pair (fun i => Sum.inl (ys i)) hPairProj hYsProj hne
    hPair hys hOldFan hCentral⟩

end FullQueue.NormalizedSample
