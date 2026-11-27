import FullQueue.NoTwoProjectClique

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- Two private vertices in one project cannot lie in a private triangle in
an early induced core. Two face batches suffice, preserving all later reserve. -/
theorem no_private_two_plus_one_triangle (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots depth)
    (hdepth : independenceBaseBudget J+2≤depth)
    (p q r : P) (hpX : Sum.inl p∈K.vertices) (hqX : Sum.inl q∈K.vertices) (hrX : Sum.inl r∈K.vertices)
    (hpq : H.Adj (Sum.inl p) (Sum.inl q)) (hpr : H.Adj (Sum.inl p) (Sum.inl r))
    (hqr : H.Adj (Sum.inl q) (Sum.inl r))
    (M R : Nat) (hMR : M≠R) (hpM : D.project (Sum.inl p)=M) (hqM : D.project (Sum.inl q)=M)
    (hrR : D.project (Sum.inl r)=R) : False := by
  classical
  let K₀ := K.shorten hdepth
  have hBase : independenceBaseBudget J=J.size+max (J.size+1) 8+3 := rfl
  have hM : D.NoPublicProject M := by simpa only [hpM] using D.private_project p
  have hR : D.NoPublicProject R := by simpa only [hrR] using D.private_project r
  let target := triangleEmbedding H (Sum.inl p) (Sum.inl q) (Sum.inl r) hpq hpr hqr
  have hTargetX : ∀ i, target i∈K₀.vertices := by intro i; fin_cases i <;> assumption
  have hClique := triple_clique_family H (Sum.inl p) (Sum.inl q) (Sum.inl r) hpq hpr hqr
  have hTargetProj : ∀ i, D.project (target i)=M ∨ D.project (target i)=R := by
    intro i
    fin_cases i
    · exact Or.inl hpM
    · exact Or.inl hqM
    · exact Or.inr hrR
  obtain ⟨K₁,children,hinj,hfresh,hOld,hChildX,hAdj⟩ := D.private_core_face_step K₀ target hTargetX hClique
    (by simp [target,triangleEmbedding,publicRoots])
  have hNoInside : ∀ i, ¬ (D.project (Sum.inl (children i))=M ∨ D.project (Sum.inl (children i))=R) := by
    intro i hi
    exact D.no_two_project_core_face_child J c₀ hconn K₁ (by omega) M R hM hR target
      (fun j => hOld (hTargetX j)) hClique hTargetProj (Sum.inl (children i)) (hChildX i) (hAdj i) hi
  have hOutside : ∀ i, D.project (Sum.inl (children i))≠D.project (Sum.inl p) := by
    intro i hi
    exact hNoInside i (Or.inl (hi.trans hpM))
  obtain ⟨E,hE,hEM,I,hI,hFiber⟩ := D.many_children_same_project p children (by decide)
    (fun i => (hAdj i 0).symm) hOutside 1 (by decide)
  have hME : M≠E := by intro he; exact hEM (he.symm.trans hpM.symm)
  obtain ⟨ys,hys,hChoose⟩ := D.ordered_children (m := 2) children hinj I (by omega)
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
  let pair : Fin 2 → P := ![p,q]
  have hPair : Function.Injective pair := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hpq.ne (congrArg Sum.inl he))
    · exact False.elim (hpq.ne (congrArg Sum.inl he.symm))
    · rfl
  have hPairM : ∀ j, D.project (Sum.inl (pair j))=M := by intro j; fin_cases j <;> assumption
  have hPairX : ∀ j, Sum.inl (pair j)∈K₁.vertices := by
    intro j
    fin_cases j
    · exact hOld hpX
    · exact hOld hqX
  have hFan : ∀ i j, H.Adj (Sum.inl (pair i)) (Sum.inl (ys j)) := by
    intro i j
    obtain ⟨a,_,he⟩ := hChoose j
    rw [he]
    fin_cases i
    · exact (hAdj a 0).symm
    · exact (hAdj a 1).symm
  have hYsInj : Function.Injective (fun j => (Sum.inl (ys j) : P ⊕ C)) := by
    intro i j he
    exact hys.injective (congrArg D.rolePos he)
  have hHeavy : 2≤D.width ⟨min M E,max M E⟩ := D.complete_bipartite_width
    (fun i => Sum.inl (pair i)) (fun j => Sum.inl (ys j)) hPairM hYsE hME
    (fun _ _ he => hPair (Sum.inl.inj he)) hYsInj hFan
  let target₂ := triangleEmbedding H (Sum.inl p) (Sum.inl q) (Sum.inl (ys 0)) hpq (hFan 0 0) (hFan 1 0)
  have hTarget₂X : ∀ i, target₂ i∈K₁.vertices := by
    intro i
    fin_cases i
    · exact hOld hpX
    · exact hOld hqX
    · exact hYsX 0
  have hClique₂ := triple_clique_family H (Sum.inl p) (Sum.inl q) (Sum.inl (ys 0)) hpq (hFan 0 0) (hFan 1 0)
  obtain ⟨K₂,children₂,hinj₂,hfresh₂,hOld₂,hChild₂X,hAdj₂⟩ :=
    D.private_core_face_step K₁ target₂ hTarget₂X hClique₂
      (by simp [target₂,triangleEmbedding,publicRoots])
  have hFan₂ : ∀ i j, H.Adj (Sum.inl (pair i)) (Sum.inl (children₂ j)) := by
    intro i j
    fin_cases i
    · exact (hAdj₂ j 0).symm
    · exact (hAdj₂ j 1).symm
  obtain ⟨j,hj⟩ := D.double_layer_batch_hits_minor J c₀ hconn K₁.vertices K₂.vertices hOld₂ K₁.roots_subset
    (reserve_shorten (by omega) K₂.reserve) M E hME pair (ys 0) children₂ hPair hinj₂ hPairX (hYsX 0)
    hChild₂X hfresh₂ hPairM (hYsE 0) hpq (fun i => hFan i 0) hFan₂ (fun i => (hAdj₂ i 2).symm) hHeavy
  have hProj₂ : ∀ i, D.project (target₂ i)=M ∨ D.project (target₂ i)=E := by
    intro i
    fin_cases i
    · exact Or.inl hpM
    · exact Or.inl hqM
    · exact Or.inr (hYsE 0)
  exact D.no_two_project_core_face_child J c₀ hconn K₂ (le_refl _) M E hM hE target₂
    (fun i => hOld₂ (hTarget₂X i)) hClique₂ hProj₂ (Sum.inl (children₂ j)) (hChild₂X j) (hAdj₂ j) (Or.inr hj)

end FullQueue.NormalizedSample
