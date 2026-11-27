import FullQueue.MiddleMissingRule
import FullQueue.NoTwoProjectClique

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- An omitted interior project of a heavy private K4 contains every fresh
child of the complementary face. The induced core and its reserve survive. -/
theorem forced_middle_core_face (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    {depth : Nat} (K : CoreState 3 H D.publicRoots (depth+1))
    (hdepth : independenceBaseBudget J+3≤depth)
    (omitted : P) (parents : Fin 3 ↪ P)
    (hOldX : Sum.inl omitted∈K.vertices) (hParentsX : ∀ i, Sum.inl (parents i)∈K.vertices)
    (hClique : ∀ i j : Fin 4, i≠j →
      H.Adj (Sum.inl ((Fin.cons omitted parents : Fin 4 → P) i))
        (Sum.inl ((Fin.cons omitted parents : Fin 4 → P) j)))
    (hInterior : (∃ i, D.project (Sum.inl (parents i))<D.project (Sum.inl omitted)) ∧
      (∃ j, D.project (Sum.inl omitted)<D.project (Sum.inl (parents j))))
    (a b : Fin 4) (hab : a≠b)
    (hHeavy : 2≤D.width
      ⟨min (D.project (Sum.inl ((Fin.cons omitted parents : Fin 4 → P) a)))
          (D.project (Sum.inl ((Fin.cons omitted parents : Fin 4 → P) b))),
       max (D.project (Sum.inl ((Fin.cons omitted parents : Fin 4 → P) a)))
          (D.project (Sum.inl ((Fin.cons omitted parents : Fin 4 → P) b)))⟩) :
    ∃ K' : CoreState 3 H D.publicRoots depth, ∃ children : Fin 49 → P,
      Function.Injective children ∧ (∀ i, Sum.inl (children i)∉K.vertices) ∧
      K.vertices⊆K'.vertices ∧ (∀ i, Sum.inl (children i)∈K'.vertices) ∧
      (∀ i j, H.Adj (Sum.inl (children i)) (Sum.inl (parents j))) ∧
      ∀ i, D.project (Sum.inl (children i))=D.project (Sum.inl omitted) := by
  classical
  let quad : Fin 4 → P := Fin.cons omitted parents
  let target : Fin 3 ↪ P ⊕ C := parents.trans Function.Embedding.inl
  have hFaceClique : ∀ i j, i≠j → H.Adj (target i) (target j) := by
    intro i j hij
    exact hClique i.succ j.succ (fun he => hij (Fin.succ_inj.mp he))
  obtain ⟨K',children,hinj,hfresh,hOld,hChildX,hAdj⟩ := D.private_core_face_step K target hParentsX hFaceClique
    (by simp [target,publicRoots])
  have hQuadX : ∀ i, Sum.inl (quad i)∈K.vertices := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hOldX
    · exact hParentsX j
  have hProjInj : Function.Injective (fun i => D.project (Sum.inl (quad i))) := by
    intro i j he
    apply Classical.byContradiction
    intro hn
    exact D.core_private_edge_separates J c₀ hconn K (by omega) (quad i) (quad j)
      (hQuadX i) (hQuadX j) (hClique i j hn) he
  refine ⟨K',children,hinj,hfresh,hOld,hChildX,hAdj,?_⟩
  intro z
  apply Classical.byContradiction
  intro hz
  have hChildNe : ∀ i, D.project (Sum.inl (children z))≠D.project (Sum.inl (parents i)) := by
    intro i he
    exact D.core_private_edge_separates J c₀ hconn K' hdepth (children z) (parents i)
      (hChildX z) (hOld (hParentsX i)) (hAdj z i) he
  let five : Fin 5 → P := Fin.cons (children z) quad
  have hFiveInj : Function.Injective (fun i => D.project (Sum.inl (five i))) := by
    have hnot : D.project (Sum.inl (children z))∉Set.range (fun i => D.project (Sum.inl (quad i))) := by
      rintro ⟨i,hi⟩
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi; exact hz hi.symm
      · intro hi; exact hChildNe j hi.symm
    have hfun : (fun i => D.project (Sum.inl (five i)))=
        Fin.cons (D.project (Sum.inl (children z))) (fun i => D.project (Sum.inl (quad i))) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [hfun]
    exact Fin.cons_injective_of_injective hnot hProjInj
  have hFiveEdges : ∀ i j : Fin 5, i≠j → ¬ ((i=1 ∧ j=0) ∨ (i=0 ∧ j=1)) →
      H.Adj (Sum.inl (five i)) (Sum.inl (five j)) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hn _; exact False.elim (hn rfl)
      · intro _ hmiss
        revert hmiss
        refine Fin.cases ?_ (fun k => ?_) j
        · intro hmiss; exact False.elim (hmiss (Or.inr ⟨rfl,rfl⟩))
        · intro _; exact hAdj z k
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _ hmiss
        revert hmiss
        refine Fin.cases ?_ (fun k => ?_) i
        · intro hmiss; exact False.elim (hmiss (Or.inl ⟨rfl,rfl⟩))
        · intro _; exact (hAdj z k).symm
      · intro hn _
        exact hClique i j (fun he => hn (congrArg Fin.succ he))
  have hFiveInterior : (∃ i, D.project (Sum.inl (five i))<D.project (Sum.inl (five 1))) ∧
      (∃ j, D.project (Sum.inl (five 1))<D.project (Sum.inl (five j))) := by
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hInterior
    exact ⟨⟨i.succ.succ,hi⟩,⟨j.succ.succ,hj⟩⟩
  exact D.five_project_middle_missing five hFiveInj 1 0 a.succ b.succ
    (fun he => hab (Fin.succ_inj.mp he)) (by decide) (Fin.succ_ne_zero a).symm
    (Fin.succ_ne_zero b).symm hFiveInterior hFiveEdges hHeavy

end FullQueue.NormalizedSample
