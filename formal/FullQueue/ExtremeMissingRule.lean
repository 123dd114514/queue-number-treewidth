import FullQueue.DisjointMissingRule
import FullQueue.OrderedCoreQuad

namespace FullQueue.NormalizedSample

variable {P C : Type} {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem quad_new_project_forbidden (quad : Fin 4 → P)
    (hProjInj : Function.Injective (fun i => D.project (Sum.inl (quad i))))
    (hClique : ∀ i j, i≠j → H.Adj (Sum.inl (quad i)) (Sum.inl (quad j)))
    (m a b : Fin 4) (hab : a≠b) (hma : m≠a) (hmb : m≠b)
    (hHeavy : 2≤D.width ⟨min (D.project (Sum.inl (quad a))) (D.project (Sum.inl (quad b))),
      max (D.project (Sum.inl (quad a))) (D.project (Sum.inl (quad b)))⟩)
    (x : P) (hNew : ∀ i, D.project (Sum.inl x)≠D.project (Sum.inl (quad i)))
    (hAdj : ∀ i, i≠m → H.Adj (Sum.inl x) (Sum.inl (quad i)))
    (hBoundary : (∃ i, D.project (Sum.inl (quad i))<D.project (Sum.inl (quad m)) ∧
      D.project (Sum.inl (quad i))<D.project (Sum.inl x)) ∨
      (∃ j, D.project (Sum.inl (quad m))<D.project (Sum.inl (quad j)) ∧
        D.project (Sum.inl x)<D.project (Sum.inl (quad j)))) : False := by
  classical
  let five : Fin 5 → P := Fin.cons x quad
  have hFiveInj : Function.Injective (fun i => D.project (Sum.inl (five i))) := by
    have hnot : D.project (Sum.inl x)∉Set.range (fun i => D.project (Sum.inl (quad i))) := by
      rintro ⟨i,hi⟩
      exact hNew i hi.symm
    have hfun : (fun i => D.project (Sum.inl (five i)))=
        Fin.cons (D.project (Sum.inl x)) (fun i => D.project (Sum.inl (quad i))) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [hfun]
    exact Fin.cons_injective_of_injective hnot hProjInj
  have hEdges : ∀ i j : Fin 5, i≠j → ¬ ((i=m.succ ∧ j=0) ∨ (i=0 ∧ j=m.succ)) →
      H.Adj (Sum.inl (five i)) (Sum.inl (five j)) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hn _; exact False.elim (hn rfl)
      · intro _ hmiss
        by_cases hj : j=m
        · subst j; exact False.elim (hmiss (Or.inr ⟨rfl,rfl⟩))
        · exact hAdj j hj
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _ hmiss
        by_cases hi : i=m
        · subst i; exact False.elim (hmiss (Or.inl ⟨rfl,rfl⟩))
        · exact (hAdj i hi).symm
      · intro hn _
        exact hClique i j (fun he => hn (congrArg Fin.succ he))
  have hFiveBoundary : (∃ i, D.project (Sum.inl (five i))<D.project (Sum.inl (five m.succ)) ∧
      D.project (Sum.inl (five i))<D.project (Sum.inl (five 0))) ∨
      (∃ j, D.project (Sum.inl (five m.succ))<D.project (Sum.inl (five j)) ∧
        D.project (Sum.inl (five 0))<D.project (Sum.inl (five j))) := by
    rcases hBoundary with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨i.succ,hi⟩
    · exact Or.inr ⟨j.succ,hj⟩
  exact D.five_project_disjoint_missing five hFiveInj m.succ 0 a.succ b.succ
    (fun he => hab (Fin.succ_inj.mp he)) (Fin.succ_ne_zero m).symm
    (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm
    (fun he => hma (Fin.succ_inj.mp he)) (fun he => hmb (Fin.succ_inj.mp he)) hFiveBoundary hEdges hHeavy

end FullQueue.NormalizedSample

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem quad_middle_right_light {depth : Nat} {K : CoreState 3 H D.publicRoots depth}
    (Q : OrderedCoreQuad D K) (hHeavy : 2≤D.width ⟨Q.layer 1,Q.layer 2⟩) :
    D.width ⟨Q.layer 1,Q.layer 3⟩≤1 := by
  have h₀₁ : Q.layer 0<Q.layer 1 := Q.ordered (by decide : (0 : Fin 4)<1)
  have h₁₂ : Q.layer 1<Q.layer 2 := Q.ordered (by decide : (1 : Fin 4)<2)
  have h₂₃ : Q.layer 2<Q.layer 3 := Q.ordered (by decide : (2 : Fin 4)<3)
  have h₀₃ : Q.layer 0<Q.layer 3 := Q.ordered (by decide)
  have hPos : 1≤D.width ⟨Q.layer 0,Q.layer 3⟩ := by
    have hh := D.edge_positive_width (Q.clique 0 3 (by decide))
    change 1≤D.width ⟨min (Q.layer 0) (Q.layer 3),max (Q.layer 0) (Q.layer 3)⟩ at hh
    simpa only [Nat.min_eq_left h₀₃.le,Nat.max_eq_right h₀₃.le] using hh
  have hcost := D.three_private_cell_cost ⟨Q.layer 0,Q.layer 3⟩ ⟨Q.layer 1,Q.layer 3⟩
    ⟨Q.layer 1,Q.layer 2⟩ (by decide)
    ⟨D.private_project (Q.vertex 0),D.private_project (Q.vertex 3)⟩
    ⟨D.private_project (Q.vertex 1),D.private_project (Q.vertex 3)⟩
    ⟨D.private_project (Q.vertex 1),D.private_project (Q.vertex 2)⟩
    ⟨h₀₁.le,le_refl _⟩ ⟨le_refl _,h₂₃.le⟩
    (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
    (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
    (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
  omega

end FullQueue.NormalizedSample
