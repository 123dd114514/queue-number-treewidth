import FullQueue.LeftExit

namespace FullQueue

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} {D : NormalizedSample H L}

namespace OrderedCoreQuad

def prepend {depth depth' : Nat} {K : CoreState 3 H D.publicRoots depth}
    (Q : OrderedCoreQuad D K) (K' : CoreState 3 H D.publicRoots depth') (hOld : K.vertices⊆K'.vertices)
    (f : P) (hfX : Sum.inl f∈K'.vertices) (hf : D.project (Sum.inl f)<Q.layer 0)
    (hfA : H.Adj (Sum.inl f) (Sum.inl (Q.vertex 0)))
    (hfB : H.Adj (Sum.inl f) (Sum.inl (Q.vertex 1)))
    (hfC : H.Adj (Sum.inl f) (Sum.inl (Q.vertex 2))) : OrderedCoreQuad D K' where
  vertex := ![f,Q.vertex 0,Q.vertex 1,Q.vertex 2]
  ordered := by
    have hAB : D.project (Sum.inl (Q.vertex 0))<D.project (Sum.inl (Q.vertex 1)) := Q.ordered (by decide)
    have hBC : D.project (Sum.inl (Q.vertex 1))<D.project (Sum.inl (Q.vertex 2)) := Q.ordered (by decide)
    change D.project (Sum.inl f)<D.project (Sum.inl (Q.vertex 0)) at hf
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp only [Matrix.cons_val_zero',Matrix.cons_val_succ'] <;> omega
  image := by
    intro i
    fin_cases i
    · exact hfX
    · exact hOld (Q.image 0)
    · exact hOld (Q.image 1)
    · exact hOld (Q.image 2)
  clique := by
    have hOldClique := triple_clique_family (H.comap Sum.inl) (Q.vertex 0) (Q.vertex 1) (Q.vertex 2)
      (Q.clique 0 1 (by decide)) (Q.clique 0 2 (by decide)) (Q.clique 1 2 (by decide))
    have hNew : ∀ i : Fin 3, H.Adj (Sum.inl f) (Sum.inl (![Q.vertex 0,Q.vertex 1,Q.vertex 2] i)) := by
      intro i
      fin_cases i <;> assumption
    exact cons_clique_family (H.comap Sum.inl) ![Q.vertex 0,Q.vertex 1,Q.vertex 2] f hOldClique hNew

end OrderedCoreQuad

namespace NormalizedSample

variable (D)

theorem quad_right_exit_of_independence {depth : Nat} {K : CoreState 3 H D.publicRoots depth}
    (Q : OrderedCoreQuad D K) (hHeavy : 2≤D.width ⟨Q.layer 1,Q.layer 2⟩)
    (x : P) (hNe : ∀ i : Fin 4, i≠3 → D.project (Sum.inl x)≠Q.layer i)
    (hAdj : ∀ i : Fin 4, i≠3 → H.Adj (Sum.inl x) (Sum.inl (Q.vertex i))) :
    D.project (Sum.inl x)=Q.layer 3 ∨ D.project (Sum.inl x)<Q.layer 0 := by
  by_cases hD : D.project (Sum.inl x)=Q.layer 3
  · exact Or.inl hD
  · right
    apply Classical.byContradiction
    intro hn
    have hNew : ∀ i, D.project (Sum.inl x)≠Q.layer i := by
      intro i
      by_cases hi : i=3
      · simpa only [hi] using hD
      · exact hNe i hi
    have hLow : Q.layer 0<D.project (Sum.inl x) := by have he := hNew 0; omega
    have hBC : Q.layer 1<Q.layer 2 := Q.ordered (by decide)
    apply D.quad_new_project_forbidden Q.vertex Q.ordered.injective Q.clique 3 1 2
      (by decide) (by decide) (by decide) ?_ x hNew hAdj
      (Or.inl ⟨0,Q.ordered (by decide),hLow⟩)
    change 2≤D.width ⟨min (Q.layer 1) (Q.layer 2),max (Q.layer 1) (Q.layer 2)⟩
    simpa only [Nat.min_eq_left hBC.le,Nat.max_eq_right hBC.le] using hHeavy

theorem quad_left_exit_of_independence {depth : Nat} {K : CoreState 3 H D.publicRoots depth}
    (Q : OrderedCoreQuad D K) (hHeavy : 2≤D.width ⟨Q.layer 2,Q.layer 3⟩)
    (x : P) (hNe : ∀ i : Fin 4, i≠0 → D.project (Sum.inl x)≠Q.layer i)
    (hAdj : ∀ i : Fin 4, i≠0 → H.Adj (Sum.inl x) (Sum.inl (Q.vertex i))) :
    D.project (Sum.inl x)=Q.layer 0 ∨ Q.layer 3<D.project (Sum.inl x) := by
  by_cases hF : D.project (Sum.inl x)=Q.layer 0
  · exact Or.inl hF
  · right
    apply Classical.byContradiction
    intro hn
    have hNew : ∀ i, D.project (Sum.inl x)≠Q.layer i := by
      intro i
      by_cases hi : i=0
      · simpa only [hi] using hF
      · exact hNe i hi
    have hHigh : D.project (Sum.inl x)<Q.layer 3 := by have he := hNew 3; omega
    have hBC : Q.layer 2<Q.layer 3 := Q.ordered (by decide)
    apply D.quad_new_project_forbidden Q.vertex Q.ordered.injective Q.clique 0 2 3
      (by decide) (by decide) (by decide) ?_ x hNew hAdj
      (Or.inr ⟨3,Q.ordered (by decide),hHigh⟩)
    change 2≤D.width ⟨min (Q.layer 2) (Q.layer 3),max (Q.layer 2) (Q.layer 3)⟩
    simpa only [Nat.min_eq_left hBC.le,Nat.max_eq_right hBC.le] using hHeavy

end NormalizedSample
end FullQueue
