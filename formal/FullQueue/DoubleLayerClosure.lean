import FullQueue.ThreeLayerTrap
import FullQueue.IncidentCost

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

/-- A 2+1 face across a heavy pair has a child in its minority project.
Later vertices are used only inside the contradiction proof; no assumptions
about independence of those vertices are needed. -/
theorem double_layer_batch_hits_minor (J : FourSeed) (c₀ : C) (hconn : H.Connected)
    (X B : Finset (P ⊕ C)) (hXB : X ⊆ B) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 3 H D.publicRoots (max (J.size+1) 8+2) B)
    (M R : Nat) (hMRne : M ≠ R)
    (parents : Fin 2 → P) (r : P) (children : Fin 49 → P)
    (hparents : Function.Injective parents) (hchildren : Function.Injective children)
    (hParentsX : ∀ i, Sum.inl (parents i) ∈ X) (hrX : Sum.inl r ∈ X)
    (hChildB : ∀ i, Sum.inl (children i) ∈ B)
    (hfresh : ∀ i, Sum.inl (children i) ∉ X)
    (hM : ∀ i, D.project (Sum.inl (parents i))=M) (hR : D.project (Sum.inl r)=R)
    (hpq : H.Adj (Sum.inl (parents 0)) (Sum.inl (parents 1)))
    (hpr : ∀ i, H.Adj (Sum.inl (parents i)) (Sum.inl r))
    (hfan : ∀ i j, H.Adj (Sum.inl (parents i)) (Sum.inl (children j)))
    (hrfan : ∀ j, H.Adj (Sum.inl r) (Sum.inl (children j)))
    (hMR : 2 ≤ D.width ⟨min M R,max M R⟩) :
    ∃ i, D.project (Sum.inl (children i))=R := by
  classical
  have hRootB := hroots.trans hXB
  have hNoM : ∀ j, D.project (Sum.inl (children j)) ≠ M := by
    intro j hj
    let triangle : Fin 3 → P := ![parents 0,parents 1,children j]
    have hTriClique : ∀ a b, a ≠ b → H.Adj (Sum.inl (triangle a)) (Sum.inl (triangle b)) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · exact hpq
      · exact hfan 0 j
      · exact hpq.symm
      · exact False.elim (hab rfl)
      · exact hfan 1 j
      · exact (hfan 0 j).symm
      · exact (hfan 1 j).symm
      · exact False.elim (hab rfl)
    have hTriInj : Function.Injective triangle := by
      intro a b he
      by_contra hn
      exact (hTriClique a b hn).ne (congrArg Sum.inl he)
    have hTriB : ∀ a, Sum.inl (triangle a) ∈ B := by
      intro a
      fin_cases a
      · exact hXB (hParentsX 0)
      · exact hXB (hParentsX 1)
      · exact hChildB j
    have hTriM : ∀ a, D.project (Sum.inl (triangle a))=M := by
      intro a
      fin_cases a
      · exact hM 0
      · exact hM 1
      · exact hj
    exact D.no_monochromatic_triangle J c₀ hconn B hRootB
      (reserve_shorten (by omega) hreserve) triangle hTriInj hTriB hTriClique M hTriM
  by_contra hn
  have hNoR : ∀ i, D.project (Sum.inl (children i)) ≠ R := by
    intro i hi
    exact hn ⟨i,hi⟩
  have hOutside : ∀ i, D.project (Sum.inl (children i)) ≠ D.project (Sum.inl (parents 0)) := by
    simpa only [hM 0] using hNoM
  obtain ⟨E,hE,hEM,I,hI,hFiber⟩ := D.many_children_same_project (parents 0) children (by decide)
    (hfan 0) hOutside 4 (by decide)
  have hEMne : E ≠ M := by simpa only [hM 0] using hEM
  obtain ⟨ys,hys,hChoose⟩ := D.ordered_children (m := 5) children hchildren I (by omega)
  have hYsE : ∀ i, D.project (Sum.inl (ys i))=E := by
    intro i
    obtain ⟨j,hj,he⟩ := hChoose i
    rw [he]
    exact hFiber j hj
  have hERne : E ≠ R := by
    intro he
    obtain ⟨j,hj,_⟩ := hChoose 0
    exact hNoR j ((hFiber j hj).trans he)
  have hYsB : ∀ i, Sum.inl (ys i) ∈ B := by
    intro i
    obtain ⟨j,_,he⟩ := hChoose i
    rw [he]
    exact hChildB j
  have hYsFan : ∀ i j, H.Adj (Sum.inl (parents i)) (Sum.inl (ys j)) := by
    intro i j
    obtain ⟨a,_,he⟩ := hChoose j
    rw [he]
    exact hfan i a
  have hYsRFan : ∀ j, H.Adj (Sum.inl r) (Sum.inl (ys j)) := by
    intro j
    obtain ⟨a,_,he⟩ := hChoose j
    rw [he]
    exact hrfan a
  have hEMwide : 2 ≤ D.width ⟨min M E,max M E⟩ := by
    let cast : Fin 2 → Fin 5 := Fin.castLE (by decide)
    have hi : Function.Injective (fun i : Fin 2 => (Sum.inl (ys (cast i)) : P ⊕ C)) := by
      intro i j h
      exact Fin.castLE_injective (by decide) (hys.injective (congrArg D.rolePos h))
    exact D.complete_bipartite_width (fun i => Sum.inl (parents i))
      (fun i => Sum.inl (ys (cast i))) hM (fun i => hYsE _) hEMne.symm
      (fun _ _ h => hparents (Sum.inl.inj h)) hi (fun i j => hYsFan i (cast j))
  have hdiag : 1 ≤ D.width ⟨M,M⟩ := by
    simpa only [hM 0,hM 1,Nat.min_self,Nat.max_self] using D.edge_positive_width hpq
  have hpM : D.NoPublicProject M := by simpa only [hM 0] using D.private_project (parents 0)
  have hpR : D.NoPublicProject R := by simpa only [hR] using D.private_project r
  have hOpposite : (E<M ∧ M<R) ∨ (R<M ∧ M<E) := by
    by_contra hnot
    have hside : (M<E ∧ M<R) ∨ (E<M ∧ R<M) := by omega
    have hc := D.incident_same_side_cost M E R (by decide) hE hpM hpR hERne hside
    omega
  exact D.no_three_layer_fan J c₀ hconn B hRootB hreserve E M R hOpposite parents r ys
    hparents (fun i => hXB (hParentsX i)) (hXB hrX) hYsB hM hR hYsE hys hpq hpr hYsFan hYsRFan hMR

end FullQueue.NormalizedSample
