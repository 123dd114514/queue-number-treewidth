import FullQueue.ProjectRule
import FullQueue.FanFrame
import FullQueue.ProjectBoundary

namespace FullQueue.NormalizedSample

variable {P C : Type} [Fintype C] {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 2} (D : NormalizedSample H L)

/-- An unconditional two-queue normalization step. The fan obstruction is proved
in this project, so this theorem does not depend on the four-rainbow seed. -/
theorem two_queue_private_edge_separates (c₀ : C) (hconn : H.Connected)
    (X : Finset (P ⊕ C)) (hroots : D.publicRoots ⊆ X)
    (hreserve : HasReserve 2 H D.publicRoots 8 X)
    (u v : P) (huX : Sum.inl u ∈ X) (hvX : Sum.inl v ∈ X)
    (hadj : H.Adj (Sum.inl u) (Sum.inl v)) :
    D.project (Sum.inl u) ≠ D.project (Sum.inl v) := by
  classical
  intro hEq
  let A := D.project (Sum.inl u)
  have hprivate : D.NoPublicProject A := D.private_project u
  have hdiag : 1 ≤ D.width ⟨A,A⟩ := by
    have h := D.edge_positive_width hadj
    simpa only [← hEq,Nat.min_self,Nat.max_self] using h
  let froot : Fin 2 → P ⊕ C := ![Sum.inl u,Sum.inl v]
  have hrootinj : Function.Injective froot := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hadj.ne h)
    · exact False.elim (hadj.ne h.symm)
    · rfl
  let target : Fin 2 ↪ P ⊕ C := ⟨froot,hrootinj⟩
  have hclique : ∀ i j, i ≠ j → H.Adj (target i) (target j) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact False.elim (h rfl)
    · exact hadj
    · exact hadj.symm
    · exact False.elim (h rfl)
  have hX : ∀ i, target i ∈ X := by
    intro i
    fin_cases i
    · exact huX
    · exact hvX
  have hproj : ∀ i, D.project (target i) = A := by
    intro i
    fin_cases i
    · rfl
    · exact hEq.symm
  have hRes : HasReserve 2 H D.publicRoots (Fintype.card (Option (Fin 7))+0) X := by simpa using hreserve
  obtain ⟨B,f,_,_,hedges,hf⟩ := D.frame_in_project fanFrame (diag := 1) (tail := 0)
    (by decide) hprivate hdiag (by decide) (by decide) (by decide)
    X hroots hRes target hclique hX hproj
  obtain ⟨es,hr,hlen⟩ := forced_rainbow_of_no_layout fanFrame.graph (D.rolePos ∘ f) 1
    fanFrame_no_one_queue (D.rolePos_injective.comp f.injective)
  have hmapped := rainbow_map f D.rolePos es (fun {a b} h => hedges a b h) hr
  have hcell : D.CellRainbow ⟨A,A⟩ (es.map (fun e => (f e.1,f e.2))) := by
    refine ⟨hmapped,?_⟩
    intro e he
    obtain ⟨e',_,rfl⟩ := List.mem_map.mp he
    exact ⟨(hf e'.1).1,(hf e'.2).1⟩
  have hw := D.length_le_width hcell
  simp only [List.length_map,hlen] at hw
  have hp := D.diagonal_protected u c₀ (hconn _ _)
  change D.width ⟨A,A⟩ + 1 ≤ 2 at hp
  omega

end FullQueue.NormalizedSample
