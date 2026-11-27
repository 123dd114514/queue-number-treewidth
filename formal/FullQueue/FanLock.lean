import FullQueue.ThirdProjectBarrier
import FullQueue.MatchingWidth
import Mathlib.Data.Fin.Tuple.Basic

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem fan_lock {r A B diag : Nat} (hr : 0 < r)
    (parents : Fin r → P) (ys : Fin (2*r+1) → P)
    (hparents : Function.Injective parents)
    (hA : ∀ i, D.project (Sum.inl (parents i)) = A)
    (hB : ∀ j, D.project (Sum.inl (ys j)) = B) (hAB : A ≠ B)
    (hfan : ∀ i j, H.Adj (Sum.inl (parents i)) (Sum.inl (ys j)))
    (hys : StrictMono (fun j => D.rolePos (Sum.inl (ys j))))
    (hCross : r ≤ D.width ⟨min A B,max A B⟩) (hDiag : diag ≤ D.width ⟨A,A⟩)
    (hq : q ≤ 4) (hcost : q < r+diag+1)
    (x : P) (hfresh : x ∉ Set.range parents)
    (hxa : H.Adj (Sum.inl x) (Sum.inl (parents ⟨0,hr⟩)))
    (hxy : H.Adj (Sum.inl x) (Sum.inl (ys ⟨r,by omega⟩))) :
    D.project (Sum.inl x) = B := by
  classical
  have hPrivA : D.NoPublicProject A := by
    simpa only [hA ⟨0,hr⟩] using D.private_project (parents ⟨0,hr⟩)
  have hPrivB : D.NoPublicProject B := by
    simpa only [hB ⟨r,by omega⟩] using D.private_project (ys ⟨r,by omega⟩)
  by_cases hxA : D.project (Sum.inl x) = A
  · let u : Fin (r+1) → P ⊕ C := Fin.cons (Sum.inl x) (fun i => Sum.inl (parents i))
    have hnot : (Sum.inl x : P ⊕ C) ∉ Set.range (fun i => Sum.inl (parents i)) := by
      rintro ⟨i,hi⟩
      exact hfresh ⟨i,Sum.inl.inj hi⟩
    have hu : Function.Injective u := Fin.cons_injective_of_injective hnot
      (fun i j h => hparents (Sum.inl.inj h))
    have huA : ∀ i, D.project (u i) = A := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hxA
      · exact hA j
    have hOldFan : ∀ i : Fin (r+1), i ≠ 0 → ∀ j, H.Adj (u i) (Sum.inl (ys j)) := by
      intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro h; exact False.elim (h rfl)
      · intro _ j; exact hfan a j
    have hWide := D.central_fan_width u (fun j => Sum.inl (ys j)) huA hB hAB hu hys hOldFan hxy
    have hSum := D.cross_diagonal_cost A B hPrivA hAB
    omega
  by_cases hxB : D.project (Sum.inl x) = B
  · exact hxB
  · have hAE : 1 ≤ D.width ⟨min A (D.project (Sum.inl x)),max A (D.project (Sum.inl x))⟩ := by
      have h := D.edge_positive_width hxa.symm
      simpa only [hA ⟨0,hr⟩] using h
    have hBE : 1 ≤ D.width ⟨min B (D.project (Sum.inl x)),max B (D.project (Sum.inl x))⟩ := by
      have h := D.edge_positive_width hxy.symm
      simpa only [hB ⟨r,by omega⟩] using h
    exact False.elim (D.third_project_barrier A B (D.project (Sum.inl x)) r diag
      hAB hxA hxB hPrivA hPrivB (D.private_project x) hCross hDiag hAE hBE hq hcost)

end FullQueue.NormalizedSample
