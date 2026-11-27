import FullQueue.CellWidth

namespace FullQueue

variable {P C : Type} {n q : Nat} {H J : SimpleGraph (P ⊕ C)}

theorem parallelGraph_mono (hJ : J ≤ H) : ParallelGraph J n ≤ ParallelGraph H n := by
  intro x y h
  cases x <;> cases y
  · exact ⟨h.1,hJ h.2⟩
  · exact hJ h
  · exact hJ h
  · exact hJ h

namespace NormalizedSample

variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

def restrictLayout (_D : NormalizedSample H L) (J : SimpleGraph (P ⊕ C)) (hJ : J ≤ H) :
    QueueLayout (ParallelGraph J n) q :=
  L.restrict (Function.Embedding.refl _) (fun {u v} h => parallelGraph_mono (n := n) hJ h)

/-- Restrict only the edge set, keeping the full sample and its project labels.
This is essential when later saturation vertices become isolated in a prefix view. -/
def restrictGraph (J : SimpleGraph (P ⊕ C)) (hJ : J ≤ H) :
    NormalizedSample J (D.restrictLayout J hJ) where
  copies := D.copies
  sample := D.sample
  pos_eq := D.pos_eq
  with_roots := D.with_roots

theorem restrict_width_le (J : SimpleGraph (P ⊕ C)) (hJ : J ≤ H) (c : QueueAudit.Cell) :
    (D.restrictGraph J hJ).width c ≤ D.width c := by
  obtain ⟨es,hr,hlen⟩ := (D.restrictGraph J hJ).width_attained c
  have hroles : D.CellRainbow c es := by
    refine ⟨⟨?_,hr.1.2⟩,hr.2⟩
    intro e he
    exact ⟨hJ (hr.1.1 e he).1,(hr.1.1 e he).2⟩
  have hh := D.length_le_width hroles
  omega

end NormalizedSample
end FullQueue
