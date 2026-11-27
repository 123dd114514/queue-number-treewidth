import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

namespace FullQueue

/-- A three-point two-colour partition has a monochromatic triple or a
specified majority pair and minority point. -/
theorem three_two_colours (col : Fin 3 → Nat) (A B : Nat)
    (hcover : ∀ i, col i=A ∨ col i=B) :
    (∀ i, col i=A) ∨ (∀ i, col i=B) ∨
      ∃ i j r : Fin 3, i≠j ∧ i≠r ∧ j≠r ∧
        ((col i=A ∧ col j=A ∧ col r=B) ∨ (col i=B ∧ col j=B ∧ col r=A)) := by
  rcases hcover 0 with h₀ | h₀ <;>
    rcases hcover 1 with h₁ | h₁ <;>
      rcases hcover 2 with h₂ | h₂
  · exact Or.inl (fun i => by fin_cases i <;> assumption)
  · exact Or.inr (Or.inr ⟨0,1,2,by decide,by decide,by decide,Or.inl ⟨h₀,h₁,h₂⟩⟩)
  · exact Or.inr (Or.inr ⟨0,2,1,by decide,by decide,by decide,Or.inl ⟨h₀,h₂,h₁⟩⟩)
  · exact Or.inr (Or.inr ⟨1,2,0,by decide,by decide,by decide,Or.inr ⟨h₁,h₂,h₀⟩⟩)
  · exact Or.inr (Or.inr ⟨1,2,0,by decide,by decide,by decide,Or.inl ⟨h₁,h₂,h₀⟩⟩)
  · exact Or.inr (Or.inr ⟨0,2,1,by decide,by decide,by decide,Or.inr ⟨h₀,h₂,h₁⟩⟩)
  · exact Or.inr (Or.inr ⟨0,1,2,by decide,by decide,by decide,Or.inr ⟨h₀,h₁,h₂⟩⟩)
  · exact Or.inr (Or.inl (fun i => by fin_cases i <;> assumption))

end FullQueue
