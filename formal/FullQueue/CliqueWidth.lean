import FullQueue.MatchingWidth

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem monochromatic_clique_width {r A : Nat} (u : Fin (2*r) → P ⊕ C)
    (hA : ∀ i, D.project (u i) = A) (hinj : Function.Injective u)
    (hclique : ∀ i j, i ≠ j → H.Adj (u i) (u j)) : r ≤ D.width ⟨A,A⟩ := by
  obtain ⟨σ,hσ⟩ := sorted_family u D.rolePos (D.rolePos_injective.comp hinj)
  let low : Fin r → Fin (2*r) := fun i => ⟨i.val,by have hi := i.isLt; omega⟩
  let f : Fin r → (P ⊕ C) × (P ⊕ C) := fun i =>
    (u (σ (low i)),u (σ (low i).rev))
  let es := (List.finRange r).map f
  have hlow : ∀ i : Fin r, low i < (low i).rev := by
    intro i
    have hi := i.isLt
    simp only [Fin.lt_iff_val_lt_val,Fin.val_rev]
    dsimp [low]
    omega
  have hr : D.CellRainbow ⟨A,A⟩ es := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      refine ⟨hclique _ _ (σ.injective.ne (ne_of_lt (hlow i))),hσ (hlow i)⟩
    · apply List.pairwise_map.mpr
      apply (List.pairwise_lt_finRange r).imp
      intro i j hij
      have hlowij : low i < low j := hij
      exact ⟨hσ hlowij,hσ (Fin.rev_lt_rev.mpr hlowij)⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact ⟨hA _,hA _⟩
  have hb := D.length_le_width hr
  simpa [es] using hb

end FullQueue.NormalizedSample
