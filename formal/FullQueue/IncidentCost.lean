import FullQueue.PrivateHeight

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

/-- Two distinct incident cells on the same side, followed by the common
diagonal, form an admissible weighted chain. -/
theorem incident_same_side_cost (M E R : Nat) (hq : q ≤ 4)
    (hE : D.NoPublicProject E) (hM : D.NoPublicProject M) (hR : D.NoPublicProject R)
    (hER : E ≠ R) (hside : (M<E ∧ M<R) ∨ (E<M ∧ R<M)) :
    D.width ⟨min M E,max M E⟩ + D.width ⟨min M R,max M R⟩ + D.width ⟨M,M⟩ ≤ q := by
  rcases hside with ⟨hme,hmr⟩ | ⟨hem,hrm⟩
  · simp only [Nat.min_eq_left hme.le,Nat.max_eq_right hme.le,
      Nat.min_eq_left hmr.le,Nat.max_eq_right hmr.le]
    by_cases her : E < R
    · have hc := D.three_private_cell_cost ⟨M,R⟩ ⟨M,E⟩ ⟨M,M⟩ hq
        ⟨hM,hR⟩ ⟨hM,hE⟩ ⟨hM,hM⟩ ⟨le_refl _,her.le⟩ ⟨le_refl _,hme.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    · have hre : R < E := by omega
      exact D.three_private_cell_cost ⟨M,E⟩ ⟨M,R⟩ ⟨M,M⟩ hq
        ⟨hM,hE⟩ ⟨hM,hR⟩ ⟨hM,hM⟩ ⟨le_refl _,hre.le⟩ ⟨le_refl _,hmr.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
  · simp only [Nat.min_eq_right hem.le,Nat.max_eq_left hem.le,
      Nat.min_eq_right hrm.le,Nat.max_eq_left hrm.le]
    by_cases her : E < R
    · exact D.three_private_cell_cost ⟨E,M⟩ ⟨R,M⟩ ⟨M,M⟩ hq
        ⟨hE,hM⟩ ⟨hR,hM⟩ ⟨hM,hM⟩ ⟨her.le,le_refl _⟩ ⟨hrm.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
    · have hre : R < E := by omega
      have hc := D.three_private_cell_cost ⟨R,M⟩ ⟨E,M⟩ ⟨M,M⟩ hq
        ⟨hR,hM⟩ ⟨hE,hM⟩ ⟨hM,hM⟩ ⟨hre.le,le_refl _⟩ ⟨hem.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega

end FullQueue.NormalizedSample
