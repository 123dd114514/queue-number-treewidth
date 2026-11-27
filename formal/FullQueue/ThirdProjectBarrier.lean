import FullQueue.StayInProject

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem third_project_barrier (A B E r diag : Nat)
    (hAB : A ≠ B) (hEA : E ≠ A) (hEB : E ≠ B)
    (hA : D.NoPublicProject A) (hB : D.NoPublicProject B) (hE : D.NoPublicProject E)
    (hCross : r ≤ D.width ⟨min A B,max A B⟩) (hDiag : diag ≤ D.width ⟨A,A⟩)
    (hAE : 1 ≤ D.width ⟨min A E,max A E⟩) (hBE : 1 ≤ D.width ⟨min B E,max B E⟩)
    (hq : q ≤ 4) (hcost : q < r+diag+1) : False := by
  by_cases hab : A < B
  · simp only [Nat.min_eq_left hab.le,Nat.max_eq_right hab.le] at hCross
    by_cases hea : E < A
    · have heb := lt_trans hea hab
      simp only [Nat.min_eq_right heb.le,Nat.max_eq_left heb.le] at hBE
      have hc := D.three_private_cell_cost ⟨E,B⟩ ⟨A,B⟩ ⟨A,A⟩ hq
        ⟨hE,hB⟩ ⟨hA,hB⟩ ⟨hA,hA⟩ ⟨hea.le,le_refl _⟩ ⟨le_refl _,hab.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    by_cases hbe : B < E
    · have hae := lt_trans hab hbe
      simp only [Nat.min_eq_left hae.le,Nat.max_eq_right hae.le] at hAE
      have hc := D.three_private_cell_cost ⟨A,E⟩ ⟨A,B⟩ ⟨A,A⟩ hq
        ⟨hA,hE⟩ ⟨hA,hB⟩ ⟨hA,hA⟩ ⟨le_refl _,hbe.le⟩ ⟨le_refl _,hab.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    · have hae : A < E := by omega
      have heb : E < B := by omega
      simp only [Nat.min_eq_left hae.le,Nat.max_eq_right hae.le] at hAE
      have hc := D.three_private_cell_cost ⟨A,B⟩ ⟨A,E⟩ ⟨A,A⟩ hq
        ⟨hA,hB⟩ ⟨hA,hE⟩ ⟨hA,hA⟩ ⟨le_refl _,heb.le⟩ ⟨le_refl _,hae.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
  · have hba : B < A := by omega
    simp only [Nat.min_eq_right hba.le,Nat.max_eq_left hba.le] at hCross
    by_cases heb : E < B
    · have hea := lt_trans heb hba
      simp only [Nat.min_eq_right hea.le,Nat.max_eq_left hea.le] at hAE
      have hc := D.three_private_cell_cost ⟨E,A⟩ ⟨B,A⟩ ⟨A,A⟩ hq
        ⟨hE,hA⟩ ⟨hB,hA⟩ ⟨hA,hA⟩ ⟨heb.le,le_refl _⟩ ⟨hba.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    by_cases hae : A < E
    · have hbe := lt_trans hba hae
      simp only [Nat.min_eq_left hbe.le,Nat.max_eq_right hbe.le] at hBE
      have hc := D.three_private_cell_cost ⟨B,E⟩ ⟨B,A⟩ ⟨A,A⟩ hq
        ⟨hB,hE⟩ ⟨hB,hA⟩ ⟨hA,hA⟩ ⟨le_refl _,hae.le⟩ ⟨hba.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    · have hbe : B < E := by omega
      have hea : E < A := by omega
      simp only [Nat.min_eq_right hea.le,Nat.max_eq_left hea.le] at hAE
      have hc := D.three_private_cell_cost ⟨B,A⟩ ⟨E,A⟩ ⟨A,A⟩ hq
        ⟨hB,hA⟩ ⟨hE,hA⟩ ⟨hA,hA⟩ ⟨hbe.le,le_refl _⟩ ⟨hea.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega

end FullQueue.NormalizedSample
