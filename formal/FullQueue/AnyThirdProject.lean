import FullQueue.ThirdProjectBarrier

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

/-- An outer cell may have a public endpoint, since neither of the two
inner private cells can reuse it. -/
theorem three_private_tail_cost (a b c : QueueAudit.Cell)
    (hb : D.PrivateCell b) (hc : D.PrivateCell c)
    (hab : QueueAudit.Inside a b) (hbc : QueueAudit.Inside b c)
    (hneab : a ≠ b) (hneac : a ≠ c) (hnebc : b ≠ c) :
    D.width a + D.width b + D.width c ≤ q :=
  D.three_cell_cost a b c hab hbc hneab hneac hnebc
    (D.publicCompatible_symm (D.private_compatible hb))
    (D.publicCompatible_symm (D.private_compatible hc))
    (D.private_compatible hb)

theorem three_private_ends_cost (a b c : QueueAudit.Cell)
    (ha : D.PrivateCell a) (hc : D.PrivateCell c)
    (hab : QueueAudit.Inside a b) (hbc : QueueAudit.Inside b c)
    (hneab : a ≠ b) (hneac : a ≠ c) (hnebc : b ≠ c) :
    D.width a + D.width b + D.width c ≤ q :=
  D.three_cell_cost a b c hab hbc hneab hneac hnebc
    (D.private_compatible ha) (D.private_compatible ha)
    (D.publicCompatible_symm (D.private_compatible hc))

/-- The third project can be public: its endpoint is used only once. -/
theorem third_project_barrier_any_project (A B E r diag : Nat)
    (hAB : A ≠ B) (hEA : E ≠ A) (hEB : E ≠ B)
    (hA : D.NoPublicProject A) (hB : D.NoPublicProject B)
    (hCross : r ≤ D.width ⟨min A B,max A B⟩) (hDiag : diag ≤ D.width ⟨A,A⟩)
    (hAE : 1 ≤ D.width ⟨min A E,max A E⟩) (hBE : 1 ≤ D.width ⟨min B E,max B E⟩)
    (hq : q ≤ 4) (hcost : q < r+diag+1) : False := by
  by_cases hab : A < B
  · simp only [Nat.min_eq_left hab.le,Nat.max_eq_right hab.le] at hCross
    by_cases hea : E < A
    · have heb := lt_trans hea hab
      simp only [Nat.min_eq_right heb.le,Nat.max_eq_left heb.le] at hBE
      have hc := D.three_private_tail_cost ⟨E,B⟩ ⟨A,B⟩ ⟨A,A⟩
        ⟨hA,hB⟩ ⟨hA,hA⟩ ⟨hea.le,le_refl _⟩ ⟨le_refl _,hab.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    by_cases hbe : B < E
    · have hae := lt_trans hab hbe
      simp only [Nat.min_eq_left hae.le,Nat.max_eq_right hae.le] at hAE
      have hc := D.three_private_tail_cost ⟨A,E⟩ ⟨A,B⟩ ⟨A,A⟩
        ⟨hA,hB⟩ ⟨hA,hA⟩ ⟨le_refl _,hbe.le⟩ ⟨le_refl _,hab.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    · have hae : A < E := by omega
      have heb : E < B := by omega
      simp only [Nat.min_eq_left hae.le,Nat.max_eq_right hae.le] at hAE
      have hc := D.three_private_ends_cost ⟨A,B⟩ ⟨A,E⟩ ⟨A,A⟩
        ⟨hA,hB⟩ ⟨hA,hA⟩ ⟨le_refl _,heb.le⟩ ⟨le_refl _,hae.le⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
  · have hba : B < A := by omega
    simp only [Nat.min_eq_right hba.le,Nat.max_eq_left hba.le] at hCross
    by_cases heb : E < B
    · have hea := lt_trans heb hba
      simp only [Nat.min_eq_right hea.le,Nat.max_eq_left hea.le] at hAE
      have hc := D.three_private_tail_cost ⟨E,A⟩ ⟨B,A⟩ ⟨A,A⟩
        ⟨hB,hA⟩ ⟨hA,hA⟩ ⟨heb.le,le_refl _⟩ ⟨hba.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    by_cases hae : A < E
    · have hbe := lt_trans hba hae
      simp only [Nat.min_eq_left hbe.le,Nat.max_eq_right hbe.le] at hBE
      have hc := D.three_private_tail_cost ⟨B,E⟩ ⟨B,A⟩ ⟨A,A⟩
        ⟨hB,hA⟩ ⟨hA,hA⟩ ⟨le_refl _,hae.le⟩ ⟨hba.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    · have hbe : B < E := by omega
      have hea : E < A := by omega
      simp only [Nat.min_eq_right hea.le,Nat.max_eq_left hea.le] at hAE
      have hc := D.three_private_ends_cost ⟨B,A⟩ ⟨E,A⟩ ⟨A,A⟩
        ⟨hB,hA⟩ ⟨hA,hA⟩ ⟨hbe.le,le_refl _⟩ ⟨hea.le,le_refl _⟩
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega

end FullQueue.NormalizedSample
