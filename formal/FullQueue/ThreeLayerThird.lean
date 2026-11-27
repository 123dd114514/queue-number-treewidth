import FullQueue.StrictCells

namespace FullQueue.NormalizedSample

variable {P C : Type} {n : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) 4} (D : NormalizedSample H L)

theorem three_layer_third_barrier (E M R F : Nat)
    (hbetween : (E<M ∧ M<R) ∨ (R<M ∧ M<E))
    (hFE : F ≠ E) (hFM : F ≠ M) (hFR : F ≠ R)
    (hE : D.NoPublicProject E) (hM : D.NoPublicProject M)
    (hR : D.NoPublicProject R) (hF : D.NoPublicProject F)
    (hEM : 2 ≤ D.width ⟨min E M,max E M⟩)
    (hMR : 2 ≤ D.width ⟨min M R,max M R⟩)
    (hER : 1 ≤ D.width ⟨min E R,max E R⟩) (hMM : 1 ≤ D.width ⟨M,M⟩)
    (hEF : 1 ≤ D.width ⟨min E F,max E F⟩)
    (hRF : 1 ≤ D.width ⟨min R F,max R F⟩) : False := by
  rcases hbetween with ⟨hem,hmr⟩ | ⟨hrm,hme⟩
  · have her := lt_trans hem hmr
    simp only [Nat.min_eq_left hem.le,Nat.max_eq_right hem.le] at hEM
    simp only [Nat.min_eq_left hmr.le,Nat.max_eq_right hmr.le] at hMR
    simp only [Nat.min_eq_left her.le,Nat.max_eq_right her.le] at hER
    by_cases hfe : F < E
    · have hfr := lt_trans hfe her
      simp only [Nat.min_eq_right hfr.le,Nat.max_eq_left hfr.le] at hRF
      have hc := D.strict_four_private_cost ⟨F,R⟩ ⟨E,R⟩ ⟨E,M⟩ ⟨M,M⟩ (by decide)
        ⟨hF,hR⟩ ⟨hE,hR⟩ ⟨hE,hM⟩ ⟨hM,hM⟩
        (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    by_cases hfm : F < M
    · have hef : E < F := by omega
      have hfr := lt_trans hfm hmr
      simp only [Nat.min_eq_right hfr.le,Nat.max_eq_left hfr.le] at hRF
      have hc := D.strict_four_private_cost ⟨E,R⟩ ⟨F,R⟩ ⟨M,R⟩ ⟨M,M⟩ (by decide)
        ⟨hE,hR⟩ ⟨hF,hR⟩ ⟨hM,hR⟩ ⟨hM,hM⟩
        (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    by_cases hfr : F < R
    · have hmf : M < F := by omega
      have hef := lt_trans hem hmf
      simp only [Nat.min_eq_left hef.le,Nat.max_eq_right hef.le] at hEF
      have hc := D.strict_four_private_cost ⟨E,R⟩ ⟨E,F⟩ ⟨E,M⟩ ⟨M,M⟩ (by decide)
        ⟨hE,hR⟩ ⟨hE,hF⟩ ⟨hE,hM⟩ ⟨hM,hM⟩
        (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    · have hrf : R < F := by omega
      have hef := lt_trans her hrf
      simp only [Nat.min_eq_left hef.le,Nat.max_eq_right hef.le] at hEF
      have hc := D.strict_four_private_cost ⟨E,F⟩ ⟨E,R⟩ ⟨E,M⟩ ⟨M,M⟩ (by decide)
        ⟨hE,hF⟩ ⟨hE,hR⟩ ⟨hE,hM⟩ ⟨hM,hM⟩
        (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
  · have hre := lt_trans hrm hme
    simp only [Nat.min_eq_right hme.le,Nat.max_eq_left hme.le] at hEM
    simp only [Nat.min_eq_right hrm.le,Nat.max_eq_left hrm.le] at hMR
    simp only [Nat.min_eq_right hre.le,Nat.max_eq_left hre.le] at hER
    by_cases hef : E < F
    · have hrf := lt_trans hre hef
      simp only [Nat.min_eq_left hrf.le,Nat.max_eq_right hrf.le] at hRF
      have hc := D.strict_four_private_cost ⟨R,F⟩ ⟨R,E⟩ ⟨M,E⟩ ⟨M,M⟩ (by decide)
        ⟨hR,hF⟩ ⟨hR,hE⟩ ⟨hM,hE⟩ ⟨hM,hM⟩
        (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    by_cases hmf : M < F
    · have hfe : F < E := by omega
      have hrf := lt_trans hrm hmf
      simp only [Nat.min_eq_left hrf.le,Nat.max_eq_right hrf.le] at hRF
      have hc := D.strict_four_private_cost ⟨R,E⟩ ⟨R,F⟩ ⟨R,M⟩ ⟨M,M⟩ (by decide)
        ⟨hR,hE⟩ ⟨hR,hF⟩ ⟨hR,hM⟩ ⟨hM,hM⟩
        (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    by_cases hrf : R < F
    · have hfm : F < M := by omega
      have hfe := lt_trans hfm hme
      simp only [Nat.min_eq_right hfe.le,Nat.max_eq_left hfe.le] at hEF
      have hc := D.strict_four_private_cost ⟨R,E⟩ ⟨F,E⟩ ⟨M,E⟩ ⟨M,M⟩ (by decide)
        ⟨hR,hE⟩ ⟨hF,hE⟩ ⟨hM,hE⟩ ⟨hM,hM⟩
        (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega
    · have hfr : F < R := by omega
      have hfe := lt_trans hfr hre
      simp only [Nat.min_eq_right hfe.le,Nat.max_eq_left hfe.le] at hEF
      have hc := D.strict_four_private_cost ⟨F,E⟩ ⟨R,E⟩ ⟨M,E⟩ ⟨M,M⟩ (by decide)
        ⟨hF,hE⟩ ⟨hR,hE⟩ ⟨hM,hE⟩ ⟨hM,hM⟩
        (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega) (by dsimp [QueueAudit.Inside]; constructor <;> omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
        (by simp only [ne_eq,QueueAudit.cell_ext_iff]; omega)
      omega

end FullQueue.NormalizedSample
